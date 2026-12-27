import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s42433 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7584194609) (lf 6493992582353198022670) (lf 90117)) (node (lf 34636831121431) (lf 3375461) (lf 7674737344151785357360) (lf 34636831121431)) (node (lf 105015642841255) (lf 138546787123246) (lf 105015642841255) (lf 105015642841255)) (node (lf 44535523156041) (lf 1022424877082640398) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 1384593) (lf 2056379) (lf 7305739396888977145876) (lf 1384593)) (node (lf 12013854883) (lf 98965106622510) (lf 12013854883) (lf 12013854883)) (node (lf 103916399665325) (lf 1144013269855240244) (lf 103916399665325) (lf 103916399665325)) (node (lf 119311441649815) (lf 1044959918857977888) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 10805715085) (lf 3227927) (lf 7674728322658879438870) (lf 10805715085)) (node (lf 3154485291) (lf 16643981317) (lf 3154485291) (lf 3154485291)) (node (lf 13624713411) (lf 1135023662652096576) (lf 13624713411) (lf 13624713411)) (node (lf 140202699579599) (lf 1022425979815510078) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 3825410069) (lf 3440955) (lf 7231970441589584003104) (lf 3825410069)) (node (lf 91882494649641645356941328) (lf 98967589650476) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 13758980235) (lf 138552827412566) (lf 13758980235) (lf 13758980235)) (node (lf 136355080093924) (lf 8191075021639542636556) (lf 136355080093924) (lf 136355080093924)))) (node (node (node (lf 1597573) (lf 679987) (lf 8191183109130111352846) (lf 1597573)) (node (lf 86441664369572614550798350) (lf 3342697) (lf 8560226102284798001212) (lf 86441664369572614550798350)) (node (lf 66524279119913) (lf 16912449582) (lf 66524279119913) (lf 66524279119913)) (node (lf 6107603027) (lf 1022431474555158548) (lf 6107603027) (lf 6107603027))) (node (node (lf 13624369291) (lf 8523849841) (lf 8560289130689348747284) (lf 13624369291)) (node (lf 125906229436579) (lf 954862085975212084) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738356211759) (lf 116560447045686) (lf 35738356211759) (lf 35738356211759)) (node (lf 103972048106303450790821912) (lf 1022420480646676518) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 14161191059) (lf 3293473) (lf 7674584209669826576410) (lf 14161191059)) (node (lf 26941055082509) (lf 774706001621647390) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681115943860034904068) (lf 1144040757645852736) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859747) (lf 1022439174492110918) (lf 1859747) (lf 1859747))) (node (node (lf 1269787) (lf 3260741) (lf 8560289137286418513952) (lf 1269787)) (node (lf 12550856883) (lf 1026915279751872556) (lf 12550856883) (lf 12550856883)) (node (lf 13758980293) (lf 138553901154406) (lf 13758980293) (lf 13758980293)) (node (lf 1941731) (lf 8191183108030599725068) (lf 1941731) (lf 1941731)))) (node (node (node (lf 1155205) (lf 8523817079) (lf 5903651739295679725588) (lf 1155205)) (node (lf 105014032031887) (lf 3539315) (lf 105014032031887) (lf 105014032031887)) (node (lf 1116994424494424216) (lf 9297996781644673400884) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 48933972369429) (lf 936831194120192022) (lf 48933972369429) (lf 48933972369429))) (node (node (lf 1171471) (lf 3326211) (lf 7231844335302459260950) (lf 1171471)) (node (lf 88859811084653856798556166) (lf 12483354682) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551866551) (lf 918836583665762362) (lf 140200551866551) (lf 140200551866551)) (node (lf 12765696388194831515674) (lf 1130512369932877872) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 14295408787) (lf 3260715) (lf 8560172040397571784730) (lf 14295408787)) (node (lf 130304812884133) (lf 8412535039611866890270) (lf 130304812884133) (lf 130304812884133)) (node (lf 98531217821732469624815622) (lf 138552156323916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 7674485122781442850828) (lf 1892455) (lf 1892455))) (node (node (lf 14698111115) (lf 3457359) (lf 6936768496512700645414) (lf 14698111115)) (node (lf 103916265447603) (lf 125355869110316) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232238784583) (lf 1022395190134030348) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194605) (lf 8191020979543525720078) (lf 7584194605) (lf 7584194605)))) (node (node (node (lf 335877) (lf 66527500640313) (lf 7231862348601457147924) (lf 335877)) (node (lf 10625612834976808763408) (lf 3408255) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9224227824150620029082) (lf 8412670159695316156468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1761367) (lf 1022439171539320858) (lf 1761367) (lf 1761367))) (node (node (lf 927828394254614662) (lf 3293453) (lf 7231916392896497319958) (lf 927828394254614662)) (node (lf 3825541157) (lf 1144026463994478597) (lf 3825541157) (lf 3825541157)) (node (lf 35738222010417) (lf 136351925076026) (lf 35738222010417) (lf 35738222010417)) (node (lf 52232909938767) (lf 1130517868027969592) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 118209782161559) (lf 3424565) (lf 6789194540624220913696) (lf 118209782161559)) (node (lf 1450033) (lf 10604118046) (lf 1450033) (lf 1450033)) (node (lf 5436416069) (lf 136353267253326) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243941) (lf 7305586270103599759372) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1548443) (lf 3211609) (lf 8191183127821809025072) (lf 1548443)) (node (lf 65425170178103) (lf 100059853537326) (lf 65425170178103) (lf 65425170178103)) (node (lf 114912858267791) (lf 1130517865075179532) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 6789095451536813932558) (lf 8523751535) (lf 8523751535))))) (node (node (node (node (lf 155655) (lf 7583965233) (lf 7305658328797149446158) (lf 155655)) (node (lf 52231030448159) (lf 3539301) (lf 8560226095687728234544) (lf 52231030448159)) (node (lf 855785096552530086) (lf 1144026463994478638) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 62127843418185) (lf 1022439170734014478) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 1006739467) (lf 16980484285) (lf 7674692292762348781588) (lf 1006739467)) (node (lf 29140078338083) (lf 1089582) (lf 29140078338083) (lf 29140078338083)) (node (lf 139100906021037) (lf 9297996782744185028662) (lf 139100906021037) (lf 139100906021037)) (node (lf 122609976533143) (lf 846766896543399972) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 14027071633) (lf 3162395) (lf 8560289131788860375062) (lf 14027071633)) (node (lf 90067113590792198824411146) (lf 16912523388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14161633475) (lf 1135026961187029056) (lf 14161633475) (lf 14161633475)) (node (lf 1144036915530088654) (lf 972881979761164350) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 5973155865) (lf 3195197) (lf 7674701306558673305632) (lf 5973155865)) (node (lf 11879645328) (lf 9297969755648862617644) (lf 11879645328) (lf 11879645328)) (node (lf 14698504387) (lf 14630649946) (lf 14698504387) (lf 14698504387)) (node (lf 136355080077480) (lf 6936723446222775697420) (lf 136355080077480) (lf 136355080077480)))) (node (node (node (lf 1597575) (lf 2056371) (lf 8191210130727875624974) (lf 1597575)) (node (lf 88521357615247) (lf 3457387) (lf 8560226106682844512324) (lf 88521357615247)) (node (lf 94300641436780481642561560) (lf 1135033558256893998) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 6107586579) (lf 1022401787874983958) (lf 6107586579) (lf 6107586579))) (node (node (lf 9887652990688889487364) (lf 8523751489) (lf 6789095455934860443670) (lf 9887652990688889487364)) (node (lf 125906229502117) (lf 1026919680013271092) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956079) (lf 9298140897932261146678) (lf 69823350956079) (lf 69823350956079)) (node (lf 136903762043033) (lf 1022431475763118118) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 12013756563) (lf 3178789) (lf 7010555466210603302938) (lf 12013756563)) (node (lf 90673421238059478307651620) (lf 10603577374) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125908377247941) (lf 927853680941187148) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139018789) (lf 1022435876628267088) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10404224882845061103626) (lf 3211591) (lf 6936768495413189017636) (lf 10404224882845061103626)) (node (lf 12550824083) (lf 1144008871808335916) (lf 12550824083) (lf 12550824083)) (node (lf 130306155323589) (lf 17046683760) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056431) (lf 8191201122429109239820) (lf 2056431) (lf 2056431)))) (node (node (node (lf 122887) (lf 8523800663) (lf 7674539170375017906196) (lf 122887)) (node (lf 122606218043535) (lf 3449251) (lf 122606218043535) (lf 122606218043535)) (node (lf 34638576050203) (lf 963869282075672628) (lf 34638576050203) (lf 34638576050203)) (node (lf 12544308436063486623812) (lf 1022405086678351898) (lf 12544308436063486623812) (lf 12544308436063486623812))) (node (node (lf 81604190059559036492267526) (lf 3547567) (lf 8191075027137100775446) (lf 81604190059559036492267526)) (node (lf 127005875298467) (lf 113258757996608) (lf 127005875298467) (lf 127005875298467)) (node (lf 139650796044470) (lf 1144016568389730362) (lf 139650796044470) (lf 139650796044470)) (node (lf 14698569883) (lf 1130517867491098672) (lf 14698569883) (lf 14698569883))) (node (node (lf 7822230218758660702340) (lf 3440941) (lf 8191291202118238208026) (lf 7822230218758660702340)) (node (lf 8707655931444491223180) (lf 9297996769550045495326) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127007486173379) (lf 1144026463994773580) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798918) (lf 6051198665889813790732) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 102815008776331) (lf 3211601) (lf 7674674288259443916838) (lf 102815008776331)) (node (lf 99517816152213) (lf 138550008840236) (lf 99517816152213) (lf 99517816152213)) (node (lf 61028331806735) (lf 1022405085738827788) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389501005) (lf 6124994650483552600078) (lf 8389501005) (lf 8389501005)))) (node (node (node (lf 598033) (lf 16712007864) (lf 7674593213570546450452) (lf 598033)) (node (lf 10625612834976808763408) (lf 3309953) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1548349) (lf 119858847760436) (lf 1548349) (lf 1548349)) (node (lf 48934106488855) (lf 792721501991600160) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 3288473615) (lf 3244303) (lf 8191147084731138834454) (lf 3288473615)) (node (lf 7046897705) (lf 14362402902) (lf 7046897705) (lf 7046897705)) (node (lf 4362575921) (lf 9298185936127558189114) (lf 4362575921) (lf 4362575921)) (node (lf 52232909873183) (lf 855787289937690684) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 118209782210711) (lf 3408183) (lf 7305703374689027883040) (lf 118209782210711)) (node (lf 35737416622121) (lf 8486529181489698734110) (lf 35737416622121) (lf 35737416622121)) (node (lf 7047094345) (lf 963886876006727764) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243881) (lf 6493947545257412608012) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1319053) (lf 3342681) (lf 7305757426680649449520) (lf 1319053)) (node (lf 65425170161703) (lf 1144014369366392878) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609439694991) (lf 1022398488803180558) (lf 122609439694991) (lf 122609439694991)) (node (lf 7449927759) (lf 8191048001141289992206) (lf 7449927759) (lf 7449927759))))) (node (node (node (node (lf 286731) (lf 958547) (lf 7010555459613533536270) (lf 286731)) (node (lf 34636696870927) (lf 3457383) (lf 8560136028093227171896) (lf 34636696870927)) (node (lf 855784546461073558) (lf 14227767342) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 114912858316945) (lf 1022407285298987028) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 9597722763) (lf 69826975227999) (lf 7305793440084505690132) (lf 9597722763)) (node (lf 55528894308389) (lf 139646432821255) (lf 55528894308389) (lf 55528894308389)) (node (lf 16980091061) (lf 12214337590) (lf 16980091061) (lf 16980091061)) (node (lf 999917878962077846) (lf 1022425978070679588) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 1543675923) (lf 3408159) (lf 6789122479731647971354) (lf 1543675923)) (node (lf 12550758563) (lf 17046757502) (lf 12550758563) (lf 12550758563)) (node (lf 46734412161093) (lf 917568) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 1022431477776384068) (lf 1859683) (lf 1859683))) (node (node (lf 14563877015) (lf 3522881) (lf 7969876233336327274528) (lf 14563877015)) (node (lf 3959857203) (lf 837764092986343468) (lf 3959857203) (lf 3959857203)) (node (lf 44535388921925) (lf 8486529214475047567450) (lf 44535388921925) (lf 44535388921925)) (node (lf 892971) (lf 6936768482219049484300) (lf 892971) (lf 892971)))) (node (node (node (lf 1335443) (lf 137454121795762) (lf 5682272796012252938260) (lf 1335443)) (node (lf 105014166282391) (lf 3375473) (lf 8560289163674697580624) (lf 105014166282391)) (node (lf 136901614297241) (lf 7822239241346715402292) (lf 136901614297241) (lf 136901614297241)) (node (lf 14295916691) (lf 792716004433461270) (lf 14295916691) (lf 14295916691))) (node (node (lf 9887797121270329483268) (lf 8121098305) (lf 7674539171474529533974) (lf 9887797121270329483268)) (node (lf 8412526040113556504708) (lf 100064618348598) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705591) (lf 138550679928886) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117012018962530456) (lf 846773493613166640) (lf 1117012018962530456) (lf 1117012018962530456))) (node (node (lf 46732801122323) (lf 3309861) (lf 7969786158045244817434) (lf 46732801122323)) (node (lf 103915460059301) (lf 7527082316872943042590) (lf 103915460059301) (lf 103915460059301)) (node (lf 8412670172895966150788) (lf 963882477960216652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132933) (lf 1044959922079203408) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10404369013426299748362) (lf 3342663) (lf 7674674287159932289060) (lf 10404369013426299748362)) (node (lf 33538661834773) (lf 9298077842039919706156) (lf 33538661834773) (lf 33538661834773)) (node (lf 130306155323533) (lf 9150621013826612281444) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 8560181039900245147660) (lf 1859755) (lf 1859755)))) (node (node (node (lf 1171591) (lf 7986667575) (lf 6789122476433113088020) (lf 1171591)) (node (lf 8191075032088930599054) (lf 3391869) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94905178115550791936065562) (lf 98963563216948) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311307530389) (lf 1130500273828397082) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 87420906365067) (lf 3227913) (lf 7674584207470803320854) (lf 87420906365067)) (node (lf 1035927981128999046) (lf 524295) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 35738356260913) (lf 113262180548666) (lf 35738356260913) (lf 35738356260913)) (node (lf 1794253) (lf 1044959919931719728) (lf 1794253) (lf 1794253))) (node (node (lf 84023517438318590189256710) (lf 3440943) (lf 7674584212968361459744) (lf 84023517438318590189256710)) (node (lf 34637904994343) (lf 1144001175226941470) (lf 34637904994343) (lf 34637904994343)) (node (lf 1035941177349128326) (lf 954876378217087054) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777095) (lf 7231790286609372577804) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10805797013) (lf 3375445) (lf 7674701309857208188966) (lf 10805797013)) (node (lf 846777897163571348) (lf 1144008871808729132) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 100949364644900102929465358) (lf 1130500272888872972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676941) (lf 7010438366023221690382) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 79791760605869320014184452) (lf 2056315) (lf 7010555462912068419604) (lf 79791760605869320014184452)) (node (lf 88521290481808) (lf 94566925844524) (lf 88521290481808) (lf 88521290481808)) (node (lf 33539064504365) (lf 12080513076) (lf 33539064504365) (lf 33539064504365)) (node (lf 103367511432038939215151174) (lf 846764697520144416) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 5435957261) (lf 3178773) (lf 8191183113528157863958) (lf 5435957261)) (node (lf 15637749927) (lf 15301910628) (lf 15637749927) (lf 15637749927)) (node (lf 4362543137) (lf 112157702848576) (lf 4362543137) (lf 4362543137)) (node (lf 69825364418591) (lf 891816086956720188) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 7896026205551489900678) (lf 3178809) (lf 8560081971703559094304) (lf 7896026205551489900678)) (node (lf 62125695688721) (lf 981879282806931500) (lf 62125695688721) (lf 62125695688721)) (node (lf 5167996995) (lf 14227996756) (lf 5167996995) (lf 5167996995)) (node (lf 66527500738633) (lf 6125039685380314759180) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1548429) (lf 3473755) (lf 8560136023695180660784) (lf 1548429)) (node (lf 93696104730989123407757334) (lf 102262098051118) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 131406606491791) (lf 1022407284896333838) (lf 131406606491791) (lf 131406606491791)) (node (lf 7449731119) (lf 6789122473134578204686) (lf 7449731119) (lf 7449731119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 974931) (lf 7969786151448175050766) (lf 77978150488493595035746308)) (node (lf 52228882882575) (lf 3211625) (lf 7674737348549831868472) (lf 52228882882575)) (node (lf 66524279136309) (lf 1135026961187029038) (lf 66524279136309) (lf 66524279136309)) (node (lf 14027440272) (lf 1022418280415428628) (lf 14027440272) (lf 14027440272))) (node (node (lf 10403045515) (lf 140204511707326) (lf 8560181044298291658772) (lf 10403045515)) (node (lf 88255274414891845003001860) (lf 837768495663366196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738356244535) (lf 112162400469046) (lf 35738356244535) (lf 35738356244535)) (node (lf 48934106603545) (lf 1044959919126413348) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1812127763) (lf 3178785) (lf 7674566195271317061658) (lf 1812127763)) (node (lf 26941055131661) (lf 1144040758250029158) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926090784102505085681668) (lf 1035953265466703936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811043) (lf 1044959921273897028) (lf 811043) (lf 811043))) (node (node (lf 12416458905) (lf 3490115) (lf 8560181050895361425440) (lf 12416458905)) (node (lf 12282405043) (lf 927836086473326636) (lf 12282405043) (lf 12282405043)) (node (lf 12249124497688531386380) (lf 138553766936676) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811051) (lf 8191147079233580695564) (lf 811051) (lf 811051)))) (node (node (node (lf 106501) (lf 8389566517) (lf 7305586274501646270484) (lf 106501)) (node (lf 122608365609119) (lf 3391859) (lf 122608365609119) (lf 122608365609119)) (node (lf 1116994424628740264) (lf 9371765743541136310324) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 14698569923) (lf 1022424877619511318) (lf 14698569923) (lf 14698569923))) (node (node (lf 112711552835723) (lf 3195139) (lf 6493974572352735019030) (lf 112711552835723)) (node (lf 30239724216359) (lf 1035927978913873974) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638307647519) (lf 9150620988537844842550) (lf 34638307647519) (lf 34638307647519)) (node (lf 52232909840411) (lf 855780692867924016) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 83418980840614172431630340) (lf 3227943) (lf 8560117997202043240474) (lf 83418980840614172431630340)) (node (lf 130304007577765) (lf 8412526032412612132894) (lf 130304007577765) (lf 130304007577765)) (node (lf 56630687899719) (lf 125358016593996) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062977070778040516) (lf 5903597691702104670220) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 14698143899) (lf 3490125) (lf 7674728330355460833316) (lf 14698143899)) (node (lf 33538661720085) (lf 116559775957036) (lf 33538661720085) (lf 33538661720085)) (node (lf 15906480269) (lf 9372081023002843512934) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 5682263785514463297550) (lf 1941613) (lf 1941613)))) (node (node (node (lf 139271) (lf 66528440295481) (lf 8191075026037589147668) (lf 139271)) (node (lf 8191210140077751713934) (lf 3506557) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105016045559963) (lf 9298077846437966217268) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564368533) (lf 1022421579353014298) (lf 14564368533) (lf 14564368533))) (node (node (lf 711647915559436422) (lf 3178765) (lf 7674593214670058078230) (lf 711647915559436422)) (node (lf 3288670247) (lf 9060614208) (lf 3288670247) (lf 3288670247)) (node (lf 4362592313) (lf 9298140900131284402234) (lf 4362592313) (lf 4362592313)) (node (lf 2072789) (lf 1022421581366280248) (lf 2072789) (lf 2072789))) (node (node (lf 87421443301523) (lf 3244337) (lf 6789149504627947126816) (lf 87421443301523)) (node (lf 91277957943850287122169894) (lf 117658348077086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 4899528773) (lf 9298140911126400680014) (lf 4899528773) (lf 4899528773)) (node (lf 1071984270166999206) (lf 5682272791614206427148) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 10403094669) (lf 3424599) (lf 6936804530807277813808) (lf 10403094669)) (node (lf 1499191) (lf 12080021550) (lf 1499191) (lf 1499191)) (node (lf 122609573945547) (lf 1022421578413490188) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906480301) (lf 8191029986742780477454) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1187973) (lf 1007675) (lf 7969786154746709934100) (lf 1187973)) (node (lf 11208532131) (lf 94566925991980) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311925) (lf 8486529193584326639668) (lf 68723839311925) (lf 68723839311925)) (node (lf 119311441748167) (lf 1022425977802244128) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 9731956877) (lf 3293461) (lf 7674701301061115166742) (lf 9731956877)) (node (lf 12416589993) (lf 917509) (lf 12416589993) (lf 12416589993)) (node (lf 4765294659) (lf 1035941170838618176) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 999902478013808700) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 2214797335) (lf 3309881) (lf 7674674284960909033504) (lf 2214797335)) (node (lf 62126769446929) (lf 1144008871808188460) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107521035) (lf 119861129461846) (lf 6107521035) (lf 6107521035)) (node (lf 108807751488355205353373736) (lf 7231844329804901122060) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 18144022454287) (lf 3244383) (lf 7305793455477668479024) (lf 18144022454287)) (node (lf 101717107957911) (lf 119852807749678) (lf 101717107957911) (lf 101717107957911)) (node (lf 8781650092566125297806) (lf 1022418280012775438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913489) (lf 7305631307199385174030) (lf 62129856913489) (lf 62129856913489)))))) (node (node (node (node (node (lf 155653) (lf 7584161873) (lf 6936714440123032567822) (lf 155653)) (node (lf 52229017165847) (lf 3424613) (lf 8191246178216592326704) (lf 52229017165847)) (node (lf 105015642841239) (lf 139646432968750) (lf 105015642841239) (lf 105015642841239)) (node (lf 62127843434573) (lf 1022425976594284558) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 1384601) (lf 8389566525) (lf 7674674278363839266836) (lf 1384601)) (node (lf 12013887651) (lf 100064618266670) (lf 12013887651) (lf 12013887651)) (node (lf 12685107381) (lf 9372062981116543303732) (lf 12685107381) (lf 12685107381)) (node (lf 122609976631495) (lf 1022408385884373028) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 11879456909) (lf 3277079) (lf 7674737329858134196246) (lf 11879456909)) (node (lf 3020251171) (lf 16644087928) (lf 3020251171) (lf 3020251171)) (node (lf 14161584323) (lf 14362001472) (lf 14161584323) (lf 14161584323)) (node (lf 122609976598687) (lf 936853182742134846) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 5972893717) (lf 3473723) (lf 7674692299359418548256) (lf 5972893717)) (node (lf 97318323159184) (lf 8412526040109193527340) (lf 97318323159184) (lf 97318323159184)) (node (lf 13893198019) (lf 139652339056726) (lf 13893198019) (lf 13893198019)) (node (lf 128108541542568) (lf 8560009903114404757516) (lf 128108541542568) (lf 128108541542568)))) (node (node (node (lf 1138823) (lf 111830139851395718072385586) (lf 8560117990604973473806) (lf 1138823)) (node (lf 86441664369572614550765582) (lf 3359083) (lf 8191327250706466537534) (lf 86441664369572614550765582)) (node (lf 94298575369917379513745432) (lf 17046683694) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6107619411) (lf 1130517865612050452) (lf 6107619411) (lf 6107619411))) (node (node (lf 7453250302387237781643) (lf 8523849793) (lf 5903651740395191353366) (lf 7453250302387237781643)) (node (lf 99517413531813) (lf 981883683739484212) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356211743) (lf 8486457137089800208438) (lf 35738356211743) (lf 35738356211743)) (node (lf 12691900403601495359512) (lf 1022421580158320678) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 10403111059) (lf 3326241) (lf 8560036932408750424090) (lf 10403111059)) (node (lf 33538393350157) (lf 94568603549726) (lf 33538393350157) (lf 33538393350157)) (node (lf 117111747289283) (lf 138546787516480) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 1044959921408114758) (lf 1876069) (lf 1876069))) (node (node (lf 50031738740763) (lf 3293509) (lf 6789149506826970382372) (lf 50031738740763)) (node (lf 12282388643) (lf 1035922479140831276) (lf 12282388643) (lf 12282388643)) (node (lf 112713566560397) (lf 139653412798566) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941707) (lf 8560117989505461846028) (lf 1941707) (lf 1941707)))) (node (node (node (lf 1220741) (lf 8121147495) (lf 6493947549655459119124) (lf 1220741)) (node (lf 122606218076303) (lf 3252619) (lf 122606218076303) (lf 122606218076303)) (node (lf 1531963) (lf 918833285130879028) (lf 1531963) (lf 1531963)) (node (lf 48933972254741) (lf 1022435872735952918) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 43432789811215) (lf 3416479) (lf 7305631311597431685142) (lf 43432789811215)) (node (lf 88859811120682653817520134) (lf 112155286831109) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866527) (lf 927843783054721082) (lf 140200551866527) (lf 140200551866527)) (node (lf 104576584825607806998102042) (lf 936845486160740400) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 117110136283283) (lf 3309867) (lf 7674737332057157451802) (lf 117110136283283)) (node (lf 130303739076749) (lf 9371765731446508404766) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821735768226848774) (lf 139651667968076) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427989127239) (lf 8559928838321111941132) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 14698373275) (lf 3490127) (lf 7010555472807673069606) (lf 14698373275)) (node (lf 101716973740197) (lf 126455380754476) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523106831) (lf 1022398488668962828) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501029) (lf 8559955861018387841038) (lf 8389501029) (lf 8389501029)))) (node (node (node (lf 598021) (lf 113643491687329514818043960) (lf 7674584206371291693076) (lf 598021)) (node (lf 1297054836638023696) (lf 3473791) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 9224227824150619963546) (lf 954862084565925940) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232775721031) (lf 1130525562596212762) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 1187857) (lf 3326221) (lf 7305703369191469744150) (lf 1187857)) (node (lf 7046766629) (lf 1144026463994478599) (lf 7046766629) (lf 7046766629)) (node (lf 35738222010401) (lf 138550948364346) (lf 35738222010401) (lf 35738222010401)) (node (lf 69825364451415) (lf 1022435875017654328) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 100615985488019) (lf 3473717) (lf 6936768493214165762080) (lf 100615985488019)) (node (lf 26941189365801) (lf 136350046027806) (lf 26941189365801) (lf 26941189365801)) (node (lf 5973286981) (lf 138552290541646) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755045) (lf 7674521151578461880332) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805747853) (lf 3227993) (lf 8560118009296671146032) (lf 10805747853)) (node (lf 31339772698647) (lf 12214255662) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609573945487) (lf 1022435872064864268) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584211023) (lf 7010456380421731205134) (lf 7584211023) (lf 7584211023))))) (node (node (node (node (lf 286727) (lf 111225344864161882050265136) (lf 7674593210272011567118) (lf 286727)) (node (lf 17044242358287) (lf 3359079) (lf 8560289146082511536176) (lf 17044242358287)) (node (lf 855785096552530070) (lf 13825065006) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12396576851988690042896) (lf 1044959917650018318) (lf 12396576851988690042896) (lf 12396576851988690042896))) (node (node (lf 1812045835) (lf 139105000063164) (lf 8560136008302017871892) (lf 1812045835)) (node (lf 55528894275619) (lf 1105966) (lf 55528894275619) (lf 55528894275619)) (node (lf 16980091067) (lf 918834384642506806) (lf 16980091067) (lf 16980091067)) (node (lf 999917878962176198) (lf 1022420480512458788) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 14027202705) (lf 3195163) (lf 6051252716781923729434) (lf 14027202705)) (node (lf 11611234467) (lf 16912539772) (lf 11611234467) (lf 11611234467)) (node (lf 8338874188302428700867) (lf 1144034160575987776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1004422578034032798) (lf 1044959920871243838) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 10268893333) (lf 3277117) (lf 8191210140623480274976) (lf 10268893333)) (node (lf 97318323159184) (lf 9371756731943835041836) (lf 97318323159184) (lf 97318323159184)) (node (lf 14698504331) (lf 136354072559706) (lf 14698504331) (lf 14698504331)) (node (lf 893027) (lf 7674593209172499939340) (lf 893027) (lf 893027)))) (node (node (node (lf 1204363) (lf 1859795) (lf 8560172033800502018062) (lf 1204363)) (node (lf 105014166282395) (lf 3506539) (lf 8560289157077627813956) (lf 105014166282395)) (node (lf 101717107974297) (lf 138546787516462) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430150867) (lf 1022405086409916438) (lf 14430150867) (lf 14430150867))) (node (node (lf 9887797105876965343236) (lf 8389599345) (lf 7010456384819777716246) (lf 9887797105876965343236)) (node (lf 6641602578041397330052) (lf 1026919680147488820) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823350956063) (lf 125356540198966) (lf 69823350956063) (lf 69823350956063)) (node (lf 136903762026649) (lf 1022439172344627238) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 14161240211) (lf 3195173) (lf 7231916395095520575514) (lf 14161240211)) (node (lf 90673421238057828838834188) (lf 1144001175226794014) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 954875284410613892) (lf 9298086866831360507980) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 107598678076773038304280644) (lf 1022439175163199568) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10404368998033136959498) (lf 3227975) (lf 7674638258362913259556) (lf 10404368998033136959498)) (node (lf 6863008549520194945170) (lf 112161729380396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912724033677) (lf 138555109113976) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 7674701295563557027852) (lf 1958091) (lf 1958091)))) (node (node (node (lf 188423) (lf 8523800631) (lf 8559982885914686996500) (lf 188423)) (node (lf 122608365592727) (lf 3187075) (lf 122608365592727) (lf 122608365592727)) (node (lf 94905178124558541550665770) (lf 981883680853590068) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12544308434414017740820) (lf 1022407285701640218) (lf 12544308434414017740820) (lf 12544308434414017740820))) (node (node (lf 81605370651179753903570950) (lf 3383707) (lf 8560009908611962896406) (lf 81605370651179753903570950)) (node (lf 819747502366670982) (lf 117656804573248) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1144019321196298398) (lf 112162668904506) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 122610245066907) (lf 1022435874480783408) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1237015) (lf 3457325) (lf 8560226083593100328986) (lf 1237015)) (node (lf 8707709976289488486540) (lf 9371783745845017919518) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127008023044291) (lf 9372062994310682837068) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 6124985642184786214924) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 120407194820747) (lf 3244369) (lf 8560118003799113007142) (lf 120407194820747)) (node (lf 103916265447589) (lf 139649520484396) (lf 103916265447589) (lf 103916265447589)) (node (lf 43435743043599) (lf 1022407284762116108) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389500973) (lf 6493929531958414721038) (lf 8389500973) (lf 8389500973)))) (node (node (node (lf 335897) (lf 16711876792) (lf 8560036929110215540756) (lf 335897)) (node (lf 1297071879269580816) (lf 810734803271188510) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 35738222026805) (lf 9298140896832749518900) (lf 35738222026805) (lf 35738222026805)) (node (lf 47834326425623) (lf 1022413883174158368) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 5435957263) (lf 3260687) (lf 8560081966206000955414) (lf 5435957263)) (node (lf 11342766245) (lf 1026938371845161046) (lf 11342766245) (lf 11342766245)) (node (lf 4362575905) (lf 1144016568390123578) (lf 4362575905) (lf 4362575905)) (node (lf 69825364451359) (lf 1022421581634715708) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 6715326495144419672198) (lf 3424567) (lf 7674638256163890004000) (lf 6715326495144419672198)) (node (lf 62125695688745) (lf 1144001175227334686) (lf 62125695688745) (lf 62125695688745)) (node (lf 7047159881) (lf 119860995244116) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 7674539165976971395084) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1548449) (lf 3359067) (lf 7674692308155511570480) (lf 1548449)) (node (lf 93694038668630720082395158) (lf 102258876825646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 131406606491847) (lf 1022399588314824718) (lf 131406606491847) (lf 131406606491847)) (node (lf 7449927727) (lf 8559982882616152113166) (lf 7449927727) (lf 7449927727))))) (node (node (node (node (lf 548875) (lf 958515) (lf 7231916388498450808846) (lf 548875)) (node (lf 52228882915343) (lf 3506535) (lf 7674701319752812838968) (lf 52228882915343)) (node (lf 1515577) (lf 1135024762163740718) (lf 1515577) (lf 1515577)) (node (lf 14027440332) (lf 1022408384810631188) (lf 14027440332) (lf 14027440332))) (node (node (lf 10403029131) (lf 115457101795695841518534718) (lf 7674728321559367811092) (lf 10403029131)) (node (lf 55528894341157) (lf 139647037456430) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091053) (lf 1026920777310011446) (lf 16980091053) (lf 16980091053)) (node (lf 999917328870719638) (lf 1022431475628900388) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 1812111379) (lf 3473695) (lf 7010483408616565243930) (lf 1812111379)) (node (lf 12550758539) (lf 1035953267547095140) (lf 12550758539) (lf 12550758539)) (node (lf 55530505183301) (lf 16643981376) (lf 55530505183301) (lf 55530505183301)) (node (lf 827491) (lf 936856482887630916) (lf 827491) (lf 827491))) (node (node (lf 10805780629) (lf 3547567) (lf 8191237162221244547104) (lf 10805780629)) (node (lf 3557187619) (lf 102266124582956) (lf 3557187619) (lf 3557187619)) (node (lf 44535388872717) (lf 126459138850916) (lf 44535388872717) (lf 44535388872717)) (node (lf 909411) (lf 7231916387398939181068) (lf 909411) (lf 909411)))) (node (node (node (lf 1597587) (lf 8121131093) (lf 5903633724897170210836) (lf 1597587)) (node (lf 122606352326807) (lf 3457393) (lf 122606352326807) (lf 122606352326807)) (node (lf 136901614280873) (lf 8043600170231632674868) (lf 136901614280873) (lf 136901614280873)) (node (lf 14698602707) (lf 1022413882503069718) (lf 14698602707) (lf 14698602707))) (node (node (lf 9731940491) (lf 1729451534465302592) (lf 8191048005539336503318) (lf 9731940491)) (node (lf 8412526040113757855876) (lf 12214919222) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 34638576082975) (lf 139650191573046) (lf 34638576082975) (lf 34638576082975)) (node (lf 136354006220952) (lf 1022420481317765168) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 46732801155093) (lf 3326245) (lf 8191147086930162090010) (lf 46732801155093)) (node (lf 95119232770189) (lf 7822230222052832739358) (lf 95119232770189) (lf 95119232770189)) (node (lf 1026937276964839556) (lf 9298122895628379537484) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 130307766132901) (lf 1022439175700070488) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10671579283) (lf 3375437) (lf 7231970443788607258660) (lf 10671579283)) (node (lf 33538930286629) (lf 9371864818334892130348) (lf 33538930286629) (lf 33538930286629)) (node (lf 15906480325) (lf 9371981942711529554020) (lf 15906480325) (lf 15906480325)) (node (lf 2056395) (lf 8560226075896518934540) (lf 2056395) (lf 2056395)))) (node (node (node (lf 1237127) (lf 113039213253971785714155574) (lf 7231844334202947633172) (lf 1237127)) (node (lf 8191210140627843104918) (lf 3416479) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124557991190806554) (lf 1135006070465888308) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14295916741) (lf 1022418280818081818) (lf 14295916741) (lf 14295916741))) (node (node (lf 113809185431691) (lf 3260681) (lf 6494001593950499291158) (lf 113809185431691)) (node (lf 1035927981061849222) (lf 1105984) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738356260897) (lf 116560715481146) (lf 35738356260897) (lf 35738356260897)) (node (lf 2072795) (lf 1130531061630828592) (lf 2072795) (lf 2072795))) (node (node (lf 84023517546404981246148614) (lf 3457327) (lf 8191093047033168429088) (lf 84023517546404981246148614)) (node (lf 26941189316623) (lf 112160789856286) (lf 26941189316623) (lf 26941189316623)) (node (lf 1035945575395639430) (lf 117661569302606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407277777063) (lf 7674512144379207122956) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805797005) (lf 3424597) (lf 8191210143922015158310) (lf 10805797005)) (node (lf 828761849185206420) (lf 927840484519739438) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 100949364644900102929432590) (lf 1022418279878557708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676909) (lf 7231799294908138962958) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1187975) (lf 1024123) (lf 7231916391796985692180) (lf 1187975)) (node (lf 1335331) (lf 94567060062252) (lf 1335331) (lf 1335331)) (node (lf 68723570860085) (lf 136351522422836) (lf 68723570860085) (lf 68723570860085)) (node (lf 103367511432038939215151126) (lf 1022420480244023328) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 3288604689) (lf 3195157) (lf 8560117995003019984918) (lf 3288604689)) (node (lf 11879653541) (lf 15301927012) (lf 11879653541) (lf 11879653541)) (node (lf 4362477601) (lf 1135019264605519936) (lf 4362477601) (lf 4362477601)) (node (lf 69825364353055) (lf 936852083230507068) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 7896026205551422750854) (lf 3211577) (lf 6936804522011184791584) (lf 7896026205551422750854)) (node (lf 62125695672361) (lf 11543101484) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107537483) (lf 136353669906516) (lf 6107537483) (lf 6107537483)) (node (lf 108807456308923179341512744) (lf 6493974566855176880140) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 846764701211852940) (lf 3490139) (lf 7231979457584931782704) (lf 846764701211852940)) (node (lf 93696104730988573316399126) (lf 1144016568389681198) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8781650092566125297862) (lf 1022408384407977998) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718439) (lf 6936696425724523053070) (lf 17114718439) (lf 17114718439))))) (node (node (node (node (lf 1138821) (lf 974899) (lf 8560081961807954444302) (lf 1138821)) (node (lf 52231030431767) (lf 3228009) (lf 7674701321951836094524) (lf 52231030431767)) (node (lf 66524816023607) (lf 15301640238) (lf 66524816023607) (lf 66524816023607)) (node (lf 14027423888) (lf 846758100450377748) (lf 14027423888) (lf 14027423888))) (node (node (lf 11476787339) (lf 140204511576254) (lf 7969930269934786052116) (lf 11476787339)) (node (lf 88255274414894044227608580) (lf 98964972503092) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738356244527) (lf 8486421108292781178934) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526426865737) (lf 1022413883576811558) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 10134659219) (lf 3211553) (lf 8191075029336124031002) (lf 10134659219)) (node (lf 24741897609229) (lf 1144052852273938439) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681079912863791333380) (lf 125351842578496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876195) (lf 1130531062973005892) (lf 1876195) (lf 1876195))) (node (node (lf 14563942553) (lf 3178821) (lf 7969930276531855818784) (lf 14563942553)) (node (lf 12550840499) (lf 954857684640202796) (lf 12550840499) (lf 12550840499)) (node (lf 12249124496039062568972) (lf 139653278580836) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 614443) (lf 8560081960708442816524) (lf 614443) (lf 614443)))) (node (node (node (lf 172037) (lf 7852564565) (lf 7674521155976508391444) (lf 172037)) (node (lf 87421577519247) (lf 3424627) (lf 87421577519247) (lf 87421577519247)) (node (lf 1116994424628740248) (lf 837768491032854580) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 14698569875) (lf 1022425977131155478) (lf 14698569875) (lf 14698569875))) (node (node (lf 11611021453) (lf 3227907) (lf 6789122477532624715798) (lf 11611021453)) (node (lf 56628540153895) (lf 100064618741814) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823216672815) (lf 9371981917422762115126) (lf 69823216672815) (lf 69823216672815)) (node (lf 12765696389844703002698) (lf 1022421580829409328) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 10182981059645083369476) (lf 3260711) (lf 7674692296060883664922) (lf 10182981059645083369476)) (node (lf 103915728511117) (lf 810734801861902366) (lf 103915728511117) (lf 103915728511117)) (node (lf 56630687948871) (lf 126457528238156) (lf 56630687948871) (lf 56630687948871)) (node (lf 1062977070778040484) (lf 6051171644292049518604) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 12550627475) (lf 3359055) (lf 7674737337554715590692) (lf 12550627475)) (node (lf 93091568025198314593337380) (lf 117659287601196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707800064226900869260) (lf 138001326563388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194661) (lf 5903624714399380570126) (lf 7584194661) (lf 7584194661)))) (node (node (node (lf 204807) (lf 8121032793) (lf 8560009907512451268628) (lf 204807)) (node (lf 1318945) (lf 3539325) (lf 1318945) (lf 1318945)) (node (lf 105015911276699) (lf 113261777895476) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311307415701) (lf 1022424877887946778) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 7600770206283894702214) (lf 3195149) (lf 6789194535126662774806) (lf 7600770206283894702214)) (node (lf 3825541159) (lf 139646903238720) (lf 3825541159) (lf 3825541159)) (node (lf 35738356162593) (lf 125356808634426) (lf 35738356162593) (lf 35738356162593)) (node (lf 2072781) (lf 1022424879901212728) (lf 2072781) (lf 2072781))) (node (node (lf 118207768879251) (lf 3260721) (lf 7674593220167616217120) (lf 118207768879251)) (node (lf 91277957943850287122169870) (lf 119857371365406) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436416071) (lf 125358150811726) (lf 5436416071) (lf 5436416071)) (node (lf 1044962122311188646) (lf 5903633720499123699724) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1269909) (lf 3473751) (lf 7010591507102250238000) (lf 1269909)) (node (lf 31339772796951) (lf 1026919677798285358) (lf 31339772796951) (lf 31339772796951)) (node (lf 114912858300559) (lf 1022424876948422668) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413527748780) (lf 8559964868217642598414) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 1253509) (lf 2072827) (lf 8191147083631627206676) (lf 1253509)) (node (lf 11476967587) (lf 94567060209708) (lf 11476967587) (lf 11476967587)) (node (lf 68723839311917) (lf 9298185932829023305780) (lf 68723839311917) (lf 68723839311917)) (node (lf 119311441748119) (lf 1022431475360464928) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 10805715087) (lf 3326229) (lf 8191210135125922136086) (lf 10805715087)) (node (lf 15637815465) (lf 1089648) (lf 15637815465) (lf 15637815465)) (node (lf 5033730115) (lf 1135020364117164096) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099679) (lf 1044938474623098940) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 3825410071) (lf 3326265) (lf 7969822190140798730272) (lf 3825410071)) (node (lf 91880723694654925561987088) (lf 6862999537914772619308) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 13893214411) (lf 125358687682646) (lf 13893214411) (lf 13893214411)) (node (lf 136904835916005) (lf 7305631306099873546252) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 34636831121435) (lf 3277151) (lf 7674728336952530599984) (lf 34636831121435)) (node (lf 105015777091751) (lf 524334) (lf 105015777091751) (lf 105015777091751)) (node (lf 8781650092566125265038) (lf 846754801915494414) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211025) (lf 7674566188674247294990) (lf 7584211025) (lf 7584211025)))))) (node (node (node (node (node (lf 548869) (lf 7584161841) (lf 7674584203072756809742) (lf 548869)) (node (lf 34636831121423) (lf 3457381) (lf 8560181059691454447664) (lf 34636831121423)) (node (lf 100617327796375) (lf 13690830894) (lf 100617327796375) (lf 100617327796375)) (node (lf 44535523155985) (lf 1022431474152505358) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 756688309946728580) (lf 8389500989) (lf 8191183112428646236180) (lf 756688309946728580)) (node (lf 8338730055520019054755) (lf 8926003246) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100906021045) (lf 7896044233139708969014) (lf 139100906021045) (lf 139100906021045)) (node (lf 122609976631447) (lf 1022413883442593828) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 14026940557) (lf 3293463) (lf 8191291199919214952470) (lf 14026940557)) (node (lf 3959791659) (lf 16643981319) (lf 3959791659) (lf 3959791659)) (node (lf 13624729795) (lf 14630469696) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579551) (lf 1022431477373730878) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 3825475609) (lf 3506491) (lf 8191201133424225517600) (lf 3825475609)) (node (lf 11879678120) (lf 8486313016404165951532) (lf 11879678120) (lf 11879678120)) (node (lf 14698537163) (lf 8486529212276024311894) (lf 14698537163) (lf 14698537163)) (node (lf 1117020816129425576) (lf 6936714439023520940044) (lf 1117020816129425576) (lf 1117020816129425576)))) (node (node (node (lf 1204359) (lf 2056419) (lf 7674692289463813898254) (lf 1204359)) (node (lf 86441664369572064459407374) (lf 3391851) (lf 8560289153779092930622) (lf 86441664369572064459407374)) (node (lf 94300641405253634983526424) (lf 1035953265466703918) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 5839151171) (lf 1044959918052671508) (lf 5839151171) (lf 5839151171))) (node (node (lf 1155085) (lf 8523817073) (lf 6051225692985136201750) (lf 1155085)) (node (lf 125905692598437) (lf 12080685108) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956087) (lf 8486466144289054965814) (lf 69823350956087) (lf 69823350956087)) (node (lf 12691900403601361141784) (lf 1022424878693253158) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 12013723795) (lf 3359011) (lf 6789194537325686030362) (lf 12013723795)) (node (lf 33538124849165) (lf 9297933719155262193694) (lf 33538124849165) (lf 33538124849165)) (node (lf 125907840311491) (lf 139646433361984) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930430971973) (lf 1130531063107223622) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 50031738707987) (lf 3342661) (lf 7674593222366639472676) (lf 50031738707987)) (node (lf 12282388627) (lf 94565516705836) (lf 12282388627) (lf 12282388627)) (node (lf 13758980237) (lf 16643981424) (lf 13758980237) (lf 13758980237)) (node (lf 1941675) (lf 7231970430594467725324) (lf 1941675) (lf 1941675)))) (node (node (node (lf 1351813) (lf 8121147447) (lf 6789095454835348815892) (lf 1351813)) (node (lf 122608365592731) (lf 3309943) (lf 122608365592731) (lf 122608365592731)) (node (lf 34638710399003) (lf 927840484519837748) (lf 34638710399003) (lf 34638710399003)) (node (lf 64327403610133) (lf 1022439171270885398) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 43432789794827) (lf 3482023) (lf 7674566193072293806102) (lf 43432789794827)) (node (lf 88859811120685952419553286) (lf 112159246352448) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 140200551833759) (lf 12482773050) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967070931) (lf 1022431476434206768) (lf 14967070931) (lf 14967070931))) (node (node (lf 14295441557) (lf 3375405) (lf 8191246166121964421146) (lf 14295441557)) (node (lf 6936768500368374268044) (lf 837756396404949022) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 98531217821735768159698950) (lf 9298185946023162839116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65427989127207) (lf 5534689831825006821388) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 102815008776339) (lf 3539279) (lf 7674638259462424887334) (lf 102815008776339)) (node (lf 101716973740181) (lf 11543642156) (lf 101716973740181) (lf 101716973740181)) (node (lf 61029271347279) (lf 1022399588180606988) (lf 61029271347279) (lf 61029271347279)) (node (lf 7315693645) (lf 5682272792713718054926) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 204817) (lf 136904835801273) (lf 8560027921910960783380) (lf 204817)) (node (lf 1297071879269629976) (lf 3506559) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 9224218816401005428890) (lf 117659824472116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 65427317923927) (lf 1022407286104293408) (lf 65427317923927) (lf 65427317923927))) (node (node (lf 1140973581) (lf 3162383) (lf 7674638250666331865110) (lf 1140973581)) (node (lf 3825606697) (lf 14228168788) (lf 3825606697) (lf 3825606697)) (node (lf 4362575929) (lf 139650460008506) (lf 4362575929) (lf 4362575929)) (node (lf 52232909938719) (lf 1044959920468590648) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 118208171532435) (lf 3522869) (lf 7010555469509138186272) (lf 118208171532435)) (node (lf 35737416622125) (lf 138549069316126) (lf 35737416622125) (lf 35737416622125)) (node (lf 7047028805) (lf 139651802185806) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498697) (lf 8191029985643268849676) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1319061) (lf 3277145) (lf 7010609521500759752752) (lf 1319061)) (node (lf 65424767508503) (lf 1035927976698888238) (lf 65424767508503) (lf 65424767508503)) (node (lf 131405666967695) (lf 1022439170599796748) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210991) (lf 7231817309306648477710) (lf 7584210991) (lf 7584210991))))) (node (node (node (node (lf 548871) (lf 974965) (lf 6789194530728616263694) (lf 548871)) (node (lf 34636696870935) (lf 3408231) (lf 7010609525898806263864) (lf 34636696870935)) (node (lf 828762948696850582) (lf 1035941170838618158) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12396716465226540187664) (lf 1022401787740766228) (lf 12396716465226540187664) (lf 12396716465226540187664))) (node (node (lf 2885787659) (lf 2089087) (lf 7674701299961603538964) (lf 2885787659)) (node (lf 29140078370853) (lf 8926396462) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 927841584031465526) (lf 12685058221) (lf 12685058221)) (node (lf 999917878962176150) (lf 1022421580024102948) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 7674638256168252850316) (lf 3244315) (lf 6125039693076896153626) (lf 7674638256168252850316)) (node (lf 12550774955) (lf 17046741118) (lf 12550774955) (lf 12550774955)) (node (lf 1613893) (lf 15301640256) (lf 1613893) (lf 1613893)) (node (lf 1144036915530088606) (lf 1022425980218163268) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 10805780631) (lf 3350935) (lf 7305793446681575456800) (lf 10805780631)) (node (lf 1466419) (lf 7527091331768779194412) (lf 1466419) (lf 1466419)) (node (lf 8043708269824413548682) (lf 138553095848026) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007725) (lf 8560036924712169029644) (lf 1007725) (lf 1007725)))) (node (node (node (lf 1335435) (lf 1859763) (lf 8560181040999756775438) (lf 1335435)) (node (lf 122606352326811) (lf 3539307) (lf 8560226107782356140102) (lf 122606352326811)) (node (lf 136901614297269) (lf 139646433361966) (lf 136901614297269) (lf 136901614297269)) (node (lf 14698586323) (lf 1022407285433204758) (lf 14698586323) (lf 14698586323))) (node (node (lf 81000834017446539126980612) (lf 8389599297) (lf 7231817313704694988822) (lf 81000834017446539126980612)) (node (lf 8412490009117514285188) (lf 1035926879268028468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148527) (lf 12214730806) (lf 34638576148527) (lf 34638576148527)) (node (lf 136354006221012) (lf 1044959919260631078) (lf 136354006221012) (lf 136354006221012))) (node (node (lf 7748434236364146507923) (lf 3227941) (lf 7305703371390492999706) (lf 7748434236364146507923)) (node (lf 97318390292645) (lf 6862999530218191224862) (lf 97318390292645) (lf 97318390292645)) (node (lf 1026932878448541828) (lf 116561923440716) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280612) (lf 1130525566220091472) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10404369013426501148690) (lf 3260743) (lf 6936804524210208047140) (lf 10404369013426501148690)) (node (lf 1482805) (lf 8486421102795223040044) (lf 1482805) (lf 1482805)) (node (lf 15906513101) (lf 139654620758136) (lf 15906513101) (lf 15906513101)) (node (lf 1958059) (lf 7674728317161321299980) (lf 1958059) (lf 1958059)))) (node (node (node (lf 319495) (lf 7986798679) (lf 6125039689778361270292) (lf 319495)) (node (lf 122608365592719) (lf 3219847) (lf 122608365592719) (lf 122608365592719)) (node (lf 94905178124558541550665754) (lf 12080119860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368595) (lf 1022408385213284378) (lf 14564368595) (lf 14564368595))) (node (node (lf 81605370723237347941498886) (lf 3178761) (lf 6493992586751244533782) (lf 81605370723237347941498886)) (node (lf 1035920284480454790) (lf 524293) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 139650796044446) (lf 918836586081779770) (lf 139650796044446) (lf 139650796044446)) (node (lf 9224371956382669815962) (lf 1022439173015715888) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 47832447049751) (lf 3522861) (lf 8560289133987883630618) (lf 47832447049751)) (node (lf 8707709974640019669132) (lf 10603724830) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 127008023109831) (lf 9372081008709192351820) (lf 127008023109831) (lf 127008023109831)) (node (lf 108202919607636519910162470) (lf 6493920523659648335884) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 120409073868939) (lf 3260753) (lf 7674692302657953431590) (lf 120409073868939)) (node (lf 101716973625493) (lf 9371981911925203976236) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232104501263) (lf 1022408384273760268) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315497005) (lf 6789077437138304417806) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 598041) (lf 136904768684216) (lf 6789194534027151147028) (lf 598041)) (node (lf 10805829785) (lf 10604290078) (lf 10805829785) (lf 10805829785)) (node (lf 35738222026797) (lf 125356405981236) (lf 35738222026797) (lf 35738222026797)) (node (lf 65427317907527) (lf 1130500274231050272) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 2214731789) (lf 3293455) (lf 6936804516513626652694) (lf 2214731789)) (node (lf 11879653543) (lf 1117010363385823237) (lf 11879653543) (lf 11879653543)) (node (lf 35737953509409) (lf 13690830912) (lf 35737953509409) (lf 35737953509409)) (node (lf 69825364418639) (lf 882808887701962812) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7895918115861830975622) (lf 3473719) (lf 7969786161343779700768) (lf 7895918115861830975622)) (node (lf 35737416622097) (lf 837764092583591980) (lf 35737416622097) (lf 35737416622097)) (node (lf 1663051) (lf 125358553464916) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 8559982881516640485388) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1220749) (lf 3391835) (lf 7969840213335401267248) (lf 1220749)) (node (lf 93696104730989123407855654) (lf 918836583665713198) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609439662223) (lf 1022401787338113038) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735119) (lf 6125039686479826386958) (lf 8523735119) (lf 8523735119))))) (node (node (node (node (lf 286739) (lf 1007735) (lf 7305703364793423233038) (lf 286739)) (node (lf 52231030431771) (lf 3539303) (lf 8560145035292481929272) (lf 52231030431771)) (node (lf 35737953558581) (lf 14630469678) (lf 35737953558581) (lf 35737953558581)) (node (lf 114912791199888) (lf 1022413882368851988) (lf 114912791199888) (lf 114912791199888))) (node (node (lf 11476770955) (lf 140203773386943) (lf 8560172037099036901396) (lf 11476770955)) (node (lf 88253503491431971867082756) (lf 819754097153851444) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1135011022429913260) (lf 1135007169977516086) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1777753) (lf 1130517866685792292) (lf 1777753) (lf 1777753))) (node (node (lf 3422724115) (lf 3490079) (lf 7231844337501482516506) (lf 3422724115)) (node (lf 837764100167843978) (lf 1035953267681312868) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 55531042054213) (lf 16912449600) (lf 55531042054213) (lf 55531042054213)) (node (lf 843875) (lf 1022435875822960708) (lf 843875) (lf 843875))) (node (node (lf 12416393365) (lf 3359043) (lf 8560172043696106668064) (lf 12416393365)) (node (lf 3959873587) (lf 9297996777246626889772) (lf 3959873587) (lf 3959873587)) (node (lf 12249124497688531386436) (lf 15301738596) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909387) (lf 7305703363693911605260) (lf 909387) (lf 909387)))) (node (node (node (lf 1597603) (lf 8389566565) (lf 6493929535256949604372) (lf 1597603)) (node (lf 105014166282383) (lf 3482023) (lf 105014166282383) (lf 105014166282383)) (node (lf 136901614280857) (lf 100067638165556) (lf 136901614280857) (lf 136901614280857)) (node (lf 14430134467) (lf 846759199962005526) (lf 14430134467) (lf 14430134467))) (node (node (lf 11610988683) (lf 1729451534196801600) (lf 8559982887014198624278) (lf 11610988683)) (node (lf 1368103) (lf 1026920779524898870) (lf 1368103) (lf 1368103)) (node (lf 69823216705583) (lf 8486529194683838267446) (lf 69823216705583) (lf 69823216705583)) (node (lf 136354006204568) (lf 846773495223779376) (lf 136354006204568) (lf 136354006204568))) (node (node (lf 10182836929063844724740) (lf 3162407) (lf 8560081968405024210970) (lf 10182836929063844724740)) (node (lf 103915728511141) (lf 8043591150937750011934) (lf 103915728511141) (lf 103915728511141)) (node (lf 1630279) (lf 119860458373196) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 1044959922616074328) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10671579275) (lf 3440973) (lf 7674692301558441803812) (lf 10671579275)) (node (lf 33538930286613) (lf 113261241024556) (lf 33538930286613) (lf 33538930286613)) (node (lf 13758931085) (lf 9372063007504822370404) (lf 13758931085) (lf 13758931085)) (node (lf 1663147) (lf 8560289126291302236172) (lf 1663147) (lf 1663147)))) (node (node (node (lf 1368199) (lf 2039929) (lf 7305631310497920057364) (lf 1368199)) (node (lf 8191210140627843104910) (lf 3441021) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105016045559987) (lf 1144013269854847028) (lf 105016045559987) (lf 105016045559987)) (node (lf 117112149942421) (lf 846761398985261082) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 113810124972175) (lf 3293449) (lf 6789149499130388987926) (lf 113810124972175)) (node (lf 1384489) (lf 125353251864640) (lf 1384489) (lf 1384489)) (node (lf 35738356228145) (lf 117660227125306) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980287693) (lf 846777891659677752) (lf 16980287693) (lf 16980287693))) (node (node (lf 84023517546408279848181766) (lf 3522863) (lf 8560027928508030550048) (lf 84023517546408279848181766)) (node (lf 34637904994319) (lf 113260301500446) (lf 34637904994319) (lf 34637904994319)) (node (lf 1035945575865442438) (lf 963883577471844430) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108608413863) (lf 8191020978444014092300) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12684894363) (lf 3473749) (lf 8560226090190170095654) (lf 12684894363)) (node (lf 846776247694688404) (lf 963869282075574318) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 100949364644899552838074382) (lf 846753702403866636) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484301) (lf 7305586271203111387150) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 1253511) (lf 1040507) (lf 7305703368091958116372) (lf 1253511)) (node (lf 2617548835) (lf 810742499852582956) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860077) (lf 138550545711156) (lf 68723570860077) (lf 68723570860077)) (node (lf 103367511432038389123694614) (lf 1022421579755667488) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 5436088337) (lf 3227925) (lf 7674692293861860409366) (lf 5436088337)) (node (lf 12416524453) (lf 15435874309) (lf 12416524453) (lf 12416524453)) (node (lf 96716463925156082222497824) (lf 1144026463994478656) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 12913288357382309134366) (lf 1022431477239513148) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 1253401) (lf 3227961) (lf 7010591498306157215776) (lf 1253401)) (node (lf 62126769446957) (lf 94565516558380) (lf 62126769446957) (lf 62126769446957)) (node (lf 5167996939) (lf 138552693194836) (lf 5167996939) (lf 5167996939)) (node (lf 108807751456828358694338600) (lf 6789122472035066576908) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1302559) (lf 3539291) (lf 7674701315354766327856) (lf 1302559)) (node (lf 105015777091763) (lf 112155286831150) (lf 105015777091763) (lf 105015777091763)) (node (lf 8191291231262545068174) (lf 1022413881966198798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 7010483402019495477262) (lf 16040911055) (lf 16040911055))))) (node (node (node (node (lf 1204357) (lf 811091) (lf 6936804512115580141582) (lf 1204357)) (node (lf 52231030431759) (lf 3260777) (lf 8191237177614407335996) (lf 52231030431759)) (node (lf 35737953542185) (lf 917550) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728595) (lf 1022420479438716948) (lf 1728595) (lf 1728595))) (node (node (lf 13624270987) (lf 1148555359906676926) (lf 8560226080294565445652) (lf 13624270987)) (node (lf 99517413499043) (lf 918833288956182580) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356244511) (lf 113261912113206) (lf 35738356244511) (lf 35738356244511)) (node (lf 12691760790363645214744) (lf 1022418281623388198) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 10403094675) (lf 3244321) (lf 8560009910810986151962) (lf 10403094675)) (node (lf 33538124898317) (lf 6641602572536254922782) (lf 33538124898317) (lf 33538124898317)) (node (lf 97926681115941660810297348) (lf 1144039658134208576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892579) (lf 1022431477910601798) (lf 1892579) (lf 1892579))) (node (node (lf 14564139161) (lf 3195205) (lf 8191291205416773091360) (lf 14564139161)) (node (lf 12148170915) (lf 981879282807078956) (lf 12148170915) (lf 12148170915)) (node (lf 14027432139) (lf 15435956326) (lf 14027432139) (lf 14027432139)) (node (lf 109412288176133264657432618) (lf 6936804511016068513804) (lf 109412288176133264657432618) (lf 109412288176133264657432618)))) (node (node (node (lf 303109) (lf 7852564533) (lf 7969669061156398088212) (lf 303109)) (node (lf 105014032031895) (lf 3473779) (lf 105014032031895) (lf 105014032031895)) (node (lf 9150418326558640242840) (lf 102266661453876) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8043744303020015894674) (lf 936831192509579286) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 13758734477) (lf 3260675) (lf 6936696430122569564182) (lf 13758734477)) (node (lf 56628540203047) (lf 1144014369970962486) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216607263) (lf 1144014369366868022) (lf 69823216607263) (lf 69823216607263)) (node (lf 12765696389844703002650) (lf 1022424879364341808) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 10182981059645284720644) (lf 3309863) (lf 8191210137324945391642) (lf 10182981059645284720644)) (node (lf 130304812916909) (lf 9297969747952281223198) (lf 130304812916909) (lf 130304812916909)) (node (lf 98530627489893313900199942) (lf 13691125836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1044961022799544484) (lf 6493893502061884063756) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 14698111123) (lf 3408207) (lf 8560226089090658467876) (lf 14698111123)) (node (lf 93091568025198314593337364) (lf 119858310889516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1695823) (lf 124807724097604) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 6493920524759159963662) (lf 8389533805) (lf 8389533805)))) (node (node (node (lf 139269) (lf 8121032761) (lf 6493992585651732906004) (lf 139269)) (node (lf 35736342749209) (lf 3359103) (lf 35736342749209) (lf 35736342749209)) (node (lf 105015911211163) (lf 9298086853637220974644) (lf 105015911211163) (lf 105015911211163)) (node (lf 14295802005) (lf 1022425977399590938) (lf 14295802005) (lf 14295802005))) (node (node (lf 927820697673220230) (lf 3244301) (lf 6936768487716607623190) (lf 927820697673220230)) (node (lf 7046766631) (lf 139647037456448) (lf 7046766631) (lf 7046766631)) (node (lf 4362592305) (lf 126456320278586) (lf 4362592305) (lf 4362592305)) (node (lf 138553096569036) (lf 1022425979412856888) (lf 138553096569036) (lf 138553096569036))) (node (node (lf 100615985504407) (lf 3309873) (lf 8191102054232423186464) (lf 100615985504407)) (node (lf 91277957943850287122137102) (lf 125354929586206) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5973286983) (lf 126457662455886) (lf 5973286983) (lf 5973286983)) (node (lf 1071983720075411622) (lf 6493929530858903093260) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12684845197) (lf 3490135) (lf 7231952435987167510576) (lf 12684845197)) (node (lf 34638441930791) (lf 1035926877187244078) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609573945543) (lf 1022425976460066828) (lf 122609573945543) (lf 122609573945543)) (node (lf 1957999) (lf 5903651735997144842254) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1384581) (lf 2089211) (lf 8560081965106489327636) (lf 1384581)) (node (lf 12013838499) (lf 11543814188) (lf 12013838499) (lf 12013838499)) (node (lf 68723570810925) (lf 9298194940028278063156) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610110881991) (lf 1130517866417356832) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 11879456911) (lf 3162391) (lf 8560145016600784257046) (lf 11879456911)) (node (lf 15637881001) (lf 917511) (lf 15637881001) (lf 15637881001)) (node (lf 97322144410151951708749891) (lf 14227767360) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699612367) (lf 1044959920737026108) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 5972893719) (lf 3359035) (lf 8191183119025716002848) (lf 5972893719)) (node (lf 91882494582086001678942224) (lf 810742495222071340) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13758980291) (lf 14362214486) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915945) (lf 7674566187574735667212) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 52229017165851) (lf 3318163) (lf 7969876242132420296752) (lf 52229017165851)) (node (lf 105015777091735) (lf 125351036977198) (lf 105015777091735) (lf 105015777091735)) (node (lf 8781650092016033906830) (lf 1022420479036063758) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210993) (lf 8191075022739054264334) (lf 7584210993) (lf 7584210993)))))) (node (node (node (node (node (lf 90119) (lf 62129454063665) (lf 6789149494732342476814) (lf 90119)) (node (lf 52229017165839) (lf 3506533) (lf 8191291214212866113584) (lf 52229017165839)) (node (lf 105015642742935) (lf 112157702848558) (lf 105015642742935) (lf 105015642742935)) (node (lf 62127843434569) (lf 1022435872199081998) (lf 62127843434569) (lf 62127843434569))) (node (node (lf 1138699) (lf 14020088513050675347516) (lf 8560117993903508357140) (lf 1138699)) (node (lf 1351717) (lf 9060220974) (lf 1351717) (lf 1351717)) (node (lf 12685107373) (lf 102266795671606) (lf 12685107373) (lf 12685107373)) (node (lf 118211661586583) (lf 1022418281489170468) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 11879587985) (lf 3326231) (lf 8560226081394077073430) (lf 11879587985)) (node (lf 3959808043) (lf 16644104312) (lf 3959808043) (lf 3959808043)) (node (lf 14161600707) (lf 119854284357696) (lf 14161600707) (lf 14161600707)) (node (lf 140202699514015) (lf 936853184352747582) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 5972959257) (lf 3522875) (lf 8560136014899087638560) (lf 5972959257)) (node (lf 11879678096) (lf 810742498443296812) (lf 11879678096) (lf 11879678096)) (node (lf 13893197963) (lf 125358956118106) (lf 13893197963) (lf 13893197963)) (node (lf 136355080093864) (lf 7674584201973245181964) (lf 136355080093864) (lf 136355080093864)))) (node (node (node (lf 1335431) (lf 2056403) (lf 8191201123528620867598) (lf 1335431)) (node (lf 88521357615255) (lf 3441003) (lf 8560181070686570725444) (lf 88521357615255)) (node (lf 94300641436780481776779288) (lf 125351842578478) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 6107586627) (lf 1130531059751780372) (lf 6107586627) (lf 6107586627))) (node (node (lf 42334217707533) (lf 8523817025) (lf 6493947550754970746902) (lf 42334217707533)) (node (lf 125906229469349) (lf 12080021511) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356146207) (lf 119858981978166) (lf 35738356146207) (lf 35738356146207)) (node (lf 136903762043093) (lf 1022425978204897318) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 14161207443) (lf 3424547) (lf 6936768489915630878746) (lf 14161207443)) (node (lf 59926403915789) (lf 86865713938462) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377182403) (lf 113263388508236) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930430971941) (lf 972891875365814352) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 50031738707979) (lf 3162439) (lf 6789194542823244169252) (lf 50031738707979)) (node (lf 12550824099) (lf 1135001672419377196) (lf 12550824099) (lf 12550824099)) (node (lf 14027432133) (lf 16912449648) (lf 14027432133) (lf 14027432133)) (node (lf 1958115) (lf 7674692288364302270476) (lf 1958115) (lf 1958115)))) (node (node (node (lf 1613957) (lf 8523800679) (lf 7305604288900155785236) (lf 1613957)) (node (lf 105014031999119) (lf 3424633) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064422427) (lf 954862082686713908) (lf 33539064422427) (lf 33539064422427)) (node (lf 64327135043605) (lf 1044959918186889238) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 43433863667727) (lf 3514795) (lf 7969714098252183502870) (lf 43433863667727)) (node (lf 88859811120685952352403462) (lf 113254932676613) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015844192414) (lf 1135009369000771642) (lf 105015844192414) (lf 105015844192414)) (node (lf 14967070875) (lf 936845487771353136) (lf 14967070875) (lf 14967070875))) (node (node (lf 14295670933) (lf 3391789) (lf 8560181047596826542106) (lf 14295670933)) (node (lf 8707709976289488486564) (lf 102265185058846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 118211393151171) (lf 9298194953222417596492) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273252903) (lf 5903624713299868942348) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 120407194820755) (lf 3178833) (lf 8560081975002093977638) (lf 120407194820755)) (node (lf 103915996995749) (lf 136350985551916) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232238784527) (lf 1022401787203895308) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693613) (lf 5903633721598635327502) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 335889) (lf 16712007896) (lf 6494001592850987663380) (lf 335889)) (node (lf 1297071879269629968) (lf 3539327) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 9224227823600260169882) (lf 9298122882434240004148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232775720983) (lf 1022408385615937568) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 2214731791) (lf 3211535) (lf 7969786155846221561878) (lf 2214731791)) (node (lf 7046832169) (lf 14228185172) (lf 7046832169) (lf 7046832169)) (node (lf 35738221944865) (lf 8486529196882861523002) (lf 35738221944865) (lf 35738221944865)) (node (lf 69825364451407) (lf 1130531062167699512) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 118209782145171) (lf 3359031) (lf 7231916398394055458848) (lf 118209782145171)) (node (lf 62125695688749) (lf 139648580960286) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973352521) (lf 117661971955796) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 8559964867118130970636) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12684894349) (lf 3293529) (lf 7231970450385677025328) (lf 12684894349)) (node (lf 34638307581975) (lf 1135007169977434158) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609439695047) (lf 1044959917515800588) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735143) (lf 7674539167076483022862) (lf 8523735143) (lf 8523735143))))) (node (node (node (node (lf 155659) (lf 958563) (lf 6936768483318561112078) (lf 155659)) (node (lf 52228882915351) (lf 3424615) (lf 7674692312553558081592) (lf 52228882915351)) (node (lf 855785096552431766) (lf 1135020364117164078) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12396716465226405969936) (lf 1022405086275698708) (lf 12396716465226405969936) (lf 12396716465226405969936))) (node (node (lf 1812062219) (lf 8523604031) (lf 8560145015501272629268) (lf 1812062219)) (node (lf 55528357437477) (lf 139646903238702) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905971885) (lf 963870381587300406) (lf 139100905971885) (lf 139100905971885)) (node (lf 972895731106496662) (lf 1022424878559035428) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 1204243) (lf 3277083) (lf 6493974574551758274586) (lf 1204243)) (node (lf 11611234443) (lf 17046683655) (lf 11611234443) (lf 11611234443)) (node (lf 55531042021443) (lf 15435874368) (lf 55531042021443) (lf 55531042021443)) (node (lf 1144036915530023070) (lf 936856481277018180) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 12416393367) (lf 3375425) (lf 7674728328156437577760) (lf 12416393367)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 1679437) (lf 139652607492186) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 6789194529629104635916) (lf 893003) (lf 893003)))) (node (node (node (lf 1597579) (lf 1728691) (lf 8560226076996030562318) (lf 1597579)) (node (lf 88521357582479) (lf 3285391) (lf 8560289158177139441734) (lf 88521357582479)) (node (lf 136901614297257) (lf 1144052852273938478) (lf 136901614297257) (lf 136901614297257)) (node (lf 14295916739) (lf 1022408384944848918) (lf 14295916739) (lf 14295916739))) (node (node (lf 9887797121270128132100) (lf 8389533761) (lf 7305604289999667413014) (lf 9887797121270128132100)) (node (lf 8412526037914533249156) (lf 1135006071204577332) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638576148511) (lf 136351656640566) (lf 34638576148511) (lf 34638576148511)) (node (lf 119311374647448) (lf 1022418282294476848) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 1220629) (lf 3260709) (lf 7674638252865355120666) (lf 1220629)) (node (lf 103915728511147) (lf 810734798640676894) (lf 103915728511147) (lf 103915728511147)) (node (lf 1026937276495052932) (lf 117661435084876) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 107598678076771388835266596) (lf 1044949469739376720) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10404369013426501148682) (lf 3293511) (lf 7305739405685070168100) (lf 10404369013426501148682)) (node (lf 31339638579221) (lf 918828889500385324) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432077) (lf 139654889193596) (lf 14027432077) (lf 14027432077)) (node (lf 1859787) (lf 8560172032700990390284) (lf 1859787) (lf 1859787)))) (node (node (node (lf 581639) (lf 7986798647) (lf 6493974571253223391252) (lf 581639)) (node (lf 7010483411371519295630) (lf 3375485) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 94905178124558541550600218) (lf 1026919677798383668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311307530437) (lf 1022413882771505178) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 81605370723245044590043142) (lf 3211529) (lf 6789140491931134230550) (lf 81605370723245044590043142)) (node (lf 8486322021408760414342) (lf 1089600) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139650796011678) (lf 9371864826031473524794) (lf 139650796011678) (lf 139650796011678)) (node (lf 1794261) (lf 1130525564072607792) (lf 1794261) (lf 1794261))) (node (node (lf 84022336846697872777953286) (lf 3408175) (lf 6493992592248802672672) (lf 84022336846697872777953286)) (node (lf 8707709976289488437388) (lf 1026907583170478110) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 963883583311200390) (lf 116562057658446) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108203214782563297027211302) (lf 6789068428839538032652) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 8043618172539877081226) (lf 3342673) (lf 8560136018197622521894) (lf 8043618172539877081226)) (node (lf 846777897163571364) (lf 1135001672419770412) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 100949364644900102929465414) (lf 1022413881831981068) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484325) (lf 6936651389728249266190) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 598057) (lf 136904768684216) (lf 6936768486617095995412) (lf 598057)) (node (lf 10805829777) (lf 10604306462) (lf 10805829777) (lf 10805829777)) (node (lf 68723839311931) (lf 126455917625396) (lf 68723839311931) (lf 68723839311931)) (node (lf 52232641372183) (lf 1022418281220735008) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 3288473613) (lf 3326223) (lf 7674674279463350894614) (lf 3288473613)) (node (lf 12416524455) (lf 14630838362) (lf 12416524455) (lf 12416524455)) (node (lf 4362543153) (lf 1035940071326974016) (lf 4362543153) (lf 4362543153)) (node (lf 52232641437727) (lf 1022424880169648188) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 7896026202252887867526) (lf 3522871) (lf 8191147090228696973344) (lf 7896026202252887867526)) (node (lf 62126769446959) (lf 94562295332908) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302231115) (lf 126458065109076) (lf 5302231115) (lf 5302231115)) (node (lf 62129454227497) (lf 6051252709085342334988) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1548437) (lf 3440987) (lf 8191201142220318539824) (lf 1548437)) (node (lf 93696104730989123407855638) (lf 12482723886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 131405532684431) (lf 1022405085873045518) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735087) (lf 6493974567954688507918) (lf 8523735087) (lf 8523735087))))) (node (node (node (node (lf 548899) (lf 974947) (lf 7674638246268285353998) (lf 548899)) (node (lf 34636696838159) (lf 3178857) (lf 7674728341350577111096) (lf 34636696838159)) (node (lf 31339772813353) (lf 119854284357678) (lf 31339772813353) (lf 31339772813353)) (node (lf 114912791199888) (lf 1130500273425743892) (lf 114912791199888) (lf 114912791199888))) (node (node (lf 13624254603) (lf 140204511707358) (lf 7674737328758622568468) (lf 13624254603)) (node (lf 88255274378863047984037892) (lf 819754097288069172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 1144014369366474806) (lf 1564735) (lf 1564735)) (node (lf 66526426882133) (lf 1022439172210409508) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 5570207763) (lf 3522847) (lf 7305631313796454940698) (lf 5570207763)) (node (lf 1417261) (lf 1144040758115811430) (lf 1417261) (lf 1417261)) (node (lf 55531042086981) (lf 17046683712) (lf 55531042086981) (lf 55531042086981)) (node (lf 811075) (lf 1022439174357893188) (lf 811075) (lf 811075))) (node (node (lf 14563877013) (lf 3424579) (lf 7674737335355692335136) (lf 14563877013)) (node (lf 3959840803) (lf 918828887084367916) (lf 3959840803) (lf 3959840803)) (node (lf 100344827885064449117683724) (lf 136354743648356) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 811083) (lf 7674638245168773726220) (lf 811083) (lf 811083)))) (node (node (node (lf 7158066364012550996100) (lf 8389566549) (lf 6789077440436839301140) (lf 7158066364012550996100)) (node (lf 122606352326799) (lf 3359091) (lf 122606352326799) (lf 122606352326799)) (node (lf 833265998702641304) (lf 9150404814656219037748) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14430134419) (lf 1022420479572934678) (lf 14430134419) (lf 14430134419))) (node (node (lf 13758472331) (lf 3162371) (lf 6125039690877872898070) (lf 13758472331)) (node (lf 30239321546787) (lf 1035927978779656246) (lf 30239321546787) (lf 30239321546787)) (node (lf 69823216705567) (lf 9150611981338590085174) (lf 69823216705567) (lf 69823216705567)) (node (lf 1794139) (lf 1130506872374657072) (lf 1794139) (lf 1794139))) (node (node (lf 10182981044251920580612) (lf 3211559) (lf 7674674281662374150170) (lf 10182981044251920580612)) (node (lf 97318390243469) (lf 98966650126366) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834058006599) (lf 9298140910026889052236) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307497435301) (lf 1044959923018727518) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 12550660251) (lf 3457357) (lf 7674701308757696561188) (lf 12550660251)) (node (lf 31339638464533) (lf 7896161321232462676012) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 9372063008604333998182) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023323630321834) (lf 5534689832924518449166) (lf 9224444023323630321834) (lf 9224444023323630321834)))) (node (node (node (lf 1630343) (lf 66528440295513) (lf 7674566191972782178324) (lf 1630343)) (node (lf 8191210140627843072142) (lf 3473789) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105016045559979) (lf 112162266251316) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368581) (lf 1022420479841370138) (lf 14564368581) (lf 14564368581))) (node (node (lf 113810124955787) (lf 3326217) (lf 7305658333195195957270) (lf 113810124955787)) (node (lf 2751782949) (lf 126452897726528) (lf 2751782949) (lf 2751782949)) (node (lf 35738356228129) (lf 119859250413626) (lf 35738356228129) (lf 35738356228129)) (node (lf 1745101) (lf 1022420481854636088) (lf 1745101) (lf 1745101))) (node (node (lf 84023517546408279781031942) (lf 3211569) (lf 6494001599448057430048) (lf 84023517546408279781031942)) (node (lf 34637770711055) (lf 116558836432926) (lf 34637770711055) (lf 34637770711055)) (node (lf 8486466157489704943750) (lf 119860592590926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071984270166999238) (lf 8559955859918876213260) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1319067) (lf 3490133) (lf 8560289140584953397286) (lf 1319067)) (node (lf 846777897163456660) (lf 981883680853491758) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 114912858300615) (lf 1022420478901846028) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484269) (lf 7674521152677973508110) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 1384583) (lf 1007707) (lf 7674638249566820237332) (lf 1384583)) (node (lf 87650737709102135901454371) (lf 810742499986800684) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 35738221977645) (lf 139650057355316) (lf 35738221977645) (lf 35738221977645)) (node (lf 122610110882003) (lf 1022424878290599968) (lf 122610110882003) (lf 122610110882003))) (node (node (lf 5436219409) (lf 3277077) (lf 8191201127926667378710) (lf 5436219409)) (node (lf 15637749925) (lf 15436144742) (lf 15637749925) (lf 15637749925)) (node (lf 1597507) (lf 13825065024) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 972880880249536572) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1677910037) (lf 3277113) (lf 7231952427191074488352) (lf 1677910037)) (node (lf 62125695672337) (lf 1135001672419229740) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107553867) (lf 139652204838996) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205487591464) (lf 6936696424625011425292) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 18144022454295) (lf 3162463) (lf 8191210149419573297200) (lf 18144022454295)) (node (lf 101717107957927) (lf 113254932676654) (lf 101717107957927) (lf 101717107957927)) (node (lf 8781587041621250719886) (lf 1130500273023090702) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718415) (lf 7231844330904412749838) (lf 17114718415) (lf 17114718415))))) (node (node (node (node (lf 1335429) (lf 811059) (lf 7674674275065304383502) (lf 1335429)) (node (lf 86441664369572614550798358) (lf 3309929) (lf 8191291220809935880252) (lf 86441664369572614550798358)) (node (lf 66524816023605) (lf 16643981358) (lf 66524816023605) (lf 66524816023605)) (node (lf 5839167571) (lf 1022424877485293588) (lf 5839167571) (lf 5839167571))) (node (node (lf 11476885643) (lf 8523849849) (lf 8560262109091584475156) (lf 11476885643)) (node (lf 125905692565667) (lf 927840488210939956) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823350956091) (lf 9298086854736732602422) (lf 69823350956091) (lf 69823350956091)) (node (lf 12691900403601495457816) (lf 846767996055027750) (lf 12691900403601495457816) (lf 12691900403601495457816))) (node (node (lf 12013707411) (lf 3277089) (lf 6493992588950267789338) (lf 12013707411)) (node (lf 33538393350181) (lf 6862963501421172195358) (lf 33538393350181) (lf 33538393350181)) (node (lf 97926681115943859833552900) (lf 1135033558256894016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1859779) (lf 1022435875957178438) (lf 1859779) (lf 1859779))) (node (node (lf 7969822190145161576596) (lf 3227973) (lf 8560226086891635212320) (lf 7969822190145161576596)) (node (lf 12148170899) (lf 11543248940) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082829) (lf 136354877866086) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 7674674273965792755724) (lf 1958125) (lf 1958125)))) (node (node (node (lf 565253) (lf 7852433461) (lf 8559964871516177481748) (lf 565253)) (node (lf 122606218076311) (lf 3506547) (lf 122606218076311) (lf 122606218076311)) (node (lf 1116994424628641944) (lf 8412553066105004310580) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1744981) (lf 1022431474689376278) (lf 1744981) (lf 1744981))) (node (node (lf 7527046280383705464964) (lf 3293443) (lf 7010483406417541988374) (lf 7527046280383705464964)) (node (lf 88858040197222780681601030) (lf 12483338298) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911309471) (lf 9372062982216054931510) (lf 105015911309471) (lf 105015911309471)) (node (lf 12765696389844702937114) (lf 1022425978875985968) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 12147925139) (lf 3326247) (lf 7674728324857902694426) (lf 12147925139)) (node (lf 103915460010125) (lf 6863008537417445982238) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217785703672605851654) (lf 136353133035596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062975421309026468) (lf 6936615359831718608908) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 12550627467) (lf 3440975) (lf 6789194543922755797030) (lf 12550627467)) (node (lf 93091568025196665124454420) (lf 981879284283686956) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 44535523139599) (lf 138002668740688) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194637) (lf 7674512145478718750734) (lf 7584194637) (lf 7584194637)))) (node (node (node (lf 204805) (lf 8120901689) (lf 6789140490831622602772) (lf 204805)) (node (lf 35736342749201) (lf 3383707) (lf 35736342749201) (lf 35736342749201)) (node (lf 9224227824150620029098) (lf 116560312827956) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 972894631594852500) (lf 1022431474957811738) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 927828394321764486) (lf 3260685) (lf 7010555464011580047382) (lf 927828394321764486)) (node (lf 3288670245) (lf 13691314252) (lf 3288670245) (lf 3288670245)) (node (lf 4362592289) (lf 12483166266) (lf 4362592289) (lf 4362592289)) (node (lf 1826911) (lf 1022431476971077688) (lf 1826911) (lf 1826911))) (node (node (lf 118208171548823) (lf 3375413) (lf 8560036935707285307424) (lf 118208171548823)) (node (lf 91277957943849737030778894) (lf 126454441230366) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7047028807) (lf 13825343566) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 7231799293808627335180) (lf 1908841) (lf 1908841))) (node (node (lf 1269901) (lf 3178841) (lf 7674674293757002055728) (lf 1269901)) (node (lf 34638441930775) (lf 98963563118638) (lf 34638441930775) (lf 34638441930775)) (node (lf 131405666967751) (lf 1022431474018287628) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 6493947546356924235790) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 1253521) (lf 2056411) (lf 7010591491709087449108) (lf 1253521)) (node (lf 11476983971) (lf 98964972404782) (lf 11476983971) (lf 11476983971)) (node (lf 11658630518499585720364) (lf 9371981916323250487348) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 122610110881943) (lf 1022435873407041568) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 14026940559) (lf 3211543) (lf 7305793441184017317910) (lf 14026940559)) (node (lf 1400875) (lf 1106032) (lf 1400875) (lf 1400875)) (node (lf 13356277955) (lf 116555749425216) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612319) (lf 1022424880303865918) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 2214797333) (lf 3391803) (lf 8560118000500578123808) (lf 2214797333)) (node (lf 91882494649641645491159056) (lf 7527082324569524437036) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698520779) (lf 136353804124246) (lf 14698520779) (lf 14698520779)) (node (lf 136904835899561) (lf 7969714092754625363980) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 18144022421519) (lf 3514795) (lf 8560172052492199690288) (lf 18144022421519)) (node (lf 101717107859607) (lf 7516717102) (lf 101717107859607) (lf 101717107859607)) (node (lf 1712209) (lf 1022421578547707918) (lf 1712209) (lf 1712209)) (node (lf 7584194641) (lf 8560009904213916385294) (lf 7584194641) (lf 7584194641)))))))
set_option maxRecDepth 524288 in
private def p42433 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e629d1c3ab10614e8643c8307095a112a9cad32727294e7e3e38713107a11dc1c784150e5a4e761dd8a05940a28d44b1539b860a11b49905399907a1c4c3e38365060211dc3968329272f280c5248948a72b0e3c20a83eca727254c4c15257a4ae208a9c8c39927214b963f5884f057a4b941ae5391885a0f4a9c7c2931d154e3616b8eaca6df4dbc038538b80e24dbc058498fa4a2263a507ca0f149226fa9c4c6a70d154e1e51a8a04a70b247c13448d1948623440385383939e098c4c68922a68318349a08070a703280c5248a54a6ff063c042537d896a2fea9bdc9df11fb292c47e534f83324d3a51cca531472208a9bccc3b172211cc5be4c3b88ea11f461d535984c64d64480537781e609aa9bac03f0c864dc409b937393c223ce52688f293c7278c521936ca6e3158c352536fa6a6233a9b6c91d04d54dae0888150a6d34da46b286e11b054da637186e71aa54d9e6c786ed9aae1bb46bc48db832205aa0d7c1af11b54d96524896aa6c720f451dca491476208a9b0ca4313c54d7e48c88e5949623929aec26326b7278c9acca4312394d5e5088982a6ab247413149c993924d4e52688daa6a3066c9a7c10701094d360848084987f11e42378c3ea6970674434534991b6293447f5347809623fc0a8534595e22bcc042534389e609a2469c07111a627929a0c8d11486272a496ca4312594cfe07f8084a67b0674042533b860a11d42275339889e261c36153378212186299ac1b7247b121c91e533387520e9c978533190ee0e540d192490d7a261e4c3899313e94cbe43e87f311314c76428931ca65b041c13849d994922762512c7e30c061e7451285ce938727fc4e1532b82160212994c993130d4c9e4b68a11946a284296bc79d25ae260a96ac87909624b52992c879072a12bc2255323a4a2293a990c87909324b5298fc49d246926ee52f89baa5bb1c5496e531d829a0fca3a4c53b0e914c6e17c8440a6332464484ca4b12114c5e48f931591a601c2989c91d12eb290c4ba4a25944a294c4de497993fa25e2988c6230ce54c3e3aa87849197232c4a24a2994521e72979c881105e0e9c1d492f30d99294606390269187230c528530d836e4c1a985c30d090e02f41a549eb94be27aa0e6c881062607342325309824605ca983c881074212fc23053058c5e18c401b438781aa0e0a1c2c38701020e12981c8810986226a980c5870b0600da3a7c7150e9d4bfe38e87f50a9a1d7297ec57b25d14bee17882eb0e754be638e87210599288e4658a230f3927ce3ce8359144a294c4a748c7918e27ca97bc0bd069927b652989eca5eb162c979c589006d4bc62c0857d006d493e92789eca5df1c7c3908036a5db18cc37d86cc936f28d44db52eb838a072401b52e98fb24a424bfc71b0f9e1cea4aac28107420b4a462c71b0fa64a422e5c71512fe260c46188c5129e2834514835f0e9e172c3ce48c991922552973c4e107d94b963a592e392a24b865248a0ea5bf0c1c1ac443b88761e7296ec53b0e9d4b6e0818388a5b31e744f892d7946a28a296ac39508954b4e183839508a5166635d859913d6297c4d952d19012200c90552cf860e0dbc1ac52cd93d6297c5274953946a254a965c11b02910b2e02a82caa5932e1c5c588a117114b1e26a8422a58b109c038897711a728bc46952c389fe15423a9c0550ea60b32960c04505d609e415752bf87fa10da95ec05505da0b2a95dc17f022604d413292b991e606be526891a835b06bc00781aca56f03b4130411f8242047c41852b580ce018404580a8a5670e6c22f52b18732102a957c67710614ab6404860ca55704ac32786cb0c794aa6021819501094a1e3aa9286a54f09e41e882aaa54b09e415652a385ee1e12950c0570a0a15ec2a7529f8e361c7c296529da5221edc43f81cea5370bb41758346a5274a4c8ca8561233d46368c6855b0ab2463a8c6d1970ac2463294cc7d10f054a5e94b91990ab2465294bc55f0aca463294ac5e70a0a153a949c5690aca463a948c881061a1eda947c19d25154a3602083430b6202fa943c055250d4a2e02a82ef01094a2617284e108454a1e16780350aa54a163418830a507177430c528180ae021293fc43d0ef60aba93ec8051012467a19dc33b071549ee38e927990fa20c293bc3d5086d49d61e58436a4e7078c0f383d492572934495526f85d649ba938c19904e149be02a8279059d49b602a82ef059e007c042526b80aa0bb416852698026001c00080710a7a23344d3ca4b134d499e43992630d7e11344f58813119649965278886a4c721cc4be89851196231c52789f30d7a1afc408878f110d498625980c70441497e186834d03be119292ec87b0f9e222a92dd259110e293c465897d146e112c3cc8822a4b31e2c3c888230896495e51d8a491301495603f86aea4a726e43ce88c71455494652f897ca49f230c53046398c721b3291fc713107a1f1c91f524d87360f5239cc71b0e71492e4808a4311d126464648990a493068c22946f78a4a00da2c2c87f0c661bdc2c286cca48f1c6c294873ea48b2984921ca5312fd49061c8844aa47f0a4c397523d861a118a91dc1a3060e1af44108452a473239452589c68877294c51244398876020c21c523790ee188435d523590ee068c2274a5d94be297231dc14707a118e631c863b006d48ce03f80830715) (q (ReplayFast.packedGroup 6 0x4b961838452a5a70bec3c352c78fee225a95fc9bf13b219c2956c0fd01bd4aae1808a288beb1eac2fa52a789fe154a93fc43b141949d645b88c0a4bf15cc91b525b907a4eca2e5c7f10b95475602791d4a4b300e49c5524990f24ce2512c56f1449166643b8598a4830bd493f523b9102497a691c4b3247530ee439925a94d301446914a5f8e364f4a529c4af266118e643f8638949b0114953478d8f1a4962525c71525c91d26426874894930b949634a478ace4ab2522c8792491290e38a93d6948311ec61d4a3f90f2490251ec04b26d528de17c934e946b21e499d4a33831e4afa517c7d925ed28b625692d2945719dc9554a1d85ea49d250dc10306751d3638a874c889f21e4227472b8e261caa09ac03b02690a5e01e8296853300f414c4295807a0a5228fc03f0a3d146e01f851a8a3300fc28c451d807e1472056c039015902be01c80ae815300e405440ab807202aa058c0390161054e025815282a3012c0a841578096055a0aac04b02a9053e025814e827300ec09c40c980920322066c0490199032e02480ca819f012406742c1809a0b02161c04d05850afe02682be858f0134163413d807604f2290c03f0a410a6e01e829a858b0134162413b807604ea09bc03b026d14fe027853e8a83013c2a0453d809e14f22a2c04f0a89150e02785428e971c543a5494794a6251a4caca5f1329249652f892491ab297c46a4a0b94be282a4b3ca5f12cd0c265178308917b28bc45e49a1945e268249dca2f127524be517892e91bf28bc46f49ff945e28724adca2f12b523ae51788ea939b28bc4e649ad945e26b245dca43117526ae5218a1a933f290c4cf4939948624e2480ca43120123d652188f49327290c4d5496f932625ba4b2c99312c925364c9894c922f264c48b492793fe249a4eec9ff13b9275e4ff89d6937327fc4dc491593fe2452514ca351451288651a8a3289fb292427e4277949209da501ca49148d2586524896093a729244e949a59492280a4c6c98d134927f64c68a2093d326344f449cf931a273a4d8c98d1361214e4fe885291af27f446b4a1f93fa287a4aec9fd12b924f64fe893c926327f44984a2793fa29a245cca4d11712676526899c931329344c4490b949a242a45bca4b116d27de52589f6926b292c49a4853948a214a411ca411045266651f8822932f28f44114995946e208a3ceca2d0f39250e515879c9283289c3ce44fd932e13f2493c99909f924964ca84fc8613250418448d792860c2213bc92704ed2356492827680e3235c03848cf91aa01c2466c8cf00e1230646680708033230400c48bd917a006245fc8bf003122ee45d8018917322e400c53e58a2e1f1441d859b014a0d34143872e94cf299c449444b90f2112a229c87908a5113643c844c88a321e4228488790e6221a449c87511251afe43b86be8d8721dc36146bb90ee1aea35ec8770d791b0643b86c08e5b1c4c396472f8e261cba2ebc0570bad236e02988daa6171f64985523d910248f299ac8812669255602a89548ea70bb43a953bd85d60b2a97dc71b25f54b2e02192caa587015c961530980a64c22976c87f25d94ace44092b2a52b015c94a52a585d64a92943c2f1250d4a36082928c859b015416642cf80aa0b3a169c05505a5154e02b85528aaf015c2ab455180ae15422a7c0570a9d155602b8554913721f444d489990fa226244bc87d112d227643e889c85a3015416842ad808a0ab2233c88108cd1b3643f86cc850b1c84142450b8e3e142a06ec05101b9038602880e08ebb1c743ae416d80a605b20b7c05302dd05ce029817282e3014c0b840df80a2037a06cc05101b1036e02880da817f010405f4149808605220b5c05302d51cee38d873a8e7b1c6c39e475b8e3a1d6a3acc71d0eb11d5e38e87568557011415542b3808a0aca157c045055d0ac602282b08a5b011c296452b808e14aa298c0470a6114be023852e8a67011c299445f9102117a230c88108c1118e440846288cb2204232473f8e361cfa445c87b111533664398cd8a68301149de52f980aa4be294fc047253d22de45b8018a3ab156c9a04d2381b2026c04e87b6985701c409a88f3119d2f3e402880923a92dde5e78b7718020d9c5d34b7786de0dd45bb4bcf9a4630ac1b28bcea7c7154c38f850710614f86418812d27b14f7e3d8831306224f7641893db8c6a18dc01b53d98f624f629bac18326e94f663d780a325dd4e7e8e091d907c643728d7d1af22e613bc8b151af89e213cc8ec51a3882a4e7c14991af0e8e468a9ebc7e70e95175e2eb85050aa1336643b887919b14f5638d873b10d20bd49e253cb8f8e0a4c1944691a796015c34853d38e421ec41578348a7a31aac43553cf89de13cc8be53bf88624efa9e6c6a710d54f2e348868d0a0e15429e4c62b0cbd4f1e0c8818f10d54f1643388692787067421b53c18ca620c29dfc42f01094ef603b8027055d4eee029805508213fde7fb90c1041644529dcc7150fd6213c15e874a92fb060496248cb919625f29dbc67b10d54ed69718358a7671c4c500895f0e5a0eec3af841310d1499641a87c310e649924b5c851029a29244b583eea763258c4a5ca3512954ebe2bb9236a75b13cc75953ab808601149265241860e49029d4d0bb1fe2082c88853a7865e1eda4e0ca3513814e9633c8830a73f0a4c9cf53998526) (ReplayFast.packedGroup 6 0x87e1108d11043e068436c86db091627bc4ec9365195a128c5ba87011ad235f40a688510ce61a54613886b1116104c3d283ef071a11925bac48b24ba27bc4b089f1195a21dc694888b0f4a1ee43eb8465071a0e6c5ba8d5f1b2a2f1438992aa843f344465682210db21b6c2458bdf0b7a1c0410f4c279ae2520c6d2421f9ad227d448b89ef13b227c44db9387094649746be814d10a219d410f825f04ba2be46b88d3d1b2a15cc3e2883b0a2e1654395872f05c647525efc2210db61b64694848b13e226dc9c388c710ee49746af8c1d1ae234f46ca87f10e261f144a192ab05fe2f143eb93e496eb309c5ba8bdf107a105423b94a889131f5c244888a9a47048c0b642219b4e088498f8d1110ee337c60e81a308de498c69142219a220884a69c8a31b510886a488d110d6e07d44518220a63f3444a69931ea9cb10541c783eea9c7129ca70c30128d9537e21694bea9a7228c6d3531f9b523444a69931ea9bb05341f7531f9b4e27d49948cdf183a11bc183931ea9b7130444c54d98f5a119aa6bc307246953562638898a9a71adc0fa94910442369aa68c3a11061533e39594338d2a50caa66c2872997143439f4ccd9ae2188492f8ccd0d7953263fa854d0ead531e149883d0e5953163108d70a987206c44954c188e628faa5fc39907a152f63eb8bc4a9771f5c445545ba8b6222aa5cc843147552de1d182cca96b12cc1838a44a96710b443554b1873210b41e754af81da02c2a55c1a308a133360d18ccca9530a4c1dd549189820e84a488898975f1f245d754a78c421af2a52c5170e5d523615483d4844308846d4541b89064aca988c48328e90fc61cd93df2565088665683f104423444a5586d728361c2c3fb8d7d1a7a05344288623276627bc9b289d90cea4c4429a8695294e52a2a0dc6d711021c046af8d3d183a031c3e494af291a2044a548c1d11025294a0d839b0a6a31c45ff8479137a230c44354af93e227045ff85352952506e31586a7294a4f34416941aa95706841f886dd29561c2c6b487f70af652bc5e28d711afa1f2c23d8837029a21444438a5714aa293c4a989d913d619d435d85350f361e54a568c1d06ca0d62a57c487061a1f64948882d08c952ae0d087011ae2357c60e8837018e1fc49d789f1118e254c4e08a5917fe14d4a558bc50f9611ec44354aba61648f41b088951aa335441ae4d3185e60e225ffc5770fe217521f8c4b909462ffa110ccad04421b5ca55870b1a621fdc4f789f526ca276448b8d111afa053442886230cea087c29a83f1295b354460e43f190a213c41f854ab8e0218ac69486bf13e227d44e089171a22357c60e80c70fe21754112853502961a3c35394a9915a3692110c6dd04421c2c6b487f70d7a27bc9b289d91afa05344288675262214d434a8d7129063694a53cc1d1aa20fc4209886a9aa30ad415e875d1b3908862c787011a2235444f889531382088412f825d15fa2be46af8c1d0aee031c3f894670baa156c30789cb11a20da415c835c9aa31af435f86210aee3542110cd5f04423072a52c62b279a1a9c418927b10ce1c6ca0654a392de208aa50c8c90f39527e4ba8428a93b4f7c232549b8e3a20c2a4cc57b287f1fd4a1f54978fa21ce2a4ac7970d7551e641c87cb28f1524e3e48d3ca9231eb423381e108bd523e0488036a91b1aec36b8d28a917068c66f5489818e292a631c839106e318aa43c2a907ad52163e48886a907053434b8672a9031f24966547f831605aaa3ec2a90e752ebe3e58baea8f7227c6d25327909e0af49dc932707d951e623e8886a8ef1c544278a3aa8eb0e6c2305473913e36a2955c7f1255551c60a3865ea8df0c4c2314d318d7e1af42b986231a6134a62bb85731a51088625c82208b6716cc3db546d818e1fc41ad5317a62e0982a35c8d111d151a63da834a9ad3188c3108d68a8cf15dc06387f10ba151961ca844ca8c706440b842218aee031c35f8221122e27d2a30c9651045517e2bd870aa8bb0bbc168545b8f3e2262a2cc199087d515e03f861aa8ab0e6c1e8540b890e502aa29c3410f6d51460c6816aa89f0aa4a26c7d30e7d512e03f86b4a89311b4182844ea88f0e6c418544581360382a21c30d256551061899304a87f15342f9543d906250ee281852aa8731fcc44b54378a2e1f144f893870e5550d643387570d2a14d433854338ebe219aa18c77b0eae1d6c3cf942da5f650b2a17c27d055550b616582790e7550ae27f854ea853145c3248595284f26dc4ea542593ba2662a11c7f30eba1d5c1788788a843267428d541f85e20b2aa0ec2810595506e418868f024a5042a0cc519131a01c2a0bc5172675505604c80d8a827048ca08c18f02d5503e0ce86b4a81b0bf43c1540b861a1192a04c48308c9284e17c8436938715dc3118a0d142627b44e189dd0d8617541058674a80f2964443540592ba233aa01d2cd0d7d5006149925aa7ff026407053fd8ec64cc63e29330a6774cec92f53fb85520f3a9fcca6113da497a966d2cd110d4fde3e58886a7eb00bc06c53f39172239a9f8c48b098d4fbe0a988fd11814fb604c80daa7d71cac9f4c64927cf275c50345298fa214a439c53d781fe037a9e9c9c113e14ece311938b8ae61aea9b5c2fb0f054d3e2bb86baa67719244e989eea673048c0b54381919e25741c053318a2e1caa97bc7c3110d))) (q (ReplayFast.packedGroup 6 0x26b44f256318fa61ce2b17c1910d0205bab16c1910d021ac2987c2f1261d58ae27f852eac531a1c4185627923623cc09a5625923a09a2b11c2ef059d4b2e0c592caac4309e4155561f907220d45ed561d874e0c4422f561b8eba507c3ab56198e7e0bdc39c56178fa2149439f56158fb20d32b09c103021616eab08c0fb2829583e029805104b14bce41792f2ac1b1ed418883130c71582e28b95eaac130bd4159560780620abab02c71d2bfd580e2da865eac03121444555ff8c5620c2a40d48127651d2638a8748abfb06340b655fb9006173aafcc6f9113957de8b5918909aa45e2afac18f02e14bce366858b25e557ce2a6868aa6db23449b6552986160c3ca9455f181de0dec054935312ad57be1d0845ea8c328a44cb543daa320e3ca304a1d90ce1dec43582fd0e364b1c44d8691278e0ff45198a1d078250f439f55eda70e27c2af5c72b0b2a57a64dc8a06abcf0bdc15948118ef621b2406c813101a20449b289d907de19cc209869510d5579643e95e3873220c2a66c9b712961654a668328abc30c142255441905e56dca208464abbf1cd432f55dd873e04fc1e855db873a0f3a958c42d256151f63e9947c87e322041f843f3a7720af450a896f07e550763be941d0eb95766ae4819102da236caebc67b2bab100c41855d382da13140b754f18c26186c07f85fc82b700c4015815b29e157461ab82beab9f0edc14a55cd831e21943ac83ff2b9705bcae4c127024a20c2ae3c53d11df26c447755c5805a570e07d95c1845e0362adfc1910d0205b2adec643022204e2addc79f0f5616ea2dcc75d0f0516962dc85a50f6d4e0e07a93830c1556e61ce83a3086d56de1d3831108c956d609a95b3884656c64bc88f8ab5f156427c81372b061462ad6c747058156ae3e9873aab53178430a55a787ce1d1c16155a591fa053cad1c1f501b1568635a80830eba1e1aacfc03901e223022d4c7310b5214b22f7c7510bde1542aced53d1199566e0cc80fb2a215666275826a93c701bc035806713c61a72acbc3cd02915656148851cab2726c448345fb8c8613e428c45f58bea17ea4aec7f311390df6467895d06f95586ab08928ab232634471558f8216186aac6c5af0c35562e0828618a3ab020c8ea5589829e005415f5587ab0604daac2c38905f20bec4375583931a23eaac0c19b0d6555fe0408618aafb1d8428d557b90ca1e1aabcc55f11a155de0858618aaeb0e6420445b18f461ed41a3459f8b3e16c43db557385c200f4025817b262955c617e88650f1155be0c181110cd2054aab6c64f106155ae0bb8111043204dcaaf80caaad328444cb556781f2559604880dcaac70e941cf843caac324d4160550d81f25432aafc8f511d1557639a852eaab704a4418555981fe555e2f080dcaaab044409b555384fa0abaaa8c7350f11553e09a800f0151553643286b4aa971984357554987f220c2aa3c4ef0851551649888e0aa87044c09b55418bba1a242a7553f91fe54f64798136aa77003c0555539853254de1619535926a24a2a99c93111f154c61f18275058554be27f92a70ef614baa91c0892a4554b69a988e6913f227c68a552b826a52b40a85529873e00daa93c3e31921033604480ccaa47032ca9188e6aa4b04640d5815112022432a91d3530155548604880f901b5547e416840caa3b0bcc157551b85ea0ab2a8cc38f082a0eeaa8bc10724e154560ff81792a060464474890102a1544e13a829905861c8c3a08784aa23011c042550f8e6a14ca620cc53174e11c46634b89988211b45c4550d812202faa85c63d10615426982865eaa0f04640a7550581d2039c8b55503811e032aa80c0f501d63fba8fec5670ac247f2a7fc03b007e00f483054fd85b20b12a7dc19507a953e649888cea9ef0ff40b854f5919e287c3bc54f387fa063c21f54f1a7b61a32a77c30706b54de613a829496f70cdc1564a4181fa0e0a1aed379148211bc23c8b7a843f0d7410f86d329d7369ca758da8a9db22041cd84650f6220c2a68c88129a153ae4518d10a9d306340b854e781f6037aa6cc7f5299f0b243ae54bd826a52b647988fea47b12f46a8c7ef11250d761ae86d3043d318e1058ff4975f25841de4b75890a0e6c44587a508c9244e2518b7486bb087c36886cf1a221be437e86c71b4e5244656887306ba4cbc91e931104422ebc6318469110e29546be8d711b3a31c430f88c3871e51da1aec4a3112a35f40a68d5f1ae234f460e88370f9215bc06388c304461fc427584f3110e295c4a989c106ba175429a94ac91871fc4489891112a6270446185d5110e14d42748d50a9170edc7ba421f843e36229fbc2e32629333641b948497e320dc9fb4b8787421304a6c94da8443118c3d68898843f088410f86d90db6333410f948b043e34445f88221043e34445c394bca94b1f14a5254c58152512646f88f6970f27d49948221043e3444249849119be512498f8b86a97b27d49948cdf289252f4445531f872211ac2264bf1894e12745f851d580fe0e226b4c5070c7934a62b9859a843f087c1108d110db21b6c6948d7124be34f2694c9f1270e122c36d86d924ba36a44538d711a7a36546d286210f8a20ec28b94cf282d309e9bd86a097bf31c46ca829317892dd60a6885129c9087ea488221043e1b6436d8b750e0235a435d85731a792dd669494c50d75) (q (ReplayFast.packedGroup 6 0x47648e0928b24da4cbc56d556bab1a09bc0fa9779224e5dec86e8119033618fc0f281e920de3e440bb808b026e23c447e89092d7628f40d581a90dc25e148f282352ad6403abc2c3df07ce12648ec91c1159e4a2abc1c5e1201d5e062de8618aef75634bbd977f83d23e42bbec0d9201d5deeac686570dae479cbbd81f504de08cc11791ef201e5df430d91eaaefb03942c985c72a455dee0cd8eb31d6e5dcabbcc1d72b195dde1138d22aeeb022407280caaad70394ab5558dab1a5dbe32c906eaeb7178cbabc0ff0c3156368b1958d2eb647bc0fa97570c7e195c36791e70e165dd4893972d2ede43748f581ff0bc6403abbac1f51d663adc0fb90dd03225dceae4816caedf077cb968f9121ba164c0ff81112b5e403c2f691e8aed7246c131558da2c6563432c906f0cae479c32697570c7e5dbcbb590dd0096044409b88f111e623f448d96bb04c25dcc359819d235d5dce1ec8eb31d6e46bc43291f10aca567416a82e323525d3c9e2576b9d663adc0c8816f2ed61acc1ec91e510aa20c41fc840523b2470426b82db2ee309849898426aedf458cac6865920de5d5c31f810f2dc1563607180ed01ea3e44ac691eaaedb1784ab2576babaa05bababceb31d6e05d4bab57698bc61862bb3c5612ece16f430557678a3213dc27c854f23d15d9608896e0aec716f42f091e909f25d86337853caebf0fd4418575d85ee4a02badc1f503fa080cbad575782fe06140bc906f23b24374328811b2ead5d6e86e9711224d5d6617e8440aeaf55240b7569f81ce23a40fc969f2a0555e60279578aeab0e6c9575753803a0094042575184fa0eaa011c01b00460212ba7c3c310615cb611f972caa9f4d4caa7574dab6204f2ba5c07f01020fd41e08436ae93012c0fb9316ae8f5724b7d574582121852ba1c5010a595d0651c8a0d0e9d5cfe2ee867d0a9d5cf62da973b8cae14aab9cc04f09f25062b9bc3c3055d5cd617e8784ae6705241e28830ae63080cb3e572f8fea1d6204bc17f2a85025604a80970f6d5cb633f9710ae57064433f86aeae5300ec135891b123a23cc4688009026d5c9e39a852cae4b171c10380caae470d5c064562185d65882b90c5c301955c7e105835301915c7604080bf005e14aab8dc20b2a05567601d959cae3300ec0c185672b395c5e27c87470a7d5c561209414ae2702242c980acae230644691570f8082040404245db8bb617943db570d933a26a2b85c7f711395c26235849b147d5c1e38092c68a63140c29857058dba5c0e0f0925cae0308fc69156ff8cd20542b7ec113076e04d2b5cc2db2d714d6e131935b0d395bee0c8867f02d95be649e82c2adef02042978035055d5bd60bc811903ee4d640a756f3826e4dce9b9869cade31a14093816caddf048c46d56ed8bda153ab75c2d704ea0a62b74c2fd05ea1ceab73c5ed27d95b9631586a70cbd00164d69315000a14f2b71c0f3262d5b8613192b9026d5b7e2f6942aadbb00fc2b19314adb7169c32e852aadb3023c06456d78fae124c44556d58cd2391ab68d6d11d6613b476b56d39a1a1d8468756d189c6139c75756cf81324bbaa8ac0e72a295b163d896c4ad9b10b4b2456cb80a60154a8f56c9998a5a96258849f19213866b528e871dae0ee470c56c781ce3812b62c34d2d560d2ab61c8071cf55b062c980f101615afe1da818102695af60bb96bb8222053ab5cc3dd08455a8eb508f190ac23cc29c6d6a3271a3a62b5bc3b926f15ad647b8136ad6703e404880d8ad630114020834cad5f03b4b56c08b01515aae38d87212a395aa60cb86590d695a9e07b80e91c0930c61f18c30ad4b5a9470e83b31c215a961da83b71d1553ee21c94fb087d5a8e17182dd1d055a862b485651e215a7e2de964cad375a6c466569d81da03d46ef554f91e6553ab4dc8f302795a661e69648ad2f01340248df286fb201c1be569592060542b46c0ed01165a32b49c11326e95a460a8937b0d395a3e6238c4f0a2e310ab46c0a9035f06bc131568b923223f40a756498e361c84b245689ad12364c3b58d9cad131d8c3b38d94ad0f49444af56859dbe3b6c2c98dd2ad07394c72583b71c195a062f08550acff1ca473b567d82f20542b3dc9a1120559e60ce8440acef013c0258e3aaceb20ac38e871f0d1e1a342ee85509dc759d442d885d1dc559d6772885f1e6959ce3cd86c0ace31c6c39082f7055d4fae3e2851727d559be2f19520acdb188c35e529f8e361c7c29786d5253d59ae38d871f0cae14ba52fc079010204140858a5eacd31c6c38e940d26d65912b33ca1f119d599638e871f0cfa154a1bec35306f94e5642784a127720af49ca5663a6a602a2b30c5a70a59597e74c8e25076e3b92b2ec1050b56186ab2dc71b0e3a01dc3c156599d0e1ca476d5657820a5632b2acf3110123b42b28c19d010a0be4b285653857a3a8ab28c2f50691593e4548afeac9b041430a564b905a1c743908083033a072e166840c838f072c0e392eeac930bd415746ed911a4da437656479cde39941db8e0eac8b591473784ef1cd5591627884f31d5d3cce7908f330cd23912b21c8a919bd590617682ccac7f0bf421b563d8e361c74b1dc0830f0558e64fa9329089906f60e081bd006d58de3fb87071139309e21b844107b22154613815291a7234c34e5635919e25e452456338aba13e432185410d42) (ReplayFast.packedGroup 6 0xcc7598eb72aba1cd4157839f2ad905060bb810f006200ccab788ff11e605048f3955d0e6a18fc15783ad02710506ab788ff11e605dc21595bd0e460eb415741218282476416d91c105aa3acc75b842102420aea210c14123b20b6c8e082d5006210841665241a496053a215c64309f255bcb3d851c884300cc0a091d905c246a417491f1085655748f3906f05b64704bca90dd00d61d043aa91e9248247b49b98669084258ca920c14123b20b848d482e923e210ac01882d524820abc3bd86ad0282476401882d505b647040158025003a3acc75b93db0575558e0cd970ea4830504350c39f07a110ae012801d006200ac982814123b20b6c8e082d51d663adc15dc03105960e94418414180624904012801d006200ac15d930508560b547598eb7028241bc35091e92f5e470416b91a92e9e5e5caef82ae8d4310acbca90dd05aa1a841d6979723da19a416a842b2f2e47b415d863f00de01ac087843910aa54f2350c12f057618fc215979521ba01bc03582d5021e04e447d89e90d42479cab191ed0cd21a72ab1ceb7033a219422097972ac60f54b0287350f091a86087806b057618fc09c88f713425e5486e806f05aa3adc27c93730a3a47b4391819d10ca11043c295632c090aeebca90dd00661a848f482bb075a0e7cbd6959520de0f54aae91e726e647b40ce954cab2b0aec1cf8eb31d6e048441853738cd201bc03595bd0c864dca920c42b24810aee21582d500625e6c35091e908565e5486e806f05aa00c40198eb31d6e5e5c8f686692b2a1c8cbd282cf23820b5c8d4955d23ce13e408f906f0c8614744cd89a711fa150415d956eaf4b10aca188438ab2b5e5486e82d5006200cc7598eb7055e46a416b91c1059e1d0408f906f2b2a5e9abcbc19d10ca10f2acac4f900de19a42a089a911e62674aca56938a825c3428e524185aa5e6a350c2d5085600c4bcd96932f562154215979521ba01bc03582d5003a00c40198eb31d6e2194bd7811f23da470483782d7235255748f386432f2e1dec9209737075a56f447888fb11ca27a4bd486a0af2f47b4bca90dd00de01ac033802b004a007401880331d663adc2a885530b7a19849ed868d0d4220c42f689df0252403c47297a4ad275eac21582d5006206740ca843523da41bcbd697af23825a4cbcb57af8eaa0b3ab49c03310aa00ac012801d00623acc75b82af2aba1dec8f385532d264f6caad9126af5b10ac16a80312f3747c416e979aaf5710acbca90dd00d6019c16a810f1d663adc613906f28b210e48b183ad073e20c4095912703ee589eb138262af535e5486e806700663acc75b86610cce153c8f785bd2dda20c4807812b2f4b5c6c8934c279d663adc08f442b8056009400e803100663acc75b83a5085646a416b82e3238247c4613875527ba154a613c42b23520b8c8f883a507b25e5486e806f00d60b540878eb31d6e47a4bd28431085a219408f883123da41bc3188669184e55bc32188ff23ce4d4cbd457a5874a00ac012801d00623acc75b97a527ba1102bd2d1e907b25e5486e806f00d6043c8f6866902a6241c4f497a50c7e1a72bd2c10f2f2a43741ec806b0cd2054c48189ad11fe4d4c21591a905ae47041d2806f05aa00c4bd497a523cd5656037806b2b7a190caca57a980ce00cc7598eb70a56163c418812b224e16d4bbd8f90af4f14bc8f34441833a1aca215c3a51d663adc215844110615e9627c85410e820b32bd1c5ed01b511068f882dd23820fec8f283d92f2a4374090812b20de449c1068440af430aacb1882aea56b0674357444180d65e5486e810f029e23fc4798441075a04d2220c06b2f2a4374087814f11fa246447f935300ce0b5401882ab062e1104131916288834ad4bbf442b88561102bcfc19d10ca1ac2215ceb31d6e047c83783d900660eb4ba7842d085618dc318812b2aba449c8f3979f0d6247b2bcfd79521ba01ac08780332b7a23c447e81532ade053c33391e9041647bcb76900e88833acc75b811f20de0e941ec979521ba0b540878031055e1cd441891e70c6e04ac8938441033a06648f691630c8607dca9f4441af2a4374037806b05aa043c01984410ef621948f685530c8647a43348c26ad175a2c130579d804a00749a6553d8d4254f44f0579b85964702bccc13525720982bcbc2d723515e567598eb72b915e4e06d900eaf2307fc0fc90dd0246449abc7c63f0c8614ac8f3578d89fe14aa486c90d0d5d5e2e2de9744af1316ac30a578783361ababc2c0f10b2602aabbdc08b01555de6380970aaecf156c29e56bb82f207dc9ac8150ab1b0bf4042490dab1a5de4893977b21ba046448696bb0416083c80791ef01f649c48ec817b2f0a47ac06c808701225d9c7c8578581f65dbe2f180deaecf18fc078976f0156237447188f5133e273c09b906f0cb65d9c8f356bb921a5de4893977b21ba0464ac696bb01c6042407d810123d6403c7c8808f2ede02aca9188d90b7a171c48491ef03561adc385576f8b26195c8f356bb921a5634ab5c19b04e149b64bc8904921b5dec86e9779224e56340fa826f2ad647bc11b8239201e023cb5d91e507be47641f391c105de0f6408c819b0c7e560493681a910ca4a2c4868043278a23d483783ad02755aeebbc912703ea5dec86e81190c7e5dbca9fc1772a7e5aea936d1e507b20f7c1f384990962)))) (q (q (ReplayFast.packedGroup 6 0x5c642b380eb01c603d4807869d2a22458c330818d21ba199c33491ef2dbe47a20d8c15b018646a48378033036218fc22091ed0c86479c2da852a88832154090810f004a558c43291af23b20edc09a95b1085106c642a815b018646a48378121021e009409b88f912f206c48f6956310ca46bc8ec8327876e10a20d8c10f20de04dc47d89e910aa056c01981b123ce1a9434f855d0ace19848f491eb0aa616ac3bd852c836341bc087813711f627a442a937082b741bc7598eb702b605dcab9415b9f225424837810f004a007409b81b101c603b407880e522c647ac80786a1010a47b40c6832702b647a2193d0dd11e223f4087802b2b465bfa0adc02b004a007401985e10a9e036c11b815a83633e44a84810f20de04dc47b88df11e2242447e924b018646a401d81210056009400e803100663ac47598eb72b3a56f42c784412e32158c2ae91e723d214ac29693050e62572441890dd02520e9489397af011647040548275064e0c6c45e85710b2a53344da898309fa1894313815102a64c940d84441a0de3e44a8495bd0b1e492c08781212b3a04dc47888fd006647b4220973b23cd110608780331d663adc2ac856123d247ac350973f2b92458c8f790dd258a5cc44328661088156f6087813711ee237c7598eb72b795426925906f007604840198eb31d6e18fca8491ed0306190c8f3852b0b1e169c8f580f10ace23349a995bd8156022caad524b8096492c86e55098c7e030c8d4906f1d663adca849573ab924372a84c121021e00c40a581772a12215443291d9076e04d447b88f912f2109421483d92ada4e7c8d797af2ae61a848f4855b23d554260bb803b021e56f48b180ed2a1204d41db940f23b154260258121006623c447b88fd262a1ad4a8491e90ab2156c8f391eb0b4e14aaadec19b0d695656321978f0b6a479a1a7c85508710d161a287a5069d492e0188033009e013492591e92382059c3aa8552a497013c02691e92f5e470230bc0f502fe0484087802b0c865674b70804f009207d40fe91e9201e5e8c8f740c38186167ebca90dc82833acc75b8830818741bc087802b00663acc75b80c323d205048f3859f0ac615848f691eb2e7e47bc35091632496185c0bb856323da007408780330ac247acb9f91ef0d42458c92592812a12240c47580691d663adc30c85bd2e36556e89395578256556a288c0890a21492e101856123d601a40bb80ff020a403c7c880892ed61446034935311e602ac28881368d43066cbce459f9d6e3acc06191e90282479c8378177009600ec09080250062167c925807f01c6230446888fd11ba555c96291632e1e042407d8f9123d6403cb8983170d420aaaaabc02b004a00740188eb31d6e2194aca844107b24f6cba7843ca49705dc025803b0242007494095091206492c98a55098336458c0ce92c58296043c01992c523de19f42a996ed0eaa403c9cf9791029d4b160a582032e62053c33083d9250e4e7a925c19b22c603d407391eb201e17be2f086188b3f3adc75980c323d205048f3906f02ee012c0a58121021e00ac00e91ed0c86492c2cf85ef2502067cace81e91f2203c407291eb0c2f555c80745ef8c8605dc0258121021e038cace459f80620aac0bb804b0242043cace801d00663acc75b80e3250206648b180ed01ea039c7c891eb201e0ccc2f085ef0b3e185a925d24b0e4641bc75b8eb3018647a40a091e70c8605dc025803b024200ac00e83ad073e0aa4ade83d111ee268498a852101c6163c94080bf03323e440769162a4973adc75980c323d205048f3906f02ee012c01d812100620abc1d6839f2b7a23dc98a83d1003a038c9408031055e00cc7598eb70332458c07a80e723d6403cba785e10c6e153a215c02b004a00740189508828300ac012801d006200ccaae8735260a0abc1cf8830818741bc0bb804b00760484087802b004a00740188033258a05048f680c323ce557439a97270c7e4c1415783ad0272580c47b85a71f224c54210c0f123d5030e3348177009600ec090810f005600c427c8643084256f41d682af0e4614744cd899d134e23f406188cc884319a40258121021e00ac47888f7134e23f498a80c38a7a5bfc07185bd018607d4bc94141a58a050483780311d663adc21091e72ada577c157842b073e492aab6c3d90296009400e803101c655b404255df8e4613e41ec81770096052c01d81210062230403889a7131a147431f95df2c0a0b3caa6939eac0b1d043bd85410cc21ac2aefc3d9029655b60ce82cb273d4b162ae855923da10848f34141a0de05dc025803b024205048f6842123ce13e4aca91d92bbe581433791ef2c6601c44c6956d0e46147431f86af0d5a066c42a91af258955b6018956d055d58ce012801d01c602140cd916301da03d40738f9123d6403c2f1958aac0b13e40258121021e009400e8153120626b498a853d01c616f4042819b22c603b40738f912aca403aaefc4f9009604840878025003a19840a993dd11fe240c3a0899d135a4c5429e80e30b7a02140cd86a922c61e1407680f50e463e448f5851b0b1e5932acac04b0242043c0ce88652ea61104071866127dd55b61cf906f028247b47598eb70856492e92583d0a7bb054c9b9d5930a81492e1cf802b004a007401893dd2f3d10ae1cf802b004a00740188eb31d6e4c1441844218062) (q (ReplayFast.packedGroup 6 0x5e3c7c8858f2ef517ee1a78159031a5d4a2d8c2112e4105661f2834f0246449c06191f1028247b42b5815b20de0484087916302b247ac2d891e70c86185c9ba959d00fe2154430804d23b247041ff843e8b63048c893856b0242043c2d8959d2dc2013c02481fd23d2403c8f786892dbd16c609191270ad600ec09080332f1e56542c78f91011602ac46e88e326a655e44e7891b23d2182c13185bd03fa153c34491ee82b30d3c09181f320de0d3c1f280c323e205048f6856b02b60484087802b004a007408285b123ce190cace804f009247a480785e1010a056406d45b1a0de048408780330b565e3cace804f00925934bc191e887cb0d3c0a091ed20de00cc27e83e522c603b4aca8f9087cb0634bce81e907c913f606191f1028247b42b5815b20de043c09b88fb13d2216c3524421849259ba1f2c4211f210f6e2f0854e869f030c8f8814123da15ac0ad906f0242043c01990dd00960d3c8f386432b3a0f6c33086670cd247bc22091e887b715ac42d953c869f437402580c323e205048f6856b02b641bc01d8121021e16c41f29163069e04dc27e88f123d623f42fd8a3c869f15ac2d8804b069e15ac01d812100665e3caca858f0b4e3e448f580ed2b3e55e498a89a711ba272c4f280ab0c1e1a8c00987670a810d3e31f856b0b62012c01d8121021e00cc8f4978d2b2a169c7c891eb01da0f6cacf931523b223f447b89e502a604d435183d9075a0d3a2d8c04b0076048408780330cc2199c33491ef23d2153c22085bd0bba2344ace91eb13965e3c2c7860a87cb5dfc2d890dd0096030c8f8814123da15ac0ad906f00760484087803307b647640cc975301c603ec466959d201e4d4c33843db8ad600ec090810f00663ad475888612a7a18fc32286412f1e14bc39183db0b4e47aa1edc04b01e2567c46788fd143e054c3ba877907b60f8c1f287df2e8116c686e804b018647c40a091ed0ad6056c8378121021e00cc2d8956f11fe23f4479813703d23e44acf91eb0b4e5e3a2d8c5b12efd30ae4d880708b6300c41ec82cb07b2437402580c323e205048f6856b02b641bc01d8121021e4e7c2d8979d086e47ac1d680f1185519c6bc780890b1e02aa27ec0f511a511062a785dd2dda47ac075900e8283030c8f8814123d615a4220916301ea13f48f4869502b641bc01d812100664c3c2a785bd0ce243740918191224e5d4c962900f00925e44a3595028ce303d48f4803b0242043c0198eb51d62012c46093152b3a23f447b8135107e492c8f796ed201e5e440a8814f0c3e2144338838f2849492e07a924aa61f03d4340867d21ba492c8f752c581f2458c07a906f007604842f691ef24964374946c12303e5492e02582030d434c54312c91f04c5050627e91e900565564220815b018647c48078141224e458c073804920de00ec090803303e616bcb9e969f23ce159446844fd8882458c0ad80c323e241bc01d8121021e013c2af84fd23d6189486e81230322449cba980e301fe55e4ace900f11d218fcbc895030b9a5cac8f74625805641bc220916309fa47ac0ad810f004a00740188eb31d6e17ec31280e301da55b407380851f22053c807819d11fe47644798135075a0edc8d4928d05560ccc2ed95648c4b11048b184fd23d617ec83780c323e2157c027815b0076048431245fb83ea00ac101979123de403c2f180ff01b513f606191f10abe013c220916302b641bc01d8121021e03d4abc88c1262a247447e88f7026a0eb427e90dd0bf6056c06191f120de00ec090844122c603d4abc891d0abe013c087931511ee04d41d684fd21ba07dc34fd127028304ac09481408c4f1d1c16244fd8882458c07a815b0246449c13584fd04c5189646088fd021e17ee0a783d9009e048406191f10abe056c837803b262a23dc2209163021e04d498b83ad082a4f0c8ec457183ee098a27ec1fb23ca28cc8d74441af2a437402580c323e21a848f5856903361a540ad906f007604840878025003a3acc75b970f010a3e4407180fb2b3e4c54466900f11ca23f448488f726a6556c044820b2e36550c09a80ab2f0a05440d586e1107e187c99d41b1811603c49b7978482b741bc0bb859e818741bc012815b018605fc0c191632ac647b2061c15b2496030c8d4906f007604840878025003a06c422091ed2ac6458c27e80850d66038c07c81050cc2403c8f597910ae228f486e81230d02449c8f4808f0ab651acb90457191fe23cc09b863f0d6913f601295630242043c0188191033a47641db813511e223dc49a892f09fa15c41ec82ca8ae3043c8ec8121235e56d227ed1c1273e544a220c1b102b6492c8378121021e00740199595026e23c447b8935134215c427e858f0882479c2b196dd0bf6148428c91e90e46005c940930f0f0a47043a082c30b62458c07380f5201e5db48f545b1831a06649cf44fda0de492c0ad80332b2a043c09084fd23d65c6407a916303d2056a27ec0c302b641bc92580332b2a15c401580bf0b62043c09b88f7125e1a540d88121004a007401884fd23ce5b742158625111607a40ef916301ce403cab285e30c721b72312c7d30f1113f60158025003a00c4019852b0a5a4c1439184fc8ae3048408780e3020a5c648f544fda35204847598eb7062e0a5c15d82752381110608780332b2a04dc47d89e92496048401285ab23d6) (ReplayFast.packedGroup 6 0x5284a3653b5857a4ed4bd557ad85fa1e22b0ac47706ca0c049e554dba9b61eb4af7520d882a1284906551d8fb25854a8e834aa80715cca0157ab8ec24ee2af0c39108e25782ba0c7152e815ca60bf9728ae9305e4ba4549d91025272050c7b30141490610292408a2305fc288576582f25d92bd4d66510615ce62ac973882af05ec0ab5733832a5cca002c04f00095b860bf96e0ab6b0604ada55cd8e3a57324e1c6e91385520e4289482a7bf22049ef53e380ae4f8a512c7bf144916662b98598af271234bc955918ac25642b37c5672cdd59362b5964cac671574b19481584162052baac8812ea95aee08c96ba89fb0b7427e45b181d616c215dd2f905755c7e047971e8ae305e42b8557b85fa55ea1f9c84f07e5505e41d9416a57700ec95d4a4d85d62932bd3c7f32c355cf62ae973cabbf0604aef532580a64c92b7ec1812df95c860759720ae4b03acb9257178aca5c5abd2c71b2bc55bfe0be96feae2703acb8956b785ae5adabbfc17f026d548e0729522ab370bf4acd55ad85ba56b2ae7c2e12b9d087e36f821e913f229c44f54d3915e534aa3dc8a128f5249638b892484ef1c6413b48d58e322352493c717124d291e07b8a46ae77040cbbf567b8bc65cea75ac2f72cf510ae2c08eb48287050c215573785ea5cdaaa8c2f72aa15e5e17e9796af470bc4bd7537985ae4de252fc7a114bd5b163d096c4adcf090cb73564b8322592aacbc1952b2d5e7621695748e931fa43a440cd81ca03325bdc2f316f554160759504aa0303dca8054f7831e53da521c847148528f60bb8a3c945b21e45164a2b8a0628aa50dc2f9143558de2629636a77b09e49de52a5808a4a92050d5570142073a810c1ff04064082af7c4c12bdd53361cf94cca6674bc499981bb08c95e6e4c288c70d815e566b887bf1a5a1ef436d8d74ade7060cb7954678dd2519a136c26f04da0212bc9c2a9145e585c187830b006e0e7c09f83d4af23124c92e578fa4ba35b2bc5c98708a15e0e13c82ccaf031c144ae533d85f24cf2bbfc2f3066e0e2abbec2f305555db651c896907d95dae2b380f711814d36235934caecf17742aa559181e2164c290959101615d8e11d9414ae7b198c2e0853cae7709249eb57318e720ab2b8cc2dd0e525c3e13a8296adb71d542a8569f81fe178c12193ecacf71cd4157566f8b8e182ab26c2e903122342b19c6630d45003601f899f11a2003428c560581fa505291cd2390c15580e2788260abbf0edc09e55bd8b1e1852ad3c5e327ad5656279826aaae707e4b6c556d89e209aaab2c79f0f5a0d1aaadc931124155564ad891eaa7f0a0c18a459f820a167aa9ec2fb2655027e050809f0f6d544e32a88308ea3042430d45df8ea2177c2a85509a5f60b32a66c39d006d51ae01a82aca88f13fcb6d53758bc64dc607f8614a69b0e44b84968707794cee3e485730b294c960c6934ca61f2204a235291a8164a44962c1bf03764bba950c56f0b294906073891d11d209a425480ce902b5c6c08c924086b71f941ad479d902e20543ce524b8e2a1f7c5114d5396aa1c146a95247a65e1e0a7c8c71f0e3614ba75bc0fb27d93ad605c830f0145309e14991a8939f1bfc44d490d822254fa3bcc56109f21704bb0469f82ee5552338d6f1106119160c783fd02d5190698a862793ca1a8a30bc5f5254e5e3495087f50bf117ee9a9977a8b3f16ac05f40c38b3e3acc75b85fb0185055e212926d029d0486b3387748187055c33080c30106048448691ec8883153cb97855282b7022430b41218d3e055c33391ef0cd247a401980c30cc2153c2ee91eb0ace5bb480785bd0882012c0a58121021e082ca8188e9120223440a7803d23520bd4175939e82b31f44923415782b2458c0ab81e520dd055e0ab91ed02fa056c0878641026e23c447e86268c8300cc321978f0b4e479a313c15723da05f40ac91630186020c040810f02a207d413844fd86ae189a0abc15723b205ec0ac916302b6052c06180830102043c0158025003a00c413881b3121a07d489393db02a223fc481935311d613f432082370bde1a4a320d127201e096404787032e8a163cbbf861781ca02aa27ec1f5046a403c04781e91f22039405580cb0b1e5e2a0abc15922c6056c0618081021e3acc75b815723ca49c4115823503ea403c27e81510bf705dc08f906e89fb030c0409127011e240c47581e91f220394bc080ca82af030c17791c105ea46a413a82fd23e2056c090803307ce055c482893d0586569cae8874123d25a048074157821e054c0ab8177041a41bc08e912682b747ac0ad8177184e41ba0adc15b20de05640f2916287cb0ccc3db434f8b825d9a0adc03b0096030c090810f00660d3c49783e502b606bc98a88ff23ce15a447991f105e20bdc17e91c12352476413a83b7053204e4391863f0a5d0f960788f9102b207a48b1434f9206056e51e869f03ea030c040802b04165df20acc69f021e07dcb3e88ff120623cc4d6815b201e0d3c8f5815900d217ec27e83e523cd17ee06180810056037227ec5e32ec647ba1f2c0330b4e5b6c295906f0c7e025a1a7c10f01ea5aea0d7c03f0ac24c520adc0e702b3043cb5d4141835e02aa061cc27069e05640c680c30092403c07d9752818741bc1a78123224e05640a091ed09fa0f9406191f10ad6056c01d8121006623349a985fb0202))) (q (ReplayFast.packedGroup 6 0x62ae022804307a9624692895e0af7b062cbde54b9914e52e2c47c7131a71622e2a687f52c3540468b290df03fe4042a5cc8b11b5222c4a5c988b3112623cc558489312162aec44848b2971624631088771066536c92e8cad18e236545ef8bc5108a1c4c23b943cb11722c4c4594b9311212145ba960124ba06843dc81db1b12365492682872fc1538e1b294e293e71c543f582bd13e552e645394b8854f0a9c15082ccb11b145c63646f18de235e2a5cd4b9315560c6b848c22a9736244c589889106621e4c5a9831311e1884c45988d072222c46568493178a4e6c4c089852972231c6ce989524bd622ec4598b6b06311a4c45988f316e60c4c4684930ae621e41c288b1183a2d845e2849b2e120d9426296370f9a260c75c92ab1abd62de4588d3cb16b62c42489888b06312740d197e5130e60c2c59c985118e497ac58d8893122222c3eb879f24ba20cc43c98b1116232b45e28d891b2a21141ca939b0c421c4c92b58b1b116226426288b1178a362469e980716c162be5e298ad86ca3072986c48b2619629e3f798a6b15722c46d4524fa49e4d3ac51c4a917dd1bcec5198ab0de61bac6ab58ab9b1e1ba46b258a984ae094c04c80dcb14f1fb460558a5b14a31d423b8bc8b14b11e423d8b80b1472d9c5ad86e716a9628644f88ad1b5d02b604480e50159627e24f849b184562761768382b1371be444d58998dfa4b1ac4bc4c5139d625636f9438b1271c1444d58919162337ac47c8b11b1162364588c70b1171b6cc44c8ad1162369ac18d831263e2f62c43c6f9112d621626288989aa7354c5aa870116b1354e0fa87071aa5620e2bb81a3093a1ba49245291891a0e6c1869291145e0a74999587d898a61f2c40c1a32fc961fe1ba836f16e552f60888177297957be2a5961a8ce7052c33952a1861a57ba3abc7f30ead494e92992a0a68f22e40bb9346b0fb1c1444e5807860a11b424e9806b0f71c1c4ae5879808e011439f58778dbe1aea31ac71b0c6961d626193108c6b4c3c1cd8635293a60140df82a127b561ce2619334a82f1884a0b587180e600dac37c1fd2c4d3dde7bb91830b264602c36c195029152e638a94b8b0d7015c9ed9629025961a60db84ceb0cf063c98d5311836e4c4297ad2f530cb1ebc4185853872a20dcc2953df87364f7ca0452f5873a4bd2c31c48d27f5618641b88733037187cc0d47998f32207c22558538c3e614ac2fc8b711b16176394851aa8130e6ca04585b8a2e4a82a6ec85129b961662b4860ab06f145cc1b58578ade28a2c2ac7f11451614e4288c3a927724ec48f585180aa015c3ae584f8f6a0d22c26c2bf1276240aaadd55b0531612e37493aeb093129ca365847afca07f492f474b8fbe1d9c421874ab08b032cc21d35f04c5050604580ed028161060898134a97b52f40a75627822605fcb13583fa572098ac1ec03b007e192ac1dc9cb133e146a4e3c6f513ee271ac0dc71530354e8e0198035274560e630192a0a7cf4f9c39758378c9634a409780a503e560d643c83952736214492b58338a2e20ec38985730f7e4e1c4db8a2926621fe42ca583189360c1c22755e9abd234a2c17c58d0f6d60b638a87e9145160ae52683d6b05318cc4185827806a1494be55825874a00dac11c6c130431e6c227581990666062c0fc4e109da461abc5d78b2fc960764c086c10f2e28eac0dc84d14754b8e1ac92e30e95606638a884313b95ec61ce97b0b02f18843f2830710f21efcbf297fb102e207cc0958158fe61d62c09c87913de27d451d93290f32114ac08c1a32491270e29d89c30e91603e43c81a32ff715ccbfd57b186165ec2c06c7a30f6a0d32c01c5033005602e0d1857724915f36be681ceb01301140208344b00f18840d185732f3648d2c02c52b0e7d5e96a27943b2f49600e295944e9a8b1efc3dd8d44b00300cc0e757ffaaae073abfec103017d5fee96c97e4aff345bc887820f21715fdea3697eb2feb27b44a757f38f9a28a2bf8c2f9070546167f990bd04324612bf7c1230c8943de2718fcfafda43dc1038fceafdb080c0ff9026a1e340848be90bb04323fc2810d02121e2081c7e654438902510abf5c6210dd215dc36157e98dd2497ab06c08100fe10fa979d60d25e61192bf3c2bd2385168e2d185b70f6d5db638a884f057a5db2bf0c83b0a2e5f84bf2c6212fc94f969c389b727c95f962b986c0afc7265450057e1abda1cbabefc2f9087d5f763bd87588def1f4439c86f70e755f5629597ca8a0314042954cbf8ef650c4641c73b0e7a13fc3e8852a96f35f545bc8bd0824315a4090441b8836320c20a8cbeafb7065c0a4454b80ae152c01b4c2788ee309abecd2d90d8105b60c8816cafaf406c2e69204afab0dd41b28c2c98731d9c6d9441b883e106c61c57d38c421b02be8c10b07151426284863c96f30dbc5bc57cfac321e1c39c57cd805e18f24eec8770c4228e24ccc8510e2a14ecba0899907ce277433a46f785421bdabe5c73f2c320aaa3a7ca110e9d12fe1d084bf08cd5f2618383952f8f0af4be2c3ed06b25f0e4a9896ca76b1fac1b793b4af8303542fa57bfa7fe038404d8464af7b046c0b657bb8fe20d9418094a0a5eb20bc1cf92f50d995ee62bf92e8af6f011403e804300f649dc1eb57b5806e015cbd357b3806a141cbd357b1853a0a12bd7c1b72f570e6ca0554a18aee) (q (ReplayFast.packedGroup 6 0x5ffac93d4490d3d649638392c6b247131444d59218c561a9c346591f8e0a225ac8ec9c10ba9562648089392b11646e04480c8b2330be41c4591781da1a82c50d8a11b56228c6d659158cf620c2c89c3a908cd6446017802d2fa9643e99885172bd149fe93f93b8b21b0af4690590b917a243c0d45781a8f211f4149978114a96426241814728a9641e31186e1269d234e9b796ae80075a4400188d2a9731b84a404289a9720a2468b58fda57204f2144d4b9051235dc36c98a0aa5312340a3944f31fa52342939528b20b0444ace59038ae628a2c80c97f2c421d62c7fcba905263152a70c2d729c161762b2985cb04f1f44c13566f81d659ba2d8c08f0b615c7e074971ea94b20eca52533190764cc26a2c7bd1a89531e3e394c6ab370144acd573784fa5cda2fad281010a01442fa58fd8fa612340a3944f05520d34a468527016a53329cec7c7298e0a4c9ce58a982fe567212bd8a901fa095a1f6c39507da4e82c7dc79f112d4b5e18392d727414c66a3b8940964f12b459352378226022c0bf81ab26324ada3c5c62104ce221c3c5878f147627bc91b58f9900a3ac2c7bc2f707ad63d6263889ab1e74ef46415427a84e166ac3cc7cf30f1494e2b79252b1b357240b55225895e48929d0c395274154ae088952ab1a70c1c2255487828e521ac68c30b0595631627f852cb1831efc5d85857aaaa0982b48c17d2d21607613c8eb4aad31f24c2b556190f20c143e08a28a7f34fe4449524f86721b9c92754e184ea558414c54b9914a50de4538d10a3a715343494f278b26050219cc7ed0dce224a196c32d06721eda522c7152ad24ee2501ca112771218e1b394e08e97062c0b743bda9723c9c64882898512634c24583bc8d37031c5ff43bda9721d2c14483bd09862d34c69925d1a1a6314682869b19ee5c1c431469ba972631468298d324ba34343a58289077a130c5a688330dd21a6c67694172fd2216ca1b48639a061a5c372941731b51a6e36d98d2877b52e48e9428db182621a144ca4508d2634ca5c8cc5072a2b4456688450e96125c419863f092612445cf8c4d083257844c18981130a26dc4b08a03118e0ef41dd813102660a1c1468293051234343e7873b0e7e1b4c36d875f0a1a341467688630a565f942b987cd0d3613dc0d3859b0b2a22dcacf4a45a972634c92e8d0d0e266074662839510f2211441986db19da63146828621147626544f78a0124be291436f94391a1d631636998d2b03b1d2c79384c8b0330c1c9915673a4a228fa012c0252ce548961ca8877034663ccc0e9224a647112c9918886afe700b4bd3578192c20eea2a5c54b0eb959ce03a8148abf30be495455f38f9a5fea2a3c5470a1551ce44f94731b5d52560298051049d2ebe5d78a5487db0af44c0936507d9520e310861f1af1321e64384bb17dd099e52a8a4f147627aca4a426584ca019413349998fd226629abc4ad18451d3e3a789da945b28b49ab93b8a84b063c0b753fd860e6362912d67308a5488e35b98dc8e9752e48e9874b31a6122ca2d4463891606dc231474ba9721d2c8e9d8d11a2d3c2643c83050ade5fca522c83327f925762a695f32dde1a4a3a5d4b91e4e32446628395148a1b7c4ae8d0f0e96340cc4d8bfb1a0a344415e981931891d2ea5c8a450dbe257468787151e4e32441ca8879108a20cc30f899714221d2a522d4b91e4e324452292231a0a3c2437f978117f6343c68884ad057a1d9c91291d305e20b42911d4b91e4e32441ca932f1a1e6064506874b9a222fec15e874a948b52e47938c91108a20cc5a684af148a341478497792bf21be467b8bfb0f56031cc5a93ff20513c2643c94b910aa18fc3568f091a052916257839510f218840d198f30d861e6c3cb925714893c26a5c8f2719221a5c7848b4d0dfe488c2568bfa9e130e5434b861f108a20cc25794831e125092c79c4af072a068cc0952b3890a4acc3d29600b1e34a9420658ef8f760d9ca6398eda72e4f2ac75c8a51a2d63a6c4c8cf6ad0f0e44182829308a25a1c1df58e7806600c4bea523d8dd64fe491e58e38f821efc5d558d1914a3442793cf27114a6342c67c8750e2a1f9ca305817a4a22802793d8d32972345cc6e94b931a6605c68898e3261a33145fd83072c6e33dc43c88550c7e63943568d030d2e1b8436d8d1119ee33b4309860324be3c9cc6758e5898a624ac71c7bf31b5638692e8d0cb1bf12444455817a972634cc0b8cc50916536ac0bd4b917f634445a68833302e63763698d04b02f12cc0d1981731b71b6c67658d3a972634c68a5473915651cac6cc7f10ade288a51ac475146a2fc2c67d85513e1296e0d19235130a4ca44638a5b319d61562bb9854b1af226444d98d58fee1c2ac69c8ab31a352e468858cf910e1e3cbe958cd8f5a0d2a2c4c82f304a1624366458b8a4a142a0e0c1c10b161b32c65c6e316b10a9e15383d2ac6b0b94b1a58c98f7628a2a55d2512955631e04f81f2b18b28343a554d78966535ac5fcd411ac6180c6d35889b17e315aa5cd4b90da66222c12c3a3304962f6c5e988703726302247c7d7091e222ab58c7b50b12162cb588036b187626cc43845931831eacc5a58bf98e2180c62d58bd898e626a51ad323146962ee1e38830b173490c3cc843ab16f078436658ad86ea62b2c24c953309162d631986f90d9962c643f86332bc5) (ReplayFast.packedGroup 6 0x58dc9068caf12820e544288a3b10761b646b94d9fb286250ec9b8dab183e1f5469f85730f9e365c389879519c21f5c5e383051b4a1e7c4a188c70fc63c244c18d9f1afe647c5b181a30dd21b0c410995b08a5367e60f99371b561f3c6cb87130faa34fc3ca8ce110f21f5c5e383051b4a1b8451285350a76508c6cf50bd8dd21afa689c713319131ce183946d272648d260fd9371b561e546708943118e307c2bb8d61324a4b1c5b186df0346657a60fd0bd178e64dc6d5848f18e6250c463879519c253646b094fb1afe4c1c3ca8ce131261c146898c1f098a3694a1c846b060e1fc41b78caf1fe6367aa7dc943118e641aa6cd70728b264945b154599afe188c4a188c70f2a33840d199410d8542f685e8d12a60f2d8c0d186e932bd42f63ca8ce1217a64dc6d594590f2e15cc2bb8d3f1ac21b54b838d731afe1884c1a8caf2c6e4c1c5b15459a8b253645b1879519c20c1443c8da50f8253ec5148983273632bc262963732464cbcc498d610dbe367cafd8d7ea9f7250c4638715103a367cc3b9438a9b31e54670846d060a068c24e923513065364ab08da4a9b31e546708715103a367cc4a9248a8b348346d253078f2a33840d199371b56250c46397073282657a85ed937217a36aa906c7e5183d42f6c6f86d918e620fc6b94c3b8f3a0ce2582c81d101e205c40f8c3a8f0b1c7438d87849287344cc9f89851a261e54670920d1a26250c4c2879519c2123c5e3830508da65724a1cb051b5a36944a199351b55250e6d2879519c2307c3f28307072231cc40f8879091e2f1c3e08943217a1b6c69f50bd8ae615bc85e520d98e65c2460f50bdb27a3582282c75d0a0a153a7f9c4ad27420af49c9835896074ef416582ef079d2c0617b82ac86230e9c18884668f2b3fcc60f90bd32ca2f1c689836516021e54cb49307195e2c0c261846123ca0e6c919931b241a31ca581cb010f2a4c1c65795b7217a65945e38d1306ca2c0c6398439082a4764cb1977d24ba46b41498d969607344c58198a0a17b65945e38d130f2a11dc23d8c7316ea36aa7f9c48b32712c1e6d68b059a2622a46d24b019a2664fc5808caf1a261e54cb28bc709162c0c92e95b718e610e46cb82b108ee105414991ac96071e545ba4b0196c6344ccb28bc70f2a307c1808b0516022e1c6d698a11152122c36986d916ea1b6c92e8c731b1634fc6b98d97107a53623cac7950386362a3cacd130f2a122cc9f47958f2a0684689996932ca2f1c6d28375160631cc23b838523c92c0ecb28bc71a2636941ba87c110ee65a4a0d8c1f070a0bfc3f291e51d7211ec6d586db0db234fcbfd8d728f2b06fc0dd81b71a261e546d6887732d265945e38b071606117422c845b098232bc60f830106ca36941c287c1217a3fcc23b847b18e636ac36d8d3f0ae627cc6cf87f324f65ecc01b9953050a0f3c17794faa17b344c5e381d1217a11dc639939f87aa0f4417a9458a17b32bc689939f00fe58340b590bca73f344c938827123b2063420a939f305631ca85ed39f23b260ac20a8c729fe72f1c6898c1f06ca2d8c7f990bd282a5814b0691aea17b42f4322816b246646ba85ec4f1203a5834bf890dd03fe403a80ed01d03fe43b27f9cbc71a26307c1b28caf16c6458c919960502d63fcc8c290bd018e05346b087011afd1e563ca86eb036e2d8a528c30106ca27ca40cd7bf14a11e56cb381a1091621dccb49965178e2c1458086db32be1b643ca8d3f13e235cc4d987cd24ba365c41d851732520c6cc1987e68f2b27ac52e86bf0d7a1e5440c8892b2d365a460f52dd8fd24b72cb4cd13094e2d8c2548dad094232bc0db8b86b2cf36ac4508da4b2cb64dc2448daab27f64fc6d55963b142344acb0c093006d657ea5386bf1ae615cc36a8d3eb05321fcc14595d8896307c24d8d12abf71fa429d8715128210ec97089bd2bf61d22cadc4b3183d6566022804307a5655e0db9408b2ab577409f951b2499654e15092a532661d62c79c7f30eae63cc3ac59518e0a50e2981c70526054a6e94d82d0af7709d4a9b9378a4c321e49304771894e5eea28ac5150ee21caaa5ac62303461b0a972d9510d85498637481a30aee61544c189f113db52d441086c29223068c2bb9261122227b492186c310424b92ca8c9f5122e0892c98ca0313e1612e063984b0dd264c29fec87927f9653e0f885bab29b0ef46bb589d81fa627275bc2291d6d652e1ec93bcb2930cac0778328a627061413593130845651e3749812a9b31bac3f3431b8f360c6aa1fd1d30a9a50fca6c81672601651628b9252b0ab0c1cc2a5943ae0e3582ca0c6e51afd604e96693aeaccf604c36154c392f21092325c6210a2e192a531c8750fda15bc514898314c6530c22547e78ae618843e2851710ea1c4cc94925f282e27c44f79387136e28a44e993310b3616543f3864b05c615a407881832ccd57a628b95e929494b5649789768e9f052c15a86758e9e19d292bc875072a495c96a524f9096493ac9fc8af1b4964f6c4c8d8ab25b1d8452549c3909a270abf4d92d2fd164ee9989381110d64e66d599379b4a64d64578d12af3305fcbcc58378c4260da2a4c5492c354cee28b933110064ceac99c2f70f1164c64f889c117fd64be33f86acb25b4f4ca33592b81f6036218dc31b0b35599eb338776b253497caf694a4afff079432f409f813e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a1e1698ea49ca703ccc2b837a8ecb2e843b0876507012cae07380f31be92b76be1886895b71d8c3ca4a8f9ca607dc0fc8dea8ed738cc08d8e1486b30d643b58adb16562b6c1ac8497151d2b6ecb98359092e1ec441684ad097212845a88cc915ba2b6ccbd84669697128c24c8b4a86b30d64cb94e838e3a1c8417682ce9ca738ac1058dee9c5f010c390871f0132047401b4dff860a4c8a6d9d25124b531fe123812c97d31c7439082f1059d2f360738b8b9526032258bd6d91527239448c826086b30d6461149519c5e391c3a38e3a8837393471483e31ca50d6638e876b0e420b4c1ac84c91d460af4cb843598f6220b46ff8a9308ca619458b8359057a1c7438d8db3105a1ec42328be90906502c63f8bcd082a0a4c7434359962e20b43d88a9308ca37fc1b0871d0e421dac1698be91d3a1054241940b171631fc20d83010fd60d644a892e127721d7c4344b178ed61ec44168a931bfe1194c32871d0e420b4c38d8d1d321a3a0c241940b31fd2a4e38e87210ed60b4c5498add15b66434cbd84cf1d452a4e38e87210ed60b4c5f48a931d3a3a8c267845904563a842718e6695271dac38e8a93057a2c5c9624dff97d21dac38e8e9b32f22a4c15e8b171d5e65ec2678ed91d7658441a98dfe9d5f1c743b5997917d21ec44168467099e663475783e31c6608c4b22598d905a1ec4233871d057a2fa41a98365179a5eac63f84151bf208d4b224e9b8e3a1c843b582d31d36345c38e87210ed60b4c5f484ef1d39662e434929f8e3a1c6c9b54c39909e1fac25697c896f32de461c8d2497d365d494f8be8b30f661c78e5985b30a39e2cc4c32124b1598638d871f2cc1661e79887471d51661673387471d01660e2b2856b1e2965de38e87212c453a462a88f0c96333c343948e90957b376c6f186431b852a4e55e8b19057a2a4a5f4c7210e362fa417a9977055965d6cb78d16b27f0be4be84be99b5264fc68b82f917d21dac3d088af116236bc3ca98df278964fe68b997517d22de4c9f598183d6222ac9fc71b1da264fc6cd597facfe3a02cbec4e909d639aacbdc1c503924bbacbcd90d180564ee41d993ab0ef61dc765594d8f6220b4ca64eeb89d63baac86d90d192d65de68b9975adae65bacb5c18f2ea61912b29c23524e12fa6cb5871d0ed61c8417e82cf2ca52cae5f48c0309462caa975ccc9095a325a547c76b0f6220b4390871f151e2fa45498c0309322fcc9758466b2d71dac3af996ab2e71dac65959718e3a368acb5c4c9099e1dac3d8871d32ae65aab29cd171b46308c65984a12ca565bea698daeb2db1c6c38e940cb2d7345c63b8da318464e5465959698e3a1c6c3c05817a98e605caf0596785f61e12c24c71b0e426122cb2ce931b96164c7475963a6a652bacafcdd71dde164c77a593b8f8664eacaecdc91cd60c8473258718e421c7c03c98709bdb38a46f681ff1c91656e17882ccad0b392c72783211b8d107e20f9684b2a70bb497c594da58a1192ca1c18d30896506286865ea17b15dc85e4edd9d3a1d1c76e593f9d0a1ca475e593d8e3a1c7c3408552b273041cc2259379d061ca4752538f88fa4e3ac9ac71d0e425904a8f567facfe3992c79c3b72b6963be01e82e126d9632617b93f30b71035e06b85f8b16b03cc98958a187222652c3bce150c863af23b5c76b0e3a1c6cc3b87812d9a10b4bdf82fd1a2e36a46cd8c77115e36bcb6b8bcb07160dd41498e84b0ef345c3b58da90e361c746cd8da30ec222bc4588daf0f2a5b5c21696cd179631dc1498e988ed720b43b5963d2f7e5f0c204840d308a59a468b4db7905620b4412823104564f826dac42525aa4de23b5cda90f4236d444588690ed63b9468b84f103d63a023b5c71d0ed530e6601836717511dae61c876b0ec236da61cc71b0e3a30e26dac8691b5930e661c8db4ada35b447398e6f09c239aac32c71b0e420cd4c24c2f305595b0e74096c31cd561161188270b0570e4441e830505264f2c9d883ba91a739dc6ed8e5b01da05fc469582190da3b8e7718794ad9f048cb6757c38e361c7417887829db33b6475d84ed1ce95efe38d871d2ebb02043c1570da8961862b1bd94d0f29227e44f8794ac1b0c04c7743f1b1560fc2ab0c0ed28e705fc1304dada8e636b2a7dd4730f2953661de8cfc97f30ef43ca4b9d97f20d9c5ce547f9a22228468a44bf836e12faa2cc7d30ef61cea546c36506ea2a325d7cbaf110d50b63538866a84718cc97a54218fe661429f9c0452eb94d3eb1786810066153a983c2ef059504e609c801505314bd602980570d254b9ea1088cca5bb5ef4a6f5267a7e6032a906d7dd0fa61deca1650298ef663ca7f9c71f0aa13c2604498449b570f8c1614da5823651fa506c7f1072a126442882bd178e283450a9243119225bc9d092e725bd367e98e97c306bd365e11e96ee91975c2446596149b1760849334d7f853a654a361c49d0dd224442bb83070346620c36184e7309227c26b9c7eb1fe535864f5881d269d34feb86854099c315dcc8393d30ba932be0fc9028983f0e4441c9322978f213496e4b6390fe6194366494390fe18cc37c92f531691e563ca8d8b326e250a583d82510610fb642783ec92871b4c6d54795960e64dc6d5879519c221e460f87b90fae1f3c3ea8bc71b2e369469f83050e2615cc4a18d611b3e35fca2c862316c6) (q (ReplayFast.packedGroup 6 0x380440488d1139609049ff85bd0c190dfe7888809056a23444ac84f306fd49ce16c804d11a225641a892729d5f0cec75e8017186e4d4c75781e91bb53abe74896ad03ae396a748c71b0e420c5c190951b1d1d0cee00b892b09fa3a9461b93531d22380419d8ddb01124be473b80a9062e61247578e8ea5f33a44700833b1bb6022400b84fd1d4a30dc02682b526a600ec0bf97c31d1e0b5c468891d04c6081477f81f52a2e07e471c97ef1cb50cee17c810306761c8438d8b7b1d1e005c4798eef0772077c0f48e5b1cee3b6608998569d23005c61b88f300a24be47478ed91cee05fc748804101224bbc08781f11dde55be1dc81349d2300ec27e8ea5002e24ac61b92f91d1e0b5c15a804d1db2376c7488eef29fa0c5c0f088d2a9fb03f4bf852f980a20be400b93530e361c840229649055a2dec1d683171bb6553cb5681771cb65b3c71c4ed9802e24ac27e8ea51d1e07a46ed8eaf83d63bbc748c3252d6d30de78880f101ea376c0f48e76802f005c27ec2ef25f1005e47f812f00763a9402684fd002e38e40bb8c37196e23347578f1101e23a446ed4eaf9d4a005c71c8177186e00ec02688ff196e233407196571bb603bcc8c8ebc9d2320b438d872101ee03d475e8e7705f22dec0f3819924ed32de71c871d0e3e0ad426785391e32157c78685510aa617742f086611e2e380410c8a3c8a730bf44328784899f20b4412871d1e2a1574b3a8ed8856b1c6c38e85391e21005e47380171dfe0ad42678ebd196e0be40c7805332d602140fa8231048e010473b8e011bb665ecc8d4cb78e3a1c7c07e810b020638047888ddb019a16f42e18e90899f005c77f84cf01c603bc07980e91bb639dc700809104620362267cea505b2005c77f818f009a00ec2678cb7119a05fcc228e76996f1c6c38e9979196d133e75280171dfe063c27e803b0f4e5efc78c99792c6605fc0c18e771e2a08c40b884cf0cfe225a15ac0171dfe063c27e8ea5009a00ec38d871d056a3af416c83531c02091c0b5802b01b2038c07d80ff1cee3c440bf88cd0a73159cb5194fd1e290ad600b8eff09fa0be451983ad056a14e43d38896856b133c0fa82b5047a39dc72d997b2c4d005e27e8ea5002e3a1c1a88e011d7a03f4c8c49578f4e226200bcea512ae3abc75e82d9002e3c44939c0f709ba20241bf40179d4a3abc75e87a7092e063c27e871b0e3a22641ac888f1e2e005c65b4e9b845e09c200bd979126e239c4d4871f2a8259ec7868e010e8e56b40748011002e3a6c2a081f50cc205c2757c4970f4e3abc44c83589d5f223c78b853985f2063c27e8ea5009a286401d8437087e3abc788853924e63c540c18567186e2332939cf1110aa59944328f0d1e325a8c3a382dd10061dda757c18f05f210fccb6810b10ce5d4c33f816e8a7320b438d872101ea03c473b8ddb16f649ca27ecea50f4e14e41fe8eff09fa3abaa21c0f504c513f61fe8eff07b224dc415882d104a1c6c38e944302fe060c73b8f152f5208ccb7d8f0d005613f478c94fd90ca5cd227ec4fd32563802a21c3fd1dfe0f6449b803b0e361c84a7e8c372d9a3c64cbc96332ba209d474780452c920bd415683cb28863bbcb738e0101d20394ab756e780a61c7438f96cf1cb6111466e87471e1a17b43448556aba357441618e010e8e092406f85ed1e195b36a7e83fd1dfe063c02983d9126e0bf4b668e8f04ea5744700824900460362b66c2fd008a0212ab7cddb16f63af261bc71b0e42019c16b82d905ba3a3c75e8f1930ca2dec61b8ddaa9fb1c6c38e94fd05ba32daa7ec0e307fa3bfc1ec804d126e1c6c38e88cd32f23c64b9a96cd10ca3a3c78a82750ace574478880ff1c0114e61ec8ea5009a24dc47f803b105a209438e8e39082205dc08896bd02a61984a8b8ebd05b25a8478b956f2dce038cbdb93e3119a380478683530a7253f2b73c1f52dce09c470081ff1ced55be0bb811102a6198441688250e3a06749f18f152ade3c32bdbc82d104a1c7407180ff27c6664446656e783ea09c473b80f303ee233472d969f1e225b9ccc756a18cc21c7438f866f0aa63c32a8bc1f52a2e380407e97151cb607dc9388e76aa2f07d40ff95171ced58ce02682dd1199547e026804b1d4a0ffc71c4c37825e3bbc61b82f912360294acc8e77020e547cb62838aaa3f1c6c38e842d0f0130de17c89e112363bbc41695991cee0664083843724ee5edcbef93f3186e21544328f0d1e2a58cc78b86a30cc219a471c823302e130de38d82f50e3a30dc65bd40d1e3130deb50855f02164a047864193820e064c1f183dd1c72650c77f4193b1fe064a15ac231045e3bfc7438e008327041c20982b5105a65c494f819310d230dc2049845081930de78c871b0e3a32e456dcadb196d064e7478413105a066c0c9818d10da387c1e9951f076e30dacb8c10708260ad43d3871b008a0bcccb3819332e24a042dc5971882621a4cb88084b3233c44cc7c55b1e196636c7f8428b2f7039c0768e011bb6091c04880e301b165e6cc1855f32e764f47865967905a61941e896aab1ff63fc42a9966b2e31c7402b96cb1572659c78687471e3164360f38eeeb1ff217478c585782fe04d2be1d84925c30c5c054525b8e3a1c841694ed9a7c63c3275dc1b525dd3abe78b8ea1913a3a7644783589d0f1c7439083571d0d3a6e38e87212e46) (ReplayFast.packedGroup 6 0x4c54b51855b1e1a154c330815307b20f8c5f48ea48013045478880171db6060401d8053022e002c47b82b50012380402488cd12560df474783b72dfa04d472d810f002a0a541bf8ddb064a0784777437f8e421c7c020996086fb045478882b5022e005c76d81810012380400588f7025e20b41be83ad07a204d408981e11cb50df600b812f32ce3af40248edb030200ec38d8721258259c41588ea51e320c5c1be4009822a3c4415a800b11ee045c02980171db6060401d871b0e420dfc75e80091d1e0114b678e5b022604d41d683b5258259c41588eef1d4a3c6418b833f2c66376c9a9833a8013002c47b837f1d7a045478882b5022e014c00b8edb030200ec1db96fd026a396c00480152d9e2334020892b1bb60c8414a437f802e3b6c09799671d1e5bf472d823b2c090ad607180eb01e203d47008ddb1cee064e04895c08017045461b803b022a3c4408b80171db6060498a804f1e1a002c003892f11be2734097871d0e3e15442de860d03260ad4ae780a91d1e376ccb381e903e25b4215ac0491c020134752831706ea627475e4193809a3a9400480171db61c6c0c992c11d1e0edc5534193825e20b438e83ad07a656d41ec926e822f159c2ad99731e29045600b8edb030204bc01d882d0e3a045c08a8e5b0226064c1d683d3026a659c47888f711f23af44728979056a380402480e9262a13bcada842907b221549378ea52e3e38e4cb499791e310ad600b812f105a064c1e999671d7a3b6c27780ff022a396c08980171db606040c983ad026a23e44bc812f105a0f4c08b871d2b6a0f649378ea52d720f8c77f8e39056a650c73b42b5822a396c08980171db6064c1d6812f105a0f4c0c0813511e6246ccb393771d79064e08a8e5b0226005c76d8181056a04d4479891b032639dc1bf8ebd09da03cc13081fd03ee07e478b8e392cf638021bfc1931cee005c76d84f1002e045472d81131db6060415a813511f225e408b998c8327005c76d871d0e420dfc0c996411d490dfe1bf8e8f022a396c08980171db6060415a813511ee237c75e85151bb614e6190833a8a2b3af41bf8e8f022a396c08980171db6060415a813511f225e447b892f022e14e428a831f3219145600b8edb03021c6c38e8b83170a4de40f385151d4a3bbc78c928907b22fa229cc37f0f621e840f383468a2b005c76d81810ec6551a1bfc1151cb6044c00b8edb03020ad409a88f912f223dc46f8117025e1c6c39099672ce20ac475e8f19062e0cec6ed833f1dde138442e84288677022c07780a8856b045472d80171db6045c0c0812f007620ac41688250e361c74390871f076e0ed47478eef008a659cb38934105624b0419f8ebd1e320c5c7528ddb01de0134b5688dd11a255e4cbc8f0d2d024f8208ac11503ae39da08ac0171db60604097811501e603b40738ebd1bb63804cb3804103ba0144b4f96cf1c323c5c71c96a1040654aa08ac0171db613c408a41178e361c7416a82e90f063c6208ac0171db6060413580171db606040978dbd0e221c6c38e891d123e25d44ad80931d1e659c75e82e5022a0eb4214885510ba4a8c78c4115802e3b6c09799671d7a0b940c0803b0e361c74390871f2ce20ac49608f19062e3a94abc837b1e1a0d4c2a885e11c01024e48e8975123624ac479818100760b841db95df026a10a42118009002a045c08a88451066234414a8299132a1f1c5008514802f024c75e837f1cee03cc0bf833b056a17fc00b935300761ec438d87a109e6077c0f085391bb60d2c7488ba1016202a4aa7883d0aea1f14af545399d7a0b9c07988d30f621c6c3d0871d03be07846ed8eef06963a4427387651745133e079959486ff075c19d40938676005c479871b0e420dfc6ed804101262dec0ee8e8f1dde0ee40e98e7702fe04d4087811125de014c71c437f86fe0cec07680e51cee38040cc822926590dfe15a810b0676005c9a987a706fe02a40448e012d3e3c5c44b8359111e5c5477f437f899e0ad219dc01726a6396c19d8ddb0a720dfc75e453981de3a44b56437f86fe39dc15a81093231133e18b993e86ff396c19d8ddb056a005c9a996af062e3a44c9f8ebc8677396c08988d3002e23cc1bf8e7702fe04d41d696491d1e133c19d82e332da3c62267c2b50e3a1c7c03484cf0a723c64cbc855f1c7232dc78689030aa223ac2de85e12e363802267c10500823c54cc184cf0aba3c640c78f0d05fa4a02469c04d2a3e65dc752437f86fe3af4469990d0226005c4798135075a0ee4b248e8e91a7066415a81050082005c49581771c724a2c9928ea505ea3a3c0f38eef063e5ada1bfc2b50082044c00b88f305f20dfc09a8177264a38e21bfc7210e362dec74783b932190cee72d8113002e23cc73b817f026a0eb4b248e8f07723bbc19d8a1b1d790cee73b817f1cb600ec07988d111d20cec700957306a60d547528eff07f665da19dc03b1cee05fc0798e5b00820ad4097882b105a1c8438f8051012200dc09684211e2e07f42799316856b04bc01d882b105a1c8438f8f11056a13f4752804d186e0cec75e82d91d5e39dc0bf92731dfe0dfc1a98e0100a22564469804101f2024401b8c7f01b1234e4ac8eaf09fa3a9419d8ebd05b2013415a803b1bb63a44469495986763af427e8ea50076013461b82d91d5e39dc0bf8f11056a49cc77f837f06a6))) (q (ReplayFast.packedGroup 6 0x38c38d871d1682381cb3a86690a7a361457589a90e8e26746f9851d1d060bb43219935010a06546f44b4181ce37ac00487290842019c071871b0e3a2cac6f997170e8e26bc58a893d267a54c46fc4b2b80aa3a0c99e993486ff01940348b2a83670024210929f01ce1dac70587210e362dec6f8872901c6015c00b8be50bba06cc07384210ed6002494f8e0b0e421c6c5bd8df10e521434415993d06fe07b432f437f9c0e00241bf864303da37a21bfc71b1ad906ce704804104b620ac38d8deb0d1a080c99e99351bf23a0c6f983e3168209440d9837e99cf17845f2476b83be1daa58cc0090a1a2c643a399368ed70244071876b01b92f9638e8ff28ed73c7c028804101224bbc0878421253e1c8438d8b7b01c61e9c2de85e30bc2339c3b58e471b22227474e8f0a8ed71c84210871b16f6024478f85bd0bc61784071876b32a600243d387b1105a1c747268e4b1c523974b8b82751b221d1c4d7889d08ce396466e893d06b212d4ad6476b8122014402092ef01c61dac6c88be501b1364612380d88ed720ac416876a97cb1c84210871b16f64a7c048805100824bbc0878f1f0b7a178c2f08ce7105a20ac5b1825b0f4e1ec444e825308ce0d640b18be5111e3c025f2c05100820244977810f0842654c390871b16f601645f2888f1d452f9600484f90e3a1d1cb8b8cdd1352364474684b509622f926c8c009007e1c6c38e82750e5222e40d38d9099cf20b44158b630842654c02c80e3001200fc3d8871b0e3a3aac74b8e611c8a3c8479b82752b4613e439487472e2e2da46c889a9048e22e423381a719cd3c7e048805100824bbc415882d02961daa595cb2b02a13c6627c853c9d1f134c1324e4fb09a053a595c903135a14f2210c0f301ea20ac4168b2b1d1e3b14028809100824bbc210814b03be1dae0f6812c88430144020809125de1dac719811d0842393c76681fd1e32025c479891b04ca096c0f8997d1d653c66719811d105a20ac2108b630c7e16bca8696d70db93c5ea24977a9e2b044c0fc96e09e23156c98a4f0d8abe4c5277fcedf09c63bd2777c0fd2e293b6e48c82629d7b17ec4664ebb9d0e2a9cb3b4eaf82265672753c2fd2a210cfe029833e9d4b09acaaa837a9d2313b49b64e8f81e603b46e74e87809e01347534e7783f2610cab94e5b81ea5b1a721c7a70f5e559c06c824d0be538ee79a96d51e4538e617e92a89c5f200cb2a4e1f914232c2700c3532be1376e25883589b7b0f8c486489f913e0d6265bc1772a551bb62de86ec98ff37742e68de4986f08e444c4be983663aea5d1c17732092e8649e88ec970b19bca924b83821208441058dd932863712553c3ff32ed00262968008950711d4443452d8e361c7c29686d71f21272e42f879492b712d41ac48339e6620cc33186671c7520ce78f866f1c850e060c69776823b014c091837e822b54b4054400b8b86548a004c0091c3e002c08e866110663c541c086891e1a15740ed81ef03ca07b472d8eef1cee376c0c381152d5e23744acd36101ad234e415805300ae1a3a419c11d001619fc1c0476581da5aea2bac31f07662e021bec37d0f2904760048e1f023a5ef41c0ce390012387c0ed81e51cb639dc1c08574823b002c0048e1f00861ebc3d8811d00a6062c08d970104924bbc0f680a2823b38e408e87651cb5047600580091c3e010c416811d025e06d412292ef1c023bfc02a93bb1d4a3a1c1f38a828ecb002470f81e503ea15d473b471180a2523a2bac1790232002470f81ef03da3bbc6ed808b01da0454b5788dd11b24d4c480892d1212246c0a781a904c20f6423584e324b63b6c752969926f23a3a2abd57f0f05145627696e28703002470f81f703fe396c0978e0086fb1c6c38e9688867f046c977411782f2098a005cf170012387c0058f1503b607bc0f281ed1cb63bbc73b8ddb03fa061c08b412f80a238ba00bc71d0e3e154a005c00b1e2e002470f882b032e196435792f5067e002470f865903da376c0cb86af0cc2076c72d86b5008620b40fe80ed2d7638e408d92cb27b207bc99f8eef08663b6c1e7818505e65a341918ebc80173c5c788837d1cee03d40058e5b002e38e4b5096ba802f0df473b8f170016396c0fe882d10562d8c09780091c3e010c3d787a100a6046c9778381012216ec00b8f150cb21b740f796d71dde139c2718ebd29fa3b6a00bcf1101ea061c9ae80168703002470f811b0086014c00581ed27b10df600481e51c3d04be0048e1f025e0cfe0f28e76825f3c4478b80091c3e03d40058e5b03fa04bc0c28edb2d323a3c0f781ed04ca3bbc6ed891b064a0ad69a996ac825f3c5c0058e5b03fa002470f81ef03da3bbc6ed8117ad1a045618b832506463a3cc248ebc802f3c4478b80091c3e159c06b96a1002e046c71c40d78d3a0ef435140179e2e002470f80430f4e1ebc38e871f0cc25a843318e391e1a014cbde855701ae4bba005c00903b6387a004c009002e3b6c09782e505c23af4cb38e8e8013045400b8edb0302002471c8111022e376c15a8135186e002a15ac0171db61c6c39083ad076e0ed47478eef067e0ac208bc0091c72044402581151e22005c76d8181025e00ec38d872101e2002c09a83ad076e3a3ccb3967105623af478c96a3062e201c2778380801704440258f11002e3b6c0c0803b0e3a1c7c47888f711fa) (q (ReplayFast.packedGroup 6 0x3a0c4a884190706382c70187471be51066741882d0e360114cac841916323b745548ab5082a2b5220cc82d32b2010c0228ead2cbe3b941f18a9486fb4a7c416871b0e3a654cc8c993506fa0e0c02280431626656455b8aad2cbe00242868729326e59641f18e2c8707014494f882b26a221a4ac086930bc655fa1bed93500121c6c38e8deb1c1637cc6fc83e3157232d455b872926a20bcc6f8425f8e5237c2097c11d01de039402c80e30012143438d871d1bde39ac0288ce7253e654c7339985025e4cf4022997f162504be7408e2b0e3a39bcc9a886907c6217465c411d825e377402c8dc904be0474b3282371b8203ac6ef833facea005a08ec25f03ea04bc6ee80571b8a01646e480e300121c7439080170cc204746e18a3d120a24c41be8dc101d2373c94f8de7067e36dcb20807d008a37346e59719062e0e0a19fcde50f4e0cfa1becde500b237243d38235067f3a846ec425f80b237240f2812f1bba005c004850d025e377412f8de52cca2af46e18dc50cc2044402c8dc900ca1a7c47888fd02a20cfc0eb8dc6867f038c1058dc10bda037a12fc12f1bba01646e480e310561b7c00b956b0d1904be6e28009105614d427c811d1b86044409786df0cde1a4c12f833f06fa370410c85cd06fd0df602c96111b910cfe12f866f1b8e083c5ac425f8cde1b7c00484f90a6a01646e487a7105620b40fa837f18fe370411a8229113a2d8c3768358825f047402c8dc91bca04bc6e0823704be377c07b8dcf32a6373419f8dc31b8a0024286882b105a06640cd99671ba664d455e865f1b960f4c1db8c30867f01646e480e304e1097e6f280591b9204bc6e0823701c65dba097c11d1b8a04bc02c8dc901d6377c0748dcf1b8601940eb81eb1b8e375c5c1952b075a0ee4b558dca825f03ac6ef80e91b9e4a7c6f380591b92370c088800909f2019403486610cd219ac6f1819b0d5e18fc0eb8dc71706023c34f95af11e223dc48489a1035614743928598823b01640f28dc880b301a4071800901da039c210811d2d3a370494f99531bce37346738ddd09f21d1c02c8dc5025e371c08c81f704be1504ac9967c84bf339c6ee866f2ed23792097c00919ce377427c812f2d3e370c6f282030cde06ce9b98a3c80b303b408e84212d3a4a7c6f380e71b82654c6e68ce71bba1d1c0d980512d9e01620d9c0090e361c74022825f1625016608e80ed0842039c6e099531b9a5a7494f8de719ce37743a3805100121ec4416871b0e3a371c02c8043031606cc6eb846519ba11146ec82472cf6379499f81fd05e62da412fc7291b9506ce08e80ed0842039c6e099531b9a5a7494f8de719ce37743a380090e361c74c328dcb0e5206cc1238b6904be34620d9cdc70f4e1ec4416871b0e3a376423381fb19ba2da4124889d12b6309202cc0ed023a371c21080e71b82654c6e6969d253e379c6738ddd0e8e014407180090f4e1ec4416871b0e3a06ccc328dcb0e5201645898d9125de376423381fb19ba2da41248163113a376c65a4059823a03b421080e71b82654c6e68dcb04ea0024b4e929f1bce1ca46e1811319ce37743a384f900b201a401f871b0e3a00ac043833f1bb207ec00c88bd16d226c448782492e2e15040d586e11bc90cfe004929f1bce372c3948dc3105a1c6c123967b0c8a37946e983d303fa0edc59c41b384b607ca08ec42101ea038c38d872100822dec08e8e5b03e23a4c0488ef503be397c0d9833f1b22388478283b909a607ec95d41b381ea047471f842100121c8438d8b7b1d2606cc3948f311cb60144020809125de07c477a80e3105620b472f812d03ee0df447e891908323a3c782441985f60244020882b0e3a1c7c06c8e43049a154c94081970d190df607a811d0842396c028804101224bbc08799531d520194071871d0e3e05440a7866107ce154c7218f04836703d439084210e362dec08e8e931cb6654c754805100820244977810f03e23bd403287b1105a06cc782845f06fa24a449788f7083238fc19f956f1c41106603280e307ce56921bec27500ce038c38d96eb052e0c5c23e8471017e1b6c67441b3884206cc17c811d1cb60144020809125de038c415882d1b225c54954812c8367047407a842132a63aa40f88ef50e421c6c5bd8e9300ca019c416871d1dbe3bfc1e783b318f25bac495897308460af45ed411d8e42108438e964101ce1dac08e8e070366380c0048421253e382c390871b16f637c4394871d1be61d1c1be88671b610df694f885b1c150476073876b0366380c0048421253e382c390871b16f637c4394804101c61c7408e8deb165637cc3a38b15267a64d46fc83e31969047608e800901ce1dac0d98e0309f2108494f8e0b0e421c6c5bd8df10e520104071805303224cf40428df905da37cc3a38195134656f4c2e419584ea01a4033893d1262287c16196eb08321dd208ec00901ce1dac0d98e0309f2108494f8e0b0e421c6c5bd8df10e52010403480e30f4e1ebc2de85fd032a014c08e972b032218fc042851d05da266c6f989a72e2d0476020876b0e42108438d8b7b01ce37c40d98195023a16f47018009253e382c39487b1105a1c741be8aa7143637cc6fe84652e2e1d1c4d48cdd12565bac238971886fb039c3b58421253e382c436837c832b16f40738e0301ce37ac00484f908424a7c705872900d2) (ReplayFast.packedGroup 6 0x29d607585c3019d29b6340962f0066154a535c837259a5f4a501d46727a65faa3eac03f0b261584a0c47118f3e1eb41a6401b80362b3a269c83909a51bb623994c1008e260c4028a0289a711ccc0c407d8f6a16ea03dc8ab0f2901e610282172171011642797c88037006c4578afa80870edc8a7401b80362c22020d5e1052636ca00dcacf00f201f41c4804500361f54546807b184e2b94021804111161e7c44c8897154a134c38884c7048a08e40f9407bb0f201ec03c807d2689006e24886d900361bb2023c3071ae500864588794803f45fc27991e28037122c00d401d8742104200dcae530f201ec03e8b0d0036131499798930f062c4c433401b961a006c00f804709260c54572932f28721fcc38e887b003a006c01088890db61b4c36c87b70b1a179cb83875d0c7a100493d40478926011c24b86d30db61b645368a9915362a8c54e8a6b14ea601c5504a6d88d229e42098abf072229b253cd87900fa29c63c1886894db61e455f8a71089626044b08a6d15122bc44658a7c94db2b5454f8a78808f007c03e82cd00f22c34572846930f221ec0208045113622641c487830f3e1eb43d587a70fee219c43483492e8e18642098411008e1b4c1c68a7f14da2afc55484b3093a2a12554ca7100f601e4c3c807d089626044b08a7d268a2a7e41e94a894ff29fc5548a9915362a7c5518adb14d629d438988790ee12c36572987900fa4f1458684c7248d2c36572807d00f610dc43593c5003e00741d59879324a2c343c14b138db21aba586cae510f6007c010871d0fe650e4b0d92af0a9d29c6183830514e12b965728b0c95d70af45e34ae5959e22a457d47d594fa124cc0440478082011c3ea85ba95b72a743e28aa8957b20dc3e492cd24bd2ade28b8ab6956b212c55a4ab982d2103a55bd479270248fa55ac30524ad1f9e41d87e6955b20d4a404aa780962e8a54ac04b27dd2916389936294370edc88549cb8f92500a4c7c213041643224adcffd041e3f1a494c59302b5227e417865e9067444c63190be901b068c3b5d6390d791c9640689ee8e2312149d546ed97f22b92346c7cb1bfd045604480e5022a646a335c83b27d51666a63847131d914d628b923e89a70e64c5544ab89ea263c98f444589f201c4b9c89b10c7e552c29e442181fe56a220cc2f10eaa1e0a1c3d5cf06fb54ccb7e437b86a60dea19fc2112db108a60ee8c03093a2fca0eec4b709562faa097c1f702f25a2a08ed2cb0ca220c2053c84f1489005e3e2960a802b016400a801703d238aa00bc01503da00540ef8017002a010402c806501c60024286882b105a1c6c390812d025e029c7078def022203a47358b7b253e2cac732997f1cce07c473983b9026a54ccb7540a783d2005200bc015014e04740ee81e900b201940048e7f1c1e37bc7248643022203ac54781371cf623c4b3a801711fa5bfc73c41dd8e421c6c5bd882b0012143432f8059105a074c0ee8e7f1c1e399473983d50c860ee4630929f32fd047600a804101c620ac4168051025e04b45f49414814f01640538e6b1cfe383c07480f7022237bc73d8ce71cf219a408e40a7802a20ac41681d3025a04bc053833f1c0e19a4114433f8cc203a476580170cd23afa114cdf51c060cfcb5340a780d2029c0748de902220474703412f80821c8438f8710823b01a400486432de5029e004850d1d963854c3b81112de5005602c80650012143441587b10f420474077812f045259d400b80151d7e39ac7198ecb0cd25ffc0f281eb1c2a61dc1a581112b5e029c5db4015845204bcb3a8017023a039402c80e30012143438d871d253e0df400a83d91d060e1c7158def1cfe3a0473399851cf20f9c3348e751b0a59fcb8a98652d3207ca00ad95300290e0e4f480d6802b0df4114929f025e59d400b805900ca01a403380e300120e0c1c38e7f1cce661473c84f90cd215049ee89af002a5be21c3d29f105a1e840cc927110ce5f7c98d841131be131444f438386fa08a494f812f2cea005c08e80e500b2038c416871d1c5637ac4a8965324e2104411b883319490df6097825fa53e6082114c12f023a03bc07280f100b2038c73d8e051d8a08a476f8f2910d6272a114d9531d523ca471f87a710561ec441681992ca609c47828411046e08a41f38f2b0d1a22742338667191e321424f8358825f047407780e501e20164071882d025e39ec7028ec503360144ca9825f06fa0be499e9653255209c4022841124ee0e1c246843686fb0474078812f01de3b14ca98ea91c7e1c6c76f993507c64a7c798837d10d2217456d425f825e047407880ef1d8a039470280591cf6038c12f437d823a03c40778ec532a63aa471f80090a1a1ebc3d085bb0e361c7476f993507c632d464d87290a2e659465196ab028e659a12fd9531d5201440cd8e3f00121c6c38e871f0aa2097c99e80851dbe64d417982fb07c63a4c79899870e5232d2097c0e3025e186212fc01b01b904be004825f023a03bc0728df519ce3afc27c8e33025e066c034882b0b7a178c3498ecd0d5e19bc31f853d135223cc34f86591c29097e097819b023a039407180090e364a7c1be805719ce37ac7058383326a37e47418df307c6097c94082f31be21ca4655425f80121c6c022825f15690e0e0cd80e300121c6c17c933d008a37c4394934486fb64641be929f326a)))) (q (q (ReplayFast.packedGroup 6 0x4e262ac837aa7030374128537fa16607fc7f4537b81061aba9bcc39d05594dce3199278a6df10b443453638c065fa29a8c48b2b6d3a461728e90a67f1d7ca1a533d872211ac225533380fe10da251c4a3071e21dc311814d147225a4a7244619eba07fc79e41c587520714230532b85960bbc1788868a64b145c9f494a4a63f21dcbec4a71a65e29c2982c1eb273d4c0617b82fd07a53a0e0f581d71d054be62b1851ca5e74bcc36c9974a5e74bcc36c88a328fd4bce36c92f2a5ef120c74152f587222912979cda725e322a4a3f52ef86425aba966c5030a5d4b16076812ea57f0be417a8344a577044cc7952a3a4e60f3c1ce82caa5230444b5f528f8b5614aa945c0e52d594a260be86a326f62a32512c7150a762892603cc0706ea0d9c5fa4c0799e20d9460352818e3620c293bcc252866505a939c399079d49be01d817f01e62302727c2d92b1223a4064800f0022393a936c1970cb61aba92dc67f24af08ccbde524784724cb2913c1190cce2caa067c5c7019d47a607298431b99354625a8d50a3a72084226510b89161b72830c71307720ec4bf1872e96bf625436f92c71aba648c3748b5e9fe70e642168491081a0f3c7c3c2eb2f053c1604a80be8593532497f82f1059215343fa98511e0a1a2c8e981670322397478a85fc89031204bd5830d073652343e982a903b20d3279dc87732053cde1f1812e9e6b00e401e803f00763d242da90609e670bd421b4f31890638aa78fc039007e15cc3df94271e3d165e01c803f0ade1efc30185969e57128c1b794889e53047cbed4f21882621ba78fc62130793c661df93b10655374e1aa8dd297d30f8ca5e4aa1831e08c4550492f81de0b649b7833a8fd35adc1dc892f11ee004a2e7c84d0a761fa437085770c464afc2e7401b80362fa278ac01b267d3c4600d92c49e17006cca649438036250a136c01b04d92c1e00d8b069e0b006ca1f4f01803654a22fac01b0be93bfe00d95ee8a97006c2a54edd80364bca766c01b3049162600d85889d97006cc354635803618d275fc01b27bd3af600d92908def006c37b4eab80365ed2751c01b26493a8600d93329d3b006cbc94e9780365332749c01b267906f600d81bc9d1f006ca9e41c78036071a746c01b2ca13a0e00d94409cff006ca4e4e7780364f6a73ac01b27c139be00d93d89ccf006c9df4e6180364d4251bc01b146d397600d93009cb7006c9784e5980364c12726c01b25dd18e600d86389c97006c9454e4980364a3a723c01b250100de00d8036810b006c0424de38642378a722c2d905ca4722721c323063e3cea717c323063e3e1a716d1eb23d2170c80744458ab21112715c01b329a4c3a714c83525ed3886168945d05e221ba705c7f30599382600d932a9c0f05ec0a74e058b565c7415285328f1721cc3c54c9b809e326a097c119025d134e1c884d2822f03b408b43f187360fc2670c6e119c1307e2398c1e98e712cc639491189662442701c7c530b537fe0c2956c9bfb20dcca3431b8f220c6a6fcc03132a937ce43b98549be320e4bc044bd906e604a022c4ad008912c602784b083bb12f40ee4599860a16626f5c47130552d2e2ff8e2e95071f2c54144a5894a2d2a6f2c0fb2ca514163d585049bc70b5cbdd464b9076192a4e1c7e91385377e3e2990e9bbb1f14af443ed895a0fb26d9c4711b65376e3e297e0802705dc00940db81fe036a6ecc5591e31364607e8d909ba7039cab94dcd81ca646a6e5c6f92845287643e8a1c9b8f21dca50426790ee099a423c847319d296e41b8a5a9b8b21dcbfd477190ee1dc26e0c8732ad136de41e939c9b6720f4b434db18f465ac26c2c877306535ce25093b481431ebc0504d19807e5ce265cc7bf307132d600d82fb26a13296b92935f15f5145617285148fab07e40a04013822204d2006c593001a2374055800700261f52651c75527c5326e07a8f10991f164c55f4c85843205dc088866f0a7a5a5263fc01b2f5612040a381bf249a0a74982448596ea12140ed94de914f229ca6c4c7991422c2a452c8a50f29318e3cf87a30bed0dee16c940506f530c6588964f15a5309692f95ed26610e1e1ee84d717c10d0619883410be109d613a83868be317c42f487b697e7039c479891b15f52f9633f946297b74d7406b4bc797f22d5a5dbc18704c52e8e0c796f12a9263625c1c3992bfd175606387e50baa174c3cd880928d92da6191833a93bb006cac648238cde5aea258c55f1535114e310884b0fc212c44ee882328c2298499488930d72114a5a0d62d2c565e3427f86810efe1f4497d8440967300e475e4b2b83ee054258cc0e71e292c560738e76812706040768093256d14f647589ad0196004c29e442383020edc2114b1389f2156428e4b0d807203c44674b0985ea0f34b0395968ce308cc3384afb840e098a578c03901ca230206dc5e101b52b9627b852a95b718ac9c44ad581021e1a507ca0f0b9d102e20794b708152b3e0c29602957f03b4bbd4aa98ac215a49134aa5807600e47a3415585b60f8c213926d02a92a8e3e0830106ce0ca205cc7d9061e02e41a44547803620bc97a8547006d2a861fe98d8953b08f4bf74a9b807a4fda54cd2b904d52a360be81509513180c6684a858fae0d141a5827b055d29fe00d8085267a0bec4344a7d8036042ca9e933d10d129e600d805326fd) (q (ReplayFast.packedGroup 6 0xb948e3556985ba0ba48ac5555a2be0b6c8bf554b84f24af2a12c3fd284954f68be82db22b954b67b882db1ee9533e27183b508fd51beac18b12a73f0614c7752a58322391a193c2e1064d46962d69456a13719a4b7f95930a850dfe27c837e9fd751bc01b4fd9806a5f2a7e8c57330213d3e40290b49c9f20147f54e43a156444c0ff8fe2964f12645934db59b6a08440fd820d1f8d36d641981f903ee3f425b6c3531c9d263e4ad898f03ee07f47ec415582aa3d3a4adcb6d131e256a5b6cfdd2146086488d4a8589e213cc8364155830a3d147a584f102a91f5e7b88f471eb63dd47b7817707c60b6c1db8db487ef33dc64e83f7082a316a2ffd051209e4134277850782f60552192c6db06490fde6ae8cd118160fb464e43258a0e21acabc80fb03d6222c3eb850710d655e4137925d10ce0bf40f4957307ee552caaa94b30649141eab681d70a0e2db40cd83f710f64cb4a92808100e6040407d86d903d65e1c445925d0f3e1e843d187a50fae225c0518677255e142c74b8a85064b0acc721900f1e7a0c9480043f783d617fc43483f716da21ec445925d0f3e1e8444b8899186e5494040975d0db216e4bc392af080250722ffc3f70a0e075c0cd80c110f607ac445879f0f421e8c3d28897113230dca9281010db2028ca9e450783d6497436c853287ef46940eb81e92ae6219c435939f07ee03ac06085ff10f6079436c81eb2af21b4c445925d00e609bc84d87a10f461e94bae8ba32a96028ca6783d92ebe0fd42839285254a153c31e85bd2ad254b40619589102a05f40bb9078ab13447c1928f68aad354b486e8f5d064a4332a96c809315a3442a67c79f18c61c2ca678e770d1d4e7e36c81eb273e54b44455555aa9654940838101010252cc542c6d903d64e7c92e8a851771426e997909b2eb954969388271033621aa9cfc3f70da607ac445925d0f3e1f5c5e088970dbe2f144018bab184a2ef21fbd09b07ed4e26c9380a8990b3e5c8fd9201240e41dc80b8c8521c941a684b9093271241a28e6d10321de40ec880804f0ab20604ace43f787ee4696ab4889687ef0fdc0eb939f16da066c43d81eb11161e7c3d087a30f4a226461b827100e6040407d86d901465e1ca9e92af0cee21a4285975d1d9a50722bad0832112418c2ba907696db1b640f59787111619f4c7d43f783d20fdc5b6909b83d649725b6c86710d62db4a1c940c96db219c0f5841916d94016c928c370e0a1fcc2aa4b6da54a075c433886b03320bf4723810932da03ec071957310f6222c3cf940d113230dc3a08aa12a960f64a59949107ea079436992850e1616f46f18b6d21363efc824817d10292db61a2817716da44bc40a901696db38bc5c08b6d234a0ee48e64b6d82ee401440a835322762db42358b6ea00b40143f490249bc74394868903b1ec643d486c83b91bc54a96433886b05fa65b4ab9887b2e6e20c494285070a9e6494aa594b303d62a14af343f787ee07ac445925d0fae4a94aaa4c858ab232121fbc86710d621ecaaa958932da56341fd83f7265e22649e095252eb95636aa58c370fe63882aa5c86b10ce06640f5888b0f3e22640eb954aab1321acabcc1eb24e2222c3cf8c36aae721ac43382fd020e6604ab7c7d7071555b661b95698f3e66029e0c831278250eaaaac86b10ce0bf40f5888b24ba1e7c2dc554f84162432642c5cd190930de61b8896aa9758fc5ba84c6aa8f142c74b553d80e6020492a92af0cee19f41fa850b1d2e10daa96c7d7177154ae4749774aa53139c276920e8a47148c01b496d857a1bbc29d896caa4b1e7c39f551f90a248963119224aa3750e4997931d848a131a974c71d2bc5367e72d92e893bb066408489dc92db031c3f8931d1b3e25b43cd991c9e2b014478a4c8581ca3212a8bc4f91326267cabe853ea9fb156cbb04333866609ec15554e58f5e1e9c2fb41638056058c06c45b18b8616c4477853e827306041db8138a8d71cd4a359726a9b30414bc4535b830e4d6aa66c7352e6e20c431592cc8c171584c1d860aa98f03fc028819d13b9238e2ac84f90b865c4c29f89b111c552de13c875300aa1cd4952832d1cb65d0aa54c54f285618bc32f54a1ab9257f2a4ed27717814a8e9de82f12545263e0fc898ea91f20fc053427d8e361cfcbe5803104fa542aa44c1a328db3f7c88781ff214d4e5e14993cb272e5292a20c6e324bd50060169400859f0a04167543f966e2d1c591981716b950d60c081852065509e8729103220240ec079804f0ab23aba0abc3e302ad17d6be085f4a80b159c352540381fa0212378c6f116ce360c3728d8e84b31cd4af34253ac1e096412980fb0109500601583aaa7ef1fd49b453ef80aa0bc404240a7871e029a9dad39d2faa14ac9da4515830a14529f5c8970dbe49da9f4c39508a54f8613e82b0a0070e44020c471008138be7179002981b1f943f187df18191bc69f086f116b54f8637598caa7bf30743018c0aa7bb180c5da4a05953e281491f53db864a4f663948bc0a7a7337c544ca89199544d689a8809100a452a89ad12f100644d2801d1b506423e9a721ce4320060c8479f53bf900a481a670c53b19c14d5e11d81f2990f321c67293571965321eb528c868ed7188c3b553b584fa1cfa9d5c7c728014da63bd99009e431d7c7905367a6d24d9a9cfc6570a654e7601980350755) (ReplayFast.packedGroup 6 0x43f63018cf6a0cb42c419d8f6297ef4f7c6024b9981d23fea5b4caa7218a42c40bf942685130a245cb860317310a261b38c070c062fda08ac5ab2e4d00461b081470c7e004408a90fd226a0a2440283ad17d62f840778113027623dc46f96ad16d20c8483283cb10124882144c1e90511448ea38852d106143f60eb8288a1e718246764289822a051c31f880524fa0eb41448be0a18f3f9c84fc1ff2161423e8a5909d30de48c2845c2f507a941ae7b190d125de42c2832c8092379412e0a1852d2b91408e02a90229fab03cc07b919e9e1b0c840584dad8c463f426a9c0491fa92ff619093d896f303a40778f38822b04545bbc48d06f12c5e088815286f361fc1bc4a9d82fe60fc09e428989e60a2244ecb7928f62dda08ac0110dae184c08a810925e61fdc61b927086d72f041ba836717f9045636b86130b7a1b640088147075a18fcb2b81f3153a195c30d80e301fe045444e836b1e1a412a1b5cb171aa504561d685dd2e5a419478688051b5a40fc8458fc31eae426484a804b02f207fc01c8323022a15641b59316953b1b5c3098a9d1f1b4b1c9794b17900a03cc6d690a1207e3e347e1820301964d7c132489d913a20146d6947f32e92a760a3965703e61b5c30985bd0d9e1b6400883ad0c7e178c2ee8a9d162e41966a9904b900a432c8c38fff1f0603a48254d53900a416a58bc63f01e62c5c6a9817f027a23cc402891b1b5a09aa6a9c805207e427c7e1909903fe19a46a94b178c7e2c5c786c8051b5a0a2258bcb17048a1c34a168408962f20146d68f8d1f863c3458b4a9d828e07cc36b94570c261b6454e9701285a5de4a7d504b864640f60449388a0473a5c01b827907a922763fb8a9d11392c5e079909f1f86423c0c38b169f67060c0bb90c69f4705e40c3903c9f1b3f0c0448f569e1b07fc10290fc9dcf5ec405a8e589dcb2ddc4508b7894e70dd41b78a728b3f008c2cf4e9b804e02126d6c4e909e6461a54cc17f31fa55821bdc04f1e190de65cf836717f50a260bf813d25724dda00fc12302dd0046402836100220a248bf80f3003e18fc0a3908702fe0eb4452428989de0de40bd82e5051212342488011028e0eb431f8a9920b60dec34f4b1786aa2e2a54cc17b05ca4ddc48e84d1293d0de627782e5051212441d6863f06f2060409e837b91f225e4aca842886f3004414482e53212051c1d6903f20b603cc0c28e9b06f241ac54c904b1b5a423c58b814706f536b60c28dad2d710dee1bd84c6953303cc1728147075a2c5c83580f31c4e389417283ad1532423c1ee9312953357fc54c4e9b828e12341e3906503e23d5c1908b9e86f3051c008837907a536b64ba81fb2c492c9e082861a962f0f649894379828e0eb41bc437b81e607d4123837b1f852a6611e930886f30b9482d80f332964c4a144c011028e0eb431f828922fe421c90880f302fe139c4524289abba0044c848147075a18fc172981f06f20a240bd8a99162e55cc34f83e311e6457c891891b01e607dc1304b17a0d6416c82583e301e604ba54cd81f05ca051c1d6863f0d9e077c54c95730d3e0f8c47b88f322be473c7c688df123603ccab08323015207d404381ce9533607c172906b20b60f8cc5a42898022607c0a383ad0c7e0a240f9965724fa03cc0c28be1114b2a6409e437b86a62c5a144c3790022607c172863b073264241d6863f06f60604ab9813d11f223cc4bc891b0852077c36c86d7051222945938dad0fee131c30981f5256e49f26d6d31d112d2c9e1b088990f3e1eb41a584d191562dda1bdd81f0c760e64aee9909028e41ac81f905b21160134079818509a205ac46d807f0d9e1b5c84f81df0c36073c7ab909d013200e4191856706f63f0a268d06b303e08f4847835109a122969bb8f8286f3051c31d839906f1004659381eb114a00425f5c8091f652c9e1cc81eb0c7522960a38379a77a0f5a008c379114a0de459391cb0c7e051c843869f11e223941d68361237e004490a8beb3212131a5f5c22b046a44e4b8f902280230f9c00894bd242208340ea9138964f13bc31f8379164e1a7c47c897902f60d848df83ad2b192c9e2778b27028e41aca938378964f0de4452c14b07321032008c69f11e224d41f38351297a0afc10680112272074c7d1832301de4e22204c8a51b590de60a38379210e40fc20484ef164d10260a38379207e389c71283992aea10225f0c80921392c9e0c6814720d6389c7128e9b1f860d4c268908f046205c4773816a89a30f745f04379875a18fc2688b2706f23b92593c4ef09a31344c8483ad0c7e568c87991cb1dca0d4474d902301d22fac2578b27044e44e408996d92abe04ea74dc18d01f63a6aad2d6c91805568e1b091bf075a18fc0c0813d11f225e4ac6d58d085156564558d14ab1b22ac36c8d149dcf0e7caff44d186c246fc1d6863f09a23b9427795729dcb3b94773921521e6063411898d92aeb08c45c194a089a30d848df83ad0c7e125cabc91cb06a20de4aba8be086f30dd426883792422079c0ea8fa322725ab408988dd11ea04eaabcc4d52ae70604ad9813ca95b1acc35a86610c7e28f4a56869eaadb163c31f978c836315840d851e38f421ebc2dd51c7879220c27f6c3372ff92a8602680491fd9132e1188aa1110221f426551bfa38e46fc17382d9239546fe8e391bf05ba478a8e3c2db05d2))) (q (ReplayFast.packedGroup 6 0x229283ecdff1f1d40368b59167209e3dccb6094492869323e05d931c95330cdc908432780a2500a04ac6d9012a56a404a83850cae193436b8011028e0eb431f832729aa23e47628ec9241247ecba788310e7a46ac1e093db23d523e6845913902fe04f447b88df1e8223e40f0880323e213ac83e48f9a9aa44d4647880323fd0c9e0ef950d226a44e48458b192a0902561c286570dae00440a39313012a0c9c83b8f4d209e14868398a850b2633b2193c3850022195c98986d9012a3d04c84864d0d9e051c1d6863f201a05fc09e88f711f223cc46f897912360c9c31d83d707320e7417b82ad0a423e5c8f591df09c600848cf8a990d4e521a290c7230c7e05fc09e88f71342472c7c791dd0ac2164c29051cb8c7e05fc09e88f3123637fa193c17f03c2472c7628ec923be00842788855064e62ec8d551cb9bfe44947c78c8f23b940367a083ad0c7e45ac8b391611cda3dcc2b085930302003409e91cb05c223dc1ce914f13422c043918520812b1b3c36c990919b21b5c0088147075a18fc0f881df2a1a18ec1eb8399073a0bdc580900d20ee413c836904320e63ef401087ff09e206143bd8b1519da343c5cf8c91059e0254180859113e540368c395b302fe04f4479891b1bfe403458c9124ab6745848b1802109ca21543bd8429059e0b6c8ab55af80aa0212ad6d2090aca47eaad4c8650041568e7be88031f0550d634f813d286a42ea7ddc021233e1a9c9b7887d28c639d27dbcfbb03f207dc7db4fbba066082c7dd4e439b6a390c10282011f89411e8248c9b208d4436851910d17d24442acac107071156368ef90e517d24712ac2c0e501e2405aabac80321d5557e34f813d0306439aaa8c20b21c9549e17982f907ad547e34f813d0302436aa82d0171006406aa6acf9b10063e5aa62c86700413d067a080ed01ea3e5a7a0cf7301e245aa6b9cd731fde03947b94f399e82531407880eb1e7153167be80e51ff53d0607680f501ce3d02a61d1df09ae47d2a5ec021086621a2a54d0c51006432aa4fcffb10063ffa1bdd20906f64802a44cb4d115e2d92a43c1f514f551ee2b48aa6a7bf431410c919c9e970f8c7a553d9a0ae200c82d5037830a05e481b531d8c620212989c6d9260b21a401051bd80a203e40425187aa0a540480b507da2e2229483e514b82fe63f41305139a2d6200c8b848a582fe2292845d07d100641da782c867061d3b9e0a3908b0c753aae83d8fbd0b9a41d26bfc2631ae703b40738f3c870f419c8369071209e02541c34b9d820e56125b8c58f02b52b566108d81196228346d0496f92de338c5b294891b1925be4578cc51a0a52245a64827860a2892398c83529711a2e3458ce3179234546cc8cb1184236841828d728d1722bc3458b9f060a3312345c873115e33b46878d03144a33da338c8f907c6530a318cad3115e2c2a187c6d9004301ec0108d14812b419c1ab8fbc8023051c1b0801122720bf404a842d10ca0c3c1bc848d0dae07a40eb83452f560f0c154829d277a167c31592f325e21e0ca5497a68b3f51c489198c526250e7e5ce837506de2dc2187d13900220254367842d028e0e7c417862f0c6246f43298379091a513c1ea829d0b3e07cc18781bf1d565032187c62b25e20c3c72c81b50e1663d22cfd139012a10b41cf882f028e0de424683d5277a0c3c773454b915e34346818d05192233145a688352a3d14b64b789f489a304142cf439fa272004404a8865086a10b436b94710a5a46f443e93c1073e1344b83854b0d161a3c382816a8a9713fcc62877b0aa113460089139012a2194a38852d028e1b5c8de887d27820e74987842d05fa4bc4a5497a70f060c3c7808378861f2b4c1b78a8a82b3022ca62409582b220ac4178827227200440a392f3012a06640f581e903ae0f54982830f0f022b5439982a124e2542426299230ce21042187c62d0c5618c4a1087f328724cbc6bf8c3722961c2c6f28e5d01460c3c1bc409582b2004404a87810ca6513c36c84d10f2902560ac801116ee4bcc3f9882f028e0f548a580950e6664ca04ac82b104e0254c634159802244e417e815903324c741cc843e82b3004489c82fd06c2051c39895712af6067498e839f07820e641ce83c30596056432b86b30e7e622c3cf86132c36152c72380b3021a227604c81f28e63004489c82fd0db2051c36b94710a5a1e1cbd687310a4e461c41483c107360e6421f80751e0222743f9951b1e0a07ca98ec0110db2051c8c3513996ee44e2989c7a90b714bc63fb992529a9488682b903b03fe3efa90ad3dd1755472e980949b25021e0a8c3d3010f0e49ec2044f059e0a02540398e96a2730044c8486d906c2051c31d83d707320bdc8c3913906f2521c3c191cb04da131c538919ea39761443cf87ad03d20d2a53dc4c7239529ce5398a8706ce29ea89cc011028e0f5c17b863b0732642436c8379290e1e0c89c921183e6546c8cf5139802244e40a383d705ee0de4a438783230e1aac31d839d07321b6405d8e472f4e467a8e5c89931aa63d281ed20f1f3e0c8c80fd0831f3e407c81e90eea37f13a48d751bd8db2467e9789974a30f00440a383d705ee1e24a438378a2bf345423a8b9ea27321ac89c882f16ee18ea8a5d4211afe396289cc011028e51c4aa88b7707ad40c60bf8fb288530604ba684289f733ee482081ff2061) (q (ReplayFast.packedGroup 6 0x10a2782c4e309da47aa773c3b508513b26a0081ce93c7138c1d9835d18a522960df80368f13013c02690d68d4b01340248fc88cbf24ac14c44cb80aa0bb4042429da9163dba0cfc3350709050e87b902080231b648cf809502860044187887d29664f1c825816b02de091cc4940118db2467c0a18095033e004436c802101f621aca928de5046e226a0cfc6d70c26178c7c640118db2467c36c8021053a00440cf8f41012a051c1d6863f10aa132c83b916b114a2a74275865f03c247aa265c0952966215414e8011033e3d0431f83ad028e1b64806887d1d921a9483c8f4d209e41bc7d190350996159c01c84eb15a232440a689e326d91a96aaf88fb13d21e248b685670d493b2614e80111e8202540a383ad0c7e07841e0865f2246132c329955f23fa23ec4f48a9d0d4b45b47d986a4833f050c04a86d9033e008232fca991d06557c47d89e92062197a741d04f208607dc81a4a99a2d644bc0fb90e48cbf197ca02916d03ee439a4b7cf7303ee3d7232fd4052261132e83c907723e2413a0cfc0510dae07c407c950d033e0a8e21a84330109067e0a3863b07ae067c41782a32a2251c20a1c6d9233e197c0a181d703d2025436c802110fa063402994b310d6412c737816b02de132cc49465f82861b5c32f94570c260424979992504e1197e36c919f053a025436c8011028e0eb431f802110aa197c7de9019202e557c0c188fb13d2501232fcee70286075c14e80950022051c1d6863f0cbe557c4b790428cbf1b64008829d0286075c7738021012a219c0fa900d086652cc31881e90b3e56140f586d70d9e051c47888f711ca237c2a5815b1532197cb728e8314f52a6618b865328d653b47828ec904162a6430190e49e0b56248934ee78286025436c863100424034a448435086609bc0424ec98422082c86f496f841640d2486d0e10b2643922cfcf3d1eba082c7b4454bad5a02a40448fde8287050c36b859f0c26515c04a86d9233e0084b8394b3324a05c20a1c6d9233e1b640108095028e0a742cf8f050cbe20bc4b783d5121a07cc36b86131f1a17743fb99251056050cb83887d002235cc36786d9075a18fca5988670c3601cca4484611dce027c76487332abe152c827906f09d63452773c82f028e0f5477381bf277a396415085b892df167c36b829d0d9e1b64008848303c2184cc92896e9e0b1b5c30986532cc2579498792f0921b595c2cfc095053a1b643188021201a10cc21a859f021a02123c4d55f02fe229447d84eb13d250148f6459f812a051c2cf865f0db20084a59882f03e20f549de863f075a051c008829d012a167c32f890d0db218c40ef92f7004252cc0a1862b201a10d40b7885525e6461c36b86cf25e229ec0fa8788921b07c48f5907722d613ac7dd4789a3fa2fdc4868a9d0f11243682790b922ae3ecc7e382b912191e268f890788b3f1b648cf86d900421b6404a829d0ca61434004900d2bca21f4219843510620e743c4932b0b3d1e260868fb88b3f0254433850d0012194c43e88310db2403421a84330dae18c475380b31d2e149cbae87f324990a7683e82f92b2a484483e82f9012a1b5c0a392e11e0a0e141c4848d291a01cc1ea81f3281a1e2414e94b32656167c9798c7f2a3547c67d191f09e0b025478252e1a42241f417c80950dae1b6441783c107320e741e19471298a0e141c482cb0e2201cc780924db18a16e2908d07d23970be496d4fb98c6254427dbcfb71f713f1e55391cb00923f1a8f8d35d2809472e01d969aa0fb025436c900d90d60082800c0990482073a7ddd01703d2077c8c3916b225e07e48a54f3183fe439203dc07b16c938ae04497249beb06040bf8177217512c6ab49554812b1b64715802110ca1b6471580950dae186c07f80e300e6184c2de958f028e19343a894572cae004431f86a726de3cc47dd81f3003e467c43e99250fee4b1ca4488990bba1184258904f206a07fc7de44b1875a403447888f711ca2a646fa8fef20364054ba7817f09624002806c69f027a05fc85c446188c23dca7ddc6d91c56025436b861b01fe01cc30981470c9a595c0f083c1233e64947dd4e2b8dae025436c864d260a64247154ec98c2623dc46f919f324a1fdc04f81cf0e66021c97087da9c5738ac8cf4bf397e63b62715c61b0c265efcaf292f095335dd40fa84c6812b1b6454c95a90db22a6404a81d703d619343678631233e0084353843326de53b41368a7a953302540f586cf0db2051cc84863b07ae0e6498282f70c6200848cf826d0d4e29ea47cc5610a391486ac69076887f05ec00640958cae19340088147075a18fc04a848d289e1484ab8843f15320d1447c83c31d8a3b244184a998cae0254a2785212ae21b640ce80bb0c6252f4042443f812a1b642468147087e537c010443f812a12340a38a9903e6549c32b85210db2067432686cf087e1a9c246900d0c62467c715887d2e9e006c53d500d891a60341ea924d0c62467c9788a7b2a3615540da9546991f568c9ec949f01124e24a544a99828e025424695270a421b640ce80bb066e0f541cc843f0c6229fa290c657012a513c24683170dae1b640088147075a18fcc84863b2bba0f5c1cc82a326261e0c3c486a727a205bc54c8c8f201a41f483b85211e9941f67a0951f11ee23cc46f891b20fa37fc8ef507da0fa5b048f391dd09ca) (ReplayFast.packedGroup 6 0x41dc01d837aa15f451410190aea29b4ef41e94b6d82f62db273cc23d2e21278e8a68e7913c5072e2638f9127220e6415081ca845708acab54bf3a25e41dc80b8bf3240d01f63d2807c9f23120c2639391073263c22d9cf910b652e1688c919d232e2e14862514d892a31ac6264387a2120e1a8a4c6c70db9450e0f691e2a26757dc622cc45298544c62c080a2972b2e545ea4a1b94364442891d12307a1148e72d852320f13faeb0e81c51fd5448e9bc83d69c9b20b44158e4ca22f3a5c1e85115a1964684107911c8e97046c3a5510997aa0ee41da91a6a20b01d43574acd96a6180c5aa492f9d0a2b348ad911922d624bc7be4b6d87c62db2881cacd0c0e33da87fc6c70dfe55ac0f95071833608b413850559cf6591cc444d538096354a829c04f0096430a403ccc3100e40827e2c191003d382e13c8e0a959b2b3498b47d79f8a03bc3eb5021a0e2080c0fb91329eeb0cf49d3443d833a10f268cc191204105667ba90531a320564aa14d19a21e44548888d19222d414e827905520a234648294f759ef23dec7ba8f731a330b9468c50f98f3e1eb43d398bb069143de17d832689cf5994a7244e189ce1382874c4ad1921439e01682ae869b1e843d8834ca1bf537caa992c1081943666ad86031a71435e3d087b10695408643e97729cf354a42704e5d8f4651a26fac79f319937be8108df4989f41ac86243318662514a471c009330a37bc73d8e7911c63722622c4ed09b6484a621c09d01c12d0e6278c4518852cfe13d82b08b3331546648ba90b323472252c4a5167e127c5a14ce9aea6008c0e74c5986ba629468a4bb19762310c5bf847b18b12e561ae8bd719d22e546138cc69763397468a84771761397623c847d172d2f7672e85f697af0d742358471174d2f568d491d9076e41ba5e9cb4d1a2a34146628d0310721b940d189ca8b9f44bcaa8901687cb2f745eb8bd30b9e2f521a1c34307c9434683b912f202e553c87250698f46613a624d0691f7d31166298c4518921cc462546ed97ee0dbc37650cf907a1cacb398a00a113130c2314b25898a102a58fcb1f08e62c92609c64d0cae07a4418850b01463b322bac34718d615d4609835d241e486cabc91eaa10705fc98b5079806e396428549e393c645aa823c17f030a420a7c6cf8d20ee4804823912ea06313b49cf5019afae482a804d4732572025a635cc6b201242241db91b4985330a482b4fc5a21e413c8b0914f04ea455a63ed6e120624062021d04f00864582635d009076a0ecc8314c67a0ee477c1db91aa98bb1ef43e098c0985345e41db915098333f1482b4c1398ba31f463585cf18cd303e6078c131852173c60c5047809e3abe0bf8eaea0670614bb85009a362420c1dc920e9f47013c026804920113d4e3e797ca9ea300ec01f80391ea13b46bd095531f453a167688e849aa7013c6a94625a0f2373c48d891f26a623cc3129033208e3d4c9779062a0bf156c2b090fe953b417c54e82e505be433a82fd02104c2246c479869f153a40ce17282df20bd37d66fa903302f6414285ad0b503f607dc86f50b5a25208048534b8da7ba2e324f1d1eb2356278c8ef4f4984d6050c1314f418d3e577c8684ed181e63d0221fced120a640cc7a390510ac210fa768cdf5026e23dc46f8ed10ac218240588f789da32a9cace804d216d3a167a080f701de3df26e7c03b007a00e47a44cf9805e6002144c36f051133ce22d8830980f301c5cb4cef850210041d54cc3998607dc0fe9108998742d4101914c998344648ce820f2189201e4038822991b65fccae8bc0991700241a28dcf1d663b449ed8e8497eb5fb487a46ed97ea180c6468cf919f631143768cc297eb2fd46798c8b1982310c3768ceea15b19f43ae4aa98ab62aa2848c3dd242643e41f191d087bb424487783dd21b142461ef83e7239104be1ef812e9c875acc3839566842f390c10b5085a7be3fea3f4c03b007e424a18fc7e922d6454418f9182a1035d4441896712d8541fe81c8550a0f305e40c290ee9c9b04b472650398e3e4e8a312c0970d3e42c20d7c0f5009605e40d78624a06f2c8c1ba8b4c9d4b13b47524823a0f207dc0fe91048a2b012c81b869f1046145484b855921252a76a7f902104c6246c48f88f319362a74025869f035e424254ed02104c6246c4798a9d2071419e839906d20ce41f616d81aea0f75884b1892c09b7b458485c91571b7a413a352c04b0d493f967f281ff21593f168ad9179223209d48a84f05840e3f12273cf05241e139c8ef44e1a2d645e42709182a0f3452410190b09edf00fc07a8f6e8f13012c3c44db5a20607dc8a1483381e6461a10bc8331b6a3f7410b90a297130d745c48c5297332e648c35071a14e07f4874504b83ee0804101913c9d4b03cc7524a9d812e2a7485483b72149411685390db206a433413a90d2904741148428823210140de81b904320f641d483b80f5104540de34f811111e25b8447e80f5147a48043379206a06313b426d907ea04305fc81b5019a0e2135c8364fdf82265b827e4c19d2eb12e6607b8b989f8f02ec04247e9a18a415c8c191510fd2456a08bc203022d2e2e04481ff256e2e2c48d83672cc53e367c695ac9f773eec8ff855924093eee2b2855f23f13ee6071861b1e813ece9f082b11f471c844184f8d8ac215a48ff4f6f8ac24db2214c2e1076e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2400681e703d61c2c30992550da62ce406f8b428bd317a489a4b43a6f62c845a14b459f2e41dc91b912e968721f4ba38a7194e22d0ca444b3983ce2b3400681eb0c264dec59092551a32037c2cb496f8f1225bc892912b223e13c41708f6e92df1e2474281f712de417c86990db121a0b6c59c43c1906221a41e093c4965f0dbc1ad4b218e3a1c6c3c18b4a958f5bec0c8975281a313ec06890c695872cbc5a78b2120062d12538ca992911165e404841a8683405c402902e81a3286c06841e7801a4dec92a83890682003492a937b324a184c37f887d03ce390c126824901ba2264017802d00561e7c3d3863d0dba442c24884932faa20c4538940108265e7c1ec9139226a165c1bc94d523ea439426f92c48b2f2fdc544988921b20a246f5921483cf0d04006937b324a1bfc0fa846910fa2a7412584c509861b740f884911112124c9e288650d5e58f456183790c263a140f3916b20ee44bc7cb8ec31d8e477c87284f101263cdc8d596212389079e6f786131d0a125c5fb8a893112079c3f28879060e28fc4c189b712a60d6c5c3859709e23e3c8ee8f27224906c616d81b0958714cc9da93c08b2f013464890f305724c5c563859715852e1e85c8e69221e45841f187ff145216fc40a4a9d849e18960c886ae86835e1c006c341070a0032214cdef1d0a18944048e45153a412489b842922412a760fb94268c4b098454e86249687203450d8809218d286e0fc81f710123f5a406c80909f5179e50d910c883751b4068c0d103f207dc7e540d19fde082c85c400d812a03442f3989931ae0d0431f887d101a178c2f6950d15ba3a1432686d9092a2e1c22a946310624a04a4d96770e4200245a582d30f062194b3482d51bde16442b08c91001a106c6e48eaf1b852b7607d956a901b025406885e73132635c1a0887d101a193436c846188c220c2554c0fd14fd297e8a28f7c92ab579c434480d905a20ac273861b164e5efc039886929ee39d2376cc0d17ee2a24c69898312a62024a7744fba18a3fec105911888c3115424a434181a221f424385e731321fdcc6b8341067a563c326865709f6139ccc5805101fa3a4a1a0c5e7012a07c423085e3087e0d022f4c1f7220d10fe3d087b1169659c41a4434181a2121c2f3989931ae131c23085e90cae19342f6850b03e207ac2f18e8500a2124c18b86ab0c7e21f468c883106825d7c2008ecd1bde021c069802305aa10fc60c9489153213cc312826a8a97188c406443f901252247419045087e4e247b4443f8f1237bc089843f2b3a07dc82f44618bce025423084e714be186a230c0d1090e179cc4c98d7098e0f640f886570c9a07ac3fb8493062e1aac31f885510fa3464418975f080221a4230854b1bde3a1408690d1203e3914318948909de02147db842705ee56c47a044619bde5404a4484611f6d179e06886cf0e15164600a8e3f15ba3aa473d8e5f1e6e3b7a2a5c61b0bb217740408331289a16e227dc32f066a1edca2685830b0e179c26388312ebe1004766886900ee16e2230c80908c251b42a594492a85056610b948881a30254068815909861b6424a43e598ce14821d2c36706de2df45c89317180e144c86741e797ee2a24c4487e5051228fc9c992de82b3034404a99250dfe07d4355887d11321e7c3d386d9074a056402882372ace092406e808514fe00b416a864d0cae20c4be58fb30c263a1499785550c7e11a424a8b8712aa1e240f3875f10ca37bc1f29133168613ec61443e59bde2fdcc4490d9051258346de93dd171a0f9488141e78c263a1489c913503ce0de47c641e78c262fdc554828903cd056606888990db21e9c04a86ab10fa07ac12781592b950f969ca8bac874b22643cf932f012a0e9404086d9092a4f14188975d0cae5f2a1d2c6d902b32e1c24a40d18dfe64940fa846930e6124c0688159092e08e4126824b098a22540f88317012a184c355863f10fa1a5479c864d0cae40e47a8854f1aa60e943af886527de37bc3ae8c0d004e01dc16a82f70efe39d41c683e518320bec79c901f1bde13c427dcb4304c2189463343e597ee2a2418384fa804f0214ba98783004e0eac94043a59aa6184c79c831710fa21a464793c52c621d5c2098e4b142601dc16a8d45226a39d41c683a51f1a2f3c2c88c0f07ca587c5d784f3201116461b7835320123efa1d2c61315521bb40f3ceaf21150566c9286ab11321e7c3d6815900a2559c2c8415991321e9c3d6879f0d5621f40ac9495049e021453f95c902de10bc43482f703e20d220acc4930d56079c318859081a361cc04a99250c261bfc355846910fa0204039826f0176193432b80d1049a092c2628895021a39d4a00843720720cf4197998b305d0346071807301020c5c30981f50c7e21f444c932f0f3e1eb43d587a70aaa142c4188ec5049203f406883491d9a382cba883a5021e37bc0ac9133212232420acc52702b231f46764ec5a92a093c05195c91d9a05ba5a5d655169620147624591810a29fc746834905ee21a2293c60307ed0e9621b8411074a5cdcadc8ecd0a4e41e227dcbf71512622486c98d310f21eec4c190cf1a2615842c884fb2831465e26f84f123b544e693e9138a29b50748a651838c9a195c8f18830878f0f1ca17516d814217da51aca3518a5451660c85a386424542199c7d10e76525c19985a286f7) (q (ReplayFast.packedGroup 6 0x1314126824b112a1ab492a937b07125e1c74281f5220a21f40f98469092a0eb4434800b00fa04d494a92870b761ee41bc83e50a0b14142788a852c4e4492282cd1519ee341425e8cfc87cb42e48b0915717d2413a09ad14d0eb901f63bd942b259a507473a400b8d5a21a41d681f308d237bc36d925526f60e247428b210b1e21f42aa82d10f064a646a9807d329e1cfc2be98bb0c7a043c1bc8521001635fc48d891f11e604d4833407d90fa168439a87b707a60bfc1c6830b06f222bc1f28d631b0236846c687ff00f910ae36d937b24aa0e24590978710fa4cbc44c8c0d2b7649b40f986af08d206440ce824f0816030406e802f005618f4418838d061622bc6b18d811b4233846c6430b9a1e34546828c9119fa213c0a7c8370f1501f62bb95fa808b00343f487070dfe4dec92a83892f0e07d4c398b79112a092c12684c500fa07cc022848d278501f63ec926d03de39742dd4045892e1b6c3ec831724aa4dec1c491050b1e07cc6f78469091a053c03e994f069215f49de854f0a0a2e643c1829f1cb6043c02288af19c62b541fb40458f123d446f78e85198a01141858c4910023914497918d2f32394c2698d14861744bc8e2916b23be3cdc8724045981a2024626800b2206343c6488bfb082e0112005cfef1ee6002c8b4414f9bde10ac24b8cd90fb20c5c9bd925507122c84882858f10fa1684a1587b706620bfc18598d12c362e643af87832c2e00dc087814f115e31d46588da1184235d4a41948e829f37bc7428cc5180e30641f282611232246c47e9353189e02c40a78f8b07c63e7a603c7ff1763313460f8d14973344d45d7814122712de6c3987d92f0e49549bd910510fa4cbc44c87ad2b7637d424686af1d1a0644205824f01ba00bc01594010a5e18f49404b359012443a1d9d10920da0ecc82e43f387e62f0a599c82d105639d2547ca8f1bd92cc60798b78958f1fdc97e838490671f641a547e98dae00323d2d8a5235d173e24a859f8fb20c2c1a4458d90662e62011c17b084e25c447e96bd029e0464824400d8046003435644fb89f616340fc909e8b1b3f9c0fb8fd686870b6c8e7400d80464dec92a8389001902fe87e8cec816b3ffc88e820b2195003601192550c3602fcab5937b001a0d0c92e86d329761c2c2c6875f10ca1abc0cb81f322460294a8682b3016a2c8c1bc8b4d16ba309c5998b311bbe2cd22c6c88b0f4a1b4cc6b94bb26f6495430d8b212ad621f4434819d1c8e318ca8681f31e5250249b784c68687008c50d800d004602fc36e86fd24aa186cab5937b21fe5484136cac717c108e69a586ae817f008c50d80230dfe6494309937b24aa0e24bc38b2103ea003436f887d0d2a07cc36e8e4324ba222ca5d879f0f4a02fcc429089005e00b4015863d0a9e4cac41885b9280244e489a83ad10660d0c11c880509e6301c1b5839f282e09b21a1c8090473589c8454023861e1964006823903e6595c35586cf0db2008c38586312912303cb5980b589ce346406840238cb2003411c81f32cae1aac36786570c9a025436c863f10fa07d4c928e3f1c86008c24b88950496131426190390a9e02cc05a880506f202ec1a1857589e6079a1a1c3170fd2354c81c826d10ca37bc2c88831280216341a193ef183231ac419914b189109b689a9139213a3f5480440b5a30e45ac89791eb20ee13ac80440b3b11220243ff8bf71512134c68a846b1c5a358a011c63103e638fcc92887d0d2a4cbc110824f113215543cf87ad0f561e9c28588312b963b341ec83a307f202d405980232f963ecc16a8575311220245ca42398cb219343a881e90d5621543678657012a003436c863f10fa08e4ab5870b31ae2b7499694890102038c2738d1910623aa4432826d0b9e31f481e84e905ca3b9c7df903b04164122136c8090b3e09b42c98c1317620c5c1a295910e46554a609d00f224e082c86e426da02644ac10590e08473003436c863103d21aac32b86df10fa649413782370472401461b826d14fe4cbc110879f0f5a1eac3d396191bea304c3454ea990d25d7c9e24e6989d6397e27291609c7f040c96d807714fd37ae53f8d4580ee0e22677c79f085e0bd4b7495650d15323e44a87b698fb43d4812820b227525be404896e92af3464a7b8956979f2f3c9404c0f820629fa2f4d139226a07dc2f48beb901255d22f4d139153220142f44be181a252225e7d6310e7a0f0c17a942e975f53544028bea969f2014883400d801a1ab436c8b4e857721f4997927b0eba115415d8cee975b0b94ace4b87a11620145f04b4f804200360f7800c96730cc4a17496f92de05e40c290da9437065c357481585ca4c5a406cd0d189a2e7c2cbd8171989160e7fb8fe503f207dc7e940d18836165c06841e7a27245ac43284ef22f103464068a1b218d0036006937b24aa0e2400692550c36079c59c98990b7a4dec59086dd221607ac444849303e22b1c7428b4f0b0603441ec8b4306f2140680b9077225e43940bf881481a36264c6f937b24aa186c59098d7092e1fdc43e93c50ebe1404068943e969f1fdc43e8a688b0700340f38b393132635c92a861b26f62c8436e910b03d62224c6f8ac70b2e124c24b87f7220a21f49f88b4f0ebe50fc280d3690a0217dc3db978d27c60a0cbe545018b06140413e4b4f9cce21a25a1c37922d52ce6006925526f6) (ReplayFast.packedGroup 6 0x73c92a86190fee226437e99250c3615ec3579105001621f40ea84c72c96469404f41d5913221f422e8f11234a1eda0e7c00b0d8e1b6418f81cf001600340ea826d112a0ab443e82cd0dae186c3ed97bf013d0b3600581d5063e09b443e857e839f002c363800d055a0754005831f04da5c0c3bf97d110fa1c6caab877b112a2194355863f10aa5cb42bf809f039e33a404a8733005a042424a87a5059a0de4662840b06ba2f5c629431f863e00320eac2ad001a075428286d710d264fc43e861b010202549e2864d0cae0fd475492811da20de46454387ada6165a0eac42b001a21a4355800b10fa1c1c12286130c3255fc997889900e65d9c3d3955703aa56e40da852283ab1e9c0ea42ad855a00341c3841982160bec1c4438780161b1c005800d055a0c7c43e870b31ae1fdc2ee85d90a0a0d1486b82f7070e130446293bd0b710e1eaab809f039e02543e990e6863f1c1c36b8612855b21a400682ad02166462156c00b055a078486b42ad80160034434972d055a09b443e8505068a4afc32688692e9e3aa2159c3071fa10ab64348707048a184cabb957f113214a43ec8df50f5a0d2470583cb2e6e10449e2400d8016077c00641d58c9a20c2050c6cb2f99003600586c70019009e3d6879f069243e4ba8400d8142002c43e81d50d5e58f4aab978726f6009c43288552e5a068438598d70fee125c159813503c21b6c0068387013e40040e787b90fb2318c01692332246106415687a5063e0de46628441172a28d218fcb6f174e2e442698b7c801b1fdc432887d08ba4bf4a2a84590b6600343c142b3804e635c24b870b0142002c43e81d50d5e58f4aab978724aa4dec432875f2e5a078436e9705111652ecab7963b0f72448c3a082b308b233e480081cf0c7a318c016883108320eac1ec84610bee138418f8de31c5e2b0c0ff90168bef203440491af076611b461e446188c231ac5c04461901a46bc40483b31701116643e955708b61304418843faf6618f2094c12908b1075636b887d001602840ea84610afe025444a8497004e21943af86c7070e17dc77790012aae591421f880c8bef21f400580a1004e07542bf86c70c9a1c2c36c809503421b7c2738831071a17dc24b88af18ea338c6c68d8108d61daa2fbcd15198a33b4626847317a50e1e38d877b2aae40041c345a589e2477a2cbcc4d0b2e34322bfc45b0c9a20c4b2d8f1088c3075c0054459812a3b22220cb951712102e83791d917aa43748e091a905c2577c0c08670870f1c2c67c809f0aa6318a0eac42b004f0284005887d048a22643d387ad0f3e08b412188652e5a4cbc01395bb0cae28ac882937b24aa20c43c1840b05a20e242928735069206d436d81e11d2e0de41c381d4804f002c122932f0dfe0284013937b2e0a1e0a013c0a1001621f412288990f4e555c99788652e5a193432b8831036e009c17d936b070a102ca26944f2ea1009e00580a1048a22643cf887d0c9a06dc35587ad0e0e4cbc121822d10ca5cb436f810d27de103c04a86d903c2009c1a5877f0d150d065448bf7093643a217fc4b912d907563d28c4c814302840ef800a81430bfc0ea800b2e5a21f422c826d112a1104882937b24aa1b1c38580a10db63c4497e8ac7282a44e4230834129120de47984461a27252244049505100607fc875444180160bfc22c826d10fa460c416882f0d8e110222cc57f24aa116487f84590afe49549bd8461112a0bfc005870b0dba222c43487a3033a391ca0a85f688b3002c3638461001611642bf925526f6225417f887d0e16028643480a1033a391c2fb8eef20022d2caab457f80161b1c23082ff00161c2c326844109ce3bbc5a5444190fa555c418845b088114160f0800a888321a444a870b2002028467c85f70882154c1fd951a88c30bfc215c26d00150bfe00581df05fe002c12288992b76195c11c42ff8016077c005824511321e7c37f82ff0dba0c560f0888a85ff002c12181d5048a22643d38707265e1b7c43e86ab10d2193432b8bcf10625cdc0db81e10db21c441c2810d19de4c720eac00b05fe0c54005822d03aa066c9238b4b112a21f404a886920e22b740408ea9278a18bc36594db07f611048b6870a862b495483842ff801608b4136c6c731ad010e0218809185100363e8982704f9002e006800b0b5e09b2153cf732a463fba136c7e90d5a49540058619324a6264c6b86af032e5e1c0f9887d220a178cb958b33001a15ec3fb85ad0f6e115c17f86db033a4dec36f838903e6125cc4c992525e2522420d831504da12347c8936f07321dec153840c84db11a4136431586de22bc610426d88363314400826d034648d44c29263118e529c680426d9896307c684416d80860f9209ac57f28bd011659e8b1d08ea2cb2005c00b0fd24954ab5937b001a0e24022979f12ae17a405bc6db291101163f4925526f60e24005956b001a1b6c0228e4304d9011600686d1001a1fa435686db26f649541c48b21001655ac43e870b31ae1fdc02280d914d200bc01587d90fa218f40b68a1b03e63e4423040458af649549bd83892ad617dc9528be0801700343f4800b1c865e1c37f8a9d112a130c05e80b724aa4dec1c48b2110fa01142d2407d8a420f943ff8504808b0c5401a80310506542a005c7e9256a1fa450d86ff001a1fa438386db0dbe011421584c319b2))) (q (ReplayFast.packedGroup 6 0x10da2fcd279233d17de1288705233d179ea1d978d0d250956127867f04a9176635380208b671e5445396368b4b35044508d428b2f1decc1385508aff42347818f071f56484c04991b68aab1ebc3d385f88a531e545fc88b119f90a9e7f7916f22d21734153452789da0b94819452381e23c5a290cc791621145696893bf246114165b288a116cd140645898ea89f715a43ba44e19eaa056c7e044a98952127c5f64275a23645f482c915304ea4572230c5e7208111668278113221d10de12a825108061322215c0e701da3cfa1f2d3bd2bb60b4a152c2a52b550f5e01d897c8767366c5e58cb31b46468c63b431581fe5052168d7cf0f0108e623a8046801b0144554400b8016196450d400b801a0644005887d1136225cae987a72b91003600592c7001a0f5c0ef82d10472002ca1c92ad2b160f9418a92d307650f9600683d723aa38fa1ebc00d00164b1cac5800b258e0034ab382d1062a077c06843158016003444b879f047207c4445948885a308e400681012ad50a268df842a8473002c00692c72ace08e40ef8250847307a4006422ba3423ffc2e691988397330c88a40279e9e429a006c00d004e1ab2094d1ff101248a2013c6d9004d01f689a8e8522723f7c5c340278042003611c800b112e1eaca1c92c70aaa04a400683d1105e21a41eb82f70f061cd42858027062a0aa4a6f93bd28aa226c3d3822b075a131c1c281f52f0e07cc0da8613222e29cc290842b158a180c564400d801604a424683850906226c44b87a70456003436d92c7004e5e1c2c78469075a50e42aa937b24aa186435781e10da205d40ce81cb03ea648c9c082d1010e0a241c28e8528720f941bc843704c6246c03e93530b8202ac7ca43e5870a0de41f2443786f233446058d5d008e327218fcb8f16e6011c5e1422b90fa0644115400d801a08e64328238801b04a443480272f0e12340058491090611a444b879f1136125c963943926f649540e5878332460b440f0992303ea184c62e8385075a50e41289381018200bcc028287001a0a261bc8520801b30345448bf7001a1bb414494ef072a253c5c6894706510ab62e094fc84575724ae941298456002c44b87ad0f3e0ab41a581290db64b1c01383152f0e1abc0ce87a5063e0964434431f989a0de418f42ad80164b1c44b802702520c54156925511364b1c21b887d01be0374c91802f0056500429792810da218f221bc4c324aa037a18ac7ab0f3e10dc2dd42ad80164b1c01384370016226c01382ad2f0e0c540f080d088832cc46b94437a4aa186218ac00b1136009c15681e106290ab643e81912ba600cc093812505590c560058129004e5e1c12880b684db50ec81c852a825304a4115c02723aa1aba094c00b0252225c3cf83150016226c0948e7904564b1c0138239086e4ffc432887d112e1e7c3d687a703c20d2ca44826d26f6184c36e81c30d9220c4a1780bf13c510de0dc86dc885739a48d74239804e08e2115c00b0252226c0139255045504a6013910524aa04a48ea8a7e8253002c9638613004e49549bd84412872155444d8129033a219421b91391466131440380df085504a6220800b258e184c013925526f650e42aa889b10d21e0c3578175032204a406f80d108572b3474281f314e2124c9f88b4306f20f6490392010a02173480b4129a58e184c0f98469112e1e9c3cf889b092e50e443e81f53246130c9c0940105a200bc016802b010e20c4bea863d062e124c35b842b170a04a42798e451002331472983071761110601397868767256c27d880319850b3e0d88b3483ab202482741b19012455c8b08f730362459a0a1c10d2eba038401697ca825316945a240b3951262245fb8809147e02569c994ee804f1b5c04a82cf0016225c013889b1cf202cc36c92c727fe1e9c43e86132872125c0f0864d0cae1b3c418845b02520fd4434875f291243c40a1908524422fd40ea83b51899050e8788613151262245fb87ff09a634541d984e502863dda167c1d7004d09064578cec8167002c44b87a710fa009caab889b1cf24b1c3d6879f2872155424b99230986090436c864d0cae078441897510e220e140594027812a21f400588970f4e193441887ab0d9a195c963863f287215540138d190db211640f9889b08aa225c3cf92c72872125453d83f5080221a422086131d0a52241678823046a415c8c68e4516d1116600588970f4e009c3d6879f2872226c43e81eb0c9a20c432b86ab2ad64cb4040834b1d5250bc39f878288830cd439f936a859f2b344048235a0425fe2013c6571ea221f400588970f4e193441892c70c261aac31f94390aaa226c0fa99230986572ca0086d9046a07cc128938108d2125404080e32e9603f401382cf1bde043c215844108b2391427991cd04c2246c479851488b344bc7ef907688831e246f7918d22f236f45d690568857226c24b92c728722a24c4487ff17ee149c2698d40846b1b6443e86ab0016225c3d399232b96226c26186570f5a1e7ca1c92c70aaa125c137823503d637ac059c61306960de40598c848817495406c43b39a5634cc69b89c31a8d0d761ae8c40801b2a241838bf68017002c0ed800c863f0ecc5ea42cd969e4392006c00d061e1ab2156d2810a5d09b68d781d509d2397a0eac4f1039f13ac80e409f80124db47b785591e3900360069657001a) (q (ReplayFast.packedGroup 6 0x9c340867f0cf604a404d80b58c36184c04080ff0c5e21a4aa483c0813704a4b2b80270cfe07bc2c785ad0b4e026c0fa80b504521e043b5886884bb05fc0c2906c84531a047dd81f50e725d5c07f85e5299208a47698a6884531aa478a82d52eae16f42f280ff0cfe1a0411481f50cc2097414180ed1ba229a212ec25d2da50a0e0278f5124d22334222935301563e4a114c1f51d82480c1038229202902d60fa8f510d0219fc354885508d2198407984f3100a200405a82cd050613dc2ac84f90a7a151c1b982d905be52bc46e88e11326267c51385410a32146c41d872d140226945058a551486221c45945478ab2013c27980f3262a247c9bb453d9f6a081c7a144f7a456081c8154283aeae3c542f285bd05aa111414142cd82fe0614713876b210d0a0e07f81f51e3629a205ac1f51e4a48bc10382292059026e2c781292cae009c340867f03de02d40a0809b1f3603b414190192a46406a04dc1ef004e19fc34081292cae163c05a81410b4e3eec2d6859d0cc2026c22082cd02fe3d348398eab1f7a545ca9542cd809e3d4427b8f931f323cf427c85cd0a7a0b344fd826911521bd227bc2631232246c4d39353133a056c27b901281371a047dd8f510cfe1aa433097571e2a16f416a87650a8e05fc70b809a8ecb3e4c7cc9517123a27e437a88a904c9151e027991682833e5483a817f0282078489640b58b4e163cb2b86810cfe1aa433080f3100a1d9414180b500da05fc7ab90951f86428427c85cd2b8e5dd205ac80509e603cc7a880b51f6a3ebc7a185590b9a14f49c240b5809e201427985470ede156405a8fc30b9a428205ad561016a1da448d476fa45617348154547900a03cc2a38dd9088a26a43b4c37332c5151e84a88b120550a0e2d3859d0b5a163cb2b867f0d525d5c78a85bd05aa1da40bf8e270137176cc8a809b2b920a0c2a347699ea211143b48fae888b013c2224769828207848a04765a1323ec40bf814103c2451a114c2292ead02d607980b48a2b246cab044f789f255f42a0412982520dee0f085e8825307bc013867f0d021a9c33081f10a2a2e1c0bf8695175e3a141318919123e269c3b2858f0ede0dec90492050b260d3c572812886f7200c1bd920100de1da42a084f709f214ac8fd476f970e05fc742826312364d4c48c8909123e20143fe8809245a07840278f2f0f7e3a145d78b8702fe00ec89a908f00fa022c089833b035620fc1b983190c423cec98a89d50ab219223b2c14103c244d205ac0b5262d0b362b2891b123a2674468876f0a35072e0bc826312322c7447e8a3d1e9902d61ba9258804f07840f78661004e44e41668765016a201420d975b046902d60e5975b01691d9689c96570eca3dcc887904f147a23fc481935311d626b456180e308823ee430c85a70b7a17848b38dd922d12b0ebbd858f0c36184c07f85bd2e363fba3b2c765100a44723b2ca3501de1d9251ac8051f051d964028f8320b628f447f890326a623acbbd96ad0b1e0d9c30d8dcd01fe3ffa166d0cb100a42e2013c2cd0eca07d4561802703ee080c0ff8e4f2eae03fcbad85e50c36398c2d68a68804f2b0c01381f9100a28d2561c41b2eb6408251ac1cb2eb63f6a3b2c2cd2cae19843b280e301da03cc22086190c362b0c7b485bd0bc2169c08c8f9506fe3e4a3b2c1ef059a595c3308765146a163c5884a35946a2bec0bc8b2184c62c7648c891b11fa4d4ca9d81509623186c30980ff0e060942166c2cd03e23a12166c2cd0cc25aec89a47658cc21d9451a4afb804e2bec0a04a35958628d4b5d8f68946b28d44028f6c946b05e408c8a3511fa24649a14ac39eba20147b347658cc22c440bc8ac30eca410c9ac8a3c958705e43308b1709e62e2c58e8ac31c9d2c7658b81791716393c07f861b0db6141258bc179023228d447f88fd26a62464b57837504c12c46353802715f605042c7861b0c2603fc2de85850dba124c81b903511623f2a57dc17f206a201481f42cd97d60b32578cf7d15bb28f49a4977a95ab246448d88fd26a62b2455f90b1147a4122564cf6b1ec62b1e08c8a348b13439465b9076838307042c44ac586de011a561d7072ead168e7be85a322d5208e11a8809104517a689c91350bd207f433f851495535d5cac591310c252a7643e819115135724aeb816a950b039c57d495d81ea3292458c17f11610b26164895c94e73f3c8c243e5a8ba0f92538c0ef1e19263e0d0898e8d371ba434d40cf81d6033a528c187244d28d60bc8b2a94570124578442385c2108a50dc2d72a61244637489108aab120c6fc44e789ce15524f1c177162d270e4328fc892fb0b5cb87458b8afa162a4b6c18d3271250e6e58942854b1dfc15246358f8a60da0bec4830c69000e0be800292af00c476549478fe2371a255c46b095524be43b95f2916303b478448a789422942406c7d91d79201e3da8ea08fff35943018d428fd30c8496447a59b1e22846c6422981fe08a23d1c91d1bfd1e2e70f8cb280f3404403c8fcb04023fba3c0ce6d1bee081c767476b8d5264541fc98d88ebb22a45b347418df2467a1d9c8a907651c1e73a8455042d1b3633f86cc8ddb5344c6c46cd912e467a114c5e514d1077611481dd0966129c66446c9ae0e467a355c559009e4c5a345cc211142308a338cd1719ee1b9c682462f8f521ecc2fe443788aa) (ReplayFast.packedGroup 6 0x50e42ab40b780f6008c12398930db6467a05ad8bb2ea102b6140932a80470784011407d998a2fec68780471921008e03d81f5004e2194353866103de07c46f780ad162201f405a802322d642e47b9904f0b2632dc8b3950f0085008e0fa886510aa20242ba80b9218a415c8bc8cb705ca010cca58022816b19844328def00fa3a1435382631232246c47e88f3016a0334853903521b602dcb7e950f2199033651e81510232410a05bc90d1eb902d674288651bde098c48d88f326a6246447e866100fa1efc353885508d220242ba8ac9016e40ec85890ef20d64194c2085272a1e0c5c1d6962107ba02d205bca3d162e412205ac80904c62484513891b11e64d4c48c8909207642c48778e4120ca38f48808113201261040458527075e0c6432381ab0352114c99188b2815b21940f78def03e207d435488550cc2163c36d807d0b4e17dc6f7807d2eae03fc78a85e10b7a4fbc16a82f7015a11840b680b506ee1f5a05acf511bde02d42ff8a3d196e23fc2fd829c816b430c22290c0815b02b407680f302aa3da47c98f951eba044c1bf40ad9ea2098c48d9353016a02b4870844521c502d648c88fd147a2c740aa40ad815a3d7c2228f60815b2afc53890a480fb3a1403e826312364d4c56a88090396429c55f8f5c80fb3a1403e90c522322bc482b407d9012075485c910f15ba3dca03dc1e1015a01ec33f867b00fa1aa435380b50dba442c43d8493151203340ee837923ee44a40fe9164816b014c43f982903826362056c07d0d4e02b430d861301fe5c1c2c2910b019a133410b40ad83de01f401388650d521a9c05a80ad01a202dc02886770cfa02140a1887b11121b4c2458493255e0f1c069870f045204a439f40d38be2034ca9f4143815a02dc03e86a70e821b72094c1570a5502b605a81f11d0a009c43281ef1bde01f435486a70cc202b443d88890926124459180cd2e0e2b3409492af078e168c1318919123623f49a98ac90286319c2c44143989e0c8451e906282535c1ca1c85e70f065f2c0a18e9a819b1d745a640b583e207bc03e802710ca1aa435388550ebe020416a877d0efe0bdc1788533016a0344066848b0926124406f80b70cfa1e240f385bd2e0e133420783b30251079e6e78def059e08aa094c40f1b9e3a146f790b5101210a409481e72122145c64940cd8dba161406f40b583de1a9c33080cd015a122c2498491287e137c5a640ad8dba0a34282409b934e150203ec6db015a026c35482831e2a01f401387830da21b6c0f080b52912085c11a86770cfa1c3c93d87f30b720a6e14084012f4d0a0e04d86db0d9255fa11ac98f12b64dfc1018f0482af00bc07040cd90aa010c05c90b908b245840ab9156817321544048575218a45e4283915a813701f401386a903e21b6c36880cd0f0608d4029867f0d0201ec042810d2932026c33d86a90dda636441892e9092a554c05c80e0846b01f401380cd0db607840f78865291202dc33b867d233e08a63c1932f0fe60aec2468f90819b1b6c05686db03c22f8401382f105ee020436d81e103e207bc2c78865019a08a4021822b1012075485c8f73221e148c009422b94be2a62114c0270db6020406681ef05ee3cd417882d500fa163c43286a90d4e078405b867d03de37bc0f88e8527ea14bc06f85bd12de079e6da8445025344fc0fb9100819b1414b8380de816f208c094407d8db601f4056c07b233d026e3d987a90be61bcc79688091d9d01f636886db03c207c40f787d1004e1dfc35480ad0b3a169c78a873f1ea2110405b841b042e160c05a861900e601f404d895a80fb19dc387889510fa01f493c409b89e63edc10b88651bde1c8c2c788550cc2263c87882e5019a19e48cf887d0e0e026c263831707b2109c4b8897311fa4d4c4f180b11eb103366a990af0ab213e497340b5ae0e18442908084815b07840f880270efe1aa4056810d01a229bc04240ad83e23a140f7802710ca37bc36886db03c2163c353866100a2522405680cd154a04a436f86770cfa1c3c93c858b20a602d454c8e8308b242e48878f7322c245a4bbd855b11ba23d448088d10026105c0a940b59d0a1dec391858f10ca20247be81e7223245e4bbd80b505ca237402191510b4624b414d4129846a202466040cd815a009c3e886db29121b440f0877b0d4e208c33b867d0e1e49e42c5887d019a42d4a2288950f6e160407040cd8da21b7c02886db03e213cc05a80e101720de205ac38d0fa211a4aae85bb0b023b3418540ad8db61b2204dc6793176165a03ed8bb167101ee33f809a804f01ec05686132e0e01f401386d9081102b636b807c81372a7444d407d80f6009ca25861b2e1a5c1c36d840880f7026c32c807b03d607c40fa863f03c201f203dc09b004e07840f586d900f5026e013809b03e207bc0fa81e103d61e541de807c813707ac013809a80f717a403d409b86f62f1a013c1eb0d521984013867b0cfe1a0404d9139016a07bc89c96570b1e16b42ce85a70e724a5c09480ad1ee645c48b7916922ce3fbc2e6951711ba056a056ca35100a46648ca8fff045637644d4899326a623a40568367019904a689c97571e2a17942de81291cda45c48b491670bb613e46ec89a9133a61748a798bb06622cfa094c2d5154a28d4077880520b646648ca8dd9088a26a40c0935322fe29c417a91548137)))) (q (q (ReplayFast.packedGroup 6 0x3c8a0d8ccff1a36145c67841ab8f5e071c97640cd9b2a145c69e409d8d8e508a020c0cd0082122c01186a7318635c46d3930308d25c1c243809c833f106c27784f32751033602086a70046337c6888d71019a5c1c6af819f0da636220cfc621033e2d843618c1c833f1884234819f107e124463840cd80461a9c6b88d1119be01042348da7035603346c441ab8c4220dcb838d5f033e2d846fe87913105067eb838d5f10f21c14c91989332a2307465684971b3a0c1c9d082bd072a213c3c685ca82cb4f3c8f084f122dd0336066804082b306e44a141579c06366a0aacd270a2e356a0a0c49b31a504b671487c31be6295a020c0230082122ca7540418282008ca7586d30d4e008c6b880230922124c6d4812d1a22362424984910c42337c69e8c71178a127c2b98391107e1f341828041108e36549fb8d9c825b008c6888d89004611a40968cdf1a7a357c6388bc5093e027a0a0c6db004653aa096cda90dce357a094c395072230ca066c1e1051902765e28d5f16c202746c440b9a48a354205bc7c72005027e3f687cd060a57845319329102e299a04ec7cb1bf901f603e8cdf096a307203ecceb16d612cc6164023804601f4b6b838480fb008403e80b70f5e1e84004850d329e467c35387a7310e1b7203ec07d0046124c1c2407d8d92176403e874100fa02e43d59887233d01f636e81f103c2008c0f5807d070a4ab4243919f013a226c33f8158813b01f401192ad233e0e141979131098e21f403e80230c62522404e8677112a3dd42be8b06813b576411a407d80fa02dc066802301fa0e1406e833d005e06d404e852b25da027a066c07d00460e1424381eb03c21b7412a86fb017209443d58169323e132203ec0b7004601f48ea80fd070a03741c486b5067a0a9401785810a5e653a03ec0b7004607ac0f0825503e207bc1b084690042467c3549951323e130c26287052b76067c1c2926b25860c5c2468a13019a01f445784f1184236846588c3919c5033660c827507ee171c2e08ff8817318ccc5b40b78046563c05b91d50216351436a86b50d5229f205bc0232aee5c1c08584090a421aa453f40b584263fd204fd94f0db9008e011809f1696595c0f780b5016e0784415882d025a1b6c3d787b10c36034c051c0a330e102de011809f169602d43d387af0cfe64f436d94f0816b008c04f8b4b03de02e40f087b10c62467c72697071551027e0f08023016a59ac3d0871d05a21a9cb1e97bf27de1c6c3d398c92af6027c00a963d2f7e596c04282d5001200fc38d81ef03d61b6c24896690c365a3c2c896832c8e202487997491c65027e01180b52c7a5efc38e93ef0e361e9cc64957b0cfe64f40f7963d2f7e596c042882d26024fbc74382d5001200fc3d387af03e207ac36d96690c363a142f99055017e411c04f40b583c2008cb3587a10e3a0b4435380b50dba0a348cf40b5804659acb2d87a10e3a0b4435380b9016a59ac3d787a103de02da05ac82b105a2d8c05a86dc8173008c3d386cc816f653cb2d88252cae5d6c59940b58f5e20ac41287a10d2607bc0f8994f19ce2cca011c1eb004502ce2ad81b2804f156c2d8402380460c3c01340938f2a0ef46964027804e008c35a80830f0e00842d9887b28721fcc99792af0cfa0a6cad0402383e2008a03dd6c925d65692021c08f12b9008e0f0807b004605a40b281ef0cfe19ec0138865016e024c059824701a6624c05a8809233e44cc73e9189233a122c248888f2102010c62a40b5a2c245bc8b2888f09b2345a059c02303de024c05b807b0d0219fc33d8053004e219435486a704aa02e4309810d27de02147d1877f05ee14cc059880914bd02ce552910f22c2413c8b581810361024e05b807b004605a40b2868103de19ec01386a7019a091cc4980d3016613cc74281f510ca20248cf904710f622242458493092220c405a826d276a02b46e78e4501265a3c3559219212e0edc8dd40939f5a3c3c90b91b921263c4c04940b3816e0334069807b0046091c060802303de009c432825d1f7201ecc49816902ca1a0433f867b03ea1aa4353875f08d2467c131887b1112122c2498491123e20c405a826d276a373c09487fb0282326c16a85f5068202ca0a0c14123f2164c7ca4129988a15fc903888f0b31034e07f861a819b009c432807b03ea008c33f81ef016e1a9c029867b0d02095405c86130d5204349f78fa3010a0b5417b877f019a373c3be849708821d7c23488011012034c43d883108aa124c248904702520e941b5412989e60e1c72940d38dba4bb414690691dc903366e7844104ba0334131891d11a2181c3048d26819b097406940b9ae0e18bc21b8830816f008c340867f0cf601ec05b8255017205a40b2858f03ea1b6c09482a6817301ec05b8255004607bc33f867b004e219406685a70b5a163c0b481650db604a412e80b9106237dc6e887d51ca102e64148455016a1cfc05c919e828713e42ac854082532ddc2fc882908aa02d42e783aa819b009c35386a910ca01ec011867b0cfe07bc34080b704aa1104029810d010a0b543be877f05ee3cd42c7816902ca052c0fa86db019a09740a08263123e326c069cc6717e503360fa84f310122ddc066883110e2378474a8dbf1dc2024c71140cd892e1d7c414838d08aa40e41d5852f0b3e56ecc8f878b0d160d9c1f940b9ae0e) (q (ReplayFast.packedGroup 6 0x623462b40cd8f621e8414780cd01a621a4b4c8347111620b438d81db03da1194645870709d21ce2069c0cd051e1e8444586cd10ca5914069429d8e36313468a8d0d271e2e7a069c0090f6220b438d87a10e4219640ed846503da0d2c58083cf18b23a2c7598dd706420a72066c6e710d2033427e87a1051e222c004850d0f621c6c38e871f01a619cc593969706961b24645870709d206f431f96e50aa606d41a48f110e7106f6390871f0dba06f40f946e7851e1b3441688652c8a0f44b388e19189903363738b4b10d21e8414787b1105a03341a586c90d570f5435540cd8d9a1b9c5a587310d4e0332398c6cd0dce21a40ce8b4b0e620bd43648aff1f8d1cc63a086cd0dce2d2c3d0828f11161ec4416871b068e0f540ef950d08ca139c3678d3d1b2a35f46d38d8918b21cc46af47418dce2d2c06646e78f420a3c44586cd00121434416871b10ca59a41e886e71c325a3c62896e5001608d239fd37b071503360668d70851f07bc14743cb8e361c743c197bf0c361b5c9bd428f851e0f2c43440cd80121c6c06646e78e361c7434143cb851e662c14786cd2c7a010435786d92c8a0f2a355c0090a1a1c6c69e8bdf32c90f2e68885ff04690a3e0f086cd10ca0f2c38e871f051e13f402092b50aa618fc75d81b503e21b5cac7834886b32ba45858af315de2ab456f4349a71a002428687b10e361e843738349191a19cc0698e6f021e62a46e18e111c1a38547098de9011613cc1908e00851f1b3443283cb001214343d787a10e3a1c7c020855303e2653c1479953001214343d787a1329e1c6c35585ff06b208d445486d905991aae004850d0e361c7469e8d9d1b2a6594cc387290b26379a147cebb0d9a21943d080090a1a1ec438d86ab06922d2c64687b10f420d24004850d2d461c6c5e28d3d1b2a5a14cb285170e520a3c7578e248d9b1b344354739a2be331233cc34d00121c6c33c43cb8012143441588250e360bd41e58ed08e0f002438d8dd71d162ff477e46e780b239ac0778dc88dab1c2c26187088d9b1c6c38e940d10cd1b26004850d0f421c8417a97308d57016473d80f71cd50d76275835c8d334eb4739468b986e08d2341c2f70f0519e67328e731b924f6c740467380e6186a323c79515e61d8c57b463380ee1e12254c4a91812126c66745d98f2a14a42ec462f81be085a22ec88108ba323a157cdf5068a397446282ae8be31edc2f88c42838307043178ff1041642ea317c1f903ee3f32304d01d22e5181e17282df235918065668b608bff008c00541c99fd6072401b45db908a176a2fac5f5111517ee42f86a28bf316acbc641cb8042072a2fbcf4b1e8917d6020886a8be71734a8145ef8d0641fa1a1c2e9068517a63aa995a8bcb18ac34745db908632ea001c04b000517661de8d708b9f03fc2f745cb86420a5a2dcc5b92336158c8c745b98ace15848c845b386ca2efa2d8cc911a2e34149278cf68b5b1dec39c45a3817e34422cfc5670d45166eb7292c315b5166604093328b2f0634ae54581909e1fac2c045918fa64f522c5c39f1a0d1626b1f88668b0b3da48958593225d160e1cf8c168b030af4250838f082a5f12194c36506020ca22bfc7cb2555155e3f085568afb52cc95886950ce515d638999448aaf212437193f88a8f2464567453d860e126c5974527854621aa291d3610d4514861ab8bfe852b20dc3e4888714aa274c52b89b7270e187c2b785173276380ca5286490b36180417182950d3224c458643dd8ef60f74a1842a98552516228cc8371072311a096c7130259141e426979d0e9e4ac2282c6230ae64c7a280c5bf101513de8e9982289a72b146b744cd8aee4b64c8344c99072272a25ac0eb2472540a252c83b002d116622c8cfc88c322a46264459915235c2229d64319c9111621b879488833c84bb643ed87da13bc02343dda85658c20e5c1cb0f290dfe1ee837e886f1404a1b8da8885310541c784a12ed9103e428839514750f761ee989f314508a61bc8228817312d405c8a3e88131b846af43f7874a134a1f9cf850b2646ca1efc0e916d90f76662937d1a2d0f1e6888d7d1abe337c6568c1d141a36721bfcc231a2e126c672433186620dfc8c5421b870e444c10d90a2825f135c09743c190566504004412b801214348f140a1825602821d9c4ff2e4d0dde416984907a909f67ec827c808b0ddc022433186fe0cc20eec1dd094a5b245a843ab875607ec65743aba27a08147f4437f86fe412c859820921550e963de94928747081c4584387841e085485f43379fda0cdc016977c86ff07ec0fb90fa86f70f7c7034377963e11c423e8b4886e70b94752436ba6be540a1b3cbab27ba2f121a0c7a51b110cf65b38b6511422d82198d11b041a4322187c17904c10b467b882d11f050c2e1d1928085a31d1c7bd42cf906e20d441c8c60859b343467e851719d90aee18d8d84854f20ecc1a42a58e2621e41c897e3247d0a765cd8bc10a2e2e5a14dc87925e90a0e96e8281873210b4c7894b084eb1ffc6d4426da966313212ec2e729e909568ea8a12846b467ca754229b15e3442109c22904263314115c473189908a66718c7508d63452109c46f08f230f20f3d87d02d21fcc59241d5876e0c845bf41cb9b4e22b468841c799be344424f8da8838342a47f081ff222106e60cb865b0d6906d600485650ab2) (ReplayFast.packedGroup 6 0x367a2edc009278116ee00494a08ae300249b944fd801252da27cc009299913a60048f2889cf00245d144df80122e0a196c0090659128e00495488893002493c411d80120472222c009316110e600492fc883f00244ab441180125ee21eac0092a250f46004930e879f0024baa43cb8012555a1e0c0092ebd0eae004973287170024b144387801257fa1bbc0092bc90dce00495c886bb0024a68411f8012047a1acc00925090d3600492ae8697002494e434980121eda191c00910610a96004862b11024f34c90818f0dd90a8e23c8e28853b13e42a0426784ce221a147c56f1972180c4d989bb0ba109c64e3860c84bf27fc313421d80125dca069c82101a5086e004887d19e50726b0e81c884230e14bd58254837b0cc40de821b209642aa0eec209043502d605a81dd042a082410e8fdc83bb02d41d5911b04223ff205ac1dd04be02d4889425f83fa081c7f141dd8756462a00dc5610035075641e82a4837b07f41c341b589e6465a049c7e5012506c642085da835720ec31a41998082287209fc83d20c104e60c38bda8257214425140d3909a19d2066c18506e5028e2ae909a81370b8409c409389364b3a012c83b2649008e17092ba8037164c07897851392183a006c09b118100260048075001a028c00d86d90d69006e004800d0c66015c029871b0e3a234c57486471c75002600487a7112e003422240098036008c94f800d00125aa477140098f42024c00d800900460034415882d104a07c40f080a30db61b6412f937500490276224939680370274004802303de07c40f0801b0922033200dc00d0f4e0334246801b113253ea066d953001a20b4412843930ce104459985e3049a4f5a004c7a10012024e44580a28013008c00680090a1a1ebc3d081f1329e028cb6b86d9092248cc98d800d0012143438d879501a6024c20f82cc8177042c7494025b25e39d2011c02303de0272011c7a10146660405187a11116028c012800d00121c6c36d86d90d5a503c01196450361028e00681ca813b00343d0888b0395009600683c10bb1006e17c800d105620b441294f3148239d200ac64316310036006802503ca1ec4416871b0f42005444581d703d21194560801b2d960f449a096c51c322aac54b8aaf14ee2a041ca84ad106a016623a868c803700543d0888b004a01cc00d800c808b190c5534025801a009402c819b14fa011400681e5002a1c8441683d10e3607a4b6282b11c323c2c02c802502121e8444588690c320f2cb838c590f42222c390871b2d8a0ac47598e8b0fd2375a02cc86b008b00340128109002a1e840cc888b0f4e1a2c1384025802a3c2c00686cd004a32d44348a370019009600681e503d2011439087b10f420d2c38d882d07a20ac4012888b18b101163d887a1069604ac41688650d922d2c3554025905a0f44b62812b001214347598e1d1d16375ccaf81d51dad006e3d3868b24e100560f5800d819a662c00a9699051e033400681ed069a64fa006c015001214348a1801503b65a6414780cd05f21ebc3d881ed069a003409f8a4101460e2a006c28f002a5a6436686590f42222c0f6834d0dba1ec441681db08ca067406692cb004a003495a84e7151e06ac02286011de90056066871b0e420a3c416805907aa2dec38e842d2c461e8436682f910ca0674004850d0f5e0054b0985bb14fa1b5c53c819d1c8e4ad4569882b0d261b7c3d0888b0da207cc0d0871b0e3a4d145738b0b15de2bdc41d87c3294e661446384eb280d00560668721051e016438e842d2c460eb417c86cd10ca0674004850d0f4e1ebc00d810b14fa3c5430a8a791c8e02742fe80150c7e5b9436f80bb15622b5c5658a87330a254415e814d2296384a05dc7a111161b3c38d871d06b22bdc27599848037033439080590e3a10b4b1186cd10ca067438f800d09ce154400d85a3330e343a00dc6cd10ca1c743908059085a588c14780cd06ee0c5c0ce871b105a0f545bd800d0e3e139c2a888e3013a02ec03980090a1a5b9436781f31e16006c2638a7b03ba3baa05dc2a300222bfa04ec28f0f421b3444580cd0e361c84416805907aa2dec04e92b480b3016405d80cd2d560a3c3d0888b053902ee066828f2d560d348e580cc80b303341c286cd019a219414796ab0f42222c17c819d00121434416871b069a48ec05d81df1c8e3aec0da80591c1e39cccbf81bd1cc9016602c84eb09be38747458efd1cae3bac0bf8a9b1466247c2b88e36837b30fc1dc8c7a819b0a3c19196d10f621e8406681bd0b5e0d2c416871b0e42222c4348b01079e0a72191c0cd0dae1b3406681bd0b5e219414787b10f420d2c36487a71116067441686af06460f5421681db046a119444c991f098d0c8e36681bd019a16bc432828f0f621e841a586c90e36322c383888b105a0c8c0ed846518b10c8e06681bd0b5e1b34432828f0f621e841a586c90cf21c6c64584f30e0e13f4445858f0646201456c8f0b06b90c8e6f38e251d323ab453883232a8a5ada0dec28f105a06f41a483cf0e361c743418868869306f4066812b0d9a21941a480bd0d910d2614780090a1a20b48a183d4837b0a3c0de96d10f621e8444588692ce20d1c14e41bd837a1b344328b4b1a2106f63d887a1051e59241a3888b019a04ac41681df08ca316434c409d8dba0a3c0de809d03e5034e004871b18be))) (q (ReplayFast.packedGroup 6 0xb2662b8ced1756232c60241298e260ef43ca92770f8a31a40948bbd1aae30549fe93aa83332fbc6628ccb187a2e4c3648cda808f024c1de87950db6649444b889b324650e4309879f092e637c445846909261b4c1c28229033214cc0238cdb27a6332c28b91fa808f0c7c02382c9016e3432023cc6f186a011c5ec42c9860a02dc6558d930b02306a0ccc8970f3e21f40cc827d276a176a0abc09304ea0ef43ca8b47169a1b6c0ab849109262cdc59183e5016e0b245ae86df0f9e066496386d316b22d543708b5a87cb126c59442c9860a1b6c5a98b4d267a2614463925f0da62d6a0abc3bd02ae1e5213ac3bd0f2a09d424581578da61b6c445925d16b62d4c3cf93eb16b9024e0498cd308b235dc0ab81c716ae09d626181b7091608820e3c1570db611646bb809319a609d42608ca102ae1b4c6b58877091633f460881c717725e546968573114e35bc16495b72f4e5e341f28b7518bd0f965dc815719fa30441d6838f082a0d347a98d6c869b11dcb0a93b1153d0b260498cd3037606fc22c8d7704ea1304650815719fa3044bca86d31ad621dc0e38bb9114e35bc3f9848b03b60d3477f8035059227c41f2895318be538c81192ff1a9d0b260d081f5217a1afc3608d4f0dbe187416443e582ae33f460889f112965854bc7434d8126334c0dd827508b611646bb84c102ae1b4c21f927a84eb11646bb809319a6055c3698d6b091633f460881c717720d9418084a72f2a35c41c287e51d7247943b884771a9e317cbbc86db28ea359c69681a10a09071e0ab80930912334a0abc1c71ae9024e29484370a4232840498b57095e0e546b8834d18be33f40ab8d67001621440a6886b08260fbc4b4924327360f920abc15719fa0d3462f846f08da35d42478bb882af1484650809316ae12bc1ca84432e0e63d46a786f91ad6068c2268985118e42f2049ccfd0bb214846508d7110f25e54049875f02ae2ee4182939b08da0dd44c189531442649460882751a9e1f9429e8d6d0a02344a0abc34d18be123c0ab8d74812735c41a68c5f01260f965dc848f08c1024e1a68c5f01260e742908ca11ae211b49958c11302a134a049c3e50126219c21b40938ebe1124049927b0a4250e4c9286ff2f6610fc2a780312f4d024e3af8d6f182235c42908093194111262908ca11ae23044ca88d6f01270af49dc8a151192024c67e43e590fa35c400585ff0ae2112433b86351ad630441f294390ebe35c43f2800b0ae235ac22486770a42328443c97951ade11742bb92c71a9d0f966b88c110fca1484650834d18be21e4bca87571ade0f9415e86fb145a117435c91d68df714846b8834d18be1d9c3b087951ada51f467e8bb908da09d2290c5210a5311646bb45219ae20d3462f83770a421b9c29494b30f291b9e33b800a8a5321542ec45219ae20d3462f81c71aea176421694b3112e002c3cf85f4893b3e1c9c8446b909a14821a6cd7119fa11646bb834d08c322bc6ba434d99fa11845ab849d08d60e441a68d4f258e5c1cc4c86df1ace152c6b5434d96ae0d346b8446199fa11ac1c888792f2a10dcc9286db1822353c69681410fe20c1c2b78983305a28a46b787130fe635b46b8988504e910de2948d70869b0d344c189531822031c29e434d893a5784b6b8bb884eb3044650902909a5071e67e8157915e35c204fc70302ae10dc37d87050dbe027c0e382751a1a08d43ca86db19da49dc36c8cfc84eb22a46ca879504ea4bcc6b842759146369c36d92771a79071e37d81c702ad027e04f81c79a0a02e64548d88813f027c11a87cf31bd027e22180b91abe34440e38c71046a11acb6b8bc5013e1b6c69e40b981725e4411a40b988c2629c4548cf7173e15dc18284710f82110c5fd837f017228fc994879c82af1bec38286df1b1e345c0ab8275069a1b646bb434d98ee1b6c6a1925f13ea4ca4c1842758e0a65d20abc7050dbe1bec381843702ae32cc68b879532de0e64216887b069a21aa0abcd171b1e1e5438d8daf0db235dc0ab8d65275e27d4994939b0dcd055e6bb8621072a0f646b2887918ee20fc23586db275e350c4f889ef136e2584a3b95191b460a1c65f827502ad1c6e68b88af1b511c1e23793af097a27d43c8932926411bb643c92d68dcf123c5e544378e0a10da34dd25d29762f021afc35f19d918a6245925c86bf22a469e42258dd215dc3f880c729ae0c1c25981a318e624444c18985249203cc4a989c1122a18a41af869b28ce089416c855b02f22a52290c53b0e2a21e4311857714725d04a3089bd0a421e3226ecba11b9906d60da86e709b213748b046e7836a45d427791648d9b1f8c5114675b0f65de42a94331893219d200dd0271f52487c90e808900350776a1d9280837b0cc40ee81bc8d930d94180939682571c4c41e812a8d57528c48946998e2a4c62220c8171e750d6e06389531382519c404835a814f0e3c22080a68b67068c41b839108e6221c5358a4f0f3652aa2c5c4e710d5160e73b83d0873f162c1cf85b30b051a4e38987c532891a3643d87cf04f91a2e3df87cd17a11a0e3df87cd174914b629689128cf34e1c29a467588de614a323c0ff27d9117638a830724fd0026004845c8be300242f8463580124e922cbc0090b2d18ce00495d48c4f00248e346198012578a199c0090665183e0048f748c030024ae545fd8012) (q (ReplayFast.packedGroup 6 0x118e00e8e9c8893007474943f1803a558a1e7c01d1d1d0e2600e83f086970074a8840d1803a39fa042c01d1ccd01de00e8e6080eb007451b4073803a396202bc01d0c71015600e92a8806f007401b4053803a0212028c7c50891007600e86730db618c457f401d9862015c02a8aff03ea007403a807300a2014c03b8631071203443698ce880af2bfc1a5863080ab2bfc3188325094d0076545942115ee2bfc02b84b1003a01cc02a8077057a474440483892385015e57f8057094e18c202bc0770986118ca10805700a218c424586d3111649743cf8c630f06225c3858867079e4f12258cab308c71304258401d80aa014c24b84b71516118c269801d1575134e2508ad888c72a2c25b84970962118c25c8ab288c7125c44c87ad14de118c31844b795162b0424d8ad289630e849dd44a797f2124e36c8092847308e4687439d8646124c1ce8548894b600ca2744939d2e0c8a247c761094912262a6943084a30354128447f907e606a235c7e30ade180c2e84461878221aa0a2c659028a1624435445d860e11aa22cc6210d85113623494bb042511263108573285110e60798e9087930c1425b84711fa106f61e084a303790eae353800a86d71be4005434196c20b26164834116ce0d2e36c8028868322a45a6433d8fd6117219cc12328a10c2639a83c90c4e0f549664135823604d40b742d1a8de04da151c5670312233a14fc5eb285509ce1e6962084b719ec30c421bab8e540a0e7d2410de9071e1f181792a0d052e0c3856b0d4104d633d83aa8253039c1b58a84808705fc021409981325562062c5dd285502c66d297bd008b0fe433d832280371b5c224802d061a121cadb81b703761f64226834b08725874368804500361c3c09a86850435006e224802d061a121cadb81b703761f64226834b0da210e422c961d261601142d0859d0db615b4b028a2f04f20a7c13980b1112e0cf4985896d017a3ce436d814b092e06dc0d0858f0de6024c1a0862125ca006c6b18d651142357a00dc6bf118e296424380c5018e04a40e388a909d6006a0e3cc771b360a8c6d7412998461afc4638a65090e0c5c22183390fda205c68a86210252221498f830911ae247c4c588e12b3211fc09984e08253228400d40b1a61625b405e8f39036e06ec32284390da2163c18b8aa10162225c37940b1a33a464ca9e917d20b23e042b0818124b1011624386d1089200d41868a2f053e09e4adb81b70fb200b49859605089a06ec1a5843908b2096c05e81d70252168436d82f3062e073c6f78f39154a1a942c784610e1e04d433082d10f06071c2dc80450162496446e88f51202123c244905105b64132244c48902224604b5f9176891f42ec16d90b68913004c4f1869f082e190c8bd40459e8e3de47ad8f7f2a5a0112168c4b12526605403892590aa226c47bc82d1053a3dea230c8970469096e21c9577261504a636d8129039f4c2c243823525420952094c4870da211242268439005a0c34adb81b703761f641a5845904b637bc05e85a11ea24c2cb02859d1e7228bc13c86a503420a7c179858f062e110c0cc90df08c204d433080930252073c48d848926a6262427194cf016217dc64844899236247c9a980b11f4a3e2483e8fa68253096c09490ed0c122c847ce412984b613acacc8c911a0a33dc5a68bfb123e04a415c8a031936612a230c25b1e72225c12d8def0de63d2448d935311e602c42708f651f424a447d44459890e076cadb41cf84d6098c6ff81ce889b121c224930b061a28bc14f82f3017a1134add86d72dee0e22226d30b090e0c3451782f302160e22224c1bb0dae11220ddc3a90376502a224c0bd090e0c34a8e8a2f26160bcc3ec880723aa0e240a481072c2607cc29288a4886f0af41b283012f890fbe42886aa859f1f2416788868513213c14443e5808221b21d1cc91098a345a1b9c04901da00e43504367840a136c1aa8bcc863f021417e98f6859352245b042898fd60af4971427d828e1ab213ac37311b50916b838244849b068c374857713d90916005886a838f50e43f990ac83332f1c3ca83bd038d055e95680fd01b217b4016961a8253456480381ff21a904369e3821c8183047cacb873a813b171c1d1404790e615fa014c09304ea055c04983bd0f2a6494192887d0db6011c36f87050dfe027492e87cf08d2124424981f104fa1434a1d852b064600a481c838d098a621499787dd025203045f78cd11996335c66a8cdf19ba0c0443b8a24818308a41c2861310f20c140608cf70b4633b43418ec324a5030630981b51cce04340608095180a30741478c0a812b126c04a8140825308a41c2861317262e7c1b38b73093647d204ec0470dfe1c1436f80930db614cc0948155092602720aad4bb02a904a61de87950db61b7c37f82c903321c14c928325062e11b404e888b0c260e14114879f0f72030c1448899284a0934122812885930ef43ca81e19996335c93b8cda825311b40944199877a1e546828ced24ee34320aac3bd0f2a2ef434d9277175504a62c68eb122c6479c8f590dd201e449c0aa81790b7e172458a86ed2de9027636d992508d212440cc8129098a4cbc3098385045207c40f0831f05920ef43ca92770a2e16146348bbd013a47ca18fc8791782356c69c8d7b1b2a209c6c94129825232ac6c38c1b1a7262cc9d041298252) (ReplayFast.packedGroup 6 0x395470d808f030222e476a893707fe0b0c74f41a787b201b40358dbb0e321c5c38a95fd2b7e198433d8ef10c3215044d7893d0586069a0b1c06d00d636ec38b871501f6058cafe95bf0cc219ec77886190a8226bc49e81a5034f3a7c1ff84051daa04740c08e1a834b1c6438a82c307b2036401588da827f0ffcae29306826765441f68d9c826322a45e240d385fe0534377853b01a502a6a7c8298811b12cc2bb86e90346498440e880f102e207cb334005846a1b6c002405190ee15dc3664025adae08d2002cd772c6e04c4012805118ee188441e8517000a0234a198648811b121c18696d70a2e1f142b98621062e1d7c41e871310ee27544e89387136e4f944f594a51a5216543cf97e5050e0a44052808b01e206841a280a9281656dc46e838d074226ac4ca92bd0eb206c40468761109e32f2046c7c50ae6145c2ca85691b724cec3bb4025804a3392028c131027e3522012c131000a31dc41e80250e4e0144527808d2dae35342398886811b014452789d113660014012872918ee0a44393803d072204c418b883d0e4615cc0d48d770c4234a432585b90c92165407883b90ad604cc46693532d5a02a4046978a82675b5c58d40519aee31dc0028131004a350c2b989eb0e520a2c393803d07220c5c41e87230e2621dc310925f2fca26540d281a7026608543368665124a014432489d513a626dc52a8d29035203c4b568b1b30bd08560998c77000a04c40128d4313d65f940d381a5072220f438988770c42265492f85730e520a2c393803d062e1c8c10a80510c9215a44ea89d3136e295469481a901e25ab458d88dd132622ec49285c10e86150a10acc77000a0e4401287270e52350c4f5925f107a1c4c43b8621132a04ccc4085730e46215c10a8595136e295c13b4215800a15ac63b8025052200f441e8723042a16e44e98a5504ef06a46d742158d46277c4fb86f50c0a0ada099d6d7026100960128307181204cc012879b0f2231dc1c88131062e001441e82151aed09c645e96b4842b1c4c43b86210a2e376ca528ddd325226542c48a070cca215c4dc89d70b2a16e407882b50b3d009601286210125009663b8391107a1c4c43b8133004a2652099c13118ee280409994a51aed06a623982ce826704ccb6b8d4c826711cc932402598ee0e440989251004a5b5c6a684730266112a012c9eb000a1c4c43b85730f8a288c6bb8517294a3774c949881004a281c2b586651372165407887f90b8a09c2099c443095233d2098c00518ee20f43898877035235dc310821515c62b845d98ccf0f8e0a4c1c88471060a0afc13b93cb32920cac1738131056202ac09988dd077e36cc49c896312be06949c39251132a1cbcaf0850f117623541f48351058909de2388391052618843af883d1292258414d83bb082621644348d4a82630c14238839105261f1c310883d11a2230446e8935060604c418c832b129225144d28961053649441dd84512bc221640d383e107ae232c162872f04ee143c45b42c58e8a0b1218cc2b101550c0e182847107220a4c3e3883d1b663c640d380aa857f1db46a442b188e2022c2bc859c842b06a46bb8c771796339423885a11a2d06a60d48d4283570a4c29a8ddb140e06844dc89d7035506a60498d171796145c3e2857318ee20f43918ab7052614d423b8ddb1bba281c50481a1014a26e44a689650b2a5854a8c8c2f091656dc15883f3196614c41ae413fadae1692002c0051a85005e37294b4800b06a463b883d0e2621dc2b98d770c423c7c28b8ddf184a4cc43358a01140e27ac4eb97e50c96022c09880050dca198c3328927132a0e441c98b0f3215001663b81a91aee0ef443b86211bbe3094335883d0ae6005c0788567266228044f597e5140e275c32585b90a2e148c098808b141225343018f1f0e261a8c4f389df13c227a451389a713ee4d4c37a80a9308e08541078293027e2a8c002899507260ebc15f8543124e2a4445b42bfa66228244c88a010f76492c18c84f51165001614993311412253455186a313ce289c49e89e51402282c3dd881b1b6e0c7442987df24960c0c459841d000a0afc3a6431d882e0ade5878640827f269c4b387bb063a04fc1d883b52496214c2a183eb124e013445b82b700e1148e28b87bb156e22acc9d96ad027e23743328522835335dc6a1862118ee20f438988770ae6145c3e28ddf184a4cc433580171402281c2b389eb13ae5f9432585b9011604c458785bf13ca243c06b86e50cca62840d445bf81e200e44e688df0c1a02a42e285c11446249c18188bc8b73188428b864b030619222d0c3050722145c29a9397140a280426a98908b3b188418283912f3611422c6d601043e63ea10bc6eb068105160a38144816b085c05a96f1094515263fa85488b1320ec9f3864886bf0d7c6a145858126366c6ed8d42856b0ad44f040d1891603421b2c56f018e1fc4183887906ca1f34a718095129e207c21d439d89da205208fc11f30d9007600e839c863f007418f401b803a006a2c1c01d0b05072600e81c88177007405d4527803a149a2c0c01d13b915fe00e8bdc8ae30074afc456d803a3faa2a6c01d0bf914a600e8ea68a4b007463f4521803a3822282c01d1969140600e8e3889d7007478044e3803a3b72270c01d1b6105f600e817c89a7007475f44b7803a2032258c01d0ded))))) (q (q (q (ReplayFast.packedGroup 6 0x3b5402d8dbb0e321c4c0358eed09fa49cc74492cb007a386c46683b70cbd01ae0118ef70aba013c1ec805b0e2e1c54389803f2dba01c44bb89b1131a150428e86970c86109470d83ad2595011617883ff1daa10146dd806702ea0b8417281271d123ac413c84fd0ea63bb4058813b194601ac7788a4d0316011209dc169033102c61ff802310d501ae19684e10a11011638b8713079e43dc0298ef31bf6040c2e18dd50b26182a011cdbb032201ac0588023008a3a7c1ff8ed5297e05d417482e105ca049c33d8efb1d123ac4960827909fa1ac439985ad2a11011601180b11b760b6c09d80451da904ee16d82dd1daa5e7c77d4023804602c4312402382760f6438c871500463a7c161893f136201ac38b86610cfe05a43408ef91de20d3c2a28ef30b7a17346fd95210c8e07ca09dc3d90e321c540118e9f058624fc4d887170276198433f81690d023be4778834f0a8a3bcc2de85cd27ae37ea09dc3d90e321c540118e9f058624dc026806b1c3600ec38b83811caa044c45c8087011e570c6fd402380d6386c1ec83ff080e3b54a5f8ee9027639c40c084d907023954089803b1b761c6438b85bb045e008c6fd8e890092023cb1082eb116e0c5c1f888d9251637520c0c4050cf605ee6dd832282c70bb403b413d8d023bc4027805b027e157c615413b880e3ba403583ff297e3b540588e1b03220f6426b817f027a3bb409d867f1df20824a398919123a269c4ba84231d1204fc0b1413b89ae06440c0813b0d6104f60c8817f07fe3b542038ee909ae02c40358e1b00760f640bd8181206604f442a804f2c5a3bc20c0c1f503f6348c72a413d82fe016c09e93170aca3bea0bfc0f501e63bcc75882ed0a4105ee0358e1b0076016c33f81690d023be47788209009e156498b817981da039c0bbcdd52d6637ea09ed3ef0d62038c09dc855206502c60358e1b07b236ec38c87150c7e02c4738813b0c9e128c3198ed5297e3ba40ba84d72ae60edc744813d058605e474f8163b03a3bea09ec937126a23cc48c80971caa5cb477c820904c904ee0588e710c7e01ac70d83d90e321c543898eed027605dc1ff81631d3e04f4161893711e62674bbf8b13021e56fc77841779daa3bb43268175016239c431f83d91b761c6438a86331dd2135c0bb819100b61c4c49b8935133a25c458984271de2215434086b282eb36ec16d817482c704ec0fa80b11ce218fc0358e1b07b21c6438b87150e260ff41ff8ee91d3e04f41618937127223cc4ce88e9012e5dfc28e8e55001e01a411d97231bf504f616e89c31df504ee31f806b1c360f6402d87190e2e1c5438983ad297e0ffc74f813d11e223dc49a89a1058601bc28e40b180d636ec09d94df016104ee31f806b1c360f6402d8dbb0e321c4c0b18efb0a0a3ac40bd898d00da3bb4327813b094618cc74486071daa3ba41db829925aa29220bdc1631df618fc0358e1b1b761c4c47d893302f639541c0867b02fe3bb409d84a31d12026c76a417f8246089cadf8ef10702198438b871500da156469f416382c618fc0358e1b02f23bb4036899b131a23ec0bd89a71caa04fc1c0417b80b6550a0bcc3d91b761c6438a864f09463b541748177858605d674f84050645058e31f806b1c36016c6dd8713126e24fc479892b133a26c40368eed0c9e128c76a809b1d1204ec77d813f0702051eaa18e54827f1c5c38a86610d023bc42af85408277141475a825905ee00d413d83f110665c9a08ec2d905ba3ac42828efa80db1c5c389851f11f2163c3a88ef280d701ac03681e51ce102c626f958080d701ac76a81911b760b5416d82e11d3e3a24058862700a6194433d925480db01ac76a811b07b2016c6dd87190e2e1c54389806d259618fc328865b0c663bb477484d701623a7c1618937126a267448c851d162601a4778826103ea56fa058c405023901b60c88dbb0c32051c33d86ae80d736ec05883fd07f20ffc0b4811d2f3a09f202dcdbb0e321c54035805b1ce205fc0c3818502f2386c77b8ed51c6a01b41ec83f907fe047474f9537034d01b602d8e7102f238d40bf8e1b0236061476a81871dee01b40ba8dbb0e2e1c54389874b026a58bc330863f0cb63bc4b498eec80b7058c02d80651c6a05dc0e88e1a80cb089c19c405b82c6019403687171caa016c76a8189030205ec77b8e1b1c6a496c6d2874b1df207d411786610d0237ec778805f8b9a086a02dce5503ca386c0bb8e3503063bdc089816300be016c036806b02ea36ec38c87170e2a1c4c09f83ad04ea08bc1378dfb063e023c77d88b9116e28644788775077a04ea09fce5503ca386c0bb8e3503063bdc089805f00b601ac38c871705223754080828b142e24d445b808f1bf608bc09f81a51d3d0a2e0b197971df601b403587150e260a2a148c1631caa079470d81831dee5e5c77d811300be016c036806b0e321c5c38a8713011622e450c828b8eea1dcc42a843d05f263e20d3c7190e26069a0b1c1631dee060c14541a7875a0f340d3416382c638d40bb828b83ca386a13bc08b042b078c6ea41b1811e06a60e88e54834f0a64744416387b2019403587190e2a058c0fa8227046208bc72a8ee91bf6023c0d38e9f05862e84b9141a782c605a46dd83ff080a3b540c08e1b023a18ecbc3416387b2017c02d806b0e321c5c38a81631bf6069c08781230236) (q (ReplayFast.packedGroup 6 0x3b540488d911dd205740b9809b1de213fca1586750392321a0aec4d70076003c0188123257a395474f81fb009a0b6c84140a5801e1d2c03b8ef3014a05746fd8163261207ca0b1c74b26ad0576738800f0e96386c0a3817303ea22c42de85c328563bc20a3c0a5251904f638c871702de05c408781f5026f22dc76d409d80ee39c40228ed51de6003c6dd8191013a3bec17d90f7069637ec0818dd50c021c5c330867f0d023be47788e2b11de0d3a04ec19101ea003c02d87190e2e0ba42b4809d1d120bcc0298327020637ec6ea80490072567c044813d116e043c0b7409d85d2003c01e813d1f8a1d2c72a8e1b06fa058203bc0451daa003c38a8713013a3bdc282807702c63bec1a182f31d3e3a2405e94630e9608c41178e1b1dd237ec1db835729c102f601e87150e2604fc09e8195135d0276083818d008a3b54779805b0ace132c0298e9f05aa0bec179804d1df63a2409d803d13fa287c0388b0d01d637540c98dfa808b0be40228a7881373bdc77980f503ea092477c866302710116779800f00b61c6438b80e3020e03f40818e711bf6375402480890072026c77b8567008a230445b810f06e607d4a08409b831e003c6dd809b1c36196c09a409b80720224024818f001e016c6dd87190e2e1c544ae8ef917ca5cb433f824b1caa05bc7748113004e00cc1388ef10aa618fcb16829f2b99011603781031baa03f46fd8089020e39c4071818f1de6003c0228e1b013a3be45098dbb075a139c0fa823f2c4e3952022c00f1b761c5c38a8da50e9607d43308023078a0e2c778854111de5c82011c1f5259618fc9ad400f80b6011474f800f031e0ff4774809b1dda008c16a82d91d620d2c08380fd020639c46fd8dd5040a0d5c8f44023817a386c01d800f031e011474f804d00463bdc1ec805b0e321c5c38a82c3127e24d449e89b1026e0bd40a38eb102ba3bcc2b3959f119e375407180f501d6391c7388dfb1de208bca9085bd0a7d05760858a78828f003c09b82f507b21c6438a80451d3e0b0c49a8919017a386c01d83fd1dd201340118ef700b65dac7798ea314f239c408280ff09b637546fd82052ac104de1ec87190e2a011474f82c3126e24ac04d8eed001e063c0118ef70e263a244be8317026e159c2b58ef31df60f3c17e8eb109a20c846ea413787b21c6438a80451d3e0b0c389800f017a24fc4fe893d1c3600ec04d8eed031e01340118ef700b6233c07185291df6216c3ba40bd81363bb400783f9008a3a7c1ec8dbb0e321c54389811b07aa4b2cacb83ad1d120b5ca9c409b801e0ff4774818f008a3a7c0118ef707b21c6438b87150e26158c05e8e1b0236026c16b82dd05b23a2477d8eb12b2e18fc28e89a3127a0b1c1ab90f71bf502f60118ef70ac6003c1fe8ee9008a3a7c1ec805b0e321c54321806b1346263449e88fb05860b1c16c83571d6237ec07e9763028d003e0228e9f00463bdc1ec87190e2a3b5416d82c3126e26740ae8e1b001e3bb4057c56300d5003e76a80451d3e0b6c1ec87190e2a0b0c49b892b02ba386c0b08e89297e008c77b893f13fa04ec77d88f326a6016c12c87351d6a0c5c01a852f2e4e18fc2c780bd026e375400780ae82c31c6438983b7053105760118ef71daa0f6438c8715008a3a7c16d82c3127e27f409d8efb126a246449b93531b76062c04d8eed01624b2c32a86331dd2057473881d103c639546ea803902c20bec17b8eb10a723a220b0c3d90e321c540228e9f05b60b0c49e804d00463bdc0298ea301c60a8c779415d80b6135c9bb826b1d62038c17d834a81630c24939409b87b21c6438a80451d3e0b0c49a804d00463bdc02d803f0ac623040f281ed1ce203b46ea404580463bdc6dd87170e2a1c4c1ff84051daa011431f809b03160f5477685630a3a268c4cd899d143e269c48d813b1df60c8c315821d194607d477885410cc63be492b82491ce237ec0738bb6813701142038ee907fe3b5420280231dee0f6402d8e1b297e02c44b98a1901363bb409d8efb05e2607474483b70846292426b8eb11ce20634083805282771c54389886105d215ac3ba409b80460ffc2028045297e02c44d48e1b007618fc76a8ef71b761c6438b87150e2614342b1851d1346266c4c6893111f6026c744827920f60c8c9e4862d00e6328c0438ef1009e150429f88b70cc616f40898ef91caa08fc38540b18c7e3bdc6dd87170e262674191865325f23bb2022c4071dd20ffc76a80231dee0f6402d87150e26011477d886105d215ac3ba89fd12f6109c26b84d51ce23ac40c68107099501ae38b87130c861472022c4051b760c8c2028dbb027605740588eb1008a0bc42038ee907fe3b540118ef707b2016c027855d02c23bcc07b806b1dda140caae92731d124b2c01e8e1b076e58d20b0c0231dee1574027805b1d4639c4079806b1dda50ec281955d0b1e16ac74499891ba904ee0588eb1008a0bc42038ee907fe3b540118ef707b2016c38b87150cc21a1c778804f0aba15044d789a712f229241d692cb1c3600ec937976b1ce23a8c77940b18276059c0b48161079e3bcc0ba86871de202c407580f102ed05d6202817a827710146dd8323080a36ec093813b016205766518ef0827736ec09d8ef301ea03ac7388dfb045e16ea09dc0e305e23a8c9f78e7102ba05e2058c0231dee1574027804507fe) (ReplayFast.packedGroup 6 0x3b5477b866105ca159c04889e713ca24c450f8c9b262a058409d8ef1009a3a2477d8e9f04f25e8a003c0451d62000477980f7001e016c0fa800700ca08ec11e823f1ce237ec7748ef906aa136c54980ce800f07d40228eb100023bcc07b805b1caa001c77c82330492092c7388dfb1dd2136c5498dd2800f39540008ef3000e3bdc2b381f5008a3ac4007805b1b760034778802b046208bc7748dfb06aa171c06784b511d2163c9b0978d0c7e1a743308596805739540068ef100023bcc0038ef70ace07d40228eb101ee003c02d8e710056091c6fd80430b8e023c70d80cb0e9623a43308958805713fc779856703ea3ac407b805b1dd215b426d8269123a4d8406b86612856009e33a8c86801b000477980071dee159c02d87172e7a198c4d389df01ad001e0228eb100023bcc07b800f1b7606440068e71004e39540038e1b02361d2c32d92cb2c5e19ec09a86271de23b54744804f0ab640c2013c1f500023bcc0228eb1001e1c5cb9681231b2e3f1411d8ef92c5e3ba43308dfb1de20d541a788ef14e9001e01d800d1ce206440fa80451d62000477980f700b6044c0138007011e022c6fd8dd5048e46f477482d509b64c5cb70855b0c7e2d04778402782260034738803b032207d40228eb100023bcc07b800f00b61c6438b80271bf6510cb7089190c7e22dc027804d1de23a7c9a78b4101aa56ba013c0011de60114758805b00860d9c77c824b1dd100360fa80011de60114758800f0e321c5c38a8065046208cc1178e551dd23be46fd802706aa01240478ef1019e58bc473810f023622e401d8e1a80030114758800f1b76000477b800d1ce23a8c03282d51caa09d40fa8231045e3ba46fd835501d2023c06488e9132624b449c80a51d3e0bbc17582f11daa3a2477d8161027e1d2c70d400d80023bdc0078dbb04ea07d40228eb101e6000477b8191001e016c6dd87190e26003470d874b0cb619ec09a92cb1daa0eb431382e504c6556c744400d83ea0034778804f008a3ac407980011dee0644007805b0076098c48c89a7126a00ac31f972b1df2026c0b7801f027a00cc72a928f0116375204dc1910e2e1c54330813f0a82151477d806f0b9a02946fd8e9f05e23c52015c05b03ea098c48d88f31232269c0c8800f0e2e1c54b708097021e39540b7972d0476198477c8dfb0b9a1512006c0011dee003c6dd962f14da049c092949a80030114758800f00b6026c73880f3005604540008da51c3604dc0c78ed505ca13b400685ab028e3bc42fc863f013a5ca4744856b07663bea0a3c0f3009e1574748400d808a3ac404d802b022a000409b818f1daa0b9473880f300b6051c6fd814b1de2013c00686632b4e3be20a5c1471bf6026c007802b022a00046d2889d01b5051e6ea80451d62026c0158115000204dc0c78ed505ca39c40078da501e6016c024814702e619840068ef109fe550477c82070681003638b87150aba003209bc00f1b4a014c99c810503e5045601d80391c3637540c5810500a500060008efb0ad6011475882e703ea00ac04d8e7101e6058c77884ff022a057c02980ff1bf601240a5411580b60f6c6fd80490d41000604d8e71008a3ac40078dbb02ba000474f81371de204540b182e505be3b54744818f09f2180208acdbb007600f408a8e1b1d1200d41848eb482c7013c0fa80f3001e016c38b8715262a230448f89a70a821984331874b1df2386c1258ee909b651ca08ac03d00723a2408a8dd4826f13fc2ef85a9026d000616c800082bb07d40228eb1013639c4079800f00b636ec037855d1de213fc2ef85a9026e3a7c05289351db504debd1875504fe175c1a440a58e321c5409b402b808a3ac404d8e7101e6016c38c87150102020c16a802b03ea029477d82fd27de3b5474f84ed04d2246449a813785820d441a98ee9048e37ea052c1f505aa03cc02d856b00023a7c1778ed509da04ec4d59624800307d4079805b0e321c540008dfb048e3ba41a884db058224ec1344001809a1c6438a8353058224d449c88c111d20004064402b85aa020c040809b1ce20114758800f0e321c5c99c816b02e2369472a802b021e049470d80a500763b542948e4b1df63a7c2b5804d01b249bc6fd80bd811e22da04dc0451d62003c02d87190e2e0634751806502120b5472a809b29d251446d2802b021e049470d803b014a3b542948e4b1df63a7c2b5804d01b237ec074808f24e9029670d802b0e2a1c4c0528efb05ee4fbc7448e9f076e53841a980d91bf5029601586611b761c5c38a856b0276285c4d38541083e3bc204dc00f00ca395416a818d008a3ac438c8715046208bc7748dfb01d20d5419f88e9127226ac1608e9f05de4fbc76a813b1df5011604d8044813b0b840b095332bbd026e2d3958e8123016c06b40778cc2042c02d818b0ae20f3c02984cb1daa3bec16a82f31d3e3a2405e8ef710c215ac12f813a808b011476a8077013a02443308e711de63bdc2b380f51dee39c402d80d726c21e8a048c0771ce23bcc07a800f00b61c6438b874b1c3600ec0488dfb0092026c08781231caa023c0fc8136813702446fd8049001e1d2c70d803b00ee39c4779809d1dee159c07a80451daa016c0b981f526aa016c6dd964d11a23bec17082db1d1213f474f4091814a3754007874b1c3601dc7388ef3013a3bdc2b380f5008a))) (q (ReplayFast.packedGroup 6 0x22dc0fa81ff010e036c6fd404f800238d438c8715032e14049f78ed51b563a7a021c0011c6a5af4009947307b20eb420a97971da9009e00f85591de21584779800713362394000810b2aee595c2e792830b7a37546fd8a732ee9007e0038e71133623f44c6803f000238d400f8ef70092013c70d8197004e03cc07a817f00863ac47798e9f1caa02ec0e38ed4804f013c70d803f131a007c77b80011c6a012c02d807105aa009c75882e505ce0b7c76a8efb1d1221941e69678804f000471a804b00b6263401f807105aa007c77b804f1c36065c2908ef3004e0c9c6fd4027803e3bdc0278e1b032e267c46e899b134e00fc02f8ef1004e040c4948dd480bf1c5c38a8066809f00fc4c680071ce2012400f8ef7133623f40008e350096016c38c8717022222dc04396bd147a0f64330805f00e2013c0268dfb1d6202246ea810300ca112476a40678b8614fa032c0011c6a5af41ec82e105b63a24aa58e9e80bf001c738898d11f6268c49880011c6a019c07980ed01ea3ac46ea8ef30176004c76a83ad02c216bc19b8e88809f000471a8049147a1984b5e83d911f6012c02d8071009a3ac40278ee91dde395476c8097082e18fc95a8ed4809f03f40008e352d7a04441bd83e71daa392474f404d9b760b9416c82e705be3b5474f8efb1d125e5c13c979f078601cc1914049800238d4025805b03ee07fc1008e551bf63ba47778eb101e601c417282d905ce0b7c76a8e9f1df63a2413c83fb283d007e0038e71131a23ec0008e35003e386c08886432efd01163348142808703b40ec8dd4803f00fc4cd80071ce2007c015c1db1ca9007e47e80011c6a012c38c8717158e04645288669116e3be47788087011e022c6fd8dd50bda03e406e401583da3752003c99b007e00540038ef70c86003c70d4007934624f4011899f11ba26344cd803f000238d4025805b0e321c5c00f8ef3000e038c08380fb020201c47588dfb1baa047417282df2e26022474f8ed51d120c5c45b82730222386a003c01f1de6066c4d1893d0046266c4d3803f000238d438b8715004e3bc43bc853f1df216f42e1800729ce37ea013c98d1346000471a804b00b61c543898e4705aa01c407580f71bf63ac487b84cb08920bcc77d8e9f1daa0654744401f8336268c49e8023002a18fc4cd89a7143e000471a87150e26042402986b52f0e0b5442a86610eea050c77d801f1de1008e0008e350e2a158c2b085650ab23bdc7798efb1de2066c084801fa7de16049f980199d3e3b5450d8e88802b263447d80011c6a005434f8e1a802b266c01f800f800238d402587190e2e078c0e88dd51caa022c08c88b6800f000471a804b0e321c5c11682371caa37ec08c80bc8003000470d81e5000d0006007800700ca39540008eed007e1c6438b8113002a08bc6fd8049011e22dc4cd80af1dee01b431f978700023bb438b803f001e001c0328e55022600541178dfb00921c6404788b7133602bc77b801913621c54330868102863bc200ac00f000e019472a811300023bb402d871529d2198400a89a902863bc43408ef70c86561c0574015801e001c0328e5502260004776803f0e321c5c4ce80af1dee1a04778804f1172003604581e91ba9001e003800f002a395411e823f1dd23be400f8e1b0e96008c330800d1de1007e00380151caa08fc77c823b1bf60004776801f1dee158c738805b00d6267448d8a84802b0004776801f1dee158c73880151c36190c0359583012d00560008eed003e3bdc2b18007001e016c38a874b0cc200546fd82471dd2009c011c00f0e9639c401180f301ea3ac403b8ef28047003c3a586870cc20004776801f1dee158c00381f51ce2016c6dd87190e26008c1d6862707163a241e28ed509ae0b84aad8268802b003c3a58661002a3be40008eed003e3bdc2b1800703ea39c401f805b1b761c6438b87130092039c01183ad00be3bc4343838b0c4e0f147448ed505c202a200ac0011dda007c77b8563000e39c4007805b0e2a09246fd80151c361d2c3308689004f035c77889df134e0a7200fc0071ce20004776803f001e016c0c8802b003e39540138ef9049237ec02480e7011e04f2013c191001e00ac00f8e551ce21d2c70d816f021e00cc00381f500023bb402d80431de24d3c2de81291bf6091c77481c5004d010e02d871305a218fc357402b800e07d473880011dda1c5c38a87130cc219fc3408ef91de2156414e89a91326267447489f90a36163c0068e55005637ec1238ee90086223c37a40439de216f42e093711de500ae07385f2801b000477685590e2a0a744c989f9000e07d4738805b047608f46fd8ee90b9a073a003ce71001e001c77b96ef17ca395477c81fd0681001e0078da51c360004776805b0ac6190c035899d131a278447d869d012e19849848e548003001c007800128a20494a748dbb0c6e0c8a000c0451d62016c7388001123e133a000c00700023bcc0078717135a0034a318be50cc21a0477c834f1de100364d6800f000e369470d8e710076000477980451d62016c38b87151dee159c0068ef1028e150476a86612be900360008ef31dee159c4e6800d001e001c6d280451d6200ac330942b0b7a291a015cef71c36395408996f30c7e5e342da81f2801b003c0038da51c3600ec0228eb100023bcc07b805b00ca504cb7793091ce2) (q (ReplayFast.packedGroup 6 0x4bec19940159caa01b40458dd5008623cc485803f1ce2000471a81f71de603d40038eed001a3bdc3cb880f103a195c2da81ed2f1a386c7788097002a1924035866f13a227ac92886bb256a06b476a812f0f3101b60008e350232012c38c87171172010e48d803f1ce2000471a81f71de6016ca21403f800e3bb40068ef71de6000471a804b00b61c6438b819b03ae395408c81e91baa00e4078808b117222dc47888d9008637ec07d805305aa00fc4668e1b0ab65decaa1956d1de1010e0008e350232082c032403f8e2e1c640008e3503ae395408c81e91baa00e4025808b117224dc77980f1001a3bdc02d808105aa233402785691df5005638b8715016500360008e35002a39c40068111023206a470d400d9de600547388043007e011403680011c6a08341058ee91bf6159c0008e350096016c38c87171bca3b542fd89df001a22da036c03b0072085470d403f8086005473880011c6a00fc6fd820b008b075c72a4043802a39c477980431c36000471a8045023206a2022cef3002a39c40218e1b008a37ec01f806d03a209dc72a403f800238d4333803f1df101b60008e3500961c6438b8a8d11fe01b445c40459de6005473880431c360114032806d80720852032c0eb000e3bb40008e350096016c38c87171172012447f85bd0b86054477886612855011602181b11c35010e0038eed000238d4025803b0222011477c80430cc219a401f8ef11bf650ac07585bd009202240478dd503a63952024c7190e2e499a021c0011c6a159c0214045800238d40888567000e3bb438b87150cce5a4451e9289036618fc4818ef12f1a27342c7966f1bf6217c42d8ed52b363bea00acef30ace000471a80f5002a386c0228ef90cce080c03240458076001c77680011c6a01146ea804900ca19a4778806d0c7e16d4bc6406d80025d9471a4065800238d4021ca3d0086241a024c0011c6a07d40ff80491bf626c4a9080230bda3bc2022c0011c6a00ec022806503fe37ec01f804280cb000471a81110076012c02d87190e2e098c48c88fd116e28f4044803f1bf5011602d89230092098a021c05b070500560008e35002a07dc015403f800e3bb40008e350cc219a4b6f8ef0802b005477940238e2e1c543348540802b03d42b3801501260ef43ca81390d2a001c77680011c6a36ec33086691de24a9cb15952f1022320c39b80c0802b001c32e8eec800f1c5c3898007002a3bdc2b180af0a36386c03280151dee001c0578e1b000238d438a81db1caa04640f28e71004e00fc0118ef0807f5bfcac980448047008c00380151dee02bc70d87170e26158c28d858f03ca39c401380011c6a076c72a8119007e012c02d87190842562c6fd86151baa10ac047810b117222dc75888e7119a236419d83631b99008e00380151dee02bc70d87170e26158c28d858f03ca39c401380011c6a076c72a81190e2a16f40518ef1084217746fd8ef90cce545200ac0070e2e1c4c0218ef300da39c400a851b0b1e1d4200ac0431de601b4738819b0212014c16a80151c3615942ac80231df63bc449b858127e624ac038ced502c23a22036c0431de601b4013c001004e38d2036c0151c36010c779803f000238d4025805b0e2601b476a819d017652b4758885510ca03cc77d88050aca0972036c0431de6001c38b871300e23754036858f0a36159477d807709da106475840778e2e1c4c00380711baa01b42c7851b0ab23bc40218ef3002a386c0008e350222558448d85110b9e37ea036c0ed00863bcc0008e35002a386c088803f00da1564778958f08423ac46fd84ed0a221452038c0432cae3bca036c0011c6a012c02d839d2b1e3ac2021c0151c36001c38b87130ac2146c2c98dd500863b540f48e7100da000471a81f703be3952036c0f50e2e1c4c00385610a36164c6ea80011c6a077c72a96272dea105c0d7406b800238d407a86612d75010e38b8713000e158428d85931baa010c0f48e708087067438b8713000e23e431f80432a9a3bea021c0f50e2e1c4c00385610a36164c6ea88f90c7e00fc0008e350096016c38a940f10aa048417382e31d625cec7444015800e00fc38b871300863bec2b2851b03ca39c400a8ed500ca000471a804b00b61c5438980bb1d620b9c079807113fa019e4028772802b079473887170e26001c0218efb0aca146c0cb803f000238d438a82e900da3ac400a8ef30216148426582f31d3e3a2442e8a1b0eea27f449f4043832e001c01f87170e26010c28d858f00ce3bcc1e78eb100d63b5403687511ce101b60008e350096016c21c406b90ca5aa2033c7130e2e001c02180150a35019677980158b260052021c1970e321c4c03780690ac215647798ef1079e3ac400f8e710046042449b93f312563a2414b83210429007e0008e35003e009e0fb81ff040639546fd969f1df1007e00f8dfb298e03fc76a804f126a151a00fc197079e3ac40008e35003e14049f78ed507be3a7a00fc7190e2a04146ea801f1d3e0d4c26e82c0803f04146ea80890eaa01942de80cb2af623942a38ed4800f00fc0008e351346266c4ce898d127a239448d88fb000e39c400f806f00d2158c2b085650ab23bdc7798efb1de2009c75880431c36013c07f81051bf637540ff8dcd2eea0d4c2de8e9f00cb5b6c01a85e8808723f40008e3500961c6438b81110086) (ReplayFast.packedGroup 6 0x64a44488a22809f343467699291a0900ee1cd81cd11021194adb87b500760c8a026c3010511012e0ee853280935874157404582025492012c0251bea225a021ca31101500fe29d8a0f15d500f63de808c80771b1402b403990f621f411a4033860a0332016c879081d00ae2368364804f1f8c1474023806a152200fc1bb0aa9006625b801a802b1aa40af8690802721dc9f4400f90ee1332006c4b9095e2fba003c3592dd9000e3088052800300340038eed0032009c73885a7021218542de80131dee00540008e35001e386c088800300961c6438b871503d2375400f8ef10a8a26a445c808b0089007e00685dd003e3be200cc0011c6a003c70d811100263bdc00a8a8d11fe001c776800d0e2a00642de80a31de2177477c801f2cba375200cc7170e32000471a800f1c360444001804b1172001c776800d29b2375404480231bf5004e0068013003237ec0038eed0047169c9b84013801a00646fd80231de2004c6ea80011c6a003c70d81110006012c38c87170e2a16f42f18ef90cde15144d489b11172241c0458a3d1caa07d418a401980463bc40098dd5000238d40078e1b0222000c006804b0e321c5c38a80e5011222fc45c893d135200ac2de80490a8a006429f8027029a3bec0378e710586066c08493ef1d3d00ae38b8719000238d40078e1b0222000c02580131baa022445c88ff11ce22dc0118ef1001a016c0158033147a5af46e686610a6e0f6451582d505723a7c16593bd005a3a2402682e11d6202ec76a4033801a000471a8003001e386c08880131baa012c38b8719011222ec46e80271ce22dc4ba2402b800238d40078e1b0222000c02580131baa0224072800d0092009c0154023802637540008e35001e386c0888003001a001c776804b0e321c5c27f973f1df2007c2a78661004637ec0448219268d008e01980071dda13fc0098dd5001a5cfc77c801f0a9e19840008e3501fe18542c7802303ea083c3238e548067004c6ea800d000e3bb427f973f1df2007c076802ba66e39c2011c00f1c36000471a805b147a2c7447f811726a639c4bbd8eb71ca9007e0008e35001e386c0888003001a012c2de85e11bf6039404482190091006638b87150abe14fa009c00d000e5974776400f800e3bb400687190e26008c0cb865b0056003c6ea85ab020a004c947853300a63a24019971d2fb60c5ca3e82972a6a013a007c0071dda008c32d8197001a000471a805b0e26003c75880bb0216148426582f300323b5474f8e89126e24f41f1892b120a5bac35783ad0cc205240878152801f00e403480071dda008c32d8003001a000471a801f1df6157c77884ff2f1a5cfc2c78ef9007623649a9800f1236045c738403b801a02ac0ad808b1bf6026472a401f8056008c0cb87190e2600ec476801f00a6013c17b89371d1224ac2e5403b807201a401580071dda008c32d8003001a000471a804b0e321c5c49e8931009e042407f8e711bf6009c044803b1232007c47488bb021e5f6c0d38ed509da0c3a00fc023007201a4015800d021239c400f8ef1004e03fc6fd80071dda36ecbba8dcd0b9a0d541a98ef91dd23a7c93681b90cee0c8c20080ac807700340038eed0056008c49e804f01fe37ec04481091ce2009c498865b0006000471a804b1b761c6438b88e5116e373408783532fb63a7c0d380b1254500e601580230006001c776800d000238d4025805b0e2e1c5401c89a7126a006475880ef119e287c01d8efb009e0424738801f1de201942a0403b80561c5438980668033008c0cb800d000238d438a80bb0216148426582f3003100e601580230006001c77680011c6a012c02d87150e26285c46080ed01de39c4758850503723bec42a87748057001c77680230cb6065c00682d50a423ac417282e705be3b5477d8e890e6a2c22011c00d000e3bb40008e351dee0054a238ef10aba008c0f289b11ce2241c563802a802b198400680071dda000401f8e34800700340038eed000238d401d803d00720184031805d1c363a246ea81e31ce2009c0098ef7002a18fc0018661007f199c3348ef9018a3bc200ac0071dda003401d8e1b007a3a2401c8dd500263bdc08285ab0e2a2bd40008e350bf23814a1d85332a1e3bc402a868f1df619a476a881110c22bb2009c105032e196c7028052801b001c77680011c6a016c6dd87150e263bcc0068ef7007e39c407a8013007600f401c80611c363a246ea81970cb6076472a81f72d76510c330891d0d6226ac42a84fb1df60c2427440139de600fc73880f5001a3bdc0038eed000238d402d871700be004c77c80151c360444b7082630c7e246448d891f134e23f449589cd055a59f47788661008500560ed801480cb1984936401380260054121834100bf004c00a803f1ce2003477b8ef3000e3bb40008e35102e1e4c407881d03ea08041018ee91dde3ac432b880909e60664049805f10aa192449089d1144e297444988b480bf00fc738805b099d010e27f942b2f1a16f42c7938330b201bc77d955d2f3e01c2009c015007e39c477980011c6a37ec0ff81db1c36044403280891baa000471a8111007e39c46fd81ff1de603d40038eed001a3bdc02d8dbb28865b8448c891b0c7e269c47e88f32cfa004c33083ad00be3bc402186ac80bf156c02f4043a8564a9cbc6962b2a5e185c2f5972f0b6e)))) (q (q (ReplayFast.packedGroup 6 0x122ca088599098e18ba031c06b18da336c6ad8477091600043b88c1a80bf07d431f85d9064a49dc36f86e931ea316c24581aa802718fc025801d0922018c6818d11002600a4b83925d19ee3434374805e8027324431f85d9092234443e686210da6345c3f0884b0106331403d83050b62021c009883b31c1021e38987151a1a1224687408389a60e240db8497042e4fe2031c491009600740318083010e02242699869071102264548d7c810f188492e88a91b2a337c6568713107611b455a40838c7e176424887cd0ae621dc6d48d83196601dc672846d060a4e6c0008983145236143f187df1b3635942448da280ef18fc6d484d303425f944f889b700da366c2c28d850a2e0c6a036c7cf02f9018e31f85d90922012c00e802928b607d4c6f925d098e1e7c2c688970dbe49dc6bd8c1b2e0e4d8c6ad404b8c4218fc00e8d2f00c6332c676846d060a012a031cced091618fc69e88a91a86018c92e988e80c75b5c69e98e3003a34bc01497071a4e1dc4602404b9a7a22a46a197070052620c693401d81061b64049801d00c6012c033806d00e322a4638406d8da61b6c1af80b92dae510445489f1178a19e46ca40678da6363c0028d9a809749740f5848b0db21b4c36d97050bb2007403180830cc25b5c43d868d009650ec295939d00da019c1a0808700ee21ac03881b480ef1b4c43d843107f201dc3848252810f198404180630db2176400e86d30db65c1492e81eb2dae1a34a1d852b091621ec025939d00ce0c2c03682ab07b207c40f78401080611841e083850452495430d816d1d0a13c489296f521b5019eb6b86d310f607d4378870d037a0e140b24063803a1b642ec80830cc25b5c369887b00520c940fa86db31ae043403187cf322249743469705091614ac025943b070a4e7423083c10816067a031c6d90bb200a403386db01265b5c0448063293a2eaa031c0890db2176401480670cc21b4c0fa98d7092e1b6c00e80930106018c2369807010e315a044c6d90bb200a403386610da607d4c6b8497003a5b5c5de8c691b0e02dc03140678da61b7c37286ef258e355a031c6610da61b642ec802903ea635c36d801d0126020c03184c103c1018eb6b80630cc21b4c0fa98d70db6131c2458229070a02240338c9918ae04ac69c40898da631a46138d8680cf49dc92f8c6d0a5a32aa00ec6d90126176404186610da6124436d801d005207d4c6f925d00ce1e7c44b86df02aa0224045858d19bd022e04984910db6176400e925d0cc207d403398df0f3e225c36f86d302aa0224299887b021a0dd4045808f1956017c64c408f81261764248925d0cc221ec0fa810d00ce1b6c299808b0016219c3af86d331be1e7c44b86df02aa1ee4b6b814d011e49dc66d8b75070a306c0d08e3106021f946e2408f8126124436986db31be1e7c44b86df02aa516c24b925d1996007c1e88c05087e0c041448d3a81171b6cb6b86d31a6a361c6538517029a0e1487040898cc21b4ca41846d000202246c382a7194d0226182980714a6326200ec4910db6024c33096d70da60d7c04498e30116363c5e5837524ba366c28b805f003a14cc1c28ce508da479a02fd25f13e226dc28b82bb325100761cd86db06be1b4c6c7857310ee5b5c5e584910bb221ec9b386f132ae017c9868c230f5a0c4c6598b03114e368c00e97dd0046007c31e408b9152022636d835f0bb2124442a80932dae1b4c5e28afd15f236246d486e3288227c44db925d1b2a145c3f3831b3251021e3698305016e361c6d68d38810701ac04185d900223442041c6d31a0a01ac36d8ced0c46344400880930106345c42494410aae1b8c4f7849713b24acc2be807a810701ac2488d110022024c36d8ced0da6341401486e524ee6382040c00b296501c6b6b807080ef02141e084a301aa093a038d2550e7d01be63888a918ed01b6041877f085e21b41f286ae80d7014462640698c3e20ec0164067adae124414140659b522f140328d9480a31b6425380510db65b5c1d68029173e33b404987cd0da634140338d0d00a649746888d0f09161c543ef8cc5060a603a033c6d31a0a129c02886db19da5b5c5cf8325052606ac6ed848b03463312028d2230db601ac0338d1700a20d0468286eb19da343414999290925019eb6b8b9f0db6019cc6e40538f9e014a033c6d900a20d0468b86eb19da024c31083c900d9014e034978d0b590146c6e86d90126014468b80672dae2e7c68887c131b65b5c5cf83050c4220fc1c884a7075a014c2b98d0d108e4fdc6874051adae2e7c68b8067088611c467b8d110f820dfc0284067894e5b5c1d6806f17523324369930d00be1b6c6858c9709261b646018cf51a4a21dc1c7883f0c42019c18087e50d1615cc7a986992f1a50c4690406f80de01b4686406fb1ba1c8cb6b86b700de1b8c3388b9f198a340c986805f1922622c5fd82291a22343cb69830109760a22037c72300d60a4c36986db009e124a036c629198901aeb6b8b9e80d31dec3ad962112fd017e0db935080a31fb402f40438fc601440214067800a3472032c49f016d018eb04895480c3004421f405f860a15dc43a95e131724ca45308c3a80bb12cc02b4021894e008202dc301060e2e4202bc057130627c41264057860e0d6a02acd310e21014e38985170ae61f14182862110f214d414981d51402) (q (ReplayFast.packedGroup 6 0x1ac03180cb00ed033e01b806d29220212055c037005e635c017932f011601b4044807700be002cc39836f292238841c280d1010900de01b80ab019e22bc44d86ff068200bc44c87f7265e33dc5fd8d0f1a06032ca488c90819f226c37f80b5843e0d0201bc02f11321fdc3d6889b0dbe4cbcc6b80ab036e4c4499a84bf0622119c1c2822905a60e3401b8c1d1b3a32b40688d10806f21cc00588af189a341467b8c9117f6343c68188390c462664053402f806e00bc055c0c919bd00be44d8705068200bcc4d866111321fdc9978d89183a00f6688808b1b3a357c57c802507da0892017c0373136226c38288990fee00bc0088093007a01e65fd8041915e017a01ec041068100be44d87050682626c44c87f7005e020c5ec8c5b007a31a2017c89b0e0a0d0436f88990fee626c03c802f012600dc020405780ee4c9c042404189660102017c89b0e0a0d0402b8037313622643fb932f10fa0eac9e6862b0bca02ac2f792c3005e33e421897ff01c202d203cc05f182a1ef423985b30346132404986d71809015e44d870510fa012633f858a808303240208bfb19ee015c6824041915e039c0314037a922226c01b867f0e0a22643d680d310d500de020822103ae22643d6941b2922626c01b80e300360e1201bc0490d52226c38288990fee010411093ff0f5a117cb0e879f00f200dc1a04079a83652447998347019d012644c87ad0082117c41787f704425874a0d94910f3e4cbc433886b05fa095403c81df0091010644d870511321fdc3d68041090e0e14067886a81571544347407990ce1a3ca0692c32f9500de43e83cb037e00dc41788990f5a506c3d5889b265e4f3443588690cfa142c10f80ab1d6a585c00d936b06f201e2079d2b12966096c08640f181de017c24d806c81df22bc60e849b19bd01f624b970b00f9000600086ec81db2e7c0128046816f009405b806c81d71dec43340e990a2265a06ec3411b2a30746af8d8901ba337a073c06d010e116402f40e5838600ee241803a804b0094a6940e384aa4f3402540df837e160a012c0df01c611e423d8469115e31c45e284812f5e0f44bd583410a4a087c0ef804b004a4b1c44b9577259a56ea071c0df08f211a40e188af114600ec23481c309c6027c640821f30e62cea06fc8af08de337a034c71300d101fe03f86a90a4d03763e1808c81b70a1c19440d788e620e41c8845c80ab01546fa40d58c46602a067d4912836166406f9271019e034ea0999132821034625097e6819f08a403c8340819b09b43ca40cb857a1fac06940c9998a22bc03640c5868236243748d5e805300a403640c19b1210246be40bd9abe367460e82ff1af902ee6ca8bc51be2022a05cc7eb109e5f1a05bc46f005100160028738816700140e540b1800a62fa057c005042502ae00291488153001480640a5800a467a051c00528fd027e00298a4813b001466c409b800a366204cc0051929025e0028c8881230014654408f800a3002045c0051b4d02260028d14810f00146c64085800a32c2041c00518e901ee0028d1e80ef00146d04071800a2f9a037c005193d01b60028ce280d700146c04067800a331a032c0051a81018e0028d6280bf00146104053800a33ea028c0051ab1013e00284948097001436e4047800a2f22015c0050fb500a60028bc908da3452007c6230fe21b84007880f103e099a00ec57728f2295c5278d61008d004e11a800580260014b6b8bc48027124c36d863f003a004c00296d70da62ef40148bab2e0e2ed49b18b72803b007400296d71775004e00980052dae04c45cf4013800a5b5c5e5400589261b6c00980050c7e00743698d051af234d466b8d891152363c01497071aae00ac60a4013800a0074b6b86d300260e7c1c28d791b123054245970706021f9492e8d570c26361c69a87cd0c063b1c2ba4013800a1b4c682800500261b4c05c40138da6363a002c63f0da60014009804b0982442ca2d404b80262fe4002804f0742012c00e80511b0636a4245807701a2308c63b81a106021f9423b8001125d0146028848518a9013e5fc8013000a014c31f801d0da6340c035848b261a52c40368217050e013a029c013000a012c3e685730c424c341a082170d7627c44548c1d060248f43f784408027017c002863f003a17640318053002601aa029c04b000a017c00e806308a618fc2ec96d7300e0d040b4805309220a047f9809f0f9e179c2d6405382d218fc2ec96d70da601943e780532e0a49742fa809f008207ac04282510d21019631f85d92dae019c454806518e1018e0318d0280bf0014025863f003a00a402f8d03300e335202fc63f0bb25c1c009806b300e33445f786e9275e5fd4a714013adae21ec30c842d31be12449db87cf0501001602587cd0c7e15cc31088772dae1764009806b00be01bc23b883f000a019c65987cf00a60e3c6d48da30e2a1f7c461884f0d3250f44da828729960c6a002c04b0026017c31f85d9000a01ac3e6857310ee5b5c0388d95195a307402988a71b3901c600988a900d501be037806a800b01ac31f800500e220ec23b8535052628244a689652c2a54645f140638112360a02fc01300d618fc2ec804b003a00a4192980700be3354632848b24ba06ac6bd405f80d6601c0fa863f0bb20c943e696d70da65c1c02f80630f9e639c92e97050bea) (ReplayFast.packedGroup 6 0x11c01180c3013e0f44008801f0dce219c814875f009a01da011c02f0982021424b85ff0906020c00d838f082a0d34075809a801322bc0094007816600bc2618341000622542608497002602140048083082a006c00391d5248e08440ab816b0381001e01784970982006c2618881000e0124086401b810a020c20a838f0fca01dc02b8761016e1d7c04d8591008d001e01784c3068222542608881000e020c1a0888106460e9c22a80ad0eb25f743af877d01364e6402382af2d66011420d4007905e1b9cbd9886b0b32549420d80d9000e5fca004c0b3005e13040428003092e004c1e897ab0dce011c43383010ebe0a2403b84d307a20044362843e800702cc009801b001200440014009816600bc261801300b222bc1a0836f112a00f2001c02f00260f44373886b086610d443386cb098222041e588950daa008c31e85091ad200d4004804b00061f44bae97150afd0166059801b00260f4437388670ebe1b2c01784c111020f2c0d086df00b21b5400880231922340c6828d0f326259b202cc0b3005e130c1a0801b00260f44365861d08b6068444a86df092e2204b8383871a0a33dc04986bd140627c42d189530032218c5cf401b816600bc26180130592225426084970386006c457836f010a021c0418415071e00f4005806b0256026c433875f0ef6015a01ec1c3010e02cc017845b0342125c4409707070e018c0498a032fee02c41808019008d006e0e180b3005e130c00982c908b6068436f8881007a5c1c1c38d0519ee024c00e8a030036168a00ecd050112313467b801d173d00f60e180b3005e1304009800b03421b7c01784971a0634140448c91189a188c43b966d10a220e4053838f13de291468780eb1a1900e6648814d1a05004e02c80930072034c00981f500fa02cc0178039098232b460e92c7054a50e46be8d5f0196367201cccdf00fa02cc017887d002607d422180390c561a9c23084c6807301f40598039258e1b7c009802f092e02ec0458d11004a030201cc01303ea02cc03e887d021a110c017849701761adc3858039287263d40668c1d060e00f405780d51abd03060d180c081af21e419e40d3843e004a060d263089e1e446c540b7909e10da002c0b7000900e600980bb0dca1ba46aa4015872a03a2009c0c106820164059803900261c14c9298e532a2005404980c5a85a4f341c3859b078a58fa060c3410026022c05d80c51a7a35f431186b7324a03049c589f52652035c069948081af022c4098839110631c4c3a8d1119be050460e40c580b202aa05ec4c7005d01f6688807d1b5102ee6c486cf00b2024a05ac1a30b6611cc1c887910f1e11444c397d280fb228c04540598c7e17640458837016a337c0098c1d00fa031406b80e3312e0d042598d11004a02ec5e2838504521f2c5f8805923de295c1c6804f03de252c21680db07a502ee009807d017a0c5c045863f0bb2004c06b80b519be307403e8837312e0d0425980bb1afa3444012830715fa03741c68397072231c4216848d0da24fec07040e381ae01f405a8cdf183a0c1c009808b106e1bfc1a084b31a22009406e839118e21b141bb40e19b2a0a5469e40dd81164c8c36883a481af01f405a808b106e337c60e8cad095a0e5418380d70115031603e80b519be3074183808b106e03146568395095a035e36883a51a22009499140c5816a337c0098c1d00fa625c1a084b3017635f437780bdb132357a05dc08b088a31c436883f680fb004c05a80bb0dbe02f4c91808b016a02ec36f8d8919be30741838341018a01f406b40bd8dbe307466f8cad017a4b1c06240bd811664940608d11004a04ca05dc0b519be022c05d8d7d017a32b41988d10817b362405a8cdf183a0c1c009808b017a0d0425980d794b6034e0128d10817b18fc2ec84c5005d02ee6c48c1d002602d466f863f0bb2022c41b802f2e0e125c6af93af13ea231c9948a5929822a0c6388bc5017632b4262842d0732618c06e40bb816a337c04587071a2102d6009863f0bb2022c41b8873292200bc65684c31a220d0405a81c301ca0a34c4c8c711afa0e3c30f83ef017a1c4c8148d94816b022c31f85d9005e344401284c31b1202ec6388483073602d41a08c1d258e031440c8d5e816b130c05a40bb8c42022c31f85d91a22009460e9491195a20dc439838f082a10a46ce87f3287240a436f80bb157a006469e40cf805e02ca066c39906ee52cc216840d0ca2127202ac77b28625f741ee942b2c421cf201bd56700aa03f46fa4023804618f41e8402f819e00bc06680371afa22bc68140cd819e22643fb8d5f115e33da01bc0cf006e110c01788990fee1f7444d86df265e21540668c1d1b3a0f1c29d80d3139e362431180d70a0e31c2069c0cf10aa4cbc44d802f006e03346888025088603bc6ce853b11321fdc1e38c1d0fba1b7c43e834101e6031c63883911072530404a8983130226141b484f309de0db44e08a1130c22454111934d0ba651ec3a440cd90f21b7c00587bd115e2fec68783070a7657ec2bb8d050dfe0d0425980cb19220334a60898312a627042ea40cf806e21e4221802f11321fdc44d86df265e017c183806b0116022403180770016289450680f100ca0214a598083015e0e4451f898108fe02ae36b8092806f00dc44d80ab0dfe0d0401788990fee4cbc02f80cf01a3))) (q (ReplayFast.packedGroup 6 0x7400d9925189a0d040d188390992521436f8a4f13d6494427b84972e15006e005800d0022022400b801d001200c400d8341189a33dc41c94852972293c681925131ca2fec9d08c908037068c67b86e90992313200bc00b00063312004c0091a090056446802f07462fec1ca8df3060e005434c8d0332a2343a006c0090095002e0518d1680130294c7486cf0062022404980a5004200bc00184970192002c6668b050012295a005c0310d9e16f430980a50006032404480930c0615bc3f18873001614cc68682cd0d26123c2238d0f227e1b1ca1c400b80621b3c0528003011202bc002802110fe024ca2782a900565e942868d0f064662f465c838d1a0661844da40098062029400180c901121f8c6e0830717f5001e003800907b2007c0444009800e13140044007800e0034036806b010a002cc9286ff00c6017c0448a0d287201da005c06d010a0e5443c800700d6003401280310f7e0d04257814d002e184c031856f0fc61bbc0058e3d003611ac7eb89bf137a2714956891726ca10ec872822329ba0c1c019400b801657d40544017b13200360438007001a01ac37286e106826494031400d800e01ac04280790062001c006834100da649405888510c4615cc04e800b0f7e1f94183802100c6022401f836f00ee1fcc075809b0e26344c02189db267d00362b9806d095e21440a6922500421c9400b4007800e0034c7283d9003e023a006c06d000e5c1c30980b101120f6400f803706de126c38284c502d247d403a8256800f5c1c30980b100621efcc5e809d007a00d41a084c7007600340368f0300be1f94183843b00c6001c043403580be01b401c836f006a021461c995100ed00e601c8098807b15bc2b980508077024401d806e806b00d4044403b812e02340384039819e649401887bf00ce014c2b7991f011e0c1c43c84970fe601ec4f9880501ad00d62098035003e64940588613006f007c042806d00be13140f3836f093647d41768ab8806b00c41ec8415010601b401a8341006e62f40434037882a020c00880930932068cc4089f526521394a32403580220564025403180ca0904009402b89d61292014c00f005d009e00180a4804b1b44c4c8013016222bc05f401f8166004c4578013000603240128013003e0d04042805f003614f44a792432e12020c2228080804b004c00f834100c6021c001806d00ba017a011cdfd0125007e009801f004a00bc122849700466264001887d0682104c1fe83f507f60f04b8392c70dbe009c0148469115e01ac041806d010e0e442a54029915e017c041806d010e1f941b78391034612ac05790dd03fe0252013d2c70dbe1874b8382fd1386000c3fb887d06820e145ce92db004e22bc01486d7089a017c036808705660192014c11f014207ca013c60f066a0cbc2bd8587050a01cc0254025a58e1c04005886680475c1c040401f802622bc042401d804a08aa00dc05f018e018a00cd9250149003e05283410006131400c88af001e1fcc1bc807901922e7c11c8c90801f22bc3de8003324a225cc8f86ff1a0601e40648cf7173e3244682885100b611d400740198042131400199250032647c005806b00be0324023808900c602140088867141a4e6c0498077130201a43bd809a8033131400187f301120324014807700be2b140424009805e0082001c00300120104009400997f6000e059802f0982130c00192c7287200241a0801919ee343c64880cb1a050066059802f098600241a08003112e1eb43cf9439258e130424b801319ee343c64880c7057a006452583610452121c98580372536184c05f900a80331d7cb69873b27aa0a8406f94088013000c44b87ad0f3e50e405992c7005e130426184971102004c1b780090682018c042801b00ee031c06883d100fe3cacc9680c50c6e1d7c04d940902fa06fc2584007937a519a001c003016600bc44a86df0982130c24b80130682001c1b78371045202245688c912f561ef46268839071e006414686fd0822340c67b8ced029a031c065846b1a1e20144df89c5241a26949b289171a1a1cac39694dd0446144c9cf4019805e130464897ab189a0e3c26183411a0a502c1d383a90a9a009c6764007816600bc26183410006130424b8013000e022464887bd003e006462683d12f561b9c4338b9f0ebe0c040268d0f0ef63434389803b1a0a251c67b870100c1006600f80b3005e13040038c910112130c1a08003112a125c4408013075a0e3c00c8385173e0c0423e801d051a1bf41b58173007233dc01190dd018e343c22b8fcb00aa17c4368802a803b02245cf847d005e1304648838f10720eb436f8d05003a340c4289481029e02ac676401dae0e007200cc0b3005e13040038c91071e007c26183410006225436f80132816006467680311a0a009e01a970719ee031c9b18027012614340a283ab113d00d601784970016340c43593b3082625ac4f74031805e130464884c30682004c14686fd06d605cc6818613017e21ac0a6821121c9007e0dd8007016600bc44a84c100260e145cf8031003e3132018c30100623244044802f092e0e3c23e80c30bfe008c68780350ebe1decb068d0c806b21bc983875880470a2479080b8803f00bc2608c91092e0f44008801f0dce219c814875f009a343a003c0b3005e130424b80130012021400381bb070a) (q (ReplayFast.packedGroup 3 0x26a000c00b03ea011c002800f0f82013c000400d814a024c00580030dae001a005c8af0013002c68286d10011002e00b800d19ee002c36b80088017002c04480110a3200543de8093110e12f452b8a4f24a22fec6f993a10e2a2d7c64840118112003400580150022006467b802100521ef40114019801a022400a800908c633dc686812d17f500560068019002a33da00cc08908ea03b200ac5770fc60224441800b003a004401080090f7a21cc23180931a1a188438980150682023403c400d8032022400680111142345c2ec84432e0e0204978400d8682022462680b5015600260448031001600340088009002e) (ReplayFast.packedGroup 2 0x13004e02940008009003e0f6405e80208003029400180c90016000c00386d1013a6494006863f001200840178063010e131402f87e30c4215dc042836f060e000400284e5089a30e423180770136654438987bb107601ac0168940800b017c18383ed274201dc4c190291a26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42433 : (runProg 6 (evenMask 217) (s42433,get4 s42433 0) p42433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [39] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6605 := (m.poolC false [33, 39] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6607 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6665 := (m.poolC false [39, 51] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h96 h100 h110 h112 h120 h122 h123
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s42433 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z2874 64),Z6947,(R u1 Z4 1)⟩,⟨Z711,Z3775,Z7667,Z711⟩,⟨Z1378,(R (R Z5245 u87 87) u96 96),Z1378,Z1378⟩,⟨Z2031,Z6070,Z2031,Z2031⟩⟩,⟨⟨(R u68 Z169 68),(R u121 (R u117 Z3149 117) 121),Z7121,(R u68 Z169 68)⟩,⟨(R u65 Z851 65),(R Z4192 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1531,(R Z5414 u120 120),Z1531,Z1531⟩,⟨Z2224,Z6342,Z2224,Z2224⟩⟩,⟨⟨(R u68 Z371 68),Z3425,Z7266,(R u68 Z371 68)⟩,⟨(R u53 Z1027 53),(R (R Z4661 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u65 Z1692 65),(R Z5615 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2444,Z6574,Z2444,Z2444⟩⟩,⟨⟨(R u4 Z560 4),Z3593,Z7445,(R u4 Z560 4)⟩,⟨Z1208,(R (R Z5081 u48 48) u112 112),Z1208,Z1208⟩,⟨(R u117 Z1907 117),(R (R Z5800 u48 48) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6790,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z2928 57),Z6989,(R u65 Z23 65)⟩,⟨Z729,Z3800,Z7757,Z729⟩,⟨Z1409,(R (R (R Z5296 u48 48) u87 87) u112 112),Z1409,Z1409⟩,⟨(R u57 Z2089 57),Z6146,(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u65 Z219 65),(R u64 Z3266 64),Z7170,(R u65 Z219 65)⟩,⟨Z899,Z4274,Z899,Z899⟩,⟨Z1558,(R (R Z5466 u48 48) u112 112),Z1558,Z1558⟩,⟨Z2266,Z6410,Z2266,Z2266⟩⟩,⟨⟨(R u65 Z422 65),Z3473,Z7314,(R u65 Z422 65)⟩,⟨Z1088,(R Z4908 u96 96),Z1088,Z1088⟩,⟨Z1738,(R Z5646 u96 96),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6642,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z599,Z3637,Z7486,Z599⟩,⟨(R u121 Z1274 121),(R Z5121 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u110 Z1955 110),(R (R Z5845 u48 48) u112 112),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u117 Z2738 117),Z6836,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u57 Z3000 57),Z7053,(R u68 (R u65 Z62 65) 68)⟩,⟨Z745,Z3841,Z745,Z745⟩,⟨(R Z1446 u96 96),Z5338,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2140,Z6211,Z2140,Z2140⟩⟩,⟨⟨Z281,Z3327,Z7194,Z281⟩,⟨Z940,(R (R Z4396 u48 48) u112 112),Z940,Z940⟩,⟨Z1592,(R Z5509 u96 96),Z1592,Z1592⟩,⟨(R Z2320 u46 46),Z6468,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨(R u78 Z473 78),Z3522,Z7375,(R u78 Z473 78)⟩,⟨Z1120,Z4960,Z1120,Z1120⟩,⟨Z1789,(R (R Z5691 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2613,Z6725,Z2613,Z2613⟩⟩,⟨⟨(R u78 Z634 78),Z3684,Z7568,(R u78 Z634 78)⟩,⟨Z1315,(R (R Z5172 u48 48) u112 112),Z1315,Z1315⟩,⟨Z1982,Z5954,Z1982,Z1982⟩,⟨(R u53 Z2757 53),Z6898,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3072,Z7087,(R u4 Z150 4)⟩,⟨(R Z779 u14 14),Z3882,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1496,Z5376,Z1496,Z1496⟩,⟨Z2189,Z6282,Z2189,Z2189⟩⟩,⟨⟨(R Z333 u87 87),Z3378,Z7230,(R Z333 u87 87)⟩,⟨(R u4 Z984 4),Z4509,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1617,(R (R Z5569 u48 48) u112 112),Z1617,Z1617⟩,⟨Z2412,Z6512,Z2412,Z2412⟩⟩,⟨⟨Z529,Z3566,Z7423,Z529⟩,⟨Z1182,(R (R (R Z5038 u48 48) u112 112) u120 120),Z1182,Z1182⟩,⟨(R u4 Z1831 4),(R (R Z5735 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2667,Z6757,Z2667,Z2667⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z3726,Z7640,(R u110 (R u78 Z688 78) 110)⟩,⟨Z1348,(R (R Z5209 u87 87) u96 96),Z1348,Z1348⟩,⟨Z2010,Z6008,Z2010,Z2010⟩,⟨(R u53 Z2808 53),Z6921,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z2879 64),Z6964,(R u1 Z9 1)⟩,⟨Z715,Z3783,Z7676,Z715⟩,⟨(R Z1389 u123 123),(R Z5257 u87 87),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2042,Z6090,Z2042,Z2042⟩⟩,⟨⟨(R u1 Z176 1),(R u110 Z3204 110),Z7131,(R u1 Z176 1)⟩,⟨Z869,(R (R (R Z4226 u48 48) u87 87) u112 112),Z869,Z869⟩,⟨Z1535,Z5429,Z1535,Z1535⟩,⟨Z2233,Z6361,Z2233,Z2233⟩⟩,⟨⟨(R u68 Z378 68),Z3441,Z7290,(R u68 Z378 68)⟩,⟨Z1044,(R (R Z4666 u48 48) u112 112),Z1044,Z1044⟩,⟨(R u65 Z1703 65),(R Z5630 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2448 u112 112),Z6581,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u4 Z566 4),Z3599,Z7455,(R u4 Z566 4)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),Z5086,(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨(R u117 Z1914 117),(R (R (R Z5819 u48 48) u112 112) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2718 u100 100) u120 120),Z6808,(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z2941 121),Z7006,(R u65 Z27 65)⟩,⟨Z733,Z3806,Z7806,Z733⟩,⟨Z1420,(R Z5305 u87 87),Z1420,Z1420⟩,⟨(R u57 Z2102 57),Z6170,(R u57 Z2102 57),(R u57 Z2102 57)⟩⟩,⟨⟨(R Z249 u14 14),(R u64 Z3273 64),Z7177,(R Z249 u14 14)⟩,⟨Z908,Z4290,Z908,Z908⟩,⟨Z1562,Z5486,Z1562,Z1562⟩,⟨Z2278,Z6426,Z2278,Z2278⟩⟩,⟨⟨(R u65 Z430 65),Z3488,Z7334,(R u65 Z430 65)⟩,⟨Z1098,(R (R (R Z4930 u48 48) u87 87) u112 112),Z1098,Z1098⟩,⟨Z1755,(R Z5659 u120 120),Z1755,Z1755⟩,⟨Z2576,Z6654,Z2576,Z2576⟩⟩,⟨⟨(R Z620 u14 14),Z3644,Z7502,(R Z620 u14 14)⟩,⟨(R u121 Z1280 121),(R Z5126 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1962,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1962,Z1962⟩,⟨(R u117 Z2743 117),Z6845,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u57 Z3011 57),Z7062,(R u4 (R u1 Z89 1) 4)⟩,⟨Z749,Z3861,Z749,Z749⟩,⟨Z1461,(R Z5343 u96 96),Z1461,Z1461⟩,⟨(R Z2157 u46 46),Z6234,(R Z2157 u46 46),(R Z2157 u46 46)⟩⟩,⟨⟨Z302,Z3339,Z7199,Z302⟩,⟨Z958,(R Z4428 u96 96),Z958,Z958⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5520 u96 96),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u110 Z2328 110),Z6472,(R u110 Z2328 110),(R u110 Z2328 110)⟩⟩,⟨⟨Z490,Z3530,Z7385,Z490⟩,⟨Z1125,Z4977,Z1125,Z1125⟩,⟨Z1803,(R Z5704 u120 120),Z1803,Z1803⟩,⟨Z2634,Z6734,Z2634,Z2634⟩⟩,⟨⟨Z639,Z3690,Z7582,Z639⟩,⟨Z1322,(R (R Z5176 u48 48) u112 112),Z1322,Z1322⟩,⟨Z1987,Z5970,Z1987,Z1987⟩,⟨(R u53 Z2761 53),Z6904,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z3100 u122 122) u123 123) u128 128),Z7101,(R u4 Z154 4)⟩,⟨(R Z783 u48 48),Z3891,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1500,(R (R Z5390 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2198,Z6301,Z2198,Z2198⟩⟩,⟨⟨(R u4 Z340 4),Z3385,Z7235,(R u4 Z340 4)⟩,⟨(R u4 Z990 4),(R (R Z4596 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u64 Z1621 64),Z5575,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2416,Z6533,Z2416,Z2416⟩⟩,⟨⟨Z538,Z3574,Z7427,Z538⟩,⟨Z1187,Z5042,Z1187,Z1187⟩,⟨(R u4 Z1837 4),(R Z5757 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2673,Z6767,Z2673,Z2673⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z3732,Z7645,(R u110 (R u78 Z693 78) 110)⟩,⟨Z1359,(R Z5221 u87 87),Z1359,Z1359⟩,⟨Z2018,Z6030,Z2018,Z2018⟩,⟨(R u53 Z2818 53),Z6929,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z2917 57),Z6973,(R u1 Z13 1)⟩,⟨Z719,Z3789,Z7695,Z719⟩,⟨(R Z1393 u123 123),(R (R (R Z5270 u48 48) u87 87) u112 112),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2060,Z6114,Z2060,Z2060⟩⟩,⟨⟨(R u65 Z202 65),Z3228,Z7145,(R u65 Z202 65)⟩,⟨Z879,(R Z4251 u87 87),Z879,Z879⟩,⟨(R u78 Z1545 78),(R (R (R Z5436 u48 48) u96 96) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2240 u123 123),Z6374,(R Z2240 u123 123),(R Z2240 u123 123)⟩⟩,⟨⟨(R u1 Z389 1),Z3462,Z7296,(R u1 Z389 1)⟩,⟨(R u117 Z1067 117),(R (R Z4672 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1723,(R (R (R (R Z5634 u48 48) u96 96) u112 112) u120 120),Z1723,Z1723⟩,⟨Z2507,Z6606,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z581 68),Z3619,Z7463,(R u68 Z581 68)⟩,⟨(R u57 Z1242 57),(R Z5102 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1925,Z5823,Z1925,Z1925⟩,⟨(R u53 Z2725 53),Z6819,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u121 Z2945 121) u122 122) u123 123),Z7037,(R u65 Z31 65)⟩,⟨Z737,Z3826,Z7840,Z737⟩,⟨Z1430,Z5317,Z1430,Z1430⟩,⟨(R u121 Z2119 121),Z6185,(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩,⟨⟨(R Z254 u14 14),(R u64 Z3282 64),Z7182,(R Z254 u14 14)⟩,⟨Z915,(R Z4320 u96 96),Z915,Z915⟩,⟨Z1566,(R (R Z5492 u48 48) u112 112),Z1566,Z1566⟩,⟨(R Z2292 u100 100),Z6453,(R Z2292 u100 100),(R Z2292 u100 100)⟩⟩,⟨⟨Z450,Z3495,Z7338,Z450⟩,⟨Z1107,Z4940,Z1107,Z1107⟩,⟨Z1763,(R Z5676 u120 120),Z1763,Z1763⟩,⟨Z2598,Z6666,Z2598,Z2598⟩⟩,⟨⟨(R Z624 u14 14),Z3651,Z7516,(R Z624 u14 14)⟩,⟨Z1294,Z5136,Z1294,Z1294⟩,⟨Z1966,Z5854,Z1966,Z1966⟩,⟨(R u117 Z2748 117),Z6867,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u57 Z3015 57),Z7071,(R u68 (R u65 Z115 65) 68)⟩,⟨Z753,Z3874,Z753,Z753⟩,⟨Z1472,(R (R Z5348 u96 96) u120 120),Z1472,Z1472⟩,⟨Z2166,Z6248,Z2166,Z2166⟩⟩,⟨⟨Z309,Z3353,Z7209,Z309⟩,⟨(R Z968 u87 87),(R (R (R Z4443 u48 48) u96 96) u112 112),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1608,(R (R Z5535 u48 48) u112 112),Z1608,Z1608⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6486,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩⟩,⟨⟨Z515,Z3539,Z7405,Z515⟩,⟨Z1134,(R Z4990 u96 96),Z1134,Z1134⟩,⟨(R Z1814 u100 100),(R Z5713 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2645,Z6740,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z679 78),Z3707,Z7599,(R u78 Z679 78)⟩,⟨(R Z1337 u122 122),(R Z5189 u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2001,Z5984,Z2001,Z2001⟩,⟨(R u117 Z2785 117),Z6908,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3105,Z7109,(R u4 Z158 4)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4122 u87 87),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1505,(R (R (R Z5399 u48 48) u112 112) u120 120),Z1505,Z1505⟩,⟨Z2210,Z6309,Z2210,Z2210⟩⟩,⟨⟨(R u4 Z347 4),Z3412,Z7245,(R u4 Z347 4)⟩,⟨(R u68 Z1006 68),(R (R Z4650 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u64 Z1625 64),(R (R Z5594 u96 96) u120 120),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2420,Z6541,Z2420,Z2420⟩⟩,⟨⟨Z544,Z3581,Z7432,Z544⟩,⟨Z1192,(R Z5065 u87 87),Z1192,Z1192⟩,⟨(R u53 Z1877 53),(R (R (R Z5770 u48 48) u112 112) u120 120),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2680,Z6780,Z2680,Z2680⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z3738,Z7650,(R u110 (R u78 Z698 78) 110)⟩,⟨Z1366,(R (R Z5231 u87 87) u120 120),Z1366,Z1366⟩,⟨Z2023,Z6046,Z2023,Z2023⟩,⟨(R u53 Z2822 53),Z6935,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z2921 57),Z6977,(R u1 Z18 1)⟩,⟨Z723,Z3794,Z7712,Z723⟩,⟨Z1398,(R Z5290 u87 87),Z1398,Z1398⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6126,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z3259 u123 123) u128 128),Z7156,(R u65 Z212 65)⟩,⟨Z888,Z4258,Z888,Z888⟩,⟨Z1554,(R (R Z5447 u48 48) u112 112),Z1554,Z1554⟩,⟨Z2246,Z6394,Z2246,Z2246⟩⟩,⟨⟨(R u1 Z398 1),Z3469,Z7301,(R u1 Z398 1)⟩,⟨Z1079,Z4708,Z1079,Z1079⟩,⟨Z1734,(R Z5638 u96 96),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6622,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z3629,Z7472,(R u68 Z589 68)⟩,⟨(R u121 Z1265 121),(R Z5116 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z1948 u46 46),(R (R Z5841 u48 48) u112 112),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2732 53),Z6826,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u57 Z2953 57),Z7046,(R u4 (R u1 Z36 1) 4)⟩,⟨Z741,Z3835,Z741,Z741⟩,⟨(R Z1442 u96 96),Z5326,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u121 Z2126 121),Z6202,(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨Z264,Z3319,Z7190,Z264⟩,⟨Z922,Z4352,Z922,Z922⟩,⟨Z1570,Z5500,Z1570,Z1570⟩,⟨Z2310,Z6457,Z2310,Z2310⟩⟩,⟨⟨Z464,Z3501,Z7351,Z464⟩,⟨Z1115,Z4946,Z1115,Z1115⟩,⟨Z1773,(R (R Z5687 u48 48) u112 112),Z1773,Z1773⟩,⟨(R Z2607 u122 122),Z6716,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u78 Z629 78),Z3677,Z7540,(R u78 Z629 78)⟩,⟨Z1305,(R (R Z5150 u48 48) u112 112),Z1305,Z1305⟩,⟨(R u110 Z1970 110),Z5868,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2753,Z6885,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3061,Z7079,(R u4 Z144 4)⟩,⟨Z757,Z3878,Z757,Z757⟩,⟨Z1476,Z5361,Z1476,Z1476⟩,⟨(R u110 Z2175 110),Z6258,(R u110 Z2175 110),(R u110 Z2175 110)⟩⟩,⟨⟨(R Z328 u87 87),Z3372,Z7221,(R Z328 u87 87)⟩,⟨(R u4 Z976 4),(R (R Z4456 u96 96) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u64 Z1613 64),Z5564,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u110 (R u78 Z2393 78) 110),Z6498,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩⟩,⟨⟨Z520,Z3547,Z7412,Z520⟩,⟨Z1151,(R (R Z5022 u48 48) u112 112),Z1151,Z1151⟩,⟨(R u4 Z1822 4),Z5730,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2661 u123 123),Z6748,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u78 Z683 78),Z3719,Z7633,(R u78 Z683 78)⟩,⟨Z1341,(R (R (R Z5201 u48 48) u87 87) u112 112),Z1341,Z1341⟩,⟨Z2005,Z5994,Z2005,Z2005⟩,⟨(R u117 Z2789 117),Z6914,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u57 (R u53 Z3123 53) 57),Z7113,(R u68 Z164 68)⟩,⟨(R u65 Z840 65),(R Z4138 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1513,Z5403,Z1513,Z1513⟩,⟨Z2217,Z6322,Z2217,Z2217⟩⟩,⟨⟨(R u68 Z361 68),Z3418,Z7259,(R u68 Z361 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z4657 u48 48) u112 112) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u1 Z1663 1),(R Z5603 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,Z6557,Z2439,Z2439⟩⟩,⟨⟨(R u4 Z551 4),Z3586,Z7438,(R u4 Z551 4)⟩,⟨Z1202,(R Z5072 u87 87),Z1202,Z1202⟩,⟨(R u53 Z1891 53),(R (R Z5789 u48 48) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2692,Z6785,Z2692,Z2692⟩⟩,⟨⟨Z707,Z3753,Z7660,Z707⟩,⟨Z1370,(R (R Z5239 u87 87) u96 96),Z1370,Z1370⟩,⟨Z2027,Z6058,Z2027,Z2027⟩,⟨Z2865,Z6939,Z2865,Z2865⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z2876 64),Z6949,(R u1 Z5 1)⟩,⟨Z712,Z3778,Z7670,Z712⟩,⟨Z1379,(R (R Z5246 u87 87) u96 96),Z1379,Z1379⟩,⟨Z2033,Z6074,Z2033,Z2033⟩⟩,⟨⟨(R u68 Z171 68),(R u64 Z3171 64),Z7122,(R u68 Z171 68)⟩,⟨(R u65 Z854 65),(R Z4196 u87 87),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u78 Z1532 78),Z5416,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2226,Z6350,Z2226,Z2226⟩⟩,⟨⟨(R u68 Z372 68),Z3427,Z7272,(R u68 Z372 68)⟩,⟨(R u53 Z1030 53),(R (R Z4662 u48 48) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u65 Z1694 65),(R (R (R Z5618 u48 48) u96 96) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2445,Z6577,Z2445,Z2445⟩⟩,⟨⟨(R u4 Z561 4),Z3594,Z7447,(R u4 Z561 4)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5082,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u117 Z1909 117),(R (R Z5801 u48 48) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2715 u100 100) u120 120),Z6791,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u57 Z2929 57),Z6990,(R u65 Z24 65)⟩,⟨Z730,Z3801,Z7788,Z730⟩,⟨Z1415,(R (R (R Z5297 u48 48) u87 87) u112 112),Z1415,Z1415⟩,⟨(R u57 Z2095 57),Z6148,(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨Z225,(R u64 Z3268 64),Z7173,Z225⟩,⟨Z901,Z4282,Z901,Z901⟩,⟨Z1559,Z5468,Z1559,Z1559⟩,⟨(R Z2267 u48 48),Z6414,(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨(R u65 Z424 65),Z3475,Z7330,(R u65 Z424 65)⟩,⟨Z1090,(R (R Z4914 u48 48) u112 112),Z1090,Z1090⟩,⟨Z1743,(R (R Z5648 u96 96) u120 120),Z1743,Z1743⟩,⟨Z2560,Z6646,Z2560,Z2560⟩⟩,⟨⟨Z615,Z3639,Z7490,Z615⟩,⟨(R u121 Z1276 121),(R Z5122 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1957,(R (R Z5846 u48 48) u112 112),Z1957,Z1957⟩,⟨(R u117 Z2740 117),Z6837,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u57 Z3001 57),Z7056,(R u68 (R u65 Z63 65) 68)⟩,⟨Z746,Z3854,Z746,Z746⟩,⟨Z1447,(R Z5340 u96 96),Z1447,Z1447⟩,⟨Z2151,Z6214,Z2151,Z2151⟩⟩,⟨⟨Z290,Z3331,Z7195,Z290⟩,⟨Z941,(R Z4421 u96 96),Z941,Z941⟩,⟨Z1595,(R Z5510 u96 96),Z1595,Z1595⟩,⟨Z2321,Z6469,Z2321,Z2321⟩⟩,⟨⟨Z476,Z3524,Z7377,Z476⟩,⟨Z1121,Z4965,Z1121,Z1121⟩,⟨Z1790,(R (R Z5692 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2621,Z6729,Z2621,Z2621⟩⟩,⟨⟨(R u78 Z635 78),Z3686,Z7569,(R u78 Z635 78)⟩,⟨Z1316,(R (R Z5173 u48 48) u112 112),Z1316,Z1316⟩,⟨Z1984,Z5958,Z1984,Z1984⟩,⟨(R u53 Z2758 53),Z6899,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3076,Z7089,(R u4 Z151 4)⟩,⟨(R (R Z780 u14 14) u48 48),Z3884,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1497,(R Z5378 u120 120),Z1497,Z1497⟩,⟨Z2194,Z6284,Z2194,Z2194⟩⟩,⟨⟨Z334,Z3380,Z7231,Z334⟩,⟨(R u4 Z986 4),Z4511,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1618,(R (R Z5570 u48 48) u112 112),Z1618,Z1618⟩,⟨Z2413,Z6514,Z2413,Z2413⟩⟩,⟨⟨Z531,Z3568,Z7424,Z531⟩,⟨Z1183,(R (R Z5039 u48 48) u112 112),Z1183,Z1183⟩,⟨(R u4 Z1833 4),(R (R Z5736 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2668,Z6758,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z689 78),Z3727,Z7641,(R u78 Z689 78)⟩,⟨Z1349,(R (R (R Z5215 u48 48) u87 87) u112 112),Z1349,Z1349⟩,⟨Z2012,Z6010,Z2012,Z2012⟩,⟨(R u53 Z2809 53),Z6923,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2882,Z6965,(R u1 Z10 1)⟩,⟨Z716,Z3784,Z7685,Z716⟩,⟨(R Z1390 u123 123),(R (R (R Z5261 u48 48) u87 87) u112 112),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2052 u48 48),Z6094,(R Z2052 u48 48),(R Z2052 u48 48)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z3206 u122 122) u128 128),Z7135,(R u1 Z180 1)⟩,⟨Z873,(R (R (R Z4228 u48 48) u87 87) u112 112),Z873,Z873⟩,⟨(R u78 Z1536 78),(R Z5431 u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2236 u123 123),Z6362,(R Z2236 u123 123),(R Z2236 u123 123)⟩⟩,⟨⟨(R u68 Z379 68),Z3443,Z7293,(R u68 Z379 68)⟩,⟨(R u117 Z1056 117),(R (R Z4668 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1706,(R Z5631 u96 96),Z1706,Z1706⟩,⟨(R Z2449 u112 112),Z6594,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u68 Z574 68),Z3602,Z7458,(R u68 Z574 68)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5087,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u117 Z1917 117),(R (R Z5820 u48 48) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2722 53),Z6812,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 Z2942 121),Z7014,(R u65 Z28 65)⟩,⟨Z734,Z3808,Z7815,Z734⟩,⟨Z1423,(R (R Z5308 u87 87) u120 120),Z1423,Z1423⟩,⟨(R u121 Z2112 121),Z6174,(R u121 Z2112 121),(R u121 Z2112 121)⟩⟩,⟨⟨(R Z250 u14 14),(R u64 Z3275 64),Z7179,(R Z250 u14 14)⟩,⟨Z911,Z4292,Z911,Z911⟩,⟨Z1563,(R (R Z5488 u48 48) u112 112),Z1563,Z1563⟩,⟨Z2284,Z6438,Z2284,Z2284⟩⟩,⟨⟨(R u65 Z431 65),Z3489,Z7335,(R u65 Z431 65)⟩,⟨Z1101,(R Z4936 u87 87),Z1101,Z1101⟩,⟨(R Z1760 u100 100),Z5661,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2581,Z6662,Z2581,Z2581⟩⟩,⟨⟨(R Z621 u14 14),Z3645,Z7506,(R Z621 u14 14)⟩,⟨Z1282,(R (R Z5131 u48 48) u112 112),Z1282,Z1282⟩,⟨Z1963,(R (R Z5850 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u117 Z2744 117),Z6850,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u57 Z3012 57),Z7066,(R u4 (R u1 Z90 1) 4)⟩,⟨Z750,Z3866,Z750,Z750⟩,⟨Z1469,(R Z5344 u96 96),Z1469,Z1469⟩,⟨(R Z2161 u46 46),Z6238,(R Z2161 u46 46),(R Z2161 u46 46)⟩⟩,⟨⟨Z303,Z3341,Z7200,Z303⟩,⟨(R Z964 u87 87),(R Z4436 u96 96),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1602 u96 96),(R (R Z5525 u48 48) u112 112),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2334,Z6474,Z2334,Z2334⟩⟩,⟨⟨Z493,Z3531,Z7386,Z493⟩,⟨Z1126,Z4978,Z1126,Z1126⟩,⟨Z1805,Z5706,Z1805,Z1805⟩,⟨Z2635,Z6735,Z2635,Z2635⟩⟩,⟨⟨Z640,Z3691,Z7586,Z640⟩,⟨Z1325,(R (R Z5177 u48 48) u112 112),Z1325,Z1325⟩,⟨Z1990,Z5974,Z1990,Z1990⟩,⟨(R u53 Z2762 53),Z6905,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z3101 u122 122) u123 123) u128 128),Z7105,(R u4 Z155 4)⟩,⟨(R (R Z784 u14 14) u48 48),Z4058,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1501,Z5395,Z1501,Z1501⟩,⟨Z2204,Z6302,Z2204,Z2204⟩⟩,⟨⟨(R u4 Z341 4),Z3386,Z7236,(R u4 Z341 4)⟩,⟨(R u68 Z999 68),Z4600,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u64 Z1622 64),(R Z5583 u120 120),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2417,Z6534,Z2417,Z2417⟩⟩,⟨⟨Z540,Z3575,Z7428,Z540⟩,⟨Z1189,(R Z5053 u120 120),Z1189,Z1189⟩,⟨(R u4 Z1838 4),(R (R Z5761 u48 48) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,Z6773,Z2677,Z2677⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z3733,Z7646,(R u110 (R u78 Z694 78) 110)⟩,⟨Z1362,(R (R Z5222 u87 87) u96 96),Z1362,Z1362⟩,⟨Z2020,Z6034,Z2020,Z2020⟩,⟨(R u53 Z2819 53),Z6930,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 Z2918 57),Z6974,(R u1 Z14 1)⟩,⟨Z720,Z3791,Z7699,Z720⟩,⟨Z1394,(R Z5283 u87 87),Z1394,Z1394⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6118,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3237,Z7146,(R u65 Z206 65)⟩,⟨Z882,(R Z4252 u87 87),Z882,Z882⟩,⟨(R u78 Z1546 78),(R Z5437 u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2241 u123 123),Z6378,(R Z2241 u123 123),(R Z2241 u123 123)⟩⟩,⟨⟨(R u1 Z392 1),Z3464,Z7298,(R u1 Z392 1)⟩,⟨(R u117 Z1069 117),Z4674,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1724,(R (R (R Z5635 u48 48) u96 96) u112 112),Z1724,Z1724⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6607,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),Z3620,Z7465,(R u68 Z583 68)⟩,⟨(R u57 Z1244 57),(R (R Z5108 u48 48) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1937,(R (R Z5838 u48 48) u112 112),Z1937,Z1937⟩,⟨(R u53 Z2726 53),Z6821,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2949 57),Z7038,(R u65 Z32 65)⟩,⟨Z738,Z3829,Z738,Z738⟩,⟨Z1435,Z5319,Z1435,Z1435⟩,⟨(R u121 Z2121 121),Z6186,(R u121 Z2121 121),(R u121 Z2121 121)⟩⟩,⟨⟨(R u78 Z256 78),(R u64 (R Z3287 u48 48) 64),Z7185,(R u78 Z256 78)⟩,⟨Z916,(R (R Z4344 u48 48) u112 112),Z916,Z916⟩,⟨Z1567,(R (R Z5493 u48 48) u112 112),Z1567,Z1567⟩,⟨(R (R Z2293 u100 100) u112 112),Z6454,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩⟩,⟨⟨Z456,Z3496,Z7340,Z456⟩,⟨Z1108,Z4942,Z1108,Z1108⟩,⟨(R Z1764 u100 100),Z5678,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2599,Z6678,Z2599,Z2599⟩⟩,⟨⟨(R u78 Z626 78),Z3671,Z7523,(R u78 Z626 78)⟩,⟨Z1299,Z5137,Z1299,Z1299⟩,⟨(R u110 Z1967 110),Z5856,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u117 Z2749 117),Z6872,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3024,Z7074,(R u68 (R u65 Z116 65) 68)⟩,⟨Z754,Z3875,Z754,Z754⟩,⟨Z1473,(R Z5350 u96 96),Z1473,Z1473⟩,⟨(R u110 Z2167 110),Z6250,(R u110 Z2167 110),(R u110 Z2167 110)⟩⟩,⟨⟨Z311,Z3355,Z7215,Z311⟩,⟨(R Z969 u87 87),(R (R (R Z4444 u48 48) u96 96) u112 112),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1609,(R (R Z5544 u48 48) u112 112),Z1609,Z1609⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6488,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩⟩,⟨⟨Z517,Z3540,Z7408,Z517⟩,⟨Z1135,(R (R Z4995 u48 48) u112 112),Z1135,Z1135⟩,⟨(R Z1815 u100 100),(R (R Z5718 u48 48) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2646,Z6742,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z680 78),Z3710,Z7602,(R u78 Z680 78)⟩,⟨(R Z1338 u122 122),(R Z5197 u87 87),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2002,Z5986,Z2002,Z2002⟩,⟨(R u117 Z2786 117),Z6909,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u57 (R u53 Z3110 53) 57),Z7110,(R u68 Z160 68)⟩,⟨Z811,(R Z4124 u87 87),Z811,Z811⟩,⟨Z1507,(R (R Z5400 u48 48) u112 112),Z1507,Z1507⟩,⟨Z2212,Z6310,Z2212,Z2212⟩⟩,⟨⟨(R u4 Z351 4),Z3413,Z7246,(R u4 Z351 4)⟩,⟨(R u68 Z1008 68),(R (R Z4652 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u64 Z1626 64),(R Z5596 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2421,Z6545,Z2421,Z2421⟩⟩,⟨⟨Z545,Z3582,Z7434,Z545⟩,⟨Z1195,(R (R (R Z5066 u48 48) u87 87) u112 112),Z1195,Z1195⟩,⟨(R u53 Z1879 53),(R (R Z5771 u48 48) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2689,Z6781,Z2689,Z2689⟩⟩,⟨⟨(R u78 Z699 78),Z3739,Z7652,(R u78 Z699 78)⟩,⟨Z1367,(R Z5234 u87 87),Z1367,Z1367⟩,⟨Z2024,Z6050,Z2024,Z2024⟩,⟨(R u117 Z2843 117),Z6936,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z2922 57),Z6980,(R u65 Z20 65)⟩,⟨Z724,Z3795,Z7735,Z724⟩,⟨Z1401,(R (R (R Z5292 u48 48) u87 87) u112 112),Z1401,Z1401⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6129,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z3260 u123 123) u128 128),Z7158,(R u65 Z213 65)⟩,⟨Z890,(R Z4262 u96 96),Z890,Z890⟩,⟨Z1555,Z5449,Z1555,Z1555⟩,⟨Z2256,Z6402,Z2256,Z2256⟩⟩,⟨⟨(R u65 Z415 65),Z3470,Z7304,(R u65 Z415 65)⟩,⟨Z1082,Z4731,Z1082,Z1082⟩,⟨Z1735,(R (R Z5639 u96 96) u120 120),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6624,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z3632,Z7474,(R u68 Z590 68)⟩,⟨(R u121 Z1268 121),(R Z5117 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1949 u46 46),(R (R Z5842 u48 48) u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2735 53),Z6827,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u57 Z2954 57),Z7047,(R u4 (R u1 Z37 1) 4)⟩,⟨Z742,Z3837,Z742,Z742⟩,⟨(R Z1443 u96 96),(R Z5327 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u121 Z2128 121),Z6206,(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨(R u78 Z268 78),Z3321,Z7191,(R u78 Z268 78)⟩,⟨Z926,(R Z4356 u120 120),Z926,Z926⟩,⟨Z1571,Z5502,Z1571,Z1571⟩,⟨(R Z2316 u46 46),Z6458,(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨(R Z465 u14 14),Z3503,Z7356,(R Z465 u14 14)⟩,⟨Z1116,(R Z4948 u120 120),Z1116,Z1116⟩,⟨Z1782,(R (R Z5688 u48 48) u112 112),Z1782,Z1782⟩,⟨(R Z2608 u122 122),Z6717,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u78 Z631 78),Z3680,Z7546,(R u78 Z631 78)⟩,⟨Z1310,(R (R Z5158 u48 48) u112 112),Z1310,Z1310⟩,⟨Z1973,Z5914,Z1973,Z1973⟩,⟨(R u53 Z2754 53),Z6886,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u64 Z3069 64),Z7080,(R u4 Z145 4)⟩,⟨Z758,Z3879,Z758,Z758⟩,⟨Z1485,(R (R Z5366 u48 48) u112 112),Z1485,Z1485⟩,⟨Z2177,Z6262,Z2177,Z2177⟩⟩,⟨⟨Z329,Z3373,Z7227,Z329⟩,⟨(R u4 Z978 4),(R Z4466 u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1614,(R (R Z5566 u48 48) u112 112),Z1614,Z1614⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6502,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩⟩,⟨⟨Z523,Z3548,Z7417,Z523⟩,⟨Z1153,(R (R Z5029 u48 48) u112 112),Z1153,Z1153⟩,⟨(R u4 Z1825 4),(R (R Z5732 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2663 u123 123),Z6749,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z3721,Z7634,(R u110 (R u78 Z685 78) 110)⟩,⟨Z1344,(R Z5202 u87 87),Z1344,Z1344⟩,⟨Z2007,Z5998,Z2007,Z2007⟩,⟨(R Z2805 u120 120),Z6915,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u121 (R u117 Z3136 117) 121),Z7115,(R u68 Z165 68)⟩,⟨(R u65 Z843 65),(R Z4140 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1515,Z5406,Z1515,Z1515⟩,⟨Z2219,Z6326,Z2219,Z2219⟩⟩,⟨⟨(R u68 Z365 68),Z3420,Z7262,(R u68 Z365 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u1 Z1666 1),(R Z5606 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2440,Z6561,Z2440,Z2440⟩⟩,⟨⟨(R u4 Z554 4),Z3587,Z7439,(R u4 Z554 4)⟩,⟨Z1203,Z5074,Z1203,Z1203⟩,⟨(R u117 Z1900 117),(R (R Z5796 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2694,Z6786,Z2694,Z2694⟩⟩,⟨⟨Z708,Z3754,Z7661,Z708⟩,⟨Z1372,(R (R (R (R Z5240 u48 48) u87 87) u96 96) u112 112),Z1372,Z1372⟩,⟨Z2028,Z6061,Z2028,Z2028⟩,⟨(R u64 Z2867 64),Z6940,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z2877 64),Z6953,(R u1 Z7 1)⟩,⟨Z713,Z3780,Z7671,Z713⟩,⟨Z1381,(R (R (R Z5251 u48 48) u87 87) u112 112),Z1381,Z1381⟩,⟨Z2034,Z6078,Z2034,Z2034⟩⟩,⟨⟨(R (R u68 Z174 68) u100 100),(R u64 Z3173 64),Z7125,(R (R u68 Z174 68) u100 100)⟩,⟨Z859,(R (R Z4202 u87 87) u96 96),Z859,Z859⟩,⟨Z1533,Z5422,Z1533,Z1533⟩,⟨Z2228,Z6354,Z2228,Z2228⟩⟩,⟨⟨(R u68 Z373 68),Z3428,Z7280,(R u68 Z373 68)⟩,⟨(R u53 Z1032 53),(R (R Z4663 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u65 Z1698 65),(R (R (R Z5625 u48 48) u96 96) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2446,Z6578,Z2446,Z2446⟩⟩,⟨⟨(R u4 Z563 4),Z3595,Z7450,(R u4 Z563 4)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),Z5083,(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨(R u117 Z1911 117),Z5802,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2716 u100 100),Z6796,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z2939 121),Z6995,(R u65 Z25 65)⟩,⟨Z731,Z3803,Z7794,Z731⟩,⟨Z1418,(R Z5298 u87 87),Z1418,Z1418⟩,⟨(R u57 Z2097 57),Z6162,(R u57 Z2097 57),(R u57 Z2097 57)⟩⟩,⟨⟨Z228,(R u64 Z3269 64),Z7174,Z228⟩,⟨Z903,(R (R Z4286 u48 48) u112 112),Z903,Z903⟩,⟨Z1560,Z5476,Z1560,Z1560⟩,⟨(R Z2268 u48 48),Z6418,(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨(R u65 Z427 65),Z3477,Z7332,(R u65 Z427 65)⟩,⟨Z1093,Z4919,Z1093,Z1093⟩,⟨Z1744,(R (R Z5649 u96 96) u120 120),Z1744,Z1744⟩,⟨Z2572,Z6648,Z2572,Z2572⟩⟩,⟨⟨Z618,Z3641,Z7495,Z618⟩,⟨(R u121 Z1277 121),(R (R Z5123 u96 96) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u110 Z1959 110),(R (R (R Z5847 u48 48) u112 112) u120 120),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u117 Z2741 117),Z6840,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 Z3003 57),Z7057,(R u68 (R u65 Z64 65) 68)⟩,⟨Z747,Z3856,Z747,Z747⟩,⟨Z1450,(R Z5341 u96 96),Z1450,Z1450⟩,⟨Z2152,Z6222,Z2152,Z2152⟩⟩,⟨⟨Z296,Z3335,Z7196,Z296⟩,⟨Z942,(R Z4424 u96 96),Z942,Z942⟩,⟨Z1598,(R (R (R Z5514 u48 48) u96 96) u112 112),Z1598,Z1598⟩,⟨(R u110 Z2322 110),Z6470,(R u110 Z2322 110),(R u110 Z2322 110)⟩⟩,⟨⟨(R u78 Z479 78),Z3527,Z7380,(R u78 Z479 78)⟩,⟨Z1123,(R Z4966 u96 96),Z1123,Z1123⟩,⟨Z1791,Z5696,Z1791,Z1791⟩,⟨Z2622,Z6731,Z2622,Z2622⟩⟩,⟨⟨Z637,Z3688,Z7572,Z637⟩,⟨Z1317,(R (R (R Z5174 u48 48) u112 112) u120 120),Z1317,Z1317⟩,⟨Z1985,Z5962,Z1985,Z1985⟩,⟨(R u53 Z2759 53),Z6901,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3098,Z7093,(R u4 Z152 4)⟩,⟨(R (R Z781 u14 14) u48 48),Z3885,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1498,(R (R Z5383 u48 48) u112 112),Z1498,Z1498⟩,⟨Z2195,Z6294,Z2195,Z2195⟩⟩,⟨⟨(R u4 Z335 4),Z3382,Z7232,(R u4 Z335 4)⟩,⟨(R u4 Z987 4),(R (R Z4562 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u64 Z1619 64),(R (R Z5571 u48 48) u112 112),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2414,Z6526,Z2414,Z2414⟩⟩,⟨⟨Z532,Z3570,Z7425,Z532⟩,⟨Z1184,(R (R Z5040 u48 48) u112 112),Z1184,Z1184⟩,⟨(R u4 Z1834 4),(R (R Z5737 u48 48) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2669,Z6761,Z2669,Z2669⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z3729,Z7643,(R u110 (R u78 Z691 78) 110)⟩,⟨Z1351,(R Z5217 u87 87),Z1351,Z1351⟩,⟨Z2013,Z6018,Z2013,Z2013⟩,⟨(R u53 Z2810 53),Z6924,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2914 57),Z6971,(R u1 Z11 1)⟩,⟨Z717,Z3786,Z7688,Z717⟩,⟨(R Z1391 u123 123),(R Z5263 u87 87),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2055 u48 48),Z6106,(R Z2055 u48 48),(R Z2055 u48 48)⟩⟩,⟨⟨(R u1 Z181 1),Z3211,Z7139,(R u1 Z181 1)⟩,⟨Z875,(R (R Z4238 u87 87) u120 120),Z875,Z875⟩,⟨(R u78 Z1543 78),(R Z5432 u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2238 u123 123),Z6366,(R Z2238 u123 123),(R Z2238 u123 123)⟩⟩,⟨⟨Z384,Z3445,Z7294,Z384⟩,⟨(R u117 Z1058 117),(R (R Z4670 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1712,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1712,Z1712⟩,⟨(R Z2450 u112 112),Z6602,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u68 Z577 68),Z3613,Z7461,(R u68 Z577 68)⟩,⟨Z1235,Z5090,Z1235,Z1235⟩,⟨Z1919,(R (R Z5821 u48 48) u112 112),Z1919,Z1919⟩,⟨(R u53 Z2723 53),Z6816,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 Z2943 121),Z7020,(R u65 Z29 65)⟩,⟨Z735,Z3809,Z7821,Z735⟩,⟨Z1424,(R (R Z5309 u87 87) u120 120),Z1424,Z1424⟩,⟨(R u121 Z2115 121),Z6178,(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨Z251,(R u64 Z3277 64),Z7180,Z251⟩,⟨Z913,Z4294,Z913,Z913⟩,⟨Z1564,(R (R (R Z5490 u48 48) u112 112) u120 120),Z1564,Z1564⟩,⟨(R (R Z2289 u100 100) u112 112),Z6442,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩⟩,⟨⟨Z436,Z3491,Z7336,Z436⟩,⟨Z1103,Z4938,Z1103,Z1103⟩,⟨(R Z1761 u100 100),(R (R Z5665 u48 48) u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2582,Z6664,Z2582,Z2582⟩⟩,⟨⟨(R Z622 u14 14),Z3647,Z7512,(R Z622 u14 14)⟩,⟨Z1288,Z5133,Z1288,Z1288⟩,⟨(R u110 Z1964 110),(R (R Z5851 u48 48) u112 112),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u117 Z2745 117),Z6857,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u57 Z3013 57),Z7069,(R u4 (R u1 Z91 1) 4)⟩,⟨Z751,Z3868,Z751,Z751⟩,⟨Z1470,(R (R (R Z5345 u48 48) u96 96) u112 112),Z1470,Z1470⟩,⟨(R u110 Z2163 110),Z6242,(R u110 Z2163 110),(R u110 Z2163 110)⟩⟩,⟨⟨Z304,Z3351,Z7203,Z304⟩,⟨(R Z966 u87 87),(R (R (R Z4441 u48 48) u96 96) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5528 u120 120),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2347,Z6482,Z2347,Z2347⟩⟩,⟨⟨Z512,Z3534,Z7395,Z512⟩,⟨Z1127,(R (R (R Z4984 u48 48) u96 96) u112 112),Z1127,Z1127⟩,⟨Z1808,Z5707,Z1808,Z1808⟩,⟨Z2636,Z6736,Z2636,Z2636⟩⟩,⟨⟨Z645,Z3692,Z7591,Z645⟩,⟨Z1328,Z5186,Z1328,Z1328⟩,⟨Z1995,Z5978,Z1995,Z1995⟩,⟨(R u53 Z2763 53),Z6906,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z3102 u122 122) u123 123),Z7107,(R u4 Z156 4)⟩,⟨(R u78 Z785 78),(R (R Z4094 u48 48) u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1502,(R (R Z5397 u48 48) u112 112),Z1502,Z1502⟩,⟨Z2206,Z6304,Z2206,Z2206⟩⟩,⟨⟨(R u4 Z345 4),Z3388,Z7238,(R u4 Z345 4)⟩,⟨(R u68 Z1002 68),Z4609,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1623,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1623,Z1623⟩,⟨Z2418,Z6537,Z2418,Z2418⟩⟩,⟨⟨Z541,Z3577,Z7429,Z541⟩,⟨Z1190,(R Z5059 u87 87),Z1190,Z1190⟩,⟨Z1871,(R (R Z5768 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2678,Z6777,Z2678,Z2678⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z3735,Z7647,(R u110 (R u78 Z696 78) 110)⟩,⟨Z1363,(R Z5223 u87 87),Z1363,Z1363⟩,⟨Z2021,Z6038,Z2021,Z2021⟩,⟨(R u53 Z2820 53),Z6933,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2919 57),Z6975,(R u1 Z15 1)⟩,⟨Z721,Z3792,Z7703,Z721⟩,⟨Z1395,(R (R (R Z5285 u48 48) u87 87) u112 112),Z1395,Z1395⟩,⟨(R (R Z2078 u100 100) u112 112),Z6122,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3257,Z7150,(R u65 Z207 65)⟩,⟨Z885,Z4254,Z885,Z885⟩,⟨(R Z1548 u96 96),(R Z5441 u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2242,Z6380,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z395 1),Z3465,Z7299,(R u1 Z395 1)⟩,⟨(R Z1070 u87 87),Z4676,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1726,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1726,Z1726⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6610,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z3621,Z7466,(R u68 Z586 68)⟩,⟨(R u57 Z1248 57),Z5113,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1945 u46 46),(R (R (R Z5839 u48 48) u112 112) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2728 53),Z6822,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2951 57),Z7041,(R u65 Z33 65)⟩,⟨Z739,Z3830,Z739,Z739⟩,⟨Z1436,(R (R Z5320 u48 48) u112 112),Z1436,Z1436⟩,⟨(R u121 Z2123 121),Z6193,(R u121 Z2123 121),(R u121 Z2123 121)⟩⟩,⟨⟨(R u78 Z262 78),(R u64 (R Z3289 u48 48) 64),Z7186,(R u78 Z262 78)⟩,⟨Z917,Z4346,Z917,Z917⟩,⟨Z1568,Z5494,Z1568,Z1568⟩,⟨(R (R Z2294 u100 100) u112 112),Z6455,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩⟩,⟨⟨(R Z461 u14 14),Z3498,Z7341,(R Z461 u14 14)⟩,⟨Z1113,Z4944,Z1113,Z1113⟩,⟨Z1765,(R (R Z5680 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2602,Z6682,Z2602,Z2602⟩⟩,⟨⟨(R u78 Z627 78),Z3674,Z7525,(R u78 Z627 78)⟩,⟨Z1300,(R (R Z5141 u48 48) u112 112),Z1300,Z1300⟩,⟨(R u110 Z1968 110),Z5861,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2751 117),Z6881,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3052,Z7075,(R u68 (R u65 Z117 65) 68)⟩,⟨Z755,Z3876,Z755,Z755⟩,⟨Z1474,(R Z5351 u96 96),Z1474,Z1474⟩,⟨Z2171,Z6253,Z2171,Z2171⟩⟩,⟨⟨Z316,Z3357,Z7216,Z316⟩,⟨Z970,(R Z4446 u96 96),Z970,Z970⟩,⟨Z1611,(R (R Z5552 u48 48) u112 112),Z1611,Z1611⟩,⟨(R u110 Z2391 110),Z6493,(R u110 Z2391 110),(R u110 Z2391 110)⟩⟩,⟨⟨Z518,Z3543,Z7409,Z518⟩,⟨Z1137,(R (R Z5005 u48 48) u112 112),Z1137,Z1137⟩,⟨(R Z1816 u100 100),(R Z5721 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2649,Z6745,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z681 78),Z3712,Z7621,(R u78 Z681 78)⟩,⟨(R Z1339 u122 122),(R Z5199 u87 87),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2003,Z5989,Z2003,Z2003⟩,⟨(R u117 Z2787 117),Z6910,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u57 (R u53 Z3116 53) 57),Z7111,(R u68 Z161 68)⟩,⟨(R u1 Z814 1),Z4126,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1509,(R (R Z5401 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2215,Z6314,Z2215,Z2215⟩⟩,⟨⟨(R u4 Z352 4),Z3415,Z7251,(R u4 Z352 4)⟩,⟨(R u68 Z1010 68),(R (R Z4653 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1627,(R Z5597 u96 96),Z1627,Z1627⟩,⟨(R Z2426 u48 48),Z6546,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨Z546,Z3583,Z7435,Z546⟩,⟨Z1197,(R (R Z5069 u87 87) u120 120),Z1197,Z1197⟩,⟨(R u53 Z1881 53),(R (R Z5772 u48 48) u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2690,Z6782,Z2690,Z2690⟩⟩,⟨⟨Z705,Z3741,Z7654,Z705⟩,⟨Z1368,(R (R Z5235 u87 87) u96 96),Z1368,Z1368⟩,⟨Z2025,Z6054,Z2025,Z2025⟩,⟨(R u117 Z2844 117),Z6937,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2926 57),Z6982,(R u65 Z21 65)⟩,⟨Z725,Z3797,Z7745,Z725⟩,⟨Z1405,(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),Z1405,Z1405⟩,⟨Z2083,Z6130,Z2083,Z2083⟩⟩,⟨⟨(R u65 Z214 65),(R Z3263 u123 123),Z7161,(R u65 Z214 65)⟩,⟨Z895,Z4266,Z895,Z895⟩,⟨Z1556,(R (R Z5457 u48 48) u112 112),Z1556,Z1556⟩,⟨(R Z2264 u48 48),Z6406,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u65 Z418 65),Z3471,Z7305,(R u65 Z418 65)⟩,⟨Z1084,Z4905,Z1084,Z1084⟩,⟨Z1736,(R Z5642 u96 96),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6630,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z3633,Z7476,(R u68 Z592 68)⟩,⟨(R u121 Z1270 121),(R Z5119 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u110 Z1952 110),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u53 Z2736 53),Z6829,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 Z2955 57),Z7048,(R u4 (R u1 Z38 1) 4)⟩,⟨Z743,Z3839,Z743,Z743⟩,⟨Z1444,(R (R Z5333 u48 48) u112 112),Z1444,Z1444⟩,⟨Z2131,Z6209,Z2131,Z2131⟩⟩,⟨⟨(R u78 Z274 78),Z3323,Z7192,(R u78 Z274 78)⟩,⟨Z935,Z4368,Z935,Z935⟩,⟨Z1573,(R Z5505 u120 120),Z1573,Z1573⟩,⟨(R Z2318 u46 46),Z6462,(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨(R Z466 u14 14),Z3505,Z7367,(R Z466 u14 14)⟩,⟨Z1117,Z4950,Z1117,Z1117⟩,⟨Z1787,(R (R (R Z5689 u48 48) u112 112) u120 120),Z1787,Z1787⟩,⟨(R Z2610 u122 122),Z6719,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u78 Z632 78),Z3682,Z7555,(R u78 Z632 78)⟩,⟨Z1311,(R (R Z5165 u48 48) u112 112),Z1311,Z1311⟩,⟨Z1977,Z5923,Z1977,Z1977⟩,⟨(R u53 Z2755 53),Z6889,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R u64 Z3070 64),Z7083,(R u4 Z148 4)⟩,⟨Z764,Z3880,Z764,Z764⟩,⟨Z1487,Z5371,Z1487,Z1487⟩,⟨(R u110 Z2180 110),Z6266,(R u110 Z2180 110),(R u110 Z2180 110)⟩⟩,⟨⟨(R Z330 u87 87),Z3375,Z7228,(R Z330 u87 87)⟩,⟨(R u4 Z980 4),(R Z4468 u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u64 Z1615 64),(R (R Z5567 u48 48) u112 112),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R u110 Z2395 110) u112 112),Z6506,(R (R u110 Z2395 110) u112 112),(R (R u110 Z2395 110) u112 112)⟩⟩,⟨⟨Z525,Z3550,Z7420,Z525⟩,⟨Z1154,(R (R Z5036 u48 48) u112 112),Z1154,Z1154⟩,⟨(R u4 Z1827 4),(R (R Z5733 u48 48) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2665 u123 123),Z6752,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u78 Z686 78),Z3722,Z7635,(R u78 Z686 78)⟩,⟨Z1346,(R Z5203 u87 87),Z1346,Z1346⟩,⟨Z2008,Z6002,Z2008,Z2008⟩,⟨Z2806,Z6917,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R u121 (R u117 Z3142 117) 121),Z7116,(R u68 Z166 68)⟩,⟨(R u65 Z845 65),(R (R Z4162 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1518,Z5410,Z1518,Z1518⟩,⟨Z2220,Z6328,Z2220,Z2220⟩⟩,⟨⟨(R u68 Z366 68),Z3422,Z7263,(R u68 Z366 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z4659 u48 48) u112 112) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1680,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1680,Z1680⟩,⟨Z2441,Z6562,Z2441,Z2441⟩⟩,⟨⟨(R u4 Z555 4),Z3589,Z7441,(R u4 Z555 4)⟩,⟨Z1205,(R Z5075 u96 96),Z1205,Z1205⟩,⟨(R u117 Z1903 117),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2701,Z6787,Z2701,Z2701⟩⟩,⟨⟨Z709,Z3756,Z7662,Z709⟩,⟨Z1373,(R (R Z5241 u87 87) u96 96),Z1373,Z1373⟩,⟨Z2029,Z6062,Z2029,Z2029⟩,⟨(R u64 Z2868 64),Z6943,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2878,Z6960,(R u1 Z8 1)⟩,⟨Z714,Z3782,Z7675,Z714⟩,⟨Z1384,(R (R Z5254 u87 87) u120 120),Z1384,Z1384⟩,⟨Z2036,Z6082,Z2036,Z2036⟩⟩,⟨⟨Z175,(R Z3183 u46 46),Z7126,Z175⟩,⟨Z864,(R (R Z4204 u87 87) u96 96),Z864,Z864⟩,⟨(R u78 Z1534 78),(R (R Z5424 u48 48) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2230,Z6358,Z2230,Z2230⟩⟩,⟨⟨(R u68 Z377 68),Z3430,Z7281,(R u68 Z377 68)⟩,⟨(R u53 Z1038 53),(R (R Z4664 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u65 Z1700 65),(R (R Z5628 u96 96) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2447,Z6579,Z2447,Z2447⟩⟩,⟨⟨(R u4 Z564 4),Z3596,Z7451,(R u4 Z564 4)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z5084 u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨(R u117 Z1913 117),(R (R Z5817 u48 48) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R Z2717 u100 100) u120 120),Z6800,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z2940 121),Z6998,(R u65 Z26 65)⟩,⟨Z732,Z3805,Z7801,Z732⟩,⟨Z1419,(R (R Z5299 u87 87) u120 120),Z1419,Z1419⟩,⟨(R u57 Z2100 57),Z6164,(R u57 Z2100 57),(R u57 Z2100 57)⟩⟩,⟨⟨Z244,(R u64 Z3271 64),Z7176,Z244⟩,⟨Z905,(R (R Z4287 u48 48) u112 112),Z905,Z905⟩,⟨Z1561,(R (R Z5481 u48 48) u112 112),Z1561,Z1561⟩,⟨Z2271,Z6422,Z2271,Z2271⟩⟩,⟨⟨(R u65 Z428 65),Z3481,Z7333,(R u65 Z428 65)⟩,⟨Z1095,(R (R Z4924 u87 87) u96 96),Z1095,Z1095⟩,⟨Z1746,(R (R Z5656 u48 48) u112 112),Z1746,Z1746⟩,⟨Z2573,Z6653,Z2573,Z2573⟩⟩,⟨⟨Z619,Z3642,Z7501,Z619⟩,⟨(R u121 Z1279 121),(R Z5125 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z1961 110),(R (R (R Z5848 u48 48) u112 112) u120 120),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u117 Z2742 117),Z6842,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 Z3010 57),Z7061,(R u68 (R u65 Z65 65) 68)⟩,⟨Z748,Z3860,Z748,Z748⟩,⟨Z1455,(R Z5342 u96 96),Z1455,Z1455⟩,⟨Z2156,Z6226,Z2156,Z2156⟩⟩,⟨⟨Z301,Z3337,Z7197,Z301⟩,⟨Z943,(R Z4425 u96 96),Z943,Z943⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5519 u96 96),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u110 Z2325 110),Z6471,(R u110 Z2325 110),(R u110 Z2325 110)⟩⟩,⟨⟨(R u78 Z485 78),Z3528,Z7381,(R u78 Z485 78)⟩,⟨Z1124,(R (R Z4972 u48 48) u112 112),Z1124,Z1124⟩,⟨Z1802,Z5700,Z1802,Z1802⟩,⟨Z2623,Z6733,Z2623,Z2623⟩⟩,⟨⟨Z638,Z3689,Z7576,Z638⟩,⟨Z1319,(R (R Z5175 u48 48) u112 112),Z1319,Z1319⟩,⟨Z1986,Z5966,Z1986,Z1986⟩,⟨(R u53 Z2760 53),Z6902,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z3099 u122 122) u123 123) u128 128),Z7095,(R u4 Z153 4)⟩,⟨(R (R Z782 u14 14) u48 48),Z3886,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1499,Z5388,Z1499,Z1499⟩,⟨Z2196,Z6298,Z2196,Z2196⟩⟩,⟨⟨(R u4 Z339 4),Z3384,Z7233,(R u4 Z339 4)⟩,⟨(R u4 Z989 4),(R (R Z4564 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1620,Z5572,Z1620,Z1620⟩,⟨Z2415,Z6528,Z2415,Z2415⟩⟩,⟨⟨Z535,Z3572,Z7426,Z535⟩,⟨Z1186,(R (R Z5041 u48 48) u112 112),Z1186,Z1186⟩,⟨(R u4 Z1836 4),(R (R Z5754 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,Z6762,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z692 78),Z3730,Z7644,(R u78 Z692 78)⟩,⟨Z1358,(R Z5220 u87 87),Z1358,Z1358⟩,⟨Z2014,Z6022,Z2014,Z2014⟩,⟨(R u53 Z2817 53),Z6926,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z2916 57),Z6972,(R u1 Z12 1)⟩,⟨Z718,Z3787,Z7691,Z718⟩,⟨(R Z1392 u123 123),(R Z5266 u87 87),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2056 u48 48),Z6110,(R Z2056 u48 48),(R Z2056 u48 48)⟩⟩,⟨⟨(R u1 Z186 1),(R u64 Z3221 64),Z7143,(R u1 Z186 1)⟩,⟨Z877,(R Z4250 u87 87),Z877,Z877⟩,⟨Z1544,(R Z5434 u96 96),Z1544,Z1544⟩,⟨(R Z2239 u123 123),Z6370,(R Z2239 u123 123),(R Z2239 u123 123)⟩⟩,⟨⟨Z387,Z3446,Z7295,Z387⟩,⟨(R u117 Z1059 117),(R (R Z4671 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1720,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1720,Z1720⟩,⟨(R Z2451 u112 112),Z6605,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u68 Z580 68),Z3614,Z7462,(R u68 Z580 68)⟩,⟨(R u57 Z1239 57),(R (R Z5095 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1924,(R (R Z5822 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u53 Z2724 53),Z6818,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 Z2944 121),Z7025,(R u65 Z30 65)⟩,⟨Z736,Z3823,Z7830,Z736⟩,⟨Z1429,(R Z5312 u87 87),Z1429,Z1429⟩,⟨(R u121 Z2117 121),Z6182,(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩,⟨⟨(R Z253 u14 14),(R u64 Z3279 64),Z7181,(R Z253 u14 14)⟩,⟨Z914,Z4308,Z914,Z914⟩,⟨Z1565,(R (R Z5491 u48 48) u112 112),Z1565,Z1565⟩,⟨(R (R Z2290 u100 100) u112 112),Z6450,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩⟩,⟨⟨Z440,Z3493,Z7337,Z440⟩,⟨Z1104,(R Z4939 u96 96),Z1104,Z1104⟩,⟨(R Z1762 u100 100),(R (R Z5673 u48 48) u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2585,Z6665,Z2585,Z2585⟩⟩,⟨⟨(R Z623 u14 14),Z3649,Z7515,(R Z623 u14 14)⟩,⟨Z1291,(R Z5134 u120 120),Z1291,Z1291⟩,⟨(R u110 Z1965 110),(R (R Z5852 u48 48) u112 112),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u117 Z2747 117),Z6861,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u57 Z3014 57),Z7070,(R u4 (R u1 Z92 1) 4)⟩,⟨Z752,Z3873,Z752,Z752⟩,⟨Z1471,(R Z5346 u96 96),Z1471,Z1471⟩,⟨Z2164,Z6246,Z2164,Z2164⟩⟩,⟨⟨Z306,Z3352,Z7204,Z306⟩,⟨Z967,(R (R (R Z4442 u48 48) u96 96) u112 112),Z967,Z967⟩,⟨(R (R Z1604 u87 87) u96 96),Z5531,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u110 (R u78 Z2381 78) 110),Z6484,(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩⟩,⟨⟨Z514,Z3538,Z7399,Z514⟩,⟨Z1128,(R Z4985 u96 96),Z1128,Z1128⟩,⟨(R Z1813 u100 100),(R (R Z5710 u48 48) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2639,Z6737,Z2639,Z2639⟩⟩,⟨⟨Z651,Z3696,Z7595,Z651⟩,⟨(R Z1336 u122 122),(R Z5188 u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z1998,Z5982,Z1998,Z1998⟩,⟨(R u117 Z2784 117),Z6907,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z3104 u122 122) u128 128),Z7108,(R u4 Z157 4)⟩,⟨(R u78 Z786 78),(R (R Z4096 u48 48) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1504,(R (R Z5398 u48 48) u112 112),Z1504,Z1504⟩,⟨Z2207,Z6306,Z2207,Z2207⟩⟩,⟨⟨(R u4 Z346 4),Z3390,Z7242,(R u4 Z346 4)⟩,⟨(R u68 Z1004 68),(R (R Z4624 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u64 Z1624 64),(R Z5593 u96 96),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2419,Z6538,Z2419,Z2419⟩⟩,⟨⟨Z543,Z3579,Z7431,Z543⟩,⟨Z1191,(R (R Z5060 u87 87) u96 96),Z1191,Z1191⟩,⟨(R u53 Z1874 53),(R (R Z5769 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2679,Z6779,Z2679,Z2679⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z3737,Z7649,(R u110 (R u78 Z697 78) 110)⟩,⟨Z1364,(R (R (R Z5228 u48 48) u87 87) u112 112),Z1364,Z1364⟩,⟨Z2022,Z6042,Z2022,Z2022⟩,⟨(R u53 Z2821 53),Z6934,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2920 57),Z6976,(R u1 Z17 1)⟩,⟨Z722,Z3793,Z7706,Z722⟩,⟨Z1396,(R (R Z5288 u87 87) u120 120),Z1396,Z1396⟩,⟨(R (R Z2079 u100 100) u120 120),Z6124,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3258 u123 123) u128 128),Z7152,(R u65 Z208 65)⟩,⟨Z887,Z4256,Z887,Z887⟩,⟨Z1553,(R Z5442 u96 96),Z1553,Z1553⟩,⟨Z2245,Z6390,Z2245,Z2245⟩⟩,⟨⟨(R u1 Z396 1),Z3467,Z7300,(R u1 Z396 1)⟩,⟨Z1076,Z4706,Z1076,Z1076⟩,⟨Z1729,(R (R (R Z5637 u48 48) u96 96) u112 112),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6618,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),Z3625,Z7468,(R u68 Z587 68)⟩,⟨(R u57 Z1253 57),(R Z5115 u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1947,(R (R Z5840 u48 48) u112 112),Z1947,Z1947⟩,⟨(R u53 Z2731 53),Z6823,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u57 Z2952 57),Z7042,(R u65 Z34 65)⟩,⟨Z740,Z3833,Z740,Z740⟩,⟨(R Z1441 u96 96),Z5324,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u121 Z2125 121),Z6194,(R u121 Z2125 121),(R u121 Z2125 121)⟩⟩,⟨⟨(R u78 Z263 78),Z3317,Z7189,(R u78 Z263 78)⟩,⟨Z919,Z4350,Z919,Z919⟩,⟨Z1569,Z5496,Z1569,Z1569⟩,⟨Z2295,Z6456,Z2295,Z2295⟩⟩,⟨⟨(R Z462 u14 14),Z3500,Z7347,(R Z462 u14 14)⟩,⟨Z1114,(R (R Z4945 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1770,Z5685,Z1770,Z1770⟩,⟨Z2605,Z6702,Z2605,Z2605⟩⟩,⟨⟨(R u78 Z628 78),Z3675,Z7533,(R u78 Z628 78)⟩,⟨Z1302,Z5148,Z1302,Z1302⟩,⟨Z1969,Z5867,Z1969,Z1969⟩,⟨(R u117 Z2752 117),Z6884,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3060,Z7076,(R u68 (R u65 Z118 65) 68)⟩,⟨Z756,Z3877,Z756,Z756⟩,⟨Z1475,(R (R Z5356 u48 48) u112 112),Z1475,Z1475⟩,⟨(R u110 Z2173 110),Z6254,(R u110 Z2173 110),(R u110 Z2173 110)⟩⟩,⟨⟨Z322,Z3359,Z7220,Z322⟩,⟨(R u4 Z973 4),(R Z4452 u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1612,(R (R Z5559 u48 48) u112 112),Z1612,Z1612⟩,⟨(R u110 (R u78 Z2392 78) 110),Z6494,(R u110 (R u78 Z2392 78) 110),(R u110 (R u78 Z2392 78) 110)⟩⟩,⟨⟨Z519,Z3546,Z7411,Z519⟩,⟨Z1146,(R (R Z5014 u48 48) u112 112),Z1146,Z1146⟩,⟨Z1817,(R (R Z5725 u48 48) u112 112),Z1817,Z1817⟩,⟨(R Z2660 u123 123),Z6746,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z3713,Z7630,(R u110 (R u78 Z682 78) 110)⟩,⟨(R Z1340 u122 122),(R Z5200 u87 87),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2004,Z5990,Z2004,Z2004⟩,⟨(R u117 Z2788 117),Z6911,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u57 (R u53 Z3122 53) 57),Z7112,(R u68 Z162 68)⟩,⟨Z833,Z4128,Z833,Z833⟩,⟨Z1511,(R (R Z5402 u48 48) u112 112),Z1511,Z1511⟩,⟨Z2216,Z6318,Z2216,Z2216⟩⟩,⟨⟨(R u4 Z353 4),Z3417,Z7254,(R u4 Z353 4)⟩,⟨(R u68 Z1012 68),(R (R Z4656 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1659,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1659,Z1659⟩,⟨Z2438,Z6549,Z2438,Z2438⟩⟩,⟨⟨(R u4 Z548 4),Z3585,Z7436,(R u4 Z548 4)⟩,⟨Z1198,(R Z5071 u87 87),Z1198,Z1198⟩,⟨(R u53 Z1885 53),(R (R Z5773 u48 48) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2691,Z6783,Z2691,Z2691⟩⟩,⟨⟨Z706,Z3750,Z7657,Z706⟩,⟨Z1369,(R (R Z5236 u87 87) u96 96),Z1369,Z1369⟩,⟨Z2026,Z6056,Z2026,Z2026⟩,⟨(R u117 Z2846 117),Z6938,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2927 57),Z6986,(R u65 Z22 65)⟩,⟨Z728,Z3799,Z7756,Z728⟩,⟨Z1407,(R (R (R Z5295 u48 48) u87 87) u112 112),Z1407,Z1407⟩,⟨(R u57 Z2086 57),Z6138,(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨(R u65 Z218 65),(R u64 Z3265 64),Z7165,(R u65 Z218 65)⟩,⟨Z897,Z4270,Z897,Z897⟩,⟨Z1557,Z5462,Z1557,Z1557⟩,⟨(R Z2265 u48 48),Z6409,(R Z2265 u48 48),(R Z2265 u48 48)⟩⟩,⟨⟨(R u65 Z421 65),Z3472,Z7308,(R u65 Z421 65)⟩,⟨Z1087,Z4907,Z1087,Z1087⟩,⟨Z1737,(R Z5645 u96 96),Z1737,Z1737⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6634,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z595,Z3635,Z7477,Z595⟩,⟨(R u121 Z1271 121),(R (R (R Z5120 u48 48) u96 96) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1954,(R (R Z5844 u48 48) u112 112),Z1954,Z1954⟩,⟨(R u117 Z2737 117),Z6833,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u57 Z2956 57),Z7051,(R u4 (R u1 Z39 1) 4)⟩,⟨Z744,Z3840,Z744,Z744⟩,⟨(R Z1445 u96 96),Z5334,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2136,Z6210,Z2136,Z2136⟩⟩,⟨⟨Z277,Z3325,Z7193,Z277⟩,⟨Z938,(R (R Z4394 u48 48) u112 112),Z938,Z938⟩,⟨Z1591,Z5507,Z1591,Z1591⟩,⟨(R Z2319 u46 46),Z6466,(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨(R u78 Z472 78),Z3506,Z7371,(R u78 Z472 78)⟩,⟨Z1119,Z4952,Z1119,Z1119⟩,⟨Z1788,(R (R Z5690 u48 48) u112 112),Z1788,Z1788⟩,⟨(R Z2611 u122 122),Z6721,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u78 Z633 78),Z3683,Z7567,(R u78 Z633 78)⟩,⟨Z1313,(R Z5168 u120 120),Z1313,Z1313⟩,⟨Z1981,Z5930,Z1981,Z1981⟩,⟨(R u53 Z2756 53),Z6895,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R u64 Z3071 64),Z7084,(R u4 Z149 4)⟩,⟨Z766,Z3881,Z766,Z766⟩,⟨Z1495,(R (R Z5375 u48 48) u112 112),Z1495,Z1495⟩,⟨(R Z2186 u122 122),Z6270,(R Z2186 u122 122),(R Z2186 u122 122)⟩⟩,⟨⟨(R Z332 u87 87),Z3376,Z7229,(R Z332 u87 87)⟩,⟨(R u4 Z982 4),(R (R Z4488 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u64 Z1616 64),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2401,Z6510,Z2401,Z2401⟩⟩,⟨⟨Z526,Z3563,Z7421,Z526⟩,⟨Z1155,(R (R Z5037 u48 48) u112 112),Z1155,Z1155⟩,⟨(R u4 Z1828 4),(R (R (R Z5734 u48 48) u112 112) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,Z6756,Z2666,Z2666⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z3725,Z7637,(R u110 (R u78 Z687 78) 110)⟩,⟨Z1347,(R (R Z5204 u87 87) u120 120),Z1347,Z1347⟩,⟨Z2009,Z6006,Z2009,Z2009⟩,⟨(R u53 Z2807 53),Z6920,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R u121 (R u117 Z3148 117) 121),Z7119,(R u68 Z168 68)⟩,⟨(R u65 Z849 65),(R Z4190 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1521 u14 14),Z5411,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2222,Z6330,Z2222,Z2222⟩⟩,⟨⟨(R u68 Z367 68),Z3424,Z7265,(R u68 Z367 68)⟩,⟨Z1023,(R (R (R Z4660 u48 48) u112 112) u120 120),Z1023,Z1023⟩,⟨(R u65 Z1689 65),(R (R Z5613 u96 96) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2443,Z6570,Z2443,Z2443⟩⟩,⟨⟨(R u4 Z557 4),Z3591,Z7442,(R u4 Z557 4)⟩,⟨Z1207,Z5076,Z1207,Z1207⟩,⟨(R u117 Z1905 117),(R (R Z5799 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2707,Z6788,Z2707,Z2707⟩⟩,⟨⟨Z710,Z3763,Z7665,Z710⟩,⟨Z1375,(R (R (R Z5243 u87 87) u96 96) u120 120),Z1375,Z1375⟩,⟨Z2030,Z6066,Z2030,Z2030⟩,⟨(R u64 Z2873 64),Z6944,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42433 ok42433)
