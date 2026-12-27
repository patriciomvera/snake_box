import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s26485 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 95666437472284) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 6862972516317008347180) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386380) (lf 1022421578413490188) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484325) (lf 13288325190) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403029131) (lf 927843786880041018) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 7527109347266800336942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855378520966094717072) (lf 1044959919260631078) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 7852564533)) (node (node (lf 46732801187861) (lf 1080983766262743130) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 9372080995515052818484) (lf 12416622745) (lf 12416622745)) (node (lf 1126020867820241050) (lf 90169349013516) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3326221)) (node (node (lf 10805797007) (lf 927843783054671900) (lf 10805797007) (lf 10805797007)) (node (lf 918844288368394372) (lf 8043744299713359953998) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777095) (lf 7674566195271317061658) (lf 131407277777095) (lf 131407277777095)) (lf 3408215))) (node (node (node (lf 1597579) (lf 125353386082332) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 8264979109117012951084) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898083468) (lf 1022399588717477908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175194343)) (node (node (lf 918813498284261508) (lf 1144016568994218042) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1080961229026328720) (lf 1144009971320127534) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544182333624451366932) (lf 16845832248) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16376463544)) (node (node (lf 1237139) (lf 1135033558995271782) (lf 1237139) (lf 1237139)) (node (lf 8389091373) (lf 8855364999165921312826) (lf 8389091373) (lf 8389091373)) (node (lf 69825498701915) (lf 81373390077966) (lf 69825498701915) (lf 69825498701915)) (lf 3162395)) (node (node (lf 6509830173) (lf 1080976068271767580) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 9372081009808703979598) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257865) (lf 114359947362336) (lf 15638257865) (lf 15638257865)) (lf 3408225))) (node (node (node (lf 581639) (lf 981879285692973100) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 1008900880974118956) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074416656526) (lf 124809334931478) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 132507191877809)) (node (node (lf 2214731791) (lf 1008919575154917454) (lf 2214731791) (lf 2214731791)) (node (lf 3557187605) (lf 837768492375031860) (lf 3557187605) (lf 3557187605)) (node (lf 118761685926086) (lf 13959651408) (lf 118761685926086) (lf 118761685926086)) (lf 139105000128748)) (node (node (lf 12416393367) (lf 1008900880973791260) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705583) (lf 9371909862027747311674) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738332016672) (lf 9530228750) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3408175)) (node (node (lf 88253503491431971867082756) (lf 126450682986524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047159881) (lf 8855446079352376918102) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 11140841510) (lf 614443) (lf 614443)) (lf 3457387))) (node (node (node (lf 1646727) (lf 927840488210939956) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 8855446056262632734764) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085573325) (lf 124805307940896) (lf 123709085573325) (lf 123709085573325)) (lf 2056437)) (node (node (lf 11879587985) (lf 138547391594580) (lf 11879587985) (lf 11879587985)) (node (lf 12819308695) (lf 1135006070466052148) (lf 12819308695) (lf 12819308695)) (node (lf 123709622509721) (lf 6493920523659648335884) (lf 123709622509721) (lf 123709622509721)) (lf 3260675)) (node (node (lf 14698111115) (lf 1080959575597105180) (lf 14698111115) (lf 14698111115)) (node (lf 3825606689) (lf 9298194943326812946490) (lf 3825606689) (lf 3825606689)) (node (lf 1859779) (lf 891794096388620308) (lf 1859779) (lf 1859779)) (lf 3440973)) (node (node (lf 10847144904496058220550) (lf 1144034160575987740) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107521091) (lf 9371981940512506298464) (lf 6107521091) (lf 6107521091)) (node (lf 9224444023323630321834) (lf 120959030509630) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 98965106622492) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 8264925065921484406828) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849485) (lf 124809334849548) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484269) (lf 13959413840) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476885643) (lf 1008908577555300357) (lf 11476885643) (lf 11476885643)) (node (lf 3288719401) (lf 8043618181331607306286) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 1022431476434206768) (lf 1728595) (lf 1728595)) (lf 2007221)) (node (node (lf 83572884127876) (lf 1035951068658057312) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124557991190806554) (lf 8043699252721969889338) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890977997) (lf 855760901323079692) (lf 123709890977997) (lf 123709890977997)) (lf 3260687)) (node (node (lf 12819112079) (lf 1008908577555300380) (lf 12819112079) (lf 12819112079)) (node (lf 1026932878649892996) (lf 9371909873022863589454) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1044962122311188646) (lf 87971265249306) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3178841))) (node (node (node (lf 7158066364012550996100) (lf 138547391594524) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 9297996777246626889772) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784527) (lf 1022413882368851988) (lf 52232238784527) (lf 52232238784527)) (lf 17114718439)) (node (node (lf 43433863553039) (lf 981896877879017548) (lf 43433863553039) (lf 43433863553039)) (node (lf 3959857203) (lf 9371909855430677545006) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 16845930564) (lf 1761367) (lf 1761367)) (lf 2056315)) (node (node (lf 1253401) (lf 1144046255673950320) (lf 1253401) (lf 1253401)) (node (lf 1024053) (lf 981886979388637242) (lf 1024053) (lf 1024053)) (node (lf 52232909938767) (lf 90169483231246) (lf 52232909938767) (lf 52232909938767)) (lf 3211553)) (node (node (lf 15100813457) (lf 963883575726948380) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489772093574) (lf 1008926169741606996) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638241449) (lf 10738188320) (lf 15638241449) (lf 15638241449)) (lf 3375461))) (node (node (node (lf 1630343) (lf 1080958477495304236) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 8043744281021662281772) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523156041) (lf 1022405086678351898) (lf 44535523156041) (lf 44535523156041)) (lf 1085498367919587504)) (node (node (lf 3288473613) (lf 1035941172919189582) (lf 3288473613) (lf 3288473613)) (node (lf 3557072917) (lf 8412553066105004310580) (lf 3557072917) (lf 3557072917)) (node (lf 118211594469526) (lf 15235481688) (lf 118211594469526) (lf 118211594469526)) (lf 69826975096895)) (node (node (lf 14563877013) (lf 1135001672419213340) (lf 14563877013) (lf 14563877013)) (node (lf 12819325103) (lf 8855419042361449857082) (lf 12819325103) (lf 12819325103)) (node (lf 123709890896033) (lf 693635712783958036) (lf 123709890896033) (lf 123709890896033)) (lf 3522881)) (node (node (lf 125906229436579) (lf 981902372551442460) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012103) (lf 9298194958719975735382) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 108863462883376) (lf 2056429) (lf 2056429)) (lf 3408241))) (node (node (node (lf 1646725) (lf 981883683739484212) (lf 1646725) (lf 1646725)) (node (lf 105015240155307) (lf 8855464070661142249516) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178595529) (lf 1022408385884373028) (lf 132505178595529) (lf 132505178595529)) (lf 2056419)) (node (node (lf 1543675923) (lf 1008923973201428566) (lf 1543675923) (lf 1543675923)) (node (lf 12819161239) (lf 8855401024664405458996) (lf 12819161239) (lf 12819161239)) (node (lf 15101272217) (lf 675616916227932172) (lf 15101272217) (lf 15101272217)) (lf 3482023)) (node (node (lf 981886983751221386) (lf 918833285130780700) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13356277955) (lf 9372080998813587701818) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 14765162516) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440975)) (node (node (lf 127005338443943) (lf 1135030259721961500) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698520779) (lf 9372081021903331885156) (lf 14698520779) (lf 14698520779)) (node (lf 7584194637) (lf 127556100358206) (lf 7584194637) (lf 7584194637)) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 5637373957) (lf 1335429) (lf 1335429)) (node (lf 15637815465) (lf 7896017206044386557996) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 16845471756) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523751535) (lf 15571058792) (lf 8523751535) (lf 8523751535))) (node (node (lf 42334217805837) (lf 1026922978682372154) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524526737) (lf 8855274920576303972398) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698602707) (lf 124806381682736) (lf 14698602707) (lf 14698602707)) (lf 8523800679)) (node (node (lf 1237015) (lf 1144037459580928096) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 9298077849736501100602) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520908) (lf 114358605185036) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3227925)) (node (node (lf 12819030159) (lf 1135009369000722460) (lf 12819030159) (lf 12819030159)) (node (lf 98531217785703672605851654) (lf 9371927887421373104206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 120956614590490) (lf 62129454243913) (lf 62129454243913)) (lf 3342681))) (node (node (node (lf 565253) (lf 783720902088310828) (lf 565253) (lf 565253)) (node (lf 26941055131685) (lf 8265060173910305767468) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465358) (lf 124809334915092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114718383)) (node (node (lf 11745239183) (lf 1080976069681348684) (lf 11745239183) (lf 11745239183)) (node (lf 12148170915) (lf 8855446057362144362542) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 1044959921408114758) (lf 52232641372183) (lf 52232641372183)) (lf 1007675)) (node (node (lf 5972893719) (lf 783720896249823260) (lf 5972893719) (lf 5972893719)) (node (lf 3557138461) (lf 1135009369000935482) (lf 3557138461) (lf 3557138461)) (node (lf 1843297) (lf 855762000834707470) (lf 1843297) (lf 1843297)) (lf 3195173)) (node (node (lf 11208532131) (lf 1035941170838618140) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 1080990361923141716) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 855774095462613028) (lf 909421) (lf 909421)) (lf 3506533))) (node (node (node (lf 598033) (lf 810743599364210734) (lf 598033) (lf 598033)) (node (lf 8707655931444491223180) (lf 8855401020266358947884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 1022407286104293408) (lf 62128917192781) (lf 62128917192781)) (lf 1085497268139327664)) (node (node (lf 5436219409) (lf 1144027563976278094) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 9371783757939645825076) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691792317210438565960) (lf 1859804) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 14093884496544365527102)) (node (node (lf 7969822190145161576596) (lf 918829986595848220) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2089151) (lf 8855446063959214129210) (lf 2089151) (lf 2089151)) (node (lf 123709823844512) (lf 720657310548230164) (lf 123709823844512) (lf 123709823844512)) (lf 3342661)) (node (node (lf 125906229502117) (lf 1080981565829988380) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335817) (lf 9298167939321234718810) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 14765391920) (lf 2056431) (lf 2056431)) (lf 3506545))) (node (node (node (lf 1384601) (lf 1080962875541815348) (lf 1384601) (lf 1384601)) (node (lf 105015240155279) (lf 9371981911925203976236) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085556937) (lf 1022431475628900388) (lf 123709085556937) (lf 123709085556937)) (lf 1859763)) (node (node (lf 10403094675) (lf 1080981567239487574) (lf 10403094675) (lf 10403094675)) (node (lf 104465954029718) (lf 8855419039062914973748) (lf 104465954029718) (lf 104465954029718)) (node (lf 12765696389844703002650) (lf 693631314737446924) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3178761)) (node (node (lf 15944730714125) (lf 981883680853491740) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 1135019264605585484) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 87970996813846) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211601)) (node (node (lf 15503581351) (lf 1144039658134208540) (lf 15503581351) (lf 15503581351)) (node (lf 14698504387) (lf 1022395190134030348) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 114362363281476) (lf 7315693613) (lf 7315693613)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 117656670355484) (lf 1335431) (lf 1335431)) (node (lf 3959791659) (lf 7527109346167288709164) (lf 3959791659) (lf 3959791659)) (node (lf 8117504253868195217548) (lf 1022431474152505358) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449927759)) (node (node (lf 95117487743115) (lf 1080966174210916410) (lf 95117487743115) (lf 95117487743115)) (node (lf 132503030833321) (lf 8855355985369596788782) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569875) (lf 11812167728) (lf 14698569875) (lf 14698569875)) (lf 16443580601)) (node (node (lf 1252047976952643590) (lf 1144039658604183652) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1024059) (lf 8043708259921224646714) (lf 1024059) (lf 1024059)) (node (lf 138553297944780) (lf 14765096972) (lf 138553297944780) (lf 138553297944780)) (lf 3211543)) (node (node (lf 104464343318670) (lf 963882476215304220) (lf 104464343318670) (lf 104464343318670)) (node (lf 127008023060679) (lf 9298194954321929224270) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257893) (lf 96767761055776) (lf 15638257893) (lf 15638257893)) (lf 3473755))) (node (node (node (lf 1613957) (lf 918828890909671468) (lf 1613957) (lf 1613957)) (node (lf 26941055082509) (lf 7896134299634698403884) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 1022413882503069718) (lf 113813078204559) (lf 113813078204559)) (lf 13577312605488510992464)) (node (node (lf 13892968591) (lf 963883578881130574) (lf 13892968591) (lf 13892968591)) (node (lf 1466515) (lf 9298194936729743179822) (lf 1466515) (lf 1466515)) (node (lf 103367511432038389123694614) (lf 124809335406672) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2056379)) (node (node (lf 5972959257) (lf 927836086473162780) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 8412679170193105797178) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 114358739402766) (lf 53332287299617) (lf 53332287299617)) (lf 3227943)) (node (node (lf 8338730055520019054755) (lf 117653516222492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 8855419057754612645974) (lf 5973286981) (lf 5973286981)) (node (lf 1007727) (lf 107763145932836) (lf 1007727) (lf 1007727)) (lf 3309929))) (node (node (node (lf 1106053) (lf 1135002772535476270) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 8855419034664868462636) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 1022425977802244128) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974931)) (node (node (lf 14026940559) (lf 123154228576340) (lf 14026940559) (lf 14026940559)) (node (lf 1098977826827436180) (lf 8855364995867386429492) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691792317210438467608) (lf 15571116136) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17114808510)) (node (node (lf 10404368996933625331722) (lf 981880382318559260) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4228259873) (lf 8855464078357723643962) (lf 4228259873) (lf 4228259873)) (node (lf 827491) (lf 101165002326036) (lf 827491) (lf 827491)) (lf 3293511)) (node (node (lf 8412526040113757855876) (lf 1026940568519524380) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663051) (lf 9372081016405773746266) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 12348801080) (lf 1859755) (lf 1859755)) (lf 3506547))) (node (node (node (lf 1006739467) (lf 1144013270325116980) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 6862999539014284247086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353737) (lf 16845668388) (lf 132506252353737) (lf 132506252353737)) (lf 8389566565)) (node (node (lf 12013756563) (lf 1144031962157006934) (lf 12013756563) (lf 12013756563)) (node (lf 1515701) (lf 9298167918430513791028) (lf 1515701) (lf 1515701)) (node (lf 121510733439179) (lf 7969714092754625363980) (lf 121510733439179) (lf 121510733439179)) (lf 3293449)) (node (node (lf 2214830101) (lf 1080962874132037660) (lf 2214830101) (lf 2214830101)) (node (lf 55531042086981) (lf 8855446073854818779212) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 936831192174034966) (lf 57731273252903) (lf 57731273252903)) (lf 3375445)) (node (node (lf 3288670247) (lf 1135039055815114780) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 1022405085738827788) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 127556503011396) (lf 16175177957) (lf 16175177957)) (lf 3506559))))) (node (node (node (node (node (lf 286731) (lf 95666571690012) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 783720898799976492) (lf 11879653543) (lf 11879653543)) (node (lf 12249124496039062568972) (lf 1130511268005314572) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 972891875030270032) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476770955) (lf 102263507550266) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 7600896323561772761134) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966672) (lf 16845684774) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 7852433461)) (node (node (lf 83417800140907063963435012) (lf 1135026961791287386) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 7600977394952135344186) (lf 1531963) (lf 1531963)) (node (lf 1126020867820175514) (lf 990888684440387596) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3162383)) (node (node (lf 12819112091) (lf 102260219002908) (lf 12819112091) (lf 12819112091)) (node (lf 8412634141899923931268) (lf 8265105228598277226574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608413863) (lf 7969714100451206758426) (lf 128108608413863) (lf 128108608413863)) (lf 3424599))) (node (node (node (lf 1335443) (lf 126452897726492) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 8412553061706957799468) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 1022401787740766228) (lf 1695823) (lf 1695823)) (lf 17114734831)) (node (node (lf 918828891447050372) (lf 927853682350473292) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080961229026295952) (lf 8265105211006091182126) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12544308436063486623764) (lf 1022431477373730878) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16376332472)) (node (node (lf 14429642899) (lf 1144040758115811430) (lf 14429642899) (lf 14429642899)) (node (lf 8389091357) (lf 9298086856935755857978) (lf 8389091357) (lf 8389091357)) (node (lf 53332690001999) (lf 675618015739559950) (lf 53332690001999) (lf 53332690001999)) (lf 3244315)) (node (node (lf 6509830169) (lf 1135019264605519900) (lf 6509830169) (lf 6509830169)) (node (lf 7896134315035445444742) (lf 1008923970718318676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257833) (lf 118757993938976) (lf 15638257833) (lf 15638257833)) (lf 3473761))) (node (node (node (lf 1171591) (lf 1026915281966759980) (lf 1171591) (lf 1171591)) (node (lf 95119232770189) (lf 1026915279752036396) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416623758) (lf 124804636852246) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 132507057660081)) (node (node (lf 3288473615) (lf 1008919575289135182) (lf 3288473615) (lf 3288473615)) (node (lf 3825639461) (lf 7896044232040197341236) (lf 3825639461) (lf 3825639461)) (node (lf 118761685926038) (lf 16846028880) (lf 118761685926038) (lf 118761685926038)) (lf 139105000128732)) (node (node (lf 14563877015) (lf 1026915279751708700) (lf 14563877015) (lf 14563877015)) (node (lf 12819325103) (lf 8265123232001670463546) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401054597152) (lf 127552879132686) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457327)) (node (node (lf 88255274378863047984037892) (lf 131948912214044) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 9298167937122211463254) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 101166881374256) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3506539))) (node (node (node (lf 1187973) (lf 98964972666932) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 9298167914032467279916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178595533) (lf 1044959918857977888) (lf 132505178595533) (lf 132505178595533)) (lf 2007267)) (node (node (lf 14027071633) (lf 139646903238740) (lf 14027071633) (lf 14027071633)) (node (lf 12416508055) (lf 1144013269855010868) (lf 12416508055) (lf 12416508055)) (node (lf 14564384969) (lf 990873291277369356) (lf 14564384969) (lf 14564384969)) (lf 3326211)) (node (node (lf 14698373275) (lf 1135002771930857500) (lf 14698373275) (lf 14698373275)) (node (lf 1441185969377509408) (lf 9371981919621785370682) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1859747) (lf 936830092662407188) (lf 1859747) (lf 1859747)) (lf 3457357)) (node (node (lf 11342766243) (lf 1026943867054456860) (lf 11342766243) (lf 11342766243)) (node (lf 6107521035) (lf 9298240000213807661152) (lf 6107521035) (lf 6107521035)) (node (lf 1941613) (lf 14765506622) (lf 1941613) (lf 1941613)) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263641554972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 8412499018511429255212) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301381) (lf 124803965763596) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 120960775340120) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624369291) (lf 1008908577555300359) (lf 13624369291) (lf 13624369291)) (node (lf 7583703087) (lf 8264979110216524578862) (lf 7583703087) (lf 7583703087)) (node (lf 5839167571) (lf 1022435874480783408) (lf 5839167571) (lf 5839167571)) (lf 16980549861)) (node (node (lf 810731505810817156) (lf 1080987064797626464) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126004372998078634) (lf 8265060181606887161914) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139103322218715) (lf 7305793435686459179020) (lf 139103322218715) (lf 139103322218715)) (lf 3326223)) (node (node (lf 10403111055) (lf 1026922976333217820) (lf 10403111055) (lf 10403111055)) (node (lf 1630279) (lf 8265123242996786741326) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 96767358402586) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3211609))) (node (node (node (lf 106501) (lf 138547525812252) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 9371783753541599313964) (lf 12550758563) (lf 12550758563)) (node (lf 52232104534031) (lf 1022418280415428628) (lf 52232104534031) (lf 52232104534031)) (lf 16040911055)) (node (node (lf 9961448974183116652550) (lf 1008918475643289676) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3557187619) (lf 8265123225404600696878) (lf 3557187619) (lf 3557187619)) (node (lf 52232775721031) (lf 1022435875957178438) (lf 52232775721031) (lf 52232775721031)) (lf 1024123)) (node (node (lf 1677910037) (lf 1144046255808168048) (lf 1677910037) (lf 1677910037)) (node (lf 368669) (lf 1008908577555513402) (lf 368669) (lf 368669)) (node (lf 69825364451415) (lf 91268994875406) (lf 69825364451415) (lf 69825364451415)) (lf 3244321)) (node (node (lf 123156108083344) (lf 981897974504865820) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466157489704943750) (lf 1135026961187029076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145161) (lf 127554087092256) (lf 16175145161) (lf 16175145161)) (lf 3391845))) (node (node (node (lf 139271) (lf 1135001673023848492) (lf 139271) (lf 139271)) (node (lf 130303739076749) (lf 8265105209906579554348) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 1022413882771505178) (lf 53331750412365) (lf 53331750412365)) (lf 8892402629997261095088)) (node (node (lf 5435957261) (lf 1080977169192976462) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 8486340042399976734772) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 16846094424) (lf 1777753) (lf 1777753)) (lf 14093884496544902529118)) (node (node (lf 12416458905) (lf 1144008871808172060) (lf 12416458905) (lf 12416458905)) (node (lf 140200551866543) (lf 9298140900131284402234) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709622460577) (lf 6493974571253223391252) (lf 123709622460577) (lf 123709622460577)) (lf 3547567)) (node (node (lf 99517413531813) (lf 1008923970718318620) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 9298239994716249522262) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 114361021104176) (lf 1941707) (lf 1941707)) (lf 3441009))) (node (node (node (lf 1253521) (lf 1026919680013271092) (lf 1253521) (lf 1253521)) (node (lf 97318524510351) (lf 9298185928430976794668) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353743) (lf 1022418281489170468) (lf 132506252353743) (lf 132506252353743)) (lf 2056403)) (node (node (lf 1812111379) (lf 1008923973335646294) (lf 1812111379) (lf 1812111379)) (node (lf 104465954128038) (lf 9298122882434240004148) (lf 104465954128038) (lf 104465954128038)) (node (lf 1008925627905540248) (lf 6789095450437302304780) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3514795)) (node (node (lf 18143888236565) (lf 927840484519739420) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 7896134317226884448332) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 1044916484390502420) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457359)) (node (node (lf 15503532199) (lf 1144037459110920220) (lf 15503532199) (lf 15503532199)) (node (lf 13893198019) (lf 9372026979807314968678) (lf 13893198019) (lf 13893198019)) (node (lf 7584194605) (lf 7674737355146901635140) (lf 7584194605) (lf 7584194605)) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 8926167068) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 8043591158634331406380) (lf 15637881001) (lf 15637881001)) (node (lf 121509793800333) (lf 1022399588314824718) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211023) (lf 15570108510) (lf 7584211023) (lf 7584211023))) (node (node (lf 80999653353768227677749252) (lf 1035930177802911802) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030849709) (lf 9297996778346138517550) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134467) (lf 1130531061630828592) (lf 14430134467) (lf 14430134467)) (lf 8523800663)) (node (node (lf 1252013892092182534) (lf 1035953267547095140) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 483381) (lf 9371864826031473524794) (lf 483381) (lf 483381)) (node (lf 123160135155916) (lf 972854491634925580) (lf 123160135155916) (lf 123160135155916)) (lf 3277077)) (node (node (lf 855771900466610318) (lf 1144016568389681180) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 98531217821732469624815622) (lf 8855446074954330406990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960348811304) (lf 14765211674) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3359067))) (node (node (node (lf 1155205) (lf 810742499852582956) (lf 1155205) (lf 1155205)) (node (lf 24741897609229) (lf 8412634126500250615852) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300615) (lf 15234924564) (lf 114912858300615) (lf 114912858300615)) (lf 16040714415)) (node (node (lf 13892722831) (lf 1135019265209892940) (lf 13892722831) (lf 13892722831)) (node (lf 12148170899) (lf 9298167915131978907694) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 15235334214) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2072827)) (node (node (lf 2214797333) (lf 810742494416699420) (lf 2214797333) (lf 2214797333)) (node (lf 8389042221) (lf 1144016568389894202) (lf 8389042221) (lf 8389042221)) (node (lf 53332690018385) (lf 107761669537806) (lf 53332690018385) (lf 53332690018385)) (lf 3260709)) (node (node (lf 11476967587) (lf 1080977167783411740) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 1135033558256894036) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 104464611000356) (lf 893003) (lf 893003)) (lf 3408231))) (node (node (node (lf 598041) (lf 837765197128482862) (lf 598041) (lf 598041)) (node (lf 1062946280693907596) (lf 9371909854331165917228) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843418129) (lf 1022408385615937568) (lf 62127843418129) (lf 62127843418129)) (lf 974965)) (node (node (lf 9731956877) (lf 1144027564110495822) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319140) (lf 918833285667848244) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103971162662587912732344344) (lf 2056412) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 115457101795695841518534718)) (node (node (lf 1269787) (lf 927837185984806940) (lf 1269787) (lf 1269787)) (node (lf 516129) (lf 9298167921729048674362) (lf 516129) (lf 516129)) (node (lf 123709823778976) (lf 87970862596116) (lf 123709823778976) (lf 123709823778976)) (lf 3162439)) (node (node (lf 6641602578041397330052) (lf 1135024762163740700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638077641) (lf 9371954915616207143002) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 11811930160) (lf 1958091) (lf 1958091)) (lf 3391859))) (node (node (node (lf 1646745) (lf 1080962874132037639) (lf 1646745) (lf 1646745)) (node (lf 131404458762415) (lf 9298239971626505338924) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353741) (lf 124809335046180) (lf 132506252353741) (lf 132506252353741)) (lf 1728691)) (node (node (lf 12013707411) (lf 1080981567373705302) (lf 12013707411) (lf 12013707411)) (node (lf 104465551376534) (lf 9298140896832749518900) (lf 104465551376534) (lf 104465551376534)) (node (lf 12765696389844702937114) (lf 6493974566855176880140) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3211529)) (node (node (lf 1946378261) (lf 1008905279020367900) (lf 1946378261) (lf 1946378261)) (node (lf 14161633475) (lf 8265105227498765598796) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 96767089967126) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244369)) (node (node (lf 8486285992611741450374) (lf 1080990361923141660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504331) (lf 1022398488668962828) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 118760409858116) (lf 8389501005) (lf 8389501005)) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 117656804573212) (lf 1597575) (lf 1597575)) (node (lf 3959808043) (lf 837764094328520748) (lf 3959808043) (lf 3959808043)) (node (lf 8707800064226900869260) (lf 124809334865934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523735119)) (node (node (lf 112711552835723) (lf 1135009369605242938) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030833297) (lf 8855364992568851546158) (lf 132503030833297) (lf 132503030833297)) (node (lf 981902380672499858) (lf 16845766704) (lf 981902380672499858) (lf 981902380672499858)) (lf 16443449529)) (node (node (lf 118207768879251) (lf 1144039658738401380) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857197) (lf 8265069188806141919290) (lf 3959857197) (lf 3959857197)) (node (lf 138553499295948) (lf 9396011020) (lf 138553499295948) (lf 138553499295948)) (lf 3227927)) (node (node (lf 104464343285902) (lf 981896874993221660) (lf 104464343285902) (lf 104464343285902)) (node (lf 118211393151171) (lf 9371981930616901648462) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175145191) (lf 101165807632416) (lf 16175145191) (lf 16175145191)) (lf 3490139))) (node (node (node (lf 122887) (lf 927836090164428844) (lf 122887) (lf 122887)) (node (lf 3288702989) (lf 8412643133699505373228) (lf 3288702989) (lf 3288702989)) (node (lf 1071971074416656582) (lf 1022425977131155478) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 13577312605488510992432)) (node (node (lf 7600842263877932630150) (lf 963883579015348302) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824099) (lf 9298239972726016966702) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 1044959922079203408) (lf 119311441748167) (lf 119311441748167)) (lf 2072701)) (node (node (lf 5973155865) (lf 94563637493788) (lf 5973155865) (lf 5973155865)) (node (lf 4228341807) (lf 8486466146488078221370) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457315920) (lf 972855591146553358) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260711)) (node (node (lf 1351717) (lf 119852807913500) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 9298140915524447191126) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 11006623780) (lf 909387) (lf 909387)) (lf 3342697))) (node (node (node (lf 1187975) (lf 837768495663366196) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 9298140892434703007788) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461298454544) (lf 1022431475360464928) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 811091)) (node (node (lf 10805715085) (lf 125353251864660) (lf 10805715085) (lf 10805715085)) (node (lf 12819308723) (lf 981883680853753908) (lf 12819308723) (lf 12819308723)) (node (lf 12691792317210304249880) (lf 16846225512) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 140204511707326)) (node (node (lf 12550627475) (lf 1008901980485435420) (lf 12550627475) (lf 12550627475)) (node (lf 466993) (lf 9298185936127558189114) (lf 466993) (lf 466993)) (node (lf 843875) (lf 104463537258516) (lf 843875) (lf 843875)) (lf 3342663)) (node (node (lf 1368103) (lf 1035947767908483100) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 8855464099248444571744) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 882809986878046270) (lf 2056395) (lf 2056395)) (lf 3252619))) (node (node (node (lf 1812045835) (lf 1144013269854748679) (lf 1812045835) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 8043591159733843034158) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353681) (lf 1022425978204897318) (lf 132506252353681) (lf 132506252353681)) (lf 8389566549)) (node (node (lf 14161240211) (lf 1008926172224684122) (lf 14161240211) (lf 14161240211)) (node (lf 1515689) (lf 9371954894725486215220) (lf 1515689) (lf 1515689)) (node (lf 121510733439131) (lf 990879888347234316) (lf 121510733439131) (lf 121510733439131)) (lf 3326217)) (node (node (lf 2214830093) (lf 1135006070465789980) (lf 2214830093) (lf 2214830093)) (node (lf 97926090784102505085681668) (lf 9371954907919625748556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 120956346155030) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391829)) (node (node (lf 7046766631) (lf 1144046255204073500) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 1022407284762116108) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980517101) (lf 114362497499206) (lf 16980517101) (lf 16980517101)) (lf 3539327))))) (node (node (node (node (node (lf 548875) (lf 98959536390149) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 7895990184446622285868) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531337228) (lf 1022425976460066828) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906676909) (lf 118761215164496) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 963872583764852794) (lf 13624254603) (lf 13624254603)) (node (lf 3288719405) (lf 837765193840148526) (lf 3288719405) (lf 3288719405)) (node (lf 8855446076609906933904) (lf 1022424879364341808) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2072821)) (node (node (lf 83418980732527781374738436) (lf 1144034161046044762) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228341787) (lf 918836584202731578) (lf 4228341787) (lf 4228341787)) (node (lf 9224362949183415074970) (lf 96766418878476) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211535)) (node (node (lf 10805764239) (lf 963872580610506780) (lf 10805764239) (lf 10805764239)) (node (lf 1026930679425286276) (lf 8855401038958056620110) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071984270166999238) (lf 990879889286758426) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3473751))) (node (node (node (lf 1597587) (lf 131950321729564) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 8486340038001930223660) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784583) (lf 1022405086275698708) (lf 52232238784583) (lf 52232238784583)) (lf 16175194319)) (node (node (lf 918828891648401540) (lf 112159112200268) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1080961228892078224) (lf 8855401021365870575662) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12544308434414017740820) (lf 16845881406) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 134155989614776)) (node (node (lf 14429642899) (lf 1135039056419192944) (lf 14429642899) (lf 14429642899)) (node (lf 434221) (lf 9371873833230728282170) (lf 434221) (lf 434221)) (node (lf 69825498701911) (lf 82472901722126) (lf 69825498701911) (lf 69825498701911)) (lf 3277083)) (node (node (lf 10625756950164750401552) (lf 1144026463994478620) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486430125394151096454) (lf 1080981565829988436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145189) (lf 120957017243680) (lf 16175145189) (lf 16175145189)) (lf 3490145))) (node (node (node (lf 1237127) (lf 1026915282100977708) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 1080958476085788716) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071970524325265550) (lf 15234940950) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 132506789224625)) (node (node (lf 5435957263) (lf 1026933973664432206) (lf 5435957263) (lf 5435957263)) (node (lf 3825639445) (lf 8043618184630142189620) (lf 3825639445) (lf 3825639445)) (node (lf 972895731106496662) (lf 124809335472216) (lf 972895731106496662) (lf 972895731106496662)) (lf 139105000063196)) (node (node (lf 10805780629) (lf 1035922479140667420) (lf 10805780629) (lf 10805780629)) (node (lf 1564859) (lf 8412697184591615311930) (lf 1564859) (lf 1564859)) (node (lf 123709890961617) (lf 7674539170375017906196) (lf 123709890961617) (lf 123709890961617)) (lf 3522875)) (node (node (lf 99517413499043) (lf 138546787287068) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399367) (lf 9371954913417183887446) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 104465416306736) (lf 1958125) (lf 1958125)) (lf 3285391))) (node (node (node (lf 1253509) (lf 98961684070407) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122137102) (lf 9371954890327439704108) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858316945) (lf 15235022880) (lf 114912858316945) (lf 114912858316945)) (lf 2007251)) (node (node (lf 14027202705) (lf 981902375437156438) (lf 14027202705) (lf 14027202705)) (node (lf 12819259559) (lf 8043744285419708792884) (lf 12819259559) (lf 12819259559)) (node (lf 14564384921) (lf 666609716973174796) (lf 14564384921) (lf 14564384921)) (lf 3416479)) (node (node (lf 120409073868947) (lf 1144009971319816220) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 9298239979323086733370) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 114359142055956) (lf 1876069) (lf 1876069)) (lf 3490125)) (node (node (lf 127004935774371) (lf 1035951066443415580) (lf 127004935774371) (lf 127004935774371)) (node (lf 13893214411) (lf 9372026976508780085344) (lf 13893214411) (lf 13893214411)) (node (lf 7584194661) (lf 1044939574134685758) (lf 7584194661) (lf 7584194661)) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 112159246352412) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 9371729710346070769708) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 1044959917515800588) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 14496284760) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 1008908580172857402) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 8412553062806469427246) (lf 7583703085) (lf 7583703085)) (node (lf 6107603027) (lf 120958091026480) (lf 6107603027) (lf 6107603027)) (lf 16980549813)) (node (node (lf 98966046916740) (lf 1080987064931844192) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126004372998078618) (lf 8486421110491804434490) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766861) (lf 990899679556829196) (lf 139103053766861) (lf 139103053766861)) (lf 3178773)) (node (node (lf 12819062935) (lf 1035930175722176540) (lf 12819062935) (lf 12819062935)) (node (lf 56630687948871) (lf 8855419053356566134862) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 101165404979226) (lf 1908841) (lf 1908841)) (lf 3227993))) (node (node (node (lf 172037) (lf 139646903238684) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 7896125292435443646508) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 1130511268542185492) (lf 52232104501263) (lf 52232104501263)) (lf 16040911023)) (node (node (lf 9961593089371192508422) (lf 1026932874152804428) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482931) (lf 8855419035764380090414) (lf 1482931) (lf 1482931)) (node (lf 52232775720983) (lf 124809335324742) (lf 52232775720983) (lf 52232775720983)) (lf 1040507)) (node (node (lf 2214797335) (lf 1144052852743716988) (lf 2214797335) (lf 2214797335)) (node (lf 1024045) (lf 1035930175722389562) (lf 1024045) (lf 1024045)) (node (lf 69825364451407) (lf 96766553096206) (lf 69825364451407) (lf 69825364451407)) (lf 3277089)) (node (node (lf 2617548835) (lf 1008919572671741980) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1080987063388209236) (lf 1646665) (lf 1646665)) (node (lf 16175145129) (lf 990888686051000356) (lf 16175145129) (lf 16175145129)) (lf 3424613))) (node (node (node (lf 204817) (lf 1135001673158066220) (lf 204817) (lf 204817)) (node (lf 792728653582860428) (lf 8412679162496524402732) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843434573) (lf 124809334964250) (lf 62127843434573) (lf 62127843434573)) (lf 1085498367919390896)) (node (node (lf 3288604689) (lf 1080977169327194190) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 8855274923874838855732) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 15235514462) (lf 53332287348821) (lf 53332287348821)) (lf 14093884496544902529086)) (node (node (lf 14563942553) (lf 810743593928343580) (lf 14563942553) (lf 14563942553)) (node (lf 17114325179) (lf 9371927876426256826426) (lf 17114325179) (lf 17114325179)) (node (lf 123709823844560) (lf 7674566191972782178324) (lf 123709823844560) (lf 123709823844560)) (lf 3195205)) (node (node (lf 125905692598437) (lf 1026938369496236060) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270277) (lf 9372081014206750490710) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 118759067680816) (lf 1941675) (lf 1941675)) (lf 3457393))) (node (node (node (lf 1384593) (lf 1026919677798285319) (lf 1384593) (lf 1384593)) (node (lf 105015240155303) (lf 9371972904725949218860) (lf 105015240155303) (lf 105015240155303)) (node (lf 123709085573265) (lf 1022424878559035428) (lf 123709085573265) (lf 123709085573265)) (lf 2056371)) (node (node (lf 1812127763) (lf 1026938371710943318) (lf 1812127763) (lf 1812127763)) (node (lf 104465954128022) (lf 9371909858729212428340) (lf 104465954128022) (lf 104465954128022)) (node (lf 1794139) (lf 7969687071156861091852) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 18143888236557) (lf 98961684070428) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 9371873843126332932172) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 9932881940) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490127)) (node (node (lf 11745419427) (lf 1080989262411497500) (lf 11745419427) (lf 11745419427)) (node (lf 14698537163) (lf 9372081023002843512934) (lf 14698537163) (lf 14698537163)) (node (lf 8389501029) (lf 8560181070686570725444) (lf 8389501029) (lf 8389501029)) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 5637373959) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 8264952087519248678956) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 1022405085873045518) (lf 130306960629901) (lf 130306960629901)) (lf 7584210991)) (node (node (lf 81000833945388945089052676) (lf 1035930177937129530) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030849705) (lf 9371783754641110941742) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 11811971120) (lf 14430134419) (lf 14430134419)) (lf 7986798679)) (node (node (lf 10256777027746147745798) (lf 1135032459349426276) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 483373) (lf 927843783457488954) (lf 483373) (lf 483373)) (node (lf 138553499295962) (lf 120955675066380) (lf 138553499295962) (lf 138553499295962)) (lf 3326229)) (node (node (lf 87971266216078) (lf 927853678659469340) (lf 87971266216078) (lf 87971266216078)) (node (lf 118211393167559) (lf 9298167932724164952142) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282160193960214593576) (lf 127553684439066) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3391835))) (node (node (node (lf 1220741) (lf 837764097616855084) (lf 1220741) (lf 1220741)) (node (lf 3020251149) (lf 9371864818334892130348) (lf 3020251149) (lf 3020251149)) (node (lf 131405666967751) (lf 16845537300) (lf 131405666967751) (lf 131405666967751)) (lf 1974385)) (node (node (lf 11745222795) (lf 1144026464464650316) (lf 11745222795) (lf 11745222795)) (node (lf 1532083) (lf 9371954891426951331886) (lf 1532083) (lf 1532083)) (node (lf 103367511432038939215151126) (lf 16845946950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089211)) (node (node (lf 3825410069) (lf 837764092583575580) (lf 3825410069) (lf 3825410069)) (node (lf 8389042205) (lf 8043744288718243676218) (lf 8389042205) (lf 8389042205)) (node (lf 53332690018337) (lf 891790797853736974) (lf 53332690018337) (lf 53332690018337)) (lf 3326245)) (node (node (lf 12013838499) (lf 1135020364117164060) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 1144046255204073556) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 7305793448880598712356) (lf 892971) (lf 892971)) (lf 3424615))) (node (node (node (lf 598057) (lf 963865986829303854) (lf 598057) (lf 598057)) (node (lf 1062944631225090188) (lf 8265123224305089069100) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192777) (lf 1022413883174158368) (lf 62128917192777) (lf 62128917192777)) (lf 958547)) (node (node (lf 10805715087) (lf 117656670355540) (lf 10805715087) (lf 10805715087)) (node (lf 1098979476296319124) (lf 8043699249423435006004) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12691792317210438565912) (lf 1859678) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 17114808558)) (node (node (lf 50031738724379) (lf 95663149137948) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228325425) (lf 9371954898024021098554) (lf 4228325425) (lf 4228325425)) (node (lf 123709555343520) (lf 7010555462912068419604) (lf 123709555343520) (lf 123709555343520)) (lf 3211591)) (node (node (lf 8412490009117514285188) (lf 1144031961552699420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638143177) (lf 8855473103149164445786) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 127555160834096) (lf 1958059) (lf 1958059)) (lf 3424627))) (node (node (node (lf 1646761) (lf 1135006071070359604) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 9372026947921477763116) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085556881) (lf 1044959919126413348) (lf 123709085556881) (lf 123709085556881)) (lf 1126034062429536434)) (node (node (lf 14161191059) (lf 1135024762768031830) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 9371927873127721943092) (lf 1515577) (lf 1515577)) (node (lf 12765696388194831515674) (lf 6789122472035066576908) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227913)) (node (node (lf 1946378253) (lf 1026919677798285340) (lf 1946378253) (lf 1946378253)) (node (lf 8338874188302428700867) (lf 8486466156383682871372) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 107762206408726) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260753)) (node (node (lf 1384489) (lf 1135033558256893980) (lf 1384489) (lf 1384489)) (node (lf 8043708269824413548682) (lf 1022399588180606988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389500973) (lf 14765555780) (lf 8389500973) (lf 8389500973)) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 119855827861532) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 7896044227642150830124) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 15234875406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523735087)) (node (node (lf 112711552868493) (lf 1135009369739460666) (lf 112711552868493) (lf 112711552868493)) (node (lf 797232803100295312) (lf 9298086850338686091310) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972254741) (lf 124809335210040) (lf 48933972254741) (lf 48933972254741)) (lf 15638143161)) (node (node (lf 1253527) (lf 1080990363332509798) (lf 1253527) (lf 1253527)) (node (lf 8389091381) (lf 8412643141396086767674) (lf 8389091381) (lf 8389091381)) (node (lf 53332690034775) (lf 127552744914956) (lf 53332690034775) (lf 53332690034775)) (lf 3277079)) (node (node (lf 104463940632718) (lf 1008918473160097820) (lf 104463940632718) (lf 104463940632718)) (node (lf 127007486173379) (lf 9298239990318203011150) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404873) (lf 104464342564896) (lf 132506789404873) (lf 132506789404873)) (lf 3318163))) (node (node (node (lf 188423) (lf 94566926155820) (lf 188423) (lf 188423)) (node (lf 3020201997) (lf 9298086849239174463532) (lf 3020201997) (lf 3020201997)) (node (lf 936862535504150670) (lf 1022431474689376278) (lf 936862535504150670) (lf 936862535504150670)) (lf 13577312605488510795824)) (node (node (lf 1187857) (lf 981897977390645326) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 9372026949020989390894) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 13959454800) (lf 119311441748119) (lf 119311441748119)) (lf 1711436586065756268)) (node (node (lf 10268893333) (lf 963864884028997660) (lf 10268893333) (lf 10268893333)) (node (lf 8523341883) (lf 8855401027962940342330) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401457315872) (lf 118756785979406) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3309863)) (node (node (lf 55528894308389) (lf 123151745450012) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352521) (lf 9371927891819419615318) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 96768163708966) (lf 811083) (lf 811083)) (lf 3359083))) (node (node (node (lf 1253511) (lf 837768495797583924) (lf 1253511) (lf 1253511)) (node (lf 34637904994319) (lf 9371927868729675431980) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901350691461164236816) (lf 1022435873407041568) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 679987)) (node (node (lf 11879456909) (lf 126452763508820) (lf 11879456909) (lf 11879456909)) (node (lf 12416606359) (lf 1026919677798547508) (lf 12416606359) (lf 12416606359)) (node (lf 123709622509769) (lf 639588119208902668) (lf 123709622509769) (lf 123709622509769)) (lf 3187075)) (node (node (lf 14698111123) (lf 1026916379263352860) (lf 14698111123) (lf 14698111123)) (node (lf 466977) (lf 9371972912422530613306) (lf 466977) (lf 466977)) (node (lf 1876195) (lf 990899680093700116) (lf 1876195) (lf 1876195)) (lf 3375437)) (node (node (lf 10846892702916925472774) (lf 1080983764853276700) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107537483) (lf 9371972933313251541088) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 107764890763326) (lf 2056363) (lf 2056363)) (lf 3449251))) (node (node (node (lf 1812062219) (lf 918836587491065914) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651726) (lf 8264952088618760306734) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855446076609906966728) (lf 1022431475763118118) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8389566517)) (node (node (lf 7748434236364146507923) (lf 1026940570734198874) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515673) (lf 9298185932829023305780) (lf 1515673) (lf 1515673)) (node (lf 121510733373595) (lf 720652912501719052) (lf 121510733373595) (lf 121510733373595)) (lf 3195149)) (node (node (lf 1946329101) (lf 1144013269854748700) (lf 1946329101) (lf 1946329101)) (node (lf 112713432342723) (lf 9372026965513663807564) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214782563847118798886) (lf 6493974574551758274586) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424597)) (node (node (lf 7046766629) (lf 1144052852273938460) (lf 7046766629) (lf 7046766629)) (node (lf 12248998395249496195084) (lf 1022408384273760268) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175177933) (lf 972886377472131142) (lf 16175177933) (lf 16175177933)) (lf 94566925828124))))) (node (node (node (node (node (lf 286739) (lf 98964972404764) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 8043564137036567134252) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082829) (lf 1022431474018287628) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 14765654096) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403045515) (lf 963872583899070522) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688749) (lf 7896044228741662457902) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609772716176) (lf 1022425978875985968) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2007269)) (node (node (lf 83418980840614172431630340) (lf 1144034161180262490) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959840795) (lf 7896125300132025040954) (lf 3959840795) (lf 3959840795)) (node (lf 1126020317460381850) (lf 101164465455116) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244303)) (node (node (lf 12819112087) (lf 981886979388424220) (lf 12819112087) (lf 12819112087)) (node (lf 1026932878448541828) (lf 9298122896727891165262) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1071984270166999206) (lf 720660609083113498) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3490135))) (node (node (node (lf 1597603) (lf 131950455947292) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 8855274919476792344620) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 1022407285298987028) (lf 44535523106831) (lf 44535523106831)) (lf 16175194287)) (node (node (lf 1171471) (lf 963882479369502796) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 9298122879135705120814) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486509076) (lf 15235317828) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 15571026104)) (node (node (lf 1761431) (lf 1135039056553410672) (lf 1761431) (lf 1761431)) (node (lf 434205) (lf 963872580610719802) (lf 434205) (lf 434205)) (node (lf 69825498701903) (lf 87970459942926) (lf 69825498701903) (lf 69825498701903)) (lf 3178785)) (node (node (lf 15100813465) (lf 113255335444508) (lf 15100813465) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 1135024762163740756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 14765260832) (lf 15638241481) (lf 15638241481)) (lf 3514795))) (node (node (node (lf 1368199) (lf 1035922481221517356) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1144008871808499756) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 16845553686) (lf 1712209) (lf 1712209)) (lf 1085498367919587536)) (node (node (lf 2214731789) (lf 1026933973798649934) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 8264979113515059462196) (lf 31339638464533) (lf 31339638464533)) (node (lf 118761685827734) (lf 124809066037336) (lf 118761685827734) (lf 118761685827734)) (lf 2089087)) (node (node (lf 12416393365) (lf 1080958476085461020) (lf 12416393365) (lf 12416393365)) (node (lf 17114325179) (lf 8486484160886587736122) (lf 17114325179) (lf 17114325179)) (node (lf 123709890961569) (lf 990876590349172756) (lf 123709890961569) (lf 123709890961569)) (lf 3350935)) (node (node (lf 125905692565667) (lf 139646433132572) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 8486529212276024311894) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 107763951239216) (lf 1941731) (lf 1941731)) (lf 3375473))) (node (node (node (lf 1384581) (lf 963869285229969460) (lf 1384581) (lf 1384581)) (node (lf 97318524510375) (lf 8486529189186280128556) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085573321) (lf 16845635616) (lf 123709085573321) (lf 123709085573321)) (lf 2007219)) (node (node (lf 1204243) (lf 981902375571374166) (lf 1204243) (lf 1204243)) (node (lf 12013854871) (lf 8265105214304626065460) (lf 12013854871) (lf 12013854871)) (node (lf 15101272265) (lf 81373255860236) (lf 15101272265) (lf 15101272265)) (lf 3449251)) (node (node (lf 120409073868939) (lf 837768490630152220) (lf 120409073868939) (lf 120409073868939)) (node (lf 4765294659) (lf 9372026955618059157562) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 120956211937300) (lf 57731139018789) (lf 57731139018789)) (lf 3408207)) (node (node (lf 11745435815) (lf 1080987063388209180) (lf 11745435815) (lf 11745435815)) (node (lf 13758980291) (lf 9372081019704308629600) (lf 13758980291) (lf 13758980291)) (node (lf 8389533805) (lf 12751454270) (lf 8389533805) (lf 8389533805)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 113258757996572) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 6862999537914772619308) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301325) (lf 15234859020) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211047) (lf 1802334) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 1026922978548154426) (lf 1155085) (lf 1155085)) (node (lf 97318524526761) (lf 8486340039101441851438) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107619411) (lf 124809335144496) (lf 6107619411) (lf 6107619411)) (lf 16443547829)) (node (node (lf 98966248267908) (lf 1135030260326170720) (lf 98966248267908) (lf 98966248267908)) (node (lf 1126002723126591642) (lf 8855355991966666555450) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103322218701) (lf 891789698342109196) (lf 139103322218701) (lf 139103322218701)) (lf 3195157)) (node (node (lf 12819062927) (lf 1080966172666970140) (lf 12819062927) (lf 12819062927)) (node (lf 98530627489893313900199942) (lf 9298140911126400680014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 114359544709146) (lf 62129454243941) (lf 62129454243941)) (lf 3277145))) (node (node (node (lf 303109) (lf 139647037456412) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 8043699245025388494892) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 1022431474555158548) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718415)) (node (node (lf 9961593105863934074886) (lf 1035940073407561804) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12550840499) (lf 9298140893534214635566) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 124807858077766) (lf 48934106488855) (lf 48934106488855)) (lf 1007707)) (node (node (lf 3825410071) (lf 1144052852877934716) (lf 3825410071) (lf 3825410071)) (node (lf 1024029) (lf 1080966172667183162) (lf 1024029) (lf 1024029)) (node (lf 69825364418639) (lf 101164599672846) (lf 69825364418639) (lf 69825364418639)) (lf 3178789)) (node (node (lf 2885984291) (lf 1026933971449659420) (lf 2885984291) (lf 2885984291)) (node (lf 4899528773) (lf 1144039658134208596) (lf 4899528773) (lf 4899528773)) (node (lf 8855486620552901755048) (lf 96768029491236) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457381))) (node (node (node (lf 335889) (lf 1144008872278605868) (lf 335889) (lf 335889)) (node (lf 1062946280693907620) (lf 8486466138791496826924) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192783) (lf 15234973722) (lf 62128917192783) (lf 62128917192783)) (lf 1085498367650955440)) (node (node (lf 5436088337) (lf 1135020364721520718) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025317) (lf 9297996781644673400884) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332377) (lf 127558584336488) (lf 53332287332377) (lf 53332287332377)) (lf 14093884496544902398014)) (node (node (lf 14564139161) (lf 837765192095219740) (lf 14564139161) (lf 14564139161)) (node (lf 1564847) (lf 8486511182484352008250) (lf 1564847) (lf 1564847)) (node (lf 1013430876934635680) (lf 990879888884105236) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3227973)) (node (node (lf 125906229469349) (lf 1035945568885194780) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012101) (lf 8855446081551400173658) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 120958090985520) (lf 1958115) (lf 1958115)) (lf 3482023))) (node (node (node (lf 1646737) (lf 1035926877187244039) (lf 1646737) (lf 1646737)) (node (lf 97318524477583) (lf 8855473077860397006892) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595473) (lf 1130511269615927332) (lf 132505178595473) (lf 132505178595473)) (lf 1859795)) (node (node (lf 10134659219) (lf 1035945570965700694) (lf 10134659219) (lf 10134659219)) (node (lf 101167016493206) (lf 8265123228703135580212) (lf 101167016493206) (lf 101167016493206)) (node (lf 12765696389844703002698) (lf 990876589812301836) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3383707)) (node (node (lf 2214830107) (lf 963869282075574300) (lf 2214830107) (lf 2214830107)) (node (lf 13624729795) (lf 1080976068271833164) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 127553281785876) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178833)) (node (node (lf 15503515811) (lf 1135032458745249820) (lf 15503515811) (lf 15503515811)) (node (lf 13893197963) (lf 9372081028500401651824) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 8560226106682844512324) (lf 7315693645) (lf 7315693645)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 9060384796) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 8855247897879028072492) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 1022413881966198798) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523735143)) (node (node (lf 81000834017446539126980612) (lf 1080966174076698682) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030849681) (lf 918829987132964910) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698569923) (lf 15235153968) (lf 14698569923) (lf 14698569923)) (lf 16443580633)) (node (node (lf 1252047977019793414) (lf 1135032459483644004) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 483357) (lf 7896134307331279798330) (lf 483357) (lf 483357)) (node (lf 1135030266232520908) (lf 1044956069225103372) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3162391)) (node (node (lf 104464343318678) (lf 112155823800348) (lf 104464343318678) (lf 104464343318678)) (node (lf 127007486189767) (lf 9371954909019137376334) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404901) (lf 91270202834976) (lf 132506789404901) (lf 132506789404901)) (lf 3440987))) (node (node (node (lf 1351813) (lf 837764097751072812) (lf 1351813) (lf 1351813)) (node (lf 3288703013) (lf 927836086876094508) (lf 3288703013) (lf 3288703013)) (node (lf 114912858267791) (lf 1022405086409916438) (lf 114912858267791) (lf 114912858267791)) (lf 62129454063665)) (node (node (lf 13892706443) (lf 113258623828046) (lf 13892706443) (lf 13892706443)) (node (lf 1466531) (lf 8855473078959908634670) (lf 1466531) (lf 1466531)) (node (lf 103367511405016791359471638) (lf 1022435876628267088) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2056411)) (node (node (lf 5972893717) (lf 918828887084204060) (lf 5972893717) (lf 5972893717)) (node (lf 8388976669) (lf 8265105217603160948794) (lf 8388976669) (lf 8388976669)) (node (lf 53332689952801) (lf 108861181181966) (lf 53332689952801) (lf 53332689952801)) (lf 3211559)) (node (node (lf 12013887651) (lf 1144027563506122780) (lf 12013887651) (lf 12013887651)) (node (lf 5436416069) (lf 8265123247394833252438) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 990899681167441956) (lf 909411) (lf 909411)) (lf 3457383))) (node (node (node (lf 79791760605869320014184452) (lf 1080959577006932014) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062946280693858444) (lf 8412697176895033917484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192721) (lf 1022424878290599968) (lf 62128917192721) (lf 62128917192721)) (lf 974947)) (node (node (lf 11879456911) (lf 119855693643860) (lf 11879456911) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 8043708256622689763380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691760790363645214744) (lf 2056286) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 140204511707326)) (node (node (lf 10404224881745549475850) (lf 963865983540641820) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4228325409) (lf 8486529196882861523002) (lf 4228325409) (lf 4228325409)) (node (lf 1013430876934635680) (lf 96766955749396) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3260743)) (node (node (lf 8412526037914533249156) (lf 1008926169741606940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262142083443769540) (lf 9298239996915272777818) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859787) (lf 104465953177656) (lf 1859787) (lf 1859787)) (lf 3473779))) (node (node (node (lf 7379454317793767374980) (lf 1135006071204577332) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7010555477762724118670) (lf 9372080991117006307372) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579089) (lf 15235055652) (lf 132505178579089) (lf 132505178579089)) (lf 2007157)) (node (node (lf 10403111059) (lf 1144031962022789206) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 8855446060660679245876) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825607806998102042) (lf 7674566187574735667212) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260681)) (node (node (lf 18143888187405) (lf 1035926877187244060) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 8855401037858544992332) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 891795195900248086) (lf 1892455) (lf 1892455)) (lf 3342673)) (node (node (lf 2751782949) (lf 1144040757645852700) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1022401787203895308) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 13154107460) (lf 7315497005) (lf 7315497005)) (lf 3473791)))) (node (node (node (node (lf 1335435) (lf 123154362794012) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 8043618180232095678508) (lf 11611234467) (lf 11611234467)) (node (lf 8707854107422429315212) (lf 16845488142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449731119)) (node (node (lf 774698310208405636) (lf 1144016568860000314) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080961229026328744) (lf 1080959575597416494) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12544308436063486623812) (lf 15235219512) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16376463576)) (node (node (lf 14429659287) (lf 1135033558861054054) (lf 14429659287) (lf 14429659287)) (node (lf 3959791645) (lf 8486430117691059191866) (lf 3959791645) (lf 3959791645)) (node (lf 53332690034767) (lf 666610816484802574) (lf 53332690034767) (lf 53332690034767)) (lf 3326231)) (node (node (lf 1318945) (lf 1026932871938015260) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 9372026966613175435342) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404841) (lf 107762877497376) (lf 132506789404841) (lf 132506789404841)) (lf 3375457))) (node (node (node (lf 319495) (lf 963864887183458348) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 981879282807242796) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781587041621250719886) (lf 1022435872735952918) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 132507192074417)) (node (node (lf 1140973581) (lf 981897977524863054) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 7600896326860307644468) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 15235416144) (lf 119311441649815) (lf 119311441649815)) (lf 1139548161054703836)) (node (node (lf 10805780631) (lf 981879282806915100) (lf 10805780631) (lf 10805780631)) (node (lf 8523341871) (lf 9298122885732774887482) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457250336) (lf 120955809284110) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359023)) (node (node (lf 55528894341157) (lf 125351037141020) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094345) (lf 8486511197877514797142) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 120957419896870) (lf 811051) (lf 811051)) (lf 3391851))) (node (node (node (lf 1384583) (lf 918833288956182580) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 8412724198492798189612) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858317001) (lf 124809335013408) (lf 114912858317001) (lf 114912858317001)) (lf 111830139851395718072385586)) (node (node (lf 14026940557) (lf 131950321729620) (lf 14026940557) (lf 14026940557)) (node (lf 12819308711) (lf 1080962874132299828) (lf 12819308711) (lf 12819308711)) (node (lf 15101272279) (lf 5682263784414951669772) (lf 15101272279) (lf 15101272279)) (lf 3195139)) (node (node (lf 12550627467) (lf 1035923578652311580) (lf 12550627467) (lf 12550627467)) (node (lf 401441) (lf 8855473085556978401338) (lf 401441) (lf 401441)) (node (lf 1892579) (lf 7674737328758622568468) (lf 1892579) (lf 1892579)) (lf 3391821)) (node (node (lf 88859811084653856798556166) (lf 1135026961187029020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 8855473106447699329120) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 936853182406590526) (lf 1663147) (lf 1663147)) (lf 3187075))) (node (node (node (lf 9597722763) (lf 927843786745823290) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 8855247898978539700270) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8265082710607389065360) (lf 124809335062566) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7852564565)) (node (node (lf 1220629) (lf 1035947769988956250) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 9371972909123995729972) (lf 12416622761) (lf 12416622761)) (node (lf 1126020867820241098) (lf 87970325725196) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3244301)) (node (node (lf 10805797015) (lf 918836583665713180) (lf 10805797015) (lf 10805797015)) (node (lf 125907840344261) (lf 1080977167783460942) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563297027211302) (lf 6789122479731647971354) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490133)) (node (node (lf 7046832169) (lf 6641611587432091074604) (lf 7046832169) (lf 7046832169)) (node (lf 100344827885064449117683724) (lf 1022413881831981068) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175177901) (lf 1044956073117417542) (lf 16175177901) (lf 16175177901)) (lf 94567060045852))))))
set_option maxRecDepth 524288 in
private def p26485 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x223c5ad8915122e01dc06f82531e9d223e35c8c9b06320d7c448888f18ce038c03b4f4b9e9a1ae47a8832d0632288c448888f1e953d467a686b916b6245448b807705363d3e18a8a6a915b3d3433086a10b5a16ac650835d06b6319c64d864511593d3635c8661118e3d343518ca1029a0d746334f4d8b4a0c047a68b5b06262bf27a6c3010b4a2b2619483191591231e330869f029e1a82456c5db0ba2193466188ad01c201dc7348043196a10fc60f8427118d1cc62888cd28de71cc437946f789b6015c37b878e9e970a6c03b48ad9986176c01c8033083632a460883f911593d2602182809237246448d80769e8f036403b4f45829e01da7a1c52d170d3d061d084e1098e04fc2aa413b825e04ec25a4f3f9c4a19ec2d986bc9e7b12441b883a29ca7088c10f802886971ad4318834a8f27394c3c94f3b8fba1e0a79cc7a70ed93cde0a7820f1e6b039403b47b78f9e1eda799c28504c53cc61d085849e5f18ec14182789e5b123c28e84ee9e571ae4360866706153ace2f58eb29e531f9c3d04f278d22185c3654f258bae19bc2824f23871a15ea790c58f0c753c7e231843e8f7f0f9420b4795879e01da32dc7950f7e196a390c7df0e413c7637b80569e37123c25a4f198bfa191a78bc6110d953c563e085c29e27188c36a4f118bfe0fb47784f0f8a161b0c33284fe9db31ae433982bb057a3b6428346e58dca1f92786c44d0c793c2e15a8eac9e13054c7734eb98d5e0f742f98eb89e0f089c2f04f0581721102777ceef0f053c0e3f8879297ab1ae40b383f317aa3bfa780c6ad0da13bfe35c822d02ce0c3a77ec3a11c2d1e9630d86d08dd71bac3d24e398d7238e2765c3451d953bee26684b49dcf1ae415a8345061938be19f8e2e85431ae4773429f854201b414f4ef98d720d1c36d4ef78d72058c7154ef5824e0bca779c127098d3bc631285e09ddf1f743fa4eed87de0fac0144eeb8d5a1af474986cd8d5a1a4430b86cc8aff156c2bf4ee98abe18ac1d0858a9dcf058c55b434b86961b5a772c207040215c23dec55f0ac607ca32dc4ef0cb6170a377c6ef0f7a170a3cdc6eb0f353b8e2f98ee18a5a1ab476f86bd0fc61bbc3c987ef0e913b7e29683df0c361ab432986550d96120c2774edd8fce1e5276dc3f31db30fc40144ed784423a8e35c82b51d453b56365848389061e52769c28d0c753b462c7857c9d9f1d0c3fa4ecd8ac2158c0144ecb8d720ad41884ec98d2614bc3654ec78fd61d8e3e787629d8b143c30386c49d87111c2204ec18c763afe3f287e70f911b7636e870301593af670f87c69d7717ac374863b0e7e1fc43e34e738c1639ca75cc7f30dca1e543f786ef0fc61af432a84ee9d6f184475ac6ad0d993ace146863c9d63157434586010ae13abe05c8227069209f2756c12705d93a4e74987ee9d4f19cc2644e278d5a3a9a3a1c7dd0f691ba610b828704c11b9e71385c284cb156c30685d30d9a1fbc3fa87f70dde1b9c37487c70f6a1d0c2bf826104ca0e2c2da80a7087a3aae223863c9d5303741514ea7842e0cfc14286d31d1e0982752c5c30f321f3c3e04ea3868a0c2a750c48b09653a7e248812709911b2e35686ca9d3b13bc2008e9b8f261fc43ae4e998a8e066a74bc21b0516098274ac7931d271fc43f14e918f9e1d0a747c7430f9e1fda37bc7c50ded3a361b483a49d1700dc10081b103ad3a2607081aa9d0f1f843944e8589221402741c0f501e619d2740c2af0615027e31380a5013e17f404282290bc139fe15682ec9cfb00d4344810e9cf700d40a380769cf306c40ea4e778d120b5273ac04906de0f941d14e738d7208842f04e718c560f942f04e6f808e081403b4e6d843a182c735c3e90bc139a602483c900ed36ae6d586371b41399e73280a10c16093a732c033013d1cc63f087308ea71f7c3a94e6381ba0282730c6b30c021a2c3604e5f87a601da72ec0ef021938f635b8e3c9cb701ac27547c38eca170c37587c297d7122c26684b294df27cc5f58a6e9cb318cc2224beb868a2faa72bc15d02c200a272ace1b0a75394e3f8879e89071b943f9447d88fa01bc2414e19824e06725eac6730a0d2ade70c850694df27cc55b8bd514de2faa71bc39b00513876225853e94df058c5374ab793e62adc0a981551c3a2d7a537c6b906560ad453782210621387635c82b5065629bc110830e956f27cc55b8beb862e2d7a55bcbeb056a2ada5d8c5590d0217c471b4ab78a421ab470e8ab70fe61b943ca8bb09ca304042514e4f824e130a726c2af05b1392e0cb827103293926266853a9c8f15742b747498d5a186c1ef86cb0cb213ba376c6ed0e9139161e6869e9c870ad433a4e1b9c3e1e7a55bc6ad1c362ada720c6b71c7f124471ec3ed09fd38b635b8e2c9c771ae415a830a9c730ad4113830a9c6f06fc2b64ab786862ada71ac44b0a7538ce35687930f2a1bbc37287e30fe61af42d886ca9c631c0c3ef876e9c5f1ab436787f30dca1e541ee85f71c52196c2774e1d8d7238741854e2d87da38ae24885069c531ab430e82170d9a170c3f98e278fce1efa712c6af1c4712342774e2186d20f0c34383849c3f1fc43f74e1d8d720c340a986af1c3a2ec6278848d176138761138ab70baa1ae43ca86e50fe6386c36d8bea9c37187419f86d09c33125c24c80289c2f157c31681f10b15385603580710549) (q (ReplayFast.packedGroup 6 0x17743e047f18a8e3a223b6c7ef109620a43b687f090531a243f8c32510e91fbe01980370526087412847df8bbe09523dac8750bbb1a243b64267850a177202cc0390ba2245402c876d10ea06fc133884a8f071754326426780b21db443a8033006e0954110878280b3099c33386890d3221d4033805904ce166c00881f30f6a0baa3e0c8750f6b0d143c1c31311351db601a8037055a1db239fc7f10e7d1db617c82d684cf099c01b8c7704ce00e42e88915194e159c66c46d783ee3202133c2670d121b5a3b4c62508d6191a3b3c6270e07089c1a182808deb0c9442546d790520c9c43a46d186720cfc49686a98c461b5a330c6210b0d099e22e82671e2624b22eec21704c1099e22e80390ba2245413388cf0c4a191c23584630bba22cc47083790cc119b674d83fa8cc300e46fb45dd921e1484292890311ea146c71f426784ce149c297890f11ea137c34f426784ce243c30d86ad0cc21884313891f10b21a4419f86d30fea1f743c1869f09be1774336466184ce243c30d8647088e11cc45983db0cc210bc3b487dd0f061a7c336c4cb09be23d447086931d4119861c5869f0b0a137c48f85dd871a23d2133c5dd0a62108c019803704ce191c32dc5d504a9099e031806904ce11fa2eec84b0d420c9417c88748ba315742ee45c38f6a1f743b44267921e118c46785270c36111c01c826707b2177c2e985d70b86247c79387f70f9e1dac21880a70ba224542eec6870b4a15ba2e8c91f0d2200cc01b85590ba2216419f85dd04a2212c2f88e288bbb018c019803700ce095414e45d1869e00dc01c827d0c8a17446f48ddd0ace36ca2e8c33d1d46226a2e1c61b0d5a166c2c28587071610bc3b687a70ff21b4419f81f110b1099e293861b0d5a11742e18f270da2247c19f855f0b3618842c388590c92099c2f045c38fde1fc43cf853f034220a222ec6b90ba2177435486b50d6e20dc426858d0b36117401b80330cc219b4223864504a2170c23984630cb519b601980390bb6106c37a88b28cc311740198039109a166c41b86b50bb61ae42f686790cc2106c33686f5115e21f419e8eea8cdb0c6444f4661906e17b422e8033006e213435b85dd0c8a09442e184630cda1f7c330466d806600dc35a87df109d198641d8ee11081196e2ac8903125a226c48f884b121e233c10c86910c2e17c429083df0cb61f9c3b387b30fe610c42be86d3014e097c0ed827b10b1170e2cd85590d6e1ad435486b90e0617bc3308903125a226c48f884b07ba086430b85c30f821f3c3cc866d08d6233c470852d1c4519b61ee890f0a42388c47046618d72198433647af8f9e1eba3efcc9b18f208e4608470390fa22cc19088388cdb220c190883c8cc300d40198037007219b43308379180630b4637823d05920b6441946f5998632a41fc8c108dbb00ec36e44db8c2e15ea23bc7db0dea015a22ec45d0cc2245c42685ad0ba211dc3268b911eba166c31a8c6709b61a7438146f380ae1bcc0e0478d8f5a1f743f4470386ba328226dccc30cc23d7463380cf0d46332c1de81390a72116c3b9876f0fb61f7c3c6870309b613642548c47074e00941b48ca9093a30d40a38108988f32d402084af188e050403b80dd01ae304460f8079015911763308917109a16b42e884770c9a2e447ae859b0c6a108c6618c67019e335c3518ccb027214e422e83a91eb6035c7ac445d9986332c1de84230cd612a426c878d0fb61dcc22e8e631eb6131406b8e8d828201da731c3f7074a3a340108ca907f2398c6084cd799863d7c272807701ae307c2148cd69ebf330c21183a9196a109466b426d84da07ca7aec8ad111e1a8a641c7890e2f1f7c38b4bb789d201da447c14b111d2e462e885db0086012421f8b910d3a2edc7ad8c828fa71f9c3e9865e9eb7330c65a8427183d320e33580450092131445d8ccb095e32d25dbc045188d11de426891708ee19845db86a30c8a16b46418f5985fa01da5ddc1a517761c6a641cccb193619ac2ee85d1008a010c0238049188e307c641827b196a131412d84af10a92f165de81050f161c3e3f0870e88ef11ec23b4bbd8772136a5dbc6450d3a2ef40718ca1176e326a5dec69d0c8a16b46508c9b172201dc0a68bb786c2319a5c8c047008a19b41774b8981d204525c1cb830a3a147c2908b8897072e0c5cb852917892e0e295852d17052e2e5c5852f176d2e065de852317211cc62928527170111de23b86b70e613a1e5f38bd10a562f0a37ece870df93d5e2748f5588f601da7a9c045008e0bca7a8c6810fab1f743ea865e9e9f1f6c3c64f4d8e4e3d2e3ef87029e8706943c68bbb8fb61caa5c7cb8f1e862eea5c7c52b0a5e2e3a3b8c77119b71f8437e48c7824e0bba456c14d111f038403b485d808a011c177484d906e245c33485d10cc2192432386a1118e083c072885d111e01dc73780490b0e2134490485d90ba223e01b803919b631e42b38ca890ef0c8418e883290bb039433086a1041e231c03b8e6f0ba219a42c380490d72213418c8894909b336c6418579196920de48b86690ba219847a6888f0b4a1924323856f0d4215c410780e5007201dc42686b9065a0ca418c883703a22172426c6b9113a0c54189884d03a221da447c9170ba222b4447820f0b5a192248bc5d10cc216ac323889187a21a7a447cf4d0bba174435c8f4b0c9a) (ReplayFast.packedGroup 6 0x13bc3f98fba896b3bbc25a4fc18f421e7c3728e1f1f7f1af42d886ca9f7b387c2778fbb8b761b2a7dcc58d0d3d3ede2c6838b0b093ed63cd84f09f6718b42c24fb1836a074a7d7c77f0fd93eb606c827c9f13143c7c44fab89ce168434f4fa9893a35b27d3cedd09dd3e9633d8f749f47180434586be9f430f1c1e4869e8adf169c2b74f9f8c060dfc72347d38fa61fca7c5c6011f153b461bc8ed09f3b1a1479183d50d453e6e23685549f33084c2d74f9783f611da7cac22706153a762f78e9c9da33b445c44f9383a20b4a7c8c7f31dba2e227c7c3791be91f9e76e86e50fcd3e361bc84cd091619fc24f4f8b8d16391a7c4c6070d7d3e1e2e586be9f0b151c3534f8388c20f9421d4f818d2a1fdc3fa87b71e76136c259858d09961a9a7bfc3dd0dd13df631886d48f271e4c29e4f7b8ad23de624f877f0f613dde28986be9eeb17cc35e4f738c0e143435f4f638be63d8c7b8ce950d793dbe1f6850b09fd3db630386c09ec7123c7abc3dd09dd3cfe28484fe9e5b08240ec4f238d0a1a8278ac2110b5d3c3e1ef84ee9da3127c3be87969d77124427f4e9d86f215a2184c21b0611399e31786d49c4f3cec259443d8ba610f2677c369074d2e261ee8e2484cb1ab41324ab78d5e3a72447c05d19dd20de23c8f568fcf1aac79f47e1850e3aea04fc033013d1f7635b8ab68fb700cc733456f8aba15ba3ecc6951e451f5e35b8f0e8f9f187471347498a5a1d223e6c55b1ec51f1601e8b8889b7156c26d426d808e09b23ddc20f111d1eae35688368dd31abc796457b8c2a1ba22b4c5590ad1040e016810286f7156c2bd41c3805e070a0e0c02f0381025e018837a805700ac04b40938056024a04ac02b0129045601e8114823300f408c4117807a045a089c03d0225041e0168106815700ec05540ad807602b2057c03b015d077e01f81de83c300fc0f041dd807e0772082c02d02090e460208390872701041c9438f80820e3a367c6ad0d9d15f62ad857c8ebf1f9c3af477b8fce1dea3d3c7e70f551b863e286e08e771f1439d47338f8a1cca384c7c50e111dd63e287748eaf1f143ab474f8fb61d3a39cc7db0e711c6e3ed871a8e231f6c38847878f4e1e1a3bfc7a70efd1d963d387648f731f3c78a47ad8f9e1f323bec7dd0ef91d463ee87ac8e8f1d1c3a8479d8e8e1eea3c8c7470f211dde3a387768eb71d1c3ad474d8f3a1ee239ec79d0e791b7e3f086de8df71f843a6465f8fb2197a37cc7d70cbd015e37d80568de31be402b46e38de2015a005c6e300151b86370800a8dbf1b7c005474b86f217bc33f8403011e09540dd856c8e8b1d143a587fb0da5330e307855b1da11e9635687a486131ac418446bd8d561af2369c6ad0da513ce35784f289ef1abc27b44ef8d5e13ba278c6af09e113d635784f48ad715642b5456d8ab215b2219c049086530b62ff8c2c8d6b158466146a98d6a1aa2330c55f0cc131e62318c78986b17f461a445d8d66117279ec0491e793c4e35a8f129dcb15747724eaf8c663aba762c6b31d893b2630d8ec89c571adc7154e858d6e3a12740c6b91d0139e61008e7883e7011c0f943a780920e9a1d5c04907550e9602483a4874701241d143a980920ea236cc6b50db11b5635a86d48db71ad436d41d5806e0752281c6b70a05140635b850086231ae418845078d6e141a27fc6b709fd141635b85048d871acc36140a38066028a050c033014106e62b181b886eb15841ba410d806a0432084c035021102ee02180ba8b17157c2c54e5d806a3972052c0330149042e01a810a821f00d408745718aba15c22b9c55d0ae516262af85888b0f157c2c345858abe16120e9c03703a5076601b81d883af00dc0eb438380720e0a1c0c03907010e1e01c8386870b00e41c2438980720e22185c6b906150c3635c830c861f1ae418745758aba15d2362c6b30d891b0635986c08d7f1acc35f4f5f8d563d7a2e8c5f90ba11fbe2ff87ee9e4b1adc79247bd808e1ef2710c0391c413dae1d3856106e219d27b2c67501fa3d927b4c5d9045a08ac33a8f67892612540144f658bb23d923b6c13700621db27b2c5d7011a3b321fac37307ea007424d4f638c2e15f2219c43306de0e927b0c6630d3d227e2af81f1113d3d7e35786b116953d6e34385a50d3d3cc615a83451de93ca6312855f0b363cc266bccd71cc701242634e3f80ee39a40218442985b0a6c6164e299bb20d846d44bc98d221a4c5e44c6f85fa31ba711ce230a4e14945c34e23972a14bc5e1456f8d0e39142b74d8d9b1a0d846f4cd8b02da34126c6cd5902d636326c4c6650d4533be08f84e519dd335e2638cd7098533be26384c3078a335e1b883a4999705340d54cc3878e0f341ba4bb789ce2eda65ac16b02ee33ba654c14302821a8a650c62508853206274855498f318941f2844098df0bec03b4c679ace05dc68a4c478b5a0bec3504c358c4a118c3264c2d8c4a11bc3264c1185fa04741764c038c4a16ac23486468fcb3ca43f24bc58cca12f43514b918abe227a48bc3df1c491f061c68cae80b301643e085dd065e201a457c62508d6110a44fc59b0cc121666a98cff02e23622426c62508d61932420c59b0c42192241bc48f0a5613c23b5c7cf0ed520a629586ca8f830ca402c476d893a2f1225dc4bb0ce91b46019803704a901663b68859006e117436880591b66))) (q (q (ReplayFast.packedGroup 6 0xa844ad82c18d26255c26f8e4e85430a84348895f0d26255c2988f688543184488086cb0fe61b9486c89630fee1eb43b1880110060b044a884510bd218f4141828d126218241108253011e10041ec83dd12b2058c5ea90c905410b0630891010d961fcc76e86e521b2258c34287f50d5a438440088030d72181c35f89550a1a256424684ef09e216f40a987d5054e0b04266900312ad4406292910112ad44163428e42a207113c1ef842ea2031484293895921bf437c4a94f698abe256c15a86b91002200c31489652202390c7b484890922125424989590a42383c28a85130c0e440c3cd87f91ce2254c3d283390622057c79881ef005139c62af8e70a207157c78784ef12a60f6482851018d121a144a690ff8652258a7d4cdf71f52383287ec91712b143ee0b18e36a1f30ca44a650f787da10ea87ac58f0c1e3b4a2a1c23712c50b062a182c121e9150e3fc86eb0fee1eb4308823712b614844ac850d12a211442f4854306be18f287ac94d0ff21bac3fa877d046e256c870853b08a225442868959091a128c07f9036858308dc4ad90e121ea0b044ac50f58ff21bac11b895b0a1a2544228853b0a4a149c4ab89531c5a058c189894e85831fcc76e87f50efa1ab4290848d09de128c2de82c10fa943ce0b18ee6846f1a1411b50f181ca0a72877c0fb093543b619c8e3a9da717ac76950eb8b2e18843234f9b834e13842aa4237846e1b026dbc1a91f3515b67e3838106d2130211dc7af0f3108de4aa8f8912a218044ae83790bf618244988db70bc6142c4ac83dd21c2391414f8dc7046e08ec2b690e5080515a62b483fb21cb1d943d84e4587120f3c7224db79f121afc30486010bf624c44b08db7053e0a344aa895112ba0de417c8f9d0712371a6dbc95512a225741bc8961126225340df8db709ce0e2414f828d1b8d36de34f8db7079e0e226dbc69f0d46084c0ec8db6a1c343948708e6112c543a62cc86a4a1cf0e34764852f0fee1dac21750e592ba19fc4aa50e38c2217a42288638a1c319ec4aa50df82c638b23dfc4610f7d43761578e4d05a6051c08447a78f4e1f2286dc25704a607141118028a1b3179c5ef832f12a9435e17c8e7e9fef18147fb50d59d7a18e25efc67b0d7929be5378bdea1a716b402c8076a1a31a5c33a411b8046007408d9074a19f3a0c86350ab87ca18cc855470b8eb61c2a866c62d04f1432e86286e2884310842e58418882b105420485e0a1930aec115830ea18f051408450c58e2e044a861c177020943062a2864ca17f1a3c2ba50bd8eb61c7a221c49d06ce025a21ec43d08851d1e29c8e0c8e03025c3a38700a177039424350b9881e121a85bc07500e213aa826c071209942d6089800703b942ce0a581aaa1630f241d450af80de06aa856c5c50ba61072855c60b201d42a631b8e12a14f01d403684848dbb01f436e50a581de0422851c0e1054601c40d550a186a21b6284fc0db1995427683081090d123a0a760c5e71d81426e15682ea9d4f049c7538ef4a13318b40f88586a12f182434686be8823101c20885e0a12b22dc29688d68df31edc37c40f981f219d2849c2ad0ce94246078810885bb0b7433a508f88160e02846c0810141422e03c80ad012a1c1666d8704a0a7040c8298114a1130ae40145079a0f21c1a843c67105dd38de1f6850682473d9c83a84c1024638da842c20903ad3b0676086bca107082c0ea479580721e52840c49b0ce941fe247848b175541f60768112a0f701f405650798e36044a83bc62508811656378874d0b2941d67b384c2a0e7086c1314cef878633ba838c21f0bc141be0d681c0a0db09140ea506b86260c941938934a0d30cb418c8329141d419e01c80330835419678090639c3614fa82fc22120be40b2721c6b91c8541860a4810ea0bf199c187505d856a412a82dc35b1b35416624584a2a0af036c05250558c5607bc2c550538e1e1c62828c62b0bc1413e34682af0d8217341874b7788962dda805c5ef2015413603582a2a0970d0c1138310a0930f74201504782021292821cf1d2085411630e8ab0a0871e3c26b50418d0a1a7a81fcf69061540f634986cea07707c417950398cb216ec277503785f2408281ac7f90fda40ce78086cf0b6240c632986bca05f2c842258b0ea05b18243604fb989963ee280cc689203140ae0358108a05318ac1d08584a04f06fc340856aa04b17b435e50238c3a3c02810c2ad1ced407e1d08e171575407634686c0a0371a14351501985f21a8a80bc2ad05f20b4a80ac21d04a5404e10e827ca0231a3c33a500f843a1782806c48d09e1402e1bc856ca013074416c4eef9dde3c6a803ceed0bc13e4e3478f92a00b1af474986cea0073da4187500188c23ffe1f28fcb8c563f2a7fec5bd09dd3fee03f80289ff31a3c7fbc1d10ae13fd62c685869df7122c77d4ff38bbe094a7f8c0db08353fbe1ce80289fdb01ac2434feb83a23fa630285749fcf18cc2f04fe58916127a7f1c693099a1b3c7f0ce1b0a793f7e110830a9fbb157433a4fdb8f361fe43674fd98fe61b9435e4fd78bda19e435e4fd584423a027e9c0831cc93f462468fba9f9f052c03b4f3f87d23cfa7e6c5090aa53f2e1d0843a9f9318ac33283a10b0a1a5c2604fc786da0e02314c6290da938ce71984ef0b6616ec7e2c6bd1d261b2a7e1c6830fa93eee33d87e71c66) (ReplayFast.packedGroup 6 0x31d63388189030a0bca634c7ad0f311b5e63486d718e9451e164906ea10b15742b19084a28b042416a50af80e642ba8a1c0d101863062852c2d505da04f609e90a4984f05140d542c3858a0b0c6135141881e0282634c1fd03f631a2636c031005e31b2379c1ad0de5308e0bc816f184544fe0a39090980f031c0678c06a27b0074084513582f244d289dc01500b60282166c2cd224944e603f80baa26f0d3c140513582f62fca899cf1d22631cb40d2512f8e3a0452896c16b01d61db2895c18302fe0bb2894c145021d449e078810c8dfb1bf40d251258aba158c0eb5123803a028262bc56718ad44860968114a23f010401e8c3aa23b19bc261511b816611027bdc5ef06f23dea888cca7093a3322404c29b0c991d362ae855f1f323c5465746f18e9a1bc2403c0df0c99200e403880900ed2006400880300ed443e6648cbf0a72319242ec67110b934be01a8d2ea20306ac038813f21ff19c42af856305da0bbc1a781f2a1fb018c03281aaa1db051c08750df931a163c4c550b98796037c2068486981330240bb8c309fef06141764fa18aba1584745c3cd0709388606f90b89a87037c23f48918cc60f4c44849098cc63e82475c16102ba3b323e0c5cf0bae19bc2af80450086012448484c9088a23ac3e088c283af082c0eb4d3d821e30ca5c5c6c717062e2a657cc65193e0d8464b4c43995e331c2578c429a670a4c3244d2f81e202047664d2b8aba157c694c07300e216ba692c06d03551f0629787c09a431a3c7fb486d8a56148459b4865966a14945a142c7807a0b1c69242e78c0a391a163c2e70d1200fc69582e31a5e0b9c0208d371cba34841638d3d1c421a1c34b8d331d1621b46a142c79cba348401f8d2b05c634bc17382c7093a437c69942c7807e34ac43282c71a521a1c74550df85ce01047108d36983f0da41c2486d9a520b1c2b3886c85cf00fc69580411a6e307c86f84bf078e011417382e30d42160c7b550eb87da110286fc03f1a560b8c35150258b061a7a7fcc1b103a53fc606e8e649f930aec115830a9f7715d41068e469ed30374072841a9e83038c7f84f3d8c8619042f0459d808a010c0ce431182c60b0418842a1a22225942ce82a09c7f0fa428485028b3b08dc4b1859d12ae1a4c4008803056a0d1418889590a563da2150d11112ca16744ab82a112c24384400880312b644041a282b50622256487c910e8623058c32883109943058c5eac651061e0b0633982c08ca3177c115822d0fb917d60708cca8b3b17d44ad82a112c219444a9846b0c4a446c4b1880117aa3f244a88f3d0be63eec4af8f4120520e842ce859f1942035471f4fc988d6189440085fd07ca31e461a87690876084406b8f9b1cd13eee88889650c2e156c5ea89592236258c35590e112a20f7435e8eeb0fd61ee410a90ec9e7b14642a94bd5a1be194688889650ca2257c348911b12c62f544ac8fbb12a92f5688d896322222594328895f0d223f242fa895b21c23cfc4a885f30d7a3bac3f183391c3e3c9c79e8bd49f7712347dd4fc9891212444ac89551f7714b47dd46518bea256c88889652236258c15089610ca212444ac8ee31dc225442f185ed08e643ac4ae46518abe446c4b186b91f92194433a4fc9a2363f244b14f3d8cce3f122fac5f5129a446c87f45f5a2222594880911b12c60a844b086b9055e1a244aa85f50fc63c0c70f8f2712be157c3108f290b36161433a895307323cf487e45f5a1c240945ef895d0bc616948708bdf204a17d44ae8ff912614446150911112c1446e150910d12c136ee0df8dbaa1e32e444209117040643c288cc6852059445e310859b0c8d44563848724a22717ec80e5111869a1aa2887c963221b17ec885c6850d8143e6349848f1c65194615790f88c9f19442e2864ea21317f423986468fb3156c3ec50d99dba3c3a77cc6bd1d2a3c3a317c62f1df13f2634490f885430a844b28eff868e1b6276cc4cb09811f363428f728583141c1f98ed885430a844ad82c121b21f344ac83ed1dfe19cc7e45107874243ee26f9055892213027eec4970932058c188822b045a00a277fc3ed046e258c40088031dfe3f2424b849900520ca4196894d1262071486e4fc982c6141a3e6c2a112b608dc4b190e10bce1af416086111002200c35c87e31c3e20a44ab87cd0ce63f244af86cd067240fa7e4c6110542256c11b89630fc6387c41489570f9a200c400849521b21fac3d685e7074240a42c68639088e3f2c82a8eec8f9b0b047e48955091a18443f18e1f1052255c3f587b70fd20b0435690e10d72156c34887d5054e1f342c78fdd12b920a63498828a1b30a844ad823712c6179c4a990d921f63b844ac50fb846e258c870849112ae3f667ec8ec8a1b30a844ad823712c6179c160895317aa43847ec8f271f933f244af50c987b610ba801c58d0c713f262af8e4297ab200440186b90a5e14b44ab895909223bdc0b185d707e63b6433a42c18542256c33282c117aa0a844ad823712c6179c87086bd0fd61edc80189590a563b844ab895321921f347e4895e8f9b1f340ed8f30a0070a844ad823712c6184487085e70cca1af43f18e1f1d6a0ce433390031f8a255a864c58d2052257c2c7868712b9400e76490fb12a53f1677b81630bbe0c425eac2a112b608dc4b185e70c2243845ea8fc49ed33f444aa4bd58cca)) (q (ReplayFast.packedGroup 6 0x38fc8fe8e56a46b113431c47a78f4e18e28abc1d1246a00848ab52458c2a3a443d6857b1fea3b4a921c6950fa9490674887ad04c218ec7fac1db1fe948fe10a87b8a47b0f341c047df8b961f7a912c3e5244948ce01b8033049915c685f92330ae148ee18b8315129140467f58d21202248e61b69232a46f11c41c252359fd63484919c3cf070148c623083e50839402630a8ed29d873b0c31e468f8d1e4022735c5fd1cd548be1a28fd4a45b17dc3dc522b841e0a72914c221055e0c3a913c3df09ed3c363098f0ca44b118422052238a02140c33985df061d296e1958a5aa44312341ee84f4a43f020c050521d84423b2a90dc7a70c7548661f28f04a42f037405252158b8a174c20b436b86d60e1a3dfc6070f7d46e68dc830ea40b185431d4e39839200a26bec3431c712af61a492048eef35f40ba8cf280af015c3bb8458941b2af45068a74a42701241cf8028a42308140f9520f8bca163c87a87a7204d43360f890cc957b0a341428abca41b0394152437386e6126a7ddc43d079a06042a74a0d85162832772cee503e5074e2ba8fbb03a5482e3db857ea41317f431283e518f210ec8b58c1f08353c163198f049f4f20a4247852b1f4e1fca8a2c0810145437676990838dde1f1a726c2af21ba03c4726908305a9437615790dd03aa01c41059144a40f17fc3265205844e3a02901c0b3087948062f686790ad53b6e1f48502856719cc1598edb0a0d2eee30a8bbaa3ff1404281849907e600a28fec49707e213fa8fdc5fd07d23cfc33785e09e5f18b484c81f10b1a3cba8fcc4df23ef124472751f5844238ea8f9c21d0bfe17828f8ce17213247be1e483a29e430a2c79051ed89223cfa8ecc5c50db51f5e36285cb0fad470e00f821f22ad3cae30482211e553d5623c8f54a1a716ac869503f8d7240fa26bc13709ad3f8e2928fe29ed701247b54ab787ba2ada8b8c3bd23b13f9633d8fe49777179c8e1486d81da2eea386c12d0e19219643688648237019408d50e78c36439a768c67f1da11f8630a87e0a2df03148b7515d818a45c21c8c3bb072140462ae9010a28f07dc8a350c381ae4572845c1332185110e05f908a87670ecc2214435879210d2837c1f720dd30ae2e38c2aa1370be484d47d98c321f62836c20920d91f1609587c489b71a4426d426d840609b24a7c2a1129d45ae03f916a858f0514848403b80760b1a60fc3c3183d44e606991389fd71a3c7f54433878a10ca22ec5c908b939e601b8e78a3d718cc05c8280a39b0acc8e651e9862e26f28f3c5a51a4146ce24186d29e8b083c7a244d58412074a168c14705a113461c091b30709014e268805309a9479606f80a485a30b4416751e380ea01bc14e8627054947863438570a3bf189432591dd8b9611028edc4df098d4766299842908b1475e084810f003a45fc0e58e64a3ab03747ee51d38baa177c22251d181c606aa8e7c0df081e42328d5c1492356042272fc0e3199516061088e5e8117022c04485e0886b160421a83a4a39b0ac4014508f86d2423a8e5c0d908fd472631283e50bfa17820b2c7dd02ca00a28e3c3db07f5471675f863ca3870a2c31d51c1878a0e928dfd07b01da41e213fcf4b0e2e02b4000811284ef09fc2ea8276a37b185413151bb8b3242628dcc5cd0d7d071e8dc84168373071c0dc4419883210743018c1e81eb0514084909101ea14127eec0811cc9388e3398fdc811b088c0464e039c462f9a6fecd3b1c06109c6fe51b98c1639942105185876e0d9c21291849ceb10f4677919b1cea18ac22051b7874645cc1d351b580f246d2692c0711a4946d605f8094a367180c2b851b1848617828c8c367232146be2129190a35b00c41db8f1ca357005c007814907a201da8d4c3c700ed45be03e916ea34f1a6c74146fd8dfa025226bc4d70209450606f91408e1b05ac0d240fb8e1a040a07cc0fb01f1095e1ea8714849b09342e68256a34b42f41c9516982d6458a718c3930eb61c7c08a4715829a45a226bc7150f22135a22dce3108b5468e1e78384a3430f241d3519f88260282386d0c50e19467606d80a0a0230ab4808519b86d20f0c1c05199881a11fa8cbc3cd09d5465606583f90129464e03d8094a3230ec41c74bbb825a2eec08a518f842601da8c6c0bf07f210a4845518b80f202fc05651898b4a17e4324518780fe034c050518589620e3a16dc2db0ce9460e1db8458a30303c48af517f801e005c03b517d801a005403b5179a2f20422167ce8302110b2e16782cb0ce945ee1d8842508b1042e08591799cfa3a0a8bbce15043a41328bac46d176d45ce31585868107020c04285e0a2e310a40564ff984023fe28b7c427015945b64c58975063a27ba1c8c3670af20e42404c5ff101145ae0698e64a2d300cc06d8076a2cf0db41c3473d8bf21da2135c26b04ea17820f0c73d03c145960138023070a01cc0855163825a03b45dd8112a2c30ea41d5806f004202ea8afc1490211396e0378e5a9cbf039472f515d84de07cc00f80baa11f0f2c847515b80fa02aa168c2d121d9337e0bc816f19bd45660bd816f17ed455e127825501ba02828aac2f921d9454e189898aa2970c4c4bf4c6b810e3b32615c5d922950b0e1618c6b059230aa8a8c0c11831453e304914d8cc61b028a5c255210a094a892c2f9224904d616281350205452609580e90225) (ReplayFast.packedGroup 6 0x9ee13d8f7d16c6186c58f80b90c1a224c44a834f024e066c85a8395086611042ef83ef04fa22b483a44339efa2d8c30d8b1f112a224c05c827b024e0d3c0cd90b5072a4cbc63c8b0d0c1a111c235846f08662d3c03b84f3029a09f4321926084f74cbc7be8b630c362c7c05c8c79161a183414a932d088e11ac5a784f303ce09ea279c1531efa2d8c30d8b1f017216ec2d88893112a087411291d3144a0e6c72b8b47131a148404884f31d3649c2997cf7d16c6186c58f80b91c314cb614a80b90882477c2ef820704f542d6263843d07a2053423780768de702e421f41f783ee1bca39cc71b0e7242d2993c079015503e633a80f909f605a2872cdcd1aae12746e34d9f9b3e368c24e8d52a0930f742fb809108020edc8244dd786b2375a392ce9d06f24392116c0a3228a08b418746e18dc21c940ab446388c6189478c4fe7844e3f9a787c48f0a523c3a900d2010f1a3f5a97ac5fd264d3c1e35c8f06a57f1acc95f4e6d8d6e39b291dc3192475494635b92509cd71adc735507788d641da8b8c0c522e143e629090f88237017408d529f8d264bd2805c67f201515fe348857ea52317f494f500f8d66403a813c5d925213a7633f8e9c8be317c4813532b9cd201dc021843c84cb1a441324c6798ce3692517ca2f26062b5223fc3d108fd4ca6239841d084242b41f391a322114c9e239864ca64b118c21d53238d1a3e22990cedd0dd112de020803d096d4c7e3008e38a63b01ac23f531b817239623e1c3db0f854c66309844f0c714c5e3078638a62b0ddc2c68f8aa0a703a48294f0d8bd23c32989c317063227f2988c317062625b2987c317062625c21c1c317062625ea1b4c369070534ce2ff86271a654c36227863ca61711442f4863ca613184431c52738d6e157c3168e6c9c3b149c70e50c988964322803c625200d0ffe31c927307fd29fe2f98a7ea60f1a3436151c3838a470a976c6b325d94c162358552a5ef3e4436950d9a5ee14b486c53038c1240723ebc50b0fad09ee319827aa60318cc80952ff8a423d5a13dc0b904f54bf62fd884c9c6b149c71a52fb8742132297cc527089e14ea97bc61b0a5a1b4a7c3c5010a0619947c352f58c3614bc36952f18c3a4bc2979c5cb0ba61922123c62d0b0d08fe11f82470bc14bc630d8a9ca5df11cc327465f8ab20de432f52ed8c66403a975c377238d482e90586bea5d3179c35e4d5b8202356a973c6110c362e4a905c66509fd3ede1ed86391f6e10ba3c2d20b0f094b967ba8e931d913a0674085cd203948b6358821924594b8e1f4850d1d7548b61ed922ca5c3058c1608fc4a5bf187496ec7ab0907120c41452db8c2220a2045c08b02d13ff635786cb0fea3ff43f9520988c6482296cce7905dd4b5e040919ca5ab124472144f1890613c2969c7d525a31e5c27752cf817218cc966cf050bbe09f2965c0b90335389e71387f4a59317fc12852538ab6494a2bfc6170afd4b1e6be8fc903e5430e10190c2a1130adc84452c5a5862622234c46908754b0e18c89e8a5830de44f145719c7215c2947c3cb087538ae24886b7098606349478e2aa57f1a3484952b9867e4ac291fd2b9247d4af60a99220a47f298c19789408e971d8c3d785590bde48fc3a54ed59daa2e2285fc605217d38661a78e189eef1a347bb529d8f362e22558d29d14c20a145584b53865e0c5c5a952bb81b642ca95cc32d065627a295bc16320954ad629689169ffb1f5476e8ffca56714ac7e84fdb8a563f6c3d552b18c3a3ad2957c34f1cfd4ab635b86271cd94a9e9538b55067e2a2a86cd0d90fe54aae0cd8197010e02ea57cd2ab15f20c9453152ab86520cb450a4f078c4e3c1a015c079017e00aa8f9c62723e54aa61e484c6a54f0cf419d8ab4a54b080c14e52618986131c335866f092a124c0249260a547369c6b481771a314a861088646a4c349842f0529f88c60f9420d529d851a0a2c504529b86560c9c50a40fb81d204ac07d524985a60b4416c500d811649223c9c7932019403e304914f201d48161459204a5330f341c447c38f86471a94bc7ad0f454a5614586150c7938e601c80370ae915c671c8570a527147c48b4ed1891a3b42925c22124e90496092849501f942fe0e890bf24961a3a948c2b5068a3b2c0af8f5302b63b3291bc41d246e107a947c2b3251b175c33a528b82c638fa944c34f1e5d4a1e284924685670ac4159528589964a02921c62b0b0947368e686748d5719ec355848b24854a0e2c692818d120be4352527f8d0e074a93ec6650d4933ee0b88cfaa4f70de48e35279820221e293bc22724eb058c76552738b1a0ddc723521988c24862538ca6d0b1e29c236ec0c508b21b743b74aad8cce1a9253fc3db0f711cee02380490b1507760ee873b0e39285e53f8285142d296652c8285155949c61ee84008ee31dc422c526f8bce2f7a936c1b103e53d367a681a48dfb01ec063816d0df949ae5ab8d21159549a601680310949499e197898ca487156c92152659d060432931c3ed0a05498611482250051497e22691c6a4bb0fb4782521b8cfe17a490d8e9ca02f1a2480b525b869e40ea07fc0ff094549661a78eaca1cb439482452578efa129232fc49f0efe197a92ac4910ce9494e30c86eea46b184c91a52518c660fb42f0524f810205a2926c3850841492e1bb80ff0949492607c8168a48f)))) (q (q (q (ReplayFast.packedGroup 6 0x1eaa3d1c3df0e951e762d2864e8de306fc3b042338466100a2c9c6f10b251d865c4823b20151d7621d8735878e0e9a321c28b1e19183630890d51e2d15be2f986590ca63dc47ab44698bf216948c48f5b0ade191c79b86a084f73afc94a423187a6463a0d7cb2d04f62d3c11881af1d8a2c320d7c1af16760fdc3218b4707ba1cd45ab83790eba2d8c2958fa71bee183430d861119de0e241b58b1f08d22d7a3aec2310d0a06bc59d8e671c8a2c7c2948df68e6b08c430083dd04f62d3c0d78b3b0e6a2d7c2d28f130ed22d8c58f874b8c363e9a39ac3dd035e2cec39a8b630c223e9a39ac1af16763df47338a8f163e0a2c7878c691e191a361f6931a8c8709ec5a782310a1647f41fb8fa316ae0e1c7c744338bee024455b427b84f64434118427b88662c7c0d78b3b16be09ec346879e84f709ec5af845108662c7c0d78b3b165a133429d85250c851bbe1468f0c8dd3112c2918e48886709ec22581af1676148c21183f70a622cb4266853b0f3e387c7648b631e2611f4704427b835e2cec13d8e1f08662d7c25190a116c51a3670f84a30c87399c5b144a38a4a11263498f16886709ec70f8f0304622c340d78b3b0d0a3dcc5a386e90b7620a47898b6284f709ec5864401834214f213dcb2d0f3e06bc59d84cd046226340d0853d0a3a1f345a34231a4ce2d820f1c0b91e0a396423383a6838314ac7b141af931a06bc1978b60835f128c5a784df035e2d5c7628b0d1eb6190a0d7c55909462d3c8508b630d5a078c13d8b2d080206bc3468f8926062c344c68a2507b617bc1bc809108061d843ae87650ea23c0c37787d120164ad41188b471e1a142c5af85fb0d7d06be2518b4f086618d45968b610bda100415f855921422d8c35681e304f63b847eb8b470fd647b43d78763131a2c3474e900b07b629fc1bc81fd035e0fec20184490122070439a879d0b251006596840109462d3c5b085ed08662b2c8508b630d5a078c13d8ee11fae2d1c3f591ed131a2c3419883db144a17fc3a5440195962cb434284a3169e42845b181e30f46178c2fd84008f4719fc7c486bf161a142c1bc898d168e04042968b89091a495c3cb44a391262d840f1827b21422d8c29388950996128c5a392e3161a0f6c2258e350f461dac217838b1d3d128e44a84cb165a078c8508b630a4e4a4c2468edf0f2e1e6c3be87f909461e9419c812721ae2b2c080898c912b2cb40f190a116c6149c44a8491168e4a4c3cd87f90f4a0ce409390d715960c9c4c64895a3ee2d1c59681e311262d848508b630a4e1a1413d83df25261e643b58127098a0e2c217844f16be17ec360489383c609ec8508b630a4e224c3f487e30efa3c0c70f87a50d961d2419c86590ca62d1c09391f721ae26342658acb1ca22cb2449cb2d17be3f5c19685e716ae28945af85a524d60cd44c644f58a423f420f1cb1f04f6399c5b181e306723ab45a784f5161a2cb44498b470a423e447804893912a224c75684911c8238b4475898d0a364afc1938aca89eb2c7c7338b631d5a2d3c27a926716c24b8c5a3898d0a4206846d44f9b8a423bd678087e70fe53ab627a8ead08c215b2219c43316bd3ab627a8b0d0c8611ac2b6c4df0aa913d60f18339112a224c0448a8f1cce2d8c093827b033e060c0c48e2d168e3ab426186651dea2d3c4c68f9b0ada2d7c23584f48adb2c3431a856c9f370cbc7c48b609deb12242908f010fee1fcc3fd87ad1dba1bb497f84ef161a16cc63c8b5f051648141b1858d05ea49f2756c1e3030638b45a3819f0672399c5b1827b0996137c5a785211fc23c020f1ce6716c6049c449889503c63a9c77a839b0ce60ae415b8029098602dc0ce819b02a6395c0cf8b471d5a137c5a74ead899649820f1ce6716c6049c44988951f3608140f18ead0ce60ae426184c909960e6c01480b7033a066c0a98e57033e2d1c26f8b4f24c314843c98b2c9f3722544498089024e1ef40f9801f00460adc9308e9f098e49c42718f9aa4e3049c011801f02d2065a930c12705da225444983951f36066c0598c6e9f37049c176814b00ee03540ce81690d6e12448fb869b0ce90226093863301720d3c70c819b1b3e3e6c0f681e724c241d477984c301120e54339827d0f760bb2930c14d00ee0f1c85ac3d108793e6e1a78ea71dea47ac1cd82292111367e05c863301c60384966443396c2179c21944f589be13d48cd8ef289eb3e6c2a684f5163e1d7c359850b168e42845b1852d165a33548bc8fa88ebf47dc28c44f58a9a06a47cd8b0d1126225427a839500ee1d7c5b085190be638b41f68433030241da3afc75f0c4a17ec95092fc8ebf2c34321cb5f0adb17a420044f5898e061421e440188661acc8508b6316be09ec44988950d0a137c7628643165a1a7c3518b0d0a16084c4c68b47080215547cd81a90f2a39a48ed8185027a10f47d4852d163d10061ee848d04261634223854907a618e42b685af0f92157476e875f05a213d4200816d1b3d190e34284df1f46153434f86a307a63e62219cb610866190c5478b5f16c242d435e87eb0f5a481426f9282a16b2d8433d8b2c8c870d3c3214e9b872a10f2321cb61024e435c219c329159509ee13d8b5f0c2218545b18f7d151d09ee306827b151e187436a8b6284f73df45b1861b163e09ec5a3843324b909ee99784ed04f613ce00f802302d1) (ReplayFast.packedGroup 6 0x183c3098b9a876729d42ae855f0e9a2f742988a711a563e6434e82f9224a0eb41e983c9079e31b45d78c77199232fc6598ca70082043c6198137093a2ef4571878b0f1e06f437d8f1d08a60eca5d7ca710e9a15742af8f99079e0be434e8d2b0aba2ebc6648ca7093a34f25f0cc29093a32125eec74d0aba157c5388f990d3a4a341e992610e9a157c2ae82f914ea2f745f08afb241e29948a7832917cd29c63a68a750aba336417c8f6125422bfc955832514e14aae2ae92a105f22bfc8a7832917d14a868928c770ace3e846535261a166443a3a6c6710cc61d349304f6598ee325c11c8c0e8cd319bc33886690cc6061c0c18f64a51b15742af806f00da16ba93cc55d0ac2468a930c6630d4129c62ae855f14e149260c382ea9fef06247fb52318c6e325a911c58f243547fe2e785d9069e43fc0c2827ca04f19c49094c9f993e0d746324a75925229d48138b668e9b47fc35182eb05de0f540c3874ca4270bac845c18705dd2fbe000908a94eb0c5418c8a75229e2fba635c0f718d547fe2ae855f0cc6081c35191dd87aa16ba242c3d10909449e93c882ca083137c82050e78b9a1754324509181c248aa7a3c3d11e8d40fe2f38ee09e633c9c767857e9e170cfc1458dc48457409415a83451ea63c2c0938ee71d4640fc11586650d361312466c8cd1ba20d646d3422b82b6057c8128f31068a3c2c102822b24264b1a288c5111ba1419e2e291dca04b35f46815001905a0cc443c4fc586660cdc4014d03868a47d46814dad8c0a16648f04d039a0636b41a2812700223cc4785820503e6018c15a8fc50a2a146475190010b9a177c955854920cd36b679883451e160814031801103e6049c8128dad068a049c0088f311e1608140f9869d0b06131a812c6852166137c81291da9a070d1409380111e623c2c10281f300c6340c794859b255642cc7f7c4df1f77393c7bac6650d3d36b681492aa9a070d147858063245600cc01b8f7510ae36b411e8d0290af0a1414688569eeb17747b7c833064e1ff2799c5ab0b5a01da6fdc461087934e669c842d1bf53c7e7048e01084e350275dcf27035d3a16030805d09d539d6312804900860f9478f4e2d8b3206ba6aec3db21cd31a61ef8fa692573c148e6931a924f189487b490d8c5a07c4924900e921747f472b91fe91e7166c2c248cd8a2e378a412c8250a4a14ac5e74825978214845dc437f842e3cca08fd0a1023e0dfc3df8825119a24944938ca0919b058c911850b119a149447888f317a92336485890d17a922660b18f86904b24ac4948ca08f7f31a477b4571919a232c014437f823e0dfc0b1859d06220e6e197882486ff0d1408fc11f16ca0cbc4c7436b838a3fd208fc89921422d9c1cd850b23fa047c59e852f1642498c597816106d6425c1bf8b590f7e0e1c30385708f7f289c4c787bf161e45141bc8d0c8ae30e1c60f8461246245ac21e437f8a16425c7b784990cca47f430085711fde1184918837f22d639d21b5c98f165e2b3489381011f462cbc5ac836b070e307c1c284611f750dae3df8b0f06f2357208fc39b0a1647f425491ed1d0a3aec7ba898f1c5a1a2408f868b159a42445ac8b2f06d60de49304e2d9132225c2858e851cae3aec2eb84910d6e0adc33a439ba1422d9c5a885250a4e2cf42488b211c5a058444b889911d61adc342867507363a7a93ec0a1014a17fc04144438852110a8d4c049235149c630486bea4d74174113862d03e240ec0c582808cb3196427b526782a64b72930c1011ab9489e2479226a39b0f141d343f38d121adc2eb83f32399495e35b928d0a0d495634886d287370e6c8444fc3891a3f0a86ec3ef016e1112202c5eb21b90ff620285b307f9263698d898d23d549262c5858706de47ba910c20d03a948260f891eaa3670fc41ba4e33891e14ac3498e328d1f48a4157868f227e3e4a8c7c08100511d1630e833f0da5197635b92548613197432c83410e8a0c2286ac197010e066a83bd31313260cbc5b4505988ca446a5c0cb8317013fd634492489ca739ac72992088af718542f386bd0fd63a44143857b1fea3b0281ac3e5264907de01f81f69e33188c78c4fef8a120fa47f0841f08ea3f727f2c5fd08e63f861f48509082d1e363c68e9c9f7b1eb490244e1842a3b2a08fc66509c2047c2614faf86f23e947d78fe49573247c0448ab88f1b1e347d24f919e063ef27bacb0f23da2cf27b8c61b0c3a2a0a7b1c3ed20ed3cde308861d153d3be619789969d8f42645534ead867e408a74ac5ed17bd394626690589c4b0d0478042338b8208ca6f7ce250f3640d2686c0911a1931a62ef92748873177c21c828096c70de43e145938916164a5b0c3ed1c6e062c83b8c7916c11e1629687a48b27133424f44a588d64972201c3dd091a17bc1bc86ad0ab21d845c48ed10f321e5c3d787630f721df474e840307f6185c25281fd077e032c09b8592897304440ed878509712d8628d8e3c967717941bc8b3b1f4919b62f2837907ba2e24228866c96bf1a4c9594b578c223c025a7c48d1df11f962278bdf0fca39225a3c58f1bdd09ee13d8f7496773b1c92f4b2d8b1e4c5a58fc48d0bda3be2586c62b03de110421d80b71fdd2b2e09392fa956f0fa42834a8fa4423a547d24a7f808200fc2bf4a25873613224c6c38b03b615fa44ac61b0a5a1b2a449c52b2366)) (q (ReplayFast.packedGroup 6 0x1bea043c0330ac615847a44007981e032413883050e2644746958007190e30e40648c8b095e329c1b380bf182e040c62a85cf0cde19c433181e1010e312c076818917fe070c64841e1819202fc60b810318aa329c1bb8c2917c226e40b881811895001e37d8271181e02fc08180bd000e09bc8598c14800f1c4c72f8305223a34ac60780bf02060134028804f194e114c2698c5d18a631b462c8367095e0e4c7188759000e0782269cc751839114e60780bf020619c461b8c1303120bca182cc0f019632fc13880bd1996303c06480bf0206305462a911f0206397c1378c6d18c631640218c3707a202f465383770cde15742af8c61099212c45e388ef08a63d1410482d502923d1a138cc0f02060c14138854b0a8a317a182c66f0986303c08183050e261e2448984d3186e1524620491398ba15246624789994e0ddc2eb85c7083e152463244d38a62032405f8103009a0144653855d0abe1ccc60a8c5518b2397c1378367095e31b41c98b75178e1d4c1bc878909a51cce2a48cd08e27303c138c0c9017e032c0818270860b303c06480bf0196040c695827198b630648928c8883871b6c92b8b8b0585040e0288ca7018e03045f38103180e2fc472f826f181a2ff488f8c0506ce15e40e18bf504e22fdc0768305072642f48904305a23e30142588c0a84e3329c88f8c0506ce021c5f98c0b096246943e241c3818e040c5f38c071cbe30340608bf104de2ff488f8c050af209c40218c6b038509c6653855d0abe00dc13889128387040c0638be701822fc41378bfd180e397c606911f180a15e42ec86710abe2fdc18781af060a070a138c56717f5070e0c88c0082072f9c0678c7f229a010c1378c7d020609c40e1819106a6328a138c5630aba41b46388d2f185e451c11791d48387033c63f8be7194e158c2ae906d18e2070c2b38cbb229a09bc021803300fe3b3405e866f0ce203f41798211006619bc2af856104e244f48d08e690292130a081c0cf18fe158c5f3855d20da31c48a68043006601fc76680e7009a1cbc39987130206431461e41038066040a0e1c0cf0ac62f9c2ae906d18fe31c48a6826f18fa010c019807f1d9a039c02681c30e5e1ccc38991c1187a040e3de8c7b184630bc1648102a383013486241c3835a013c0e1822f1fe12ffe026805117fd31fe0608c7f1839464e7a286faa23f10dc78a4c7f98fe1ef45f391118ce209bc8884f158abe15848e04c7f80fe31fc88f81911e29447e8a08c409e2b01fc02180331d9a067c09081969cbf0f4c78a4c7f97ce01fc02180331d9a158c2ae906d01ce450463f4bff97fe0452656c367071d31fe5f3826f009a013c05e8c7318fe06b465680bb04b207760ee8112995b04440268051194e108c21b8e5f195a04541b38bff8e3a1d5c1c74be7819a033c5f38bff191201fc8a08c8e97df336c3878bef012921b60b6886c9f5b05b48c9404180820b8c88f479584261e52102c5cf0bb2157c2b1820503e639bc16f80e51f59463e4dc89c1071a269a626cc4d02d630c28a8c179186139960b78c4c98f701147324bff819a031c5ff4041808200fc63d514d819e454289ec5cf0bae10ec89c512d8cc61a92892c26f18e9445619e81aea223063c1795101842639ea7d0c5630ac2010c03f9110994f329c7d09100a22300a43378671030a060407e5101994e49e47b050538256414a5c5c4230a4e2e2a843c55d0abe198c239854b1f321a8a78ac55d0abe191478a4bf9989205d45fc506999b248c465f502780ba06aa72fcccd195a12c46204c438a96397a398c731171530fe6218c3b987e12ac2568c3a987f32ac2588c3e8f7b011407b87bc9ff71c140494159a22a05627acc3bd09b113163378045009213127a4c0431ff53c76207851a9ccb03bc7664e5d881e479271dd13d1cc934f60a291d0810f010c0434d2b8abe15848e647bd8ac61584019918e84df080c13787bc995f17bc2b44ca989521f1216ac6710cc60b548424be78182033460b40f181e2011c2e785d906923d24078c67117cd021e01a85630ac2021c07880288fe305343f84c6d98da3162642c14b1d1131b6629857918c52f9e5f3904a98af083c9064c4f99b2329c2b38c7697cf056c0af8ecc97c32f846454baf986644b46274a71842615742af86631f323d7462b4807a2fa3992161c2c30e9b171c8a643b3a1664402161cbe7125e29c416183b30b9e171c3a68baf01ba201a3a6cbe70e99315e2e785c70c992f9e1618329065e0be44be4bdda22230ca538cb9b14e22e6c16185c70bb2449412a82c305f241a453b4a71845e0cb45384bbd8fde213a5d7c2fd21a52e6e2ec8ea2901330940be8bf8858720241618cae8f1f081c0f942c38f1e1bec331867105a63974161897d10bb0cbc58048098766202442e855f0ac6080c0f982930df60ba43c785d90ce2198c1698e3b20d229c653b831516d1217640486fb0ce24922404c3b30abe158c813885d040e202242ec5cf0b8e1922404d1ff03e51e3e3c783b30cc61a8401b885d0b9e15742e385630cc616ac2d692211012193403b8ca90df51e3e53a878f14e129d633186a294e30ecc33186a10c8a32ba3c7c03707a2217433880e3029a01dc10092128e9b0ecc2e785c70cc624bc49686470c92311c350889101ca3d6237dc6710abe158c176826d210d114e62b8c50879f) (ReplayFast.packedGroup 6 0x235c29588d484fb02e4319834f04fa09dc2ef81f112550e4605c834f0026497434683a7213207c41c891ea815308e405c834f038601dc8be917f024e38640cd83a3015206aa11cc011038601dc11c9095038601dc009834f0726049c0288e9f06d20e921c9c2390022070c03b88b70a5e235211cc011038601dc7be88e280230d3c0e1807700263df40088127072601442298369074a3a7c11c88d11222147c4824239847223ec29388bc88a7137c02843b38cfe3dea1d1d02502d10e4e0e18077002240941a7917d22fe02e470c8393015205a21c9c011038601dc05c834f024e43f40cd4369a13207c434e82f08473148429688c080a3049c2618cd70ce6496a008c1c300ee00cc01c8f7d00220da402882392522114c1c988d1120a148c7f28910872700cc01c92910a4a14bc45e8fe5118108e645a85250a5614bc45588a9094a228a028c1c300ee00441b4834f00263df402888b50a5614bc45488a30d1a0e9c0f891eb0bba0874113885f10720c6c43e4051838601dc008805106d2004c7be839323e20e8c22985af076608e4240852f1192163c46544819252163c49142398472234449189050a460e3448885091bfd08e633f80330072149429788bd1182232446583e90a12185c20f86070c16233c41d92011d8208e468b43b3923614bc4624393869e070c03b801301720f9449581f109010da61a780131efa229c1b481f123e247ac2ee821d044e219c41f831b11090da6009836907ca24aa1b4c8f7006600e422988b911ca149c1f488e90a124a2c20f88850c0e182c47a8321107d014600881c300ee0da402888a686d3070c03b8011069e004c1c9852f076642640f891f10b2e47ac05c83688767004c01b80390d0e15d42e586031256228a1c9cf7d116a0146301839280230d3c0e18077002645f48bf80510766004405c83ed125642640f88597090347ac1b4c277043a0a92008c0391efa004447b88b906d21744478436984de23d42f9861b006e00e42268fa506d21faa008c013074647c41fb80351efa00444688923071a134c2408929089a357c2ee912689a700e42e8401184de004400980390a5e232446784d30ba215c2269c67b04e23e943f486ab054e4adc19e887e87673df41d98453120a239429788bc88a7114c295852911a1114e26988f6876746ec009892b0b960e4e3438e3880a30d3c0e1807700263df41c983a700a2114c1d9863301724c6c8e9827d07b20a0c2b485250a5623ec47e88ff115e185c91189008ad310f422388e511da23bc29083790bde19fc2b488e90b1e22bc47843b388a63df40e18077072601441d988e509a714b445c44539efa070c03b839300a21ab400983a70d1a0ecc45c88ed11de0f6c1bc85ef08a61fbc41f84d324a61ea45d885dd10cd134e10a821924ea2212229c8ef11da22e41fb8039090216bc478844d168d0ece7be81c300ee0e4c0288013074e00e4297848b119223141bc867f0766232c2d7858f1bda12ac7bd43b38a5e23141bc87ef107600dc01c85dd10c206fc6dc405180260e9c019803911ee248c48c837900a2241434688d1071a342c1d98bbd012220b21d9c8d107ee00e42408929089a37aa028c67f0bde0de41ee85290a3a234448880b9087a11ac223805112510e4e1a78013213218b470b81f123e210e405c91eb1e0a0e4613b821d0c8a0a921b4c6870f5a400c2b943058d120ab432e42bd86f22ec2138c5e71dd509be345931e83bf087430486d083873df40218049038609bc4698e59069e077a137c0491efa070c023834f0b3a3a9c47c8529120e058c41783171141078602380450ce60bca0efc0470086177c2e982808387070c0ef834f0b3a078445d852b117e058c407831711010786297852d11ce058c40d8317110d077e0248047008a1324339834f05e5070e0248047008618cc8e99136835b46d421387708327081c1e485830b5d03f61e1836881cf056c15e904a8153390409391f701723a62043ce931d2901462c78568809f14b458f404d8d12259c34283291321002e28d8ab70a29001e622800b000e1ccc05e83b30015012e2a490b2800f002c003804b009a00cc7d0404d8016001c0548087009a014405e85cf0bae19bc2af8561216614c42a38e4f08820eac61f804f022d02a665383770bae171c20b91871972031460d40878df6012c005800700663e84043404b8016001c05e8ca706ee175c2e38663028a012c863801d0142105c0d585470d45012e005804b218d021e8a18c17018a3222025c00b000e013402880bd194e0ddc2e785d70cde171c2af8561003a039c0508417216614c42a3804b0882130c1d58c3f022a013e38e871f0eae1e4426c8ca71956013c65b404b817a001c2ec82cd003a1f6c137804a809f4614663404b98ea002e00381030cde19c42ae856303c2312407680fd0206078462480ed0386040c6248007006602f42ae8563010e3054061807d18aa41b472f8c510096002c0248d2b078a464c88e404b8ac6021c2af826d0325002e653810318b20d9c631804b009e00c46298c6d035a002c36f875b0e6e0e4405481de83c3040c003827103c2316a138c103018a034460a911118a907868e78c5e8387040c003801d2282317a07ecc5b018a034460a8c55010e45ac83680fd045e070c0818c5104de314c02682bf20de431439741c3a1da))) (q (q (ReplayFast.packedGroup 6 0x3852270c0b90c661c0a253ce3f230d12860638fac88a7052484e436f8c261eb43b5844d1f6d0bb61ed8613085d0b4e0f891eb12190a1e00684df2082022409392a900a109b6010802502d1093634482d2817702ec6ce83551b3502ee1b08dd680d304c408a406788a2113458d4063894e19542504059801a01dc7a282110d4100e600680e50b023d1435040378bf216948f04035826e12b426c8c830f8900ce1b791a080270bb413682ee802300340228e8c801f171432d400d8bba003401983290dea003c0318067006a00e2006c01110f2399c430800d00c6003c05d803510e2214414580670546004443c801300d234b43148dd3085a0e946e44035806600d443a80590bfe1cca01ac03300220ca449686a906260d1c44d4033801e018c0338033221a0a8a019c00f006a443442b8033006e341411e8dae806b00cc01b824d006a44344244035806600dc126800f106200d41458d57050e341220fc60722150e8e312846b21ed00462ee800f00c6019c00882a32466114c7b74393864a200a199c5e5067e18747908ebd0d990a1e0be87fc80cb05c46c540118022019488687b480cb0c94008910d109617fc36880650442226a032d10d00220c4c3da4039854648ca008c00f072618d4032841f074600442ee8851001e0ccc41840118bba138419983930bce1844270828700ca004420f92e90fd61eb431e8447006600e42b4886907d2106c2e692748ad3218c20f800f16be340c43344e1872618d4032841f07460ca4419441f883e177427088771069138603280110726184430585e7006600dc01c824d0fbe0a0c20d8447238a4ba220fc5dd0dbd004633b867b0cf2004446d43a3801e018c019803700ce182c11082a304a10196032833f0bba0e8c194885e874717741d187f30dca3e94431833510250e8e03283a30726179c30886ad1d6e1b3432986570d26107c46a88ef0ad213844724569a4ea1754110857b107d13867d287eb07ba2a3c3dc815309c1107e81283a280cb1774007885100ca018c0338069066a20021d1c00f083e0c641d1833f0726220c7d287e31c3e1fac3d6867b0bce3bac75b81af0d2622141458bbb1e1a1634814887e874721f418e871287371a4c1cd4393874615a41c9883d0bba0194031806700d23f122b4c5dd063217fc36882210652216a24dc62111e50e8e1c988de87371494365439387360e4c2ee83a2883f0c6442943a38d760c6442d8325083e20d21c9c6bb001e17741d187e31c3e0e4c42883331062107e2ff8058874700e42e883291d2a21aa1c9c5dd07264ae4812869310cd0e4e81292b90d260cd440c426f8d224ae20efce9325d1013e3fb87ad2611003e2ee800e802300dc01c86030ae9003e229800f10661d64007806700c600441528453009e212c419826f0aca01a439785af0df6211a008c453009e003c886884a801f013c13787ef001e077c492400f87261844033806500c601a4008800f0f8e387c3658b570d260cf40ef8770801f17941c9861100ce01940318069002208740078033006e077c2b4878926120e8c141890f04a2182c4598e9d089a1ea44678f031c3e2e2424d8f2712061a4c48f910711e9013e229826f1fae1f8c70f85710faa08743f18e1f0fd61eb42f6800f07260194031806700d2004420f8f270fca247484c8efd0b1a013c3c6927311611f961c9806700ca018c03480111e4e18445ab8339067a3cbc81281ae8fab09bc2298fd70fc6387c2b8839300ca018c0338069054a21240088f2716ae211c19e872f106915c63f7839300ca018c03380690022227c7938846809f003c33f83931202013c2b847898c2218ea3b8c8f50456226a3acc31310691bee033806500c601a4008845304de003c01a81df0df61ff42c781011ad51cde2fd86c488a70c94229472f844e0d0c866445380ca018c03380690656200a137c72f10d609bc22988750e670cb4419472f864a1cbc421832903be2452397c26f08a60ca442545978c223b4a229c0370072114a201c67f080515a62c6858f0ad10e8e01980370c7218ec2288283074622ca24dc06700ca018c034801107263c9c365891f0c22227c492441f80ce0194031806900220e4c3f587e30f5a387c793841f093618442248b57107e0ce410e8f2e8937004c8f8889f00ce0194031806900220e4c47886930d9e0ce419e8597112d107e1c9884711de1fbc224891c801f003c47085dd10c60c746be8882801f003c0ef883c801f1cbc2ee8863037e003c4528033006e204c0488d00801f077c41e800f11aa08ac44185dd0636218a007c72f1d8a236420f88d70bba218c34085590d0a1acc1c986ad001e004c2548693091e126c39988df09461fdc3fa87ad0faa0a9c33a855f229e237487a883c8e671774397886300ce01940318069002200dc3f78dbb10791cbe13788da883f181c019803907d2143420f47138bba217a37dc1df10911b7e199832110b51aae1ee8fa68b2f089c904457191961fbc41d4569a132247a269c5591ea10e0e18c838287273df41c944a58cf6179c5a742398bce08e2240cd4f19f636121c9c5dd072640040ef884e87270e4c41644538d0e3fa21d1c60b04a10e4e2ee892d066a21e21c8c0b923a647aa11cc5230fc9070e1c68ea0815301e405f8ffb264d00467be81c300ee004447182390022070c03b80a90722) (ReplayFast.packedGroup 6 0x21141158b9b149a390c764885f067e28ec52b8a0b024222dc53348e194d60ad447088d191a249dc52b905d02a64284536822b149a23663498fda8f573b743d548d191a2236453548db9486250c8508a6d11b6297c0d08fe306e5236688688d914d123868508a6d067e08ac5058a4d256e38cc52b48df9f92075246ed09b1cf21d9246cc6352142236453648db8a16378a46cca0b053e3c2a46bc68905f21a8246ac46b0aa9233e11588ce86e708ac52640e791a6288c39b85fb0d0a3b142858a3314ae290c46a8a4d0a561a4c5c4879b0ff21d145058b9b01ce3c1c1b98e4291ab234c1158a2291a70c5c4a143f387e20fca468c32f1285233e18b8a228f633fd4344807104160b3c73b4765855a0b623b0c48d07ba0de4805876111961ec4299876507f5232e1bc8f792015210e0398fec8bbf083410982d683db24ac1a785df108607b48f541df83be128a224c5251c3e1122269c2a909a504860f881208373087c0dc41318262136464180688b6f124456544098b7616dc96940838b96174c204808323391c068ca83f90e0123261468285153123162ae86870ce91ce634886930456273c1a291f50e7122fe2d885211f691fb62d8852125391ce61958a4e8d7b14842d886cf1e021e6c81c41f984763ee476841dd8c0a4782055c2ad0499000e0fc87390e0e02ac000800303b919860a49196845302fc7a682b8824318ac2c5839d01720d3c1408229044a21f4014812124b516c629087f90d9e14843fc8f010cc216c41a78de28cc314c429087f90b3e2d5c36386bd0cc229bc30d861d0d26234235ec7f90fda14848194437878a10dc8e546618a421fe43d286bd0cc214843fc859f1732227c46246bd8d7a22fc33087f90a4223242cd903d1d8d232645f86610a421fe45e486ce917f198429087f90b3e3ca44908ab90d7b14843fc90228cc316c439b40398d0a166c42091170e763c8c34f83d1029e00e22d8c5b10cc214843fc910d0a62167c5ab86c714de1e943678f0116fe1a4c79b8efd174916c629087f916ae1fb446488cf0f4a1b3c78086530b62187435e88cb117e2e7477e8bca919f14843fc903c8967126c2cd838b0d3e132c25948cb95762a747948aa6919314843fc8f010ff21fb429085b1119240c436748c98a421fe42cf8bb30cc314c427686610a2922fe30e859b1d8e3ca444f92f08cc344343fc87ed1192232c2908b570a62167c3638a6f0f4a1b3c78086930c3a198445f8313119e234654d83a11549233e0f888d11dfa233c56c48d195d2233e1a7909a919714c4290859f16ae1b1c53787a50d9e3c045ce86930c3a407c5e548c99f3616c45ef48c5a5e23c0245fc8bf1183443454848bfa21a2c8477e8b3c8cc3187429884ed0a2a35f4886822b1549167e30b9254839307247724201840249b22b4c5a30b0d11be237911a899307ac2cf8660887f08441018660874318ac39d8ee90742049c0f790dd10a2132213ec62b0e76426470b81f11dfa0e741a7827d017247ac21c8441043a15a206bc3e51ed2035c677843e917b17e42d2864a9177028c052801d205522e62d984ee916f185c41448b588f60a6c32748b38bfe30b44508768916302e421e48af85f20ab40e882ef027a0b5a456c1a7035201da455c7d91d9e3b22454c12719ad1cf62d2873c914f1a143614869891a49a2102c60b0d6e0fa4284907110d100360068204914b00347a340f1801a03c2334c00d0cd1228e0068a709143003479943f3801a0fca44dc00d2351225e006890a912700347294885801a2c32234c00d08d1220e006932a91030034803487f801a2f5243ec00d211121e60068e5690ef00349704875801a38aa438c00d250d21ae0068ca090d300349234311801a0c42159c00d0565219e0068f5482cb00340b24863801a3d12430c00d22e9217e0068e228ca30034328485b801a23aa42bc00d21b50b0600682c0824700340914853801a41d2428c00d1ecd213e0068c6e909700345db4849801a3d72423c00d11591eee00687ba906f003441b4843801a3bb23eec00d0fb920fe0068e6e907b00347344029801a00a203bc00d00ed20ee30e8818811300340444839834e320241ac61b0d26148c3658e1b0dd120ce00683d11e69044e097811284f717cc13d47d18d121f4201ac3bd006920c63578fc283ef031c5f7402f805e07da416c5ef24f516d62988b80846716d411948198d26224a409c67b169d19ae335845285db113417648018d723f9a3fec3d3210d0c2630e83088fdf0f9482c44398c6610e2392c5ef0e4904d607581348fcb0ebc65647df8182456a15cc0bf264d049615c812485b31a2416c47d5828e0524353465f8cfe197a3e8c2ad21491ed63448e4c8ee317f499447598c0a455a399c6b723f51cbe2f4925e8e2700341ea821111591c0e8ae85371e991bee1b691a28deb09148ea46df87f212822e1c12b01d212c42e1912e806b14cc01a45dd865e1772368d019209e460481b45bf8b8216fc357848d1f864b4211dcb8904763a7233bd26f1d26128a09ac17302690b5e34482d68cb73d0c26c46299e721f42118c00d04611776194832d1265170e3848757015a00141c741cf821200940368075039e475c926436587ee0d941c0458185f60baa2bdd1e501420924041437b86f6170c2174571801a1a7c6c482131f9d15a600685810c8a)) (q (ReplayFast.packedGroup 6 0x37021aacde706aa376213cc21d1a66189c13c4bef87aa0f4432743af994e0eec1d78cb097cf010c024843c852b0a5414b807697c33ca40d7429b85320a6c03b4bd5865e26b25e9c6ad0d221f4c7934bc98c4e02c60589012978f0bfc03b4b7b869e2dea3a4ce1f0e912ef619c8b7b824e435a5b6cf910f3d1c1619e833f15210f9e1f3841c857346d438282b894db29b45bd844f16d90f9e1f3924c84d309a413985e094db11445bd406580ca355a334c07d0cd10d86536836102ee341a42ccd8d10b12e7607691208e0703040d24669819e1c0a065c3b1019506260c4866882bf056c0af486d818e21b2237c62508dd00e62fd8038972f179c98c41f782ee07da30cc0db1739020e2ed80828b53189481a41cd8b5207321ffc5e907fd0dee30a9240835b18641bd40cb819606b243ac68910e92dee5cb844d16f52e260d7858f16b51b8e7148dd2897b04ac3714279897a09e205dc0bb171237125ddc5d70b9e110228fcbbb0a3e26dc29089aa8a3f147c29389e0977727ac4d6852d13ad000e6cc8d270186000a31bcdf90c6e371a1dac3b50b852ede84692a297670f940e34bb19c1242a46e947a78f4e15aa502ca0511c226ac29789c8940b27544f08529136d247e75b8ebd0f111d762b0855f0bae173c3ae490185160a34502428f85220a3c03b48e7920227ac47389d492032404473891e8b9336440b78da487df36446b3816b1b49077654784530b92176c20b408d87de02320e6c1cd03b92a6e54d80e6973b448c8634ad995b23662490c9211a723c7a5ccc66705dd034606280d11a592b2e8468194819303240658dca85770aec5654b8b8bce17a44d144859cb612125a7c17b02f2339a5a3c54508f90aee5a78177168d000e6cc8d271ae2000c6cb415f82be0aec0144aff8d6a13aa31bc6371be12ba691d8935065a2642467cacb119e2ba40b58afe971336641ab8dc297071c041c18a0fa0d60cac5074a3b947636641ae8dc29703037402c4b7584163ec25a7cd051a3a18dc6884b479aae35bc31b8d64963f381c6e886371c21121e1e88486961b0a2c8de4b0b8c6a157c2ae91dd20d12bfe6ab86371add29b66a983611ab11206536848095f735a46d3816b1b252ba64678acb02d63592572c5a300ed2b666ab816b1b152b2e6d58d98956f2adc55cc17902f6338255bccf302fa352a54dc58f128908b6157822c95330c5c197832b14512a3e2e385d7082d29fe2ee8949064a25ea538c04502c221f2536ccb51a8e05b467143fd87fa2162535d15918bd09562e385d904a909260ba8d808483090412485e094d3071c0504a678b963fca469c63511a6236c227899494bf0f1c1d443cf8c220f3a4ffc28d051627fa125c24b2361297694b863c94af429c9064a53819e00f409691ad226122de22083a7887a0fac1d34747916e1d1a33acc9b192e19d236fcd8b1a0a1b7c6e34a4f808e01da526c04301a601da503c28d0516281a524c5c90bb61072521c62d0e7528ee1af905a878701241e1807694673fec8c546058c0a288e3438e4691cf149428e89e091cb239c47246e3807a00b43718a0b8e2e32a42754a038e2e4522385ccd30d6e1acc28a4427884e45bc38587e4928733e40ba8d82925b050c44d48bf823e20923b6c48d117d0ff60bd8cde811f023c1fe41d3804e074a380d06b12ce0c54499400384b6000a2e1c42d0b85097672d8cca8013097400140018eda127400080090e0124a61d884250b85249691c86749247381c68c83f91be90dd61ba887c92433c7c21484251a6d01960328d04923f14844e4491d8d62086c30a90832529246e0b491b3005111a6343846892330a34501480181e220021fdc5e90f5a1d8c1fd93150c712456341904692271a242af9092922315442a6890f8296038c118490d8aba18142f0490b8c5a403a452c0431149241e07683bd0261241606f83cb2331135e25780e909ad15d60a684ea836b15742ba927f004606d484043b38b1a0eca481c4cd0946149472a46f38c661bca47ec52b171123ae36388fd11d62952480c9cb0a56275a47fcaa30a562aaa47ec8fd0a42149452448fd94ba14745294883a406220a47dcd151b2205c46b348f9808a011c17848f78f3e14f247ac58d21c512f6023820700ed0e2625e82ee81fb03f4947838891e71fdc5ab48f19caa2d5a361c6850d8623be7b6851291db05f40bd8d5091d714ac52548e988da119c03b44458b96171402180490889239e47385210a4a2b92473caef0a562b9a472cafb15ea147457648e38cfe1a0c57f48e18a5614b44d447478e8e382246dc451089626ca469c9e7133a11344d645678cfe15aa11ec23d0ace039a468c4ad0261019e033902f16a1019e0338b0b089e2c0a467cd8b1b1e18dc6ca48b78a6e14d4702487ba5521a7a437c86f14fe21ea2dacb830b691cc66ed8de50ace36c22dac7310b6a2f4a2cac56707761652422c689055e46e2073c8d314460d1407347ab8c4a43aa32ac45120c50dce0d08fe281cf039c4698a2281cf21148508a6d01ce295c93b8a0b067e236a073c845214229b432a8a5f1d8a039c5198a6907ba18447d383728cab1eac3298655128642845368521119e3e44526879f0802133452148458f5629ac33d8a428f570ad48508a6d11a2238419f822b14162934422905d256e1fcc0a987ab14ad211634290a114da) (ReplayFast.packedGroup 6 0x71c0a1818d031603dc275883323ea23fc1e6900d02d216d42e9808108360aea0e3ce5b000642dc15282a3043a03f48a791810d0a1acc07c825d24e2144c85585b511da10541398275033503f607c825d01fa14540e385c881fb03e412e8515230203f40e3c32f1d0d03f66d281791acd03e607c910d038e03f44de8e8501f2132c13592631c6e146c24c84970c4a118c33785a5112509ae4e589eb0d262ad44d68ec90fea3cec750838b0935071e07e80f902c6262418c81b7a21a27a207ece5b1d0a03e4001825d036e03f488681c681fb1404792866b01f9071e28d800b0bfa0fa4337866b038e190431286270c7e302c43183cd083644e40fec19905c206520e3c3e90d6e39ac0e38fd307f9071e12083fc836f03e4886816316a5057609981fc81f3000c12e84cb01f227ac4e586931cb642dc4de82a3091605747258111125a1a3455a84b5180d05760b1812993121ad496140f98006097407c8e5b216e0a8c1528e4b028604f427580fd07aa446472586b70016146c3378c0b09f2182c170826b033103e6001825d0586396c85b82a3054a04a4342860901f21b12094ce5b216e0a9415191810d6e145c9398e6d2156297c13a848512422f545ca40f982c2058c35b84fb09fa03e4134826b0336050c57f8a708007097434d800281fb3c940944003800642dc12e84cb01fa05744f589cb13ce239c4eb86110d261b2c3fa8f3b1e3604440ca86e3029e1a744528bb082bb03f400186c3216e396c12e85150a22383c57d85b50cc2052408491ab003a2eca07ec0031cb63a1412e80fd0d0a047c0ae89bd13ce06dc243899d0bd2071c0a7869d09d60f3431b8f8b2581071e4f589cb0d261b8c05d8ab5067238dc92e8eb71816256c3fb858d1f7906de2868eda82bb1adc22980fd0006097472d87cd090e132c0ae8489092e48f40db869d119e3e2c5e08be5175a2de45ed86930d5a19fc32f88cb0376071c45f8b5102da417c05241c785521d9457b41b79f3a13ac0a18195230e21620aece5b01fa097400187cd0a0e38dc3a3816d0f821a7442c412989021d1c281411f8cde30a207ec0031d0a03f44f4831910fe262207ec00304ba03f4005866f0cd6146c12e8a3b07fa1a7420788cf065e2f8a07ecafb19a219ac280400384ba047c00180fd0e6e2fbc28984eb186a053c41240fd982a460472d8bef09d6053c28b8c351049000e08f84cb0d6e058c0b082c30006272c4de898909160c644f487370bf61f3427d84fd133a0dd431291890c920ecc4f14003858605840ae81630d6e047c8c08e5b1d0a09740e387370bf61f345f784fb09fa423427582b70252050c1ba86252312193432485e101fa43440db891b086e066c1728ab706c2000a1bac8411cb63a1423f8a5f0c9e1e74868929906e9071e08f825d038e2fbc275814f0dc51a6e5f788cd09d5047e0a9869b023e27ac4e589e70c221ad44c4816325ba275a35ac31312e60c5498189408577144c8468c66823f047c34d86851cb609747b691810a262eda15bc6850d6642dc72d8e85029e13ac44d80f9079a0adc48d411f823e1a6c34291811cb609744768f732119047e34d91811cb609743e6908d2546396c3e6848702c613ec35a811f05861acc15d83d50d3a434427581290286497416181630176063c95f82e510b6000c1458ab88d6b0c5c35a485b95160c4c53e411f862e047a34dc69b13d6272c4de89e916be275c18c816313111a6e8c0825d10b609748c081c70a2a29b20e3c25d02c6396c8c085170586058485b8e851726063c05d814f0d3613ac45281c6972709740b18c13119a23fe85b8c2c919b053c51d45178a362eda24dc49b071a2792288c5170a220d3c46648258b6a1b8a288cc170a2223fc412485b9ada05e46d447c188fa0aec5c942c385861f0442d48ff851623fa476c8ed19fa05e4672480781ba09144034c2f8fde01da616ce5b09d6226c85a4c13956a380c19186b5966e304c5aa41c7879a1adc1f481c701f213ec35a887c985319c442d9256983b311c03b4c1b83d645ca60cc5cb0ba6191a60bc5171c1d30366068ba2982714bc58d4b9397ca2f042978b929817199435047478d6e172c2e983e9243d074e3a38c12836b074c0da47478e8e302a609c7471b450e9e1d38c1323bd0e9e312844123be166c1d34b9997321a8a605cda90a663682570cae1099a2baa1a9c35f06a63712519c07914652ad660589ea85670acc73b4825904a2f9247fc8ff156930564f489eb1396275c5af89bc98270f2421e4c0d82022b9a605c9cb0a5e26b23e9c48f0fa5301e97386ca980b16841cb8fb28af7009c009441181ca15ec1208fd308210c864c789f90642251a536cda702f235a2027c04f16ad05de5368176980307c41784aed95c613345764add8d12424a13fc27f0e4d19f633d86790cfa2b72501ca030e4d13de3088ed48907184424184f681f73bec07d8e5089a71ac42694bff8c224b725fec45112052f1e15682f925b2405a574ca6d17c90c061808bc695332a645744bfb91421a7a2cac073263907f60fe859497ef087c0144bf58d6e3c425f9cedf21f12fc62cd9280973f3dac441486590ca2d525bec5ff1de121de1a48876810b45ac05191e5010a11020b6c16d1aa233f40b88d8682ef2df42258b9e82db05dc6a4816d19c905de0bb816b19e115e67008e130af2))))) (q (q (q (ReplayFast.packedGroup 6 0x10fe1f6862b0e7643ac21d80b7073a0e5c23f81e5115a10fa0f2c5a303ca45ca23fc8790fb910fe31590eb01661cec1fe8415909615521fec5a3183507a60f4856886f70a2c2f4837a87e7086c19d8b0c87df0e441f743a788d602e48338be710720e9c601829487df0fbc28c9305034e06a4235854d17ce228427387690c9e213c02c90670cce3fda1f7cf6301660e8c2358be710722284459864f24560a7495286a1181601d421f91b70cce2d842bd43918c4a1fbc2fe846b17ce20e4869846286eb0c04351424b8c560dea0b4c1db07160e420aac62b0e761a2446b90191f56168c2748077115a21843f780b30aa643ac28c415184963c4c125800302d205441978375179a2e845ec8b690a5205543cb848f125e189c44f827917da11a4580869509a62fa21bac375062e2c8c1ef861b1f4e2cfa1bac317169509e6156834f21ae235c608813d0b4a16ac13c88dc82a3000c0a8824a86631a4c19f90d882d30cbc0a8831716d22c8c1ba8b11167e14bc30d8b3109160f6c44e8627069e227c0d78469071a2d6c0b4867f06f22b3c1f7833114510fbe31385ff052634cc326858d079f111c6574151865e0c5c5b48b3f16462a4c349852f0e8a2274598848b065628a42ff811d035e0e347c082f9064e2b3a08ec4c90b36445c433883705fa04740d387d502a10efe1bb83790ba22c721bac6270d6e17f479f83e90a1211cc399866f23e610741128fd300b621c215bc58d11ad092e850824a8373076c0dc424b856e41dc197824b062e2d92125c32f0496000c1e7831716460dd46348b4a86eb2c8c0d7838d0a5e227479388ab1e621fdc5c481db0ed60bb45888f3f10e219cc0dc8a9885cb406422990368497092c15bc32f062e2cfa125d07700060cbc349855f062e22745918b651662186c29786cb0fee1fcc76e92b516961adc1258b111e7e21c43398a99064e0dac567424b8f5a17a422682e5252a18b4549422183a236b2058c62d016105a634a909b0972435a001d0a1000503f69488cef0b51015e305824b0835000e0b4910d01fa015c4f589cb0d26000c4f3861104422af44ad82b711ce275c365816d0fee25043d6928320110ade87980fc8443015c07e89731dae0c944a040fd81fa000c80c416980ae27a44f589cb0d2605a447389d71fa226f20b6d267245105a60b48057258903f602b89730626262207cc5130e6d015e07c80571dae03f20b4c16302d104ee1ef8ea51e1d03e609d910d01f1050e30e8f0925b903e60a1813b01f2088402b82b7247e000c0b68fd524520ce40a9818f0d9e31e43f98edd065e2f0c5e8922717290ade0a180f90276088402b85b518f20efc7ea818f2451050e07c82210d123dcc02b822102c648a415792b701f2000c09d816d02860dd415b832f15650dd61978a62856f1f3c0ed83452135050e0a1852f07dd050e0b183e90a0e19bc35c82b70ca2050c46142b7a3920cbc5ca40f9800604ec110816d00ae0abc1ba8abd1dae0adc07c83f314962dcc7178aa287e703e424783f302a60c3419c86cf0fe63b747ab832b14610fce96e861d065628221f7cbc3065a292a1dfce87065a23aa1bac1632452443491f416d97e205b21b7c37712290886110929a856f0cac475414382c639d443f413b80ae04ec8798abd0286088415b832b14950ade773815306560ada09dc05702763b5c6068345056a30440878f9514962f041468aa3053e0dba09dc05702762bdc76b833114c10cd61f28800827704ec02b8221066a0cac50a4335866a184434983bf0a56123c1988a410d0604047fe82a7068a4174608829f15620dd450443bf97522954080828d068a0ad482e8c11053e2aac1bac10f06df0cfc6aa43358c22054c19a92dd15dd0cd60a98bff064a2952110ced700ad04ee02b813b03c30d145cd910503c2217a09dc003203204ec5e1833515cd04ee57c8057044204ec5f18bad16be49d45e7413b80ae1844925816924ce04ea15bd2dd14a90a8e0b1859d062104ee5e8833515dd015e5a9910d062e2d4c5aa8b2b166e122c349888911162d4430882a310ca2d0c3658ed50fee1fd43fd8fa725ba3a443d68f3b0dda17042d983d907be2c6c195816f14424bb454592a705164a549028261237a0d8c1df81fb018a04ec02b42a3862e2d4c342888d00060c9c1958f73158e28848a790970c121a1435982f9257e40dc3e88499092e13ec09e90cf22f20d3c15182b703290d8684b890b148613e41f942e58bd20dba161c2f90fa10aee09e9036856f413489c885685470fb48a786b3055a0be494092bf206e3e4c24c813d22f20bbc02e8843110a34a20f6c38d0359048609081ec82ab05549134279869e0a4c5e4827884e7122c37c426b8d0e43a212ecb9b2209071e6268c5e836f189c149920682db1a4c3488bbe82d3487491f40f7817203da0a1c611208903f61958a6481f30cac52a40f78c660a3c8094003a1420974265800301f203dc4f589cb11ce275c07e8e5b216e26f45af89e9221a27ac34989e705461844725882902223bba07ec0f713d6272c07c89d702a626f407e8b5f036d03f64f58bff13cd03de07c800304ba03f472d90b701ee443435982a50546453c725821d027a050c85585b502da0fbc20a827304ea06620a1c51315f503de07e910d230242dc72d8e8501fa1a1435980f900060974152914f0c12) (q (ReplayFast.packedGroup 6 0x2394579848f1f221e7c5708400883b0cbc5754419a1e60c9c13c839d862e0cbc5674271867e09c213cc39d04f200ca1d3c05b204d0e7688681a1074e0c9c20c853111ca2bd41ce8ae315da3c243c943a7873a0c9c1d3832b1dae28421d3c4190a620c9c4728693074e2bc42478f910f3e10042668ade874f1064193839d083a0e9c7848bfe874f068453d833f074d107620c8327073a0d2425187f70f5a18448fa905d02a62ffc509828d0bd64c2c31e8ad5089e181c19a8ad687df0a342f583ee883307841ce43bf889e14fc3d0879f1dba1d221cec39d064e0c5c561439d864e0e7420c853111ca0efa1cec327073a106618b8ad083871a540e1439d83421f341ce43ef94ba14fa1dfc1a10d260c5c5628ac1091e13347c888f6874f3f8c56d439d8a4a0e742668fe30a7a0cf43cf844915990e7656f8ad30a4a19542514397872e2dac2288b84872f113c5bb4391889e240a01cc62100710e1e317808486df1a1c2d38f9e86ab17943d34333891e120a186c30d0a5a14ac5c2430d971a14bc5dc42939bd21dda13ccea30b9a442a102c3551ba506d61428a5082db142c44c40c58286399c0624155867e4ac474782668287047400180c5010a0d1415786b91822426c7a9868911ae40640aa820707aa23a45cf411d865e000c0628085036a04741a282b505460c346be815307de050a08ec085065e04740da414395762f2c96f8bd6823b050c1a282b5061a054c151832717fe2bca080c4e710c503d677f8084818b021477f80851afa0cbc0628085020203d4917820481eb4bc42768b8f01ea2e1c08e8aa681eb4bc463492f102da03d2080c32f020206d2102c32b14ed06d61938b0082030cbc0808143864e2baa085c79b0ff21d12080c0c5065e4bc40428c6902862a72078c68703690316042832f018a43cc5ec8b8f040a0ad41a480f115e61ae4608810b175604046b64205a1e61ae41a28b9b056a2f64557833f15e630440858d5b1755058623985fd08390546149862725e9047619f8f010fe63b7495a8ba681eb0cac51e40c5a45e43cc52d40af8cf62b6a042c0a31cce00ce18b8151010a054418b911900660cac50e4085a2320cac515403380060544051831722323b1407a8033074e028c0018151062e446476280f5006618cc04280b904b2108c08e8161165e289c5a4848b012214ac47e843319ba1e640628763015e412422d41619d8a03d401980b90c66058408ec69316122c3c50c848f0a56184414685eb1f223e9c3e383d91d8500ce019811d02c22a4459787051692187424341618c220cac102411d853e2c2450c88c90a56374a07acec50a160fb471e92631f46482c8b391450bf6111408e82790a160fb490584451c7a03d43328923254611b40b04279853e28644648dd0823b142c08e42058d26287c1028a1a84db1a4c29584f683d3184424340338bf64bf43b4821108d62f9c601803310720a6a019c76908d60e9c60190f110722284441803308dd07968c08d8a83c709b4877416188ce152c2b840f58cde03d43358550823b47f41f6925d125607940f485508147428418b8151014604748868b66823b028c18b815100061a1476281e302c22cf458b8887164e2c1c2fd852d256a1e6c3fc811d03f206bc59c869108d21d143138a8682c33b140b0874b091e14ac3498b1516422c0c1df8f570f2e1e6c3be87f9122a1d1455f82791505078e3eb910d1691028e18b81510146000a0b0c3df07ba2c0a051cec503c62c945898b41166611340518b4d0a52245c3cc87630ed61cbc41682ed06ee0dbc5ae40a396663b14589850b23fa3e1c7d186c5070e05845ae860901460de46868a2a83c7078c199436f871a38b47c541e38c223b14342836f07be14b47d38b27160e4ad43cc81e303f22ce21b7cec506de2c9c5838b350a1647f47d183871f1e2ce21b7c6111d8a14bc76487f71c1e1d8c2858b2916120f6c22681e3105a2d12199c6111d8a2c5c58183330d562c62199cec516062c5428591fd1f460e1c7c78b1c84cb156c5e941e3889a0fea0dcc55916c505460a88e67065e0c5c0a8800316d206e413e81af0c2e2cc490c8b11167e1a4c0f18b4b040b14ac76a41e383c649720dcc32f062e2da4001815115260dbc0dc839116c906e618b800302a20cbc59f8205035e0fdc19f861d0d262274211828b06664ae45ad87f71d221eb40dc8b4b10763e9c2e085b304c6481494a85910db906e630184611e7e14244388fe10ce610646778f831bf609940dc916a840b11841f2833f1662122c30e8693113a157c31587ef244a3e0c0538397040a2d2c29586d30fee1fcc7488edd09de17041c8826305162d921b7ca9316d22cfc598848b0d262c441ce81af06de0fbc5b2436f867e0a2c2f483332572247c5ad87f50b1a1df41958a291a4218141b78ace873b2cfc5b48a930c3a2cc419f8b11090e2d2c1f6889d0abe10fc7b183a3016e0e7423f832b1452087c5fa443f967e2da4549861d16620cfc588848716961a4c5b285e925721fdc3d69295088e10fa243c6930a564bda1bac1cb05ad0bae344837483d318cc60281e91159078e233846d08d609f41a783ed0d1a078c02491fd109e151435186a70cce1a1c0c982ea883342b42108cef1f0508162848e3f040a3f7420c4485a34210f2240c3970b42490a0f2c62b0e76151443081e5112d) (ReplayFast.packedGroup 6 0x1e04081bd210a0004107869d029e01bc12a80dd113601041d7820d07a2003400886d718ca001c0ae90bb0c6a05020aec53102b908360de908504aa000434e85cf0b8e191c0de9085041e083211ecca70aba3364607823d18ed093e1e885452175059661982c918ed020604081bd0002053c84285c7041e1a7465383770bae3da4127841b18560f4400688a518ae0a743b38164849f06f42e38001210a083c34e85cf081e191c106cea91afa05962e386630d82329c1bb855d186631dc6278ac905922bf2040c1bd0b8e198c00086c1029e01bc2eb866f0a36020428c84e71702141c0b28c2b1705081e65383770aba313c4f641bd98ca198c337867106be19d20d6d0b70549040e3ae85d70cde13fc081415d800e329c0189133026604b46104141994e00c46398c3102ba333a040cca70aba0202084ca0519a900060008a74801727bc18c898a8003455466881410002198c34f85630aba473c72f85d90b8e094c910806f0211000666885c70cc61b04000866f001505068878140828f176433885c705b2093c3804141800201bc653837717ba26f2000c00114e9040e5028ccc800300040378ca70aba171c2af86630d3e22440818e5f1f3205044268473223a3c5461f8999139a0de44dc4103888e01bc2ae85c70abe198c34f88910b1a397c1098f99109a11ec23988671e2a004441184c51036203c406869518760e341ed81ac8103208440b83791019000633186a309fa14c40008f610b9e15742e3855f028e1ef408186f50c9a02047cc41038a6219c416c8102828f14c46328ca7175e3322000cca719920ee40378ca7199232fc6198001181d040e0378ca700620ddc2ae8cc917ba319463b8c33077204dc4b68815137e040c0de86f68213329c1bb8bdd1eca24ea040c909075a01bc653837719922f746598c3309ae3112037c06f0212310c2e3806f010204242fa85cf0cc6193428086a1251a332a084c06f05aa083416a810900de02040a39181040d0b5608484eb07a6473c8a88c5e841b460427c42079cca317a084c0c311ae081c0408ca706ee175c2e3820d0836442c28d810914d50836037814907aa1a742e786710aba171c2af866305aa005c5c0864d049a08348ee42d5a0c201ba103c06f0d3a173c338855d0b8e157c06185df05ae477416a864c81c30834126406f8a0244b4037813d040d01be338849d098644ac261849d0102329c1bb85cf0bae19bc2e3855f0ac2198c272806f00b6035407180e11e82228c5dd864b074a13040bf8003023e30fc28983971971130e53a86710cc619bc92b84c3093a020465383770b9e175c2e3855f0ac21394037805b01aa038c7a08bbb0a260e9447d84c10b6a062436d44e5810242ca261c49d0102198c95d86a2893b0204653866f07a614442728cc50f7a130c6188ccd18be310424e8535095a2e8a288c4eb07a6020433781470f7a443c2618002820f1274083450185f2030a0b3d0190185051e78e914f1cb902062e785c70a62051c26f80810a8e1402040c6710cc619bc0b381472302495c8308081194e0ddc2eb85c714d6151420d901d0a31140e34f89110d45051e28181670aba157c331869f0d46224410981471f32005c43345038aaa071c3a68510838f198c351869f0cde131428184c082cf334404081c70a8e13aa0b2c5d70ac615840b38164838f171c0e38517203a030a28bcca706ee02042eb85c70a92106c33186a30d3e146428884c521f6140e48488a2838f020427540a58a62050a040c5030ce2198c3378081014a460492b84df0a62173c36a81c71176453c28c45118a62173c36a8142814b0294281c08109be14c42e785c70a031b543628142814b020426f85310b9e198c36a81c70102137c05285cf0daa14c48a2914f0285071e7c48142814b02042a383d28103071c0408ca706ee175c33180a50a02036c96b8a690ffa1a7a280c551014b19bc0e387bd098614c42e7850101b61b5405281428a03071c8e78554838f14c42e7866f0cc61b5434f86a30426071c06d814b014a20f42608142838f198c338866f24ae15540e380df081e029428c44fda03243b21e9cc23189205cc61240a59d8a453c05241c78b9e15742af86630d3e155c35183d30426397c06f8f9925ea44ec73d81c689f345645fc41098cc6460489f86a2802f005c02e8108840f19c487f820705dd13de182851289e71ae493244eba26a2022272cc0918bd007600f8015003a088c44044e3881e350a269c55f0d6e0fb482844c9928605ec0b78cec8973137c0d48127096b131c22284c3009221ec2b8449ba30e2b2a224d0e725910476093822b23ee13cc22440c3823a08ac24d82788013030c004449b823a08ac88c810e890f189c14a90c0811b02dc046448389be406a237c0cf235905f65a78cff02fa354a213cdcb1b9234b46e384271b1511b62e6878288d3160c3c7417588d205d467a446982de05ec675417582ea35fa233c11d045609e222dc02910a22892224c4c70092214a222c665098507ae024839903d622b221fc4e509c601da219c59914450e762d08ae482ef05dc574411b823605bc0bc8d44823736040b98d4c821f0c9c1ce410d821e0434830811a883b27fc50b4279862e283a08ed0a104f20474193885c88330d146088c1c823b0474193827908390476197869304f2047419384190a62))) (q (q (ReplayFast.packedGroup 6 0x27ec2f489c70216264c2858685061640644be81ed0d3e1a8c2cc85a713ee213c3078db7115226dc2ad86af13aa281434a85bf027507de4bc826d12dd042e0b380510a1e142c0fb822b047a08341a28f2b056a08ac88985fb0d0a00e412e8c110e7212245fd8db707ea140411b810b12d20c9449b410b82163d5a11ed1130a1e26943428f5b03d9083646a88e08083123402092f683ef059c028850f0a161a1488c822b068a0ad4368825d182212246c484f30d3e0bec2c6923901e207dc4cf89a5126e25a44cc85f10a561a4c7c887a883ef014428580f10d0a1a7c2c6816703da15544748a051eae1e643d68fa91386165c49d41ed87ba1a7c2c689c711c627c41bc83cf0aa903c6359860101e1071e14589188313407406b40539cc21ed48274051a1420144029818913be4064435897b062626420c4c5550186093423a847105d502be34a81ec80a71554029847908f6213c35386451475014e028855500a614242388475088e0bac20489dd13c2179c05787eb0f5a4c242c6884f0d4d014e3af8052814b0c14061405380a2155429880530a1211840a189dd139226ec4f089ab0bce19ec7ec40538aaa02940298519038e26844e889c30d2606243f587e30f6e387c95c8ec9047a25844d9858d0d1a1e341c589ed09b616644f941c785ae111c80c81c70fd61eb4984858d0d3e21ac1064189861e21ac1994053814a01442aa8447134a27844fd89c70cf609ec4b2907706920c42028c55509da062421c805113fa155429889f90c2207dc25483fd07ee102c230847508e2103c4da852d0896014a0fbc4ed13a609543d1846113690146276855500a20626239851880a310e42aa84470a6206241fe83f70816118423a8471081e07dc02843a7845626020fbc4a905d60434029852d065225aa029cda91c1a346c6b68fa900a607dc3c54051938e27ec33d85e7074e1fac3d6929500a225920c4c43909da155428c8461140a12940c484f718d20f52252c9c713f612944db44f7934e2d7c4d44001800213da00ec001003913ce00084f28977000425d40578002015a172c00105c91046000841086d700041b54241800209022b4c00116f9158e0008adc84d3000413445618002487a2afc00120191576000892481170004045452980021ec2041c001010508fe000823e85bb000416e451b800219aa182c0010609114e00084528a2f000493e451180021972281c0011fe914060008f0689fb000495644f9800239b2275c00121551396000925089af00048e442cf80020b3a165c00105950b6e00082da89a700048d344c580023cf2261c001219d130600090d0893b0004741409f8002027a242c0011ce5120600085e088970bac086443b8bce4c2221cc55507fa1026238847505d6030a1fec4ed0a310fc618c898685a30b443f18e1f07fa0a8490c89ab1d920fc21fed2b90d260fc611589c885a30cb47eb893f13b20ca43478970859b0be4168427196be19ec1f58fff24320b3418c898f04e2253a1f5c31913090f564e8903f13510f4e4e892e90fc6387c15a83452432304415092b90e7218ac1fe8481185d0ebe194897c874f4ba44fd400f8826003a0f3c1e7149d0e962fe9116815f4ba419480ae872f1b2c7938693139d0d7e19f833d129d0cce18c8982861f0b5c5ef430b855240644be42d990d6146216bc5e70be62682126c531049a146216ac021004e0fc43ee42d387d60482168c2ad05dd0b3618c81ae85930a2c1b142a588723c1213cc98712fe1aac4c240c58a62031212ac9df13461aac4e9424da3ee050a11ed28112f20c4c435898e841b0e0c026420780020b420eacebf2469051e1f68e370882419c24b85d5028d02361f6808d0fb9073e00092d4838f4ba419481bd8cf625b20c4c6110c3626ca0b2c94f062625320aed3111305055618c8980828f134c24241418a560cca08fc61d02a900361a7800c81630a440584109817e28ca081c127255d035e13c87008017185400540819d7215bc78b40718272196a037c071039d012e23280d6808316e420440118cfe1d82006c21d05a5002e19d8e96800f03941e888628003004400080070a960032003c041194e0ddc547800b008600445dd806f000e207c407880d089632e2020c0410002310c00840418022002c02f800100de173c2e387f10c9a2c2c413401180161314024804500de30fc40d400d80160e9c000400b80020104025800d0002002c07190b3225a397c008404b801a198c281400d80020034020cc430015003653a80010016038c025400b80160004331800d00820204005800d000e0104000814d0b9e171c33186a10c9a4a340d540418082001e26f8006801b002c00086630a8e010400680818e261a82006c00b0002151c02085d90ce215742e38563213e349412981d5049a418400640418002321434e85cf0b8e191c83485c7000201bc2ec855d0ac6427c692825303aa081a008cc9d06b6323a005c66300161a8a006c00100de176433881890616051a005c0010cc61a7c0e385cf0daa175c00088a3121210ec331806f023e0422003c06f0b9e1b540814001993e17643388001000e460418782cd0b8e198c360869d00de329c1bb855d189e002a003c2f90b8e00040de820f029e01bc65383770bae421404080071ed22a3c1e881651005001e0de908500021a7400392170479) (ReplayFast.packedGroup 6 0x1f146e4871d23361dd41fb9170800b0ddc163800521ca151c6e84005830203746e580df01960edc2988d2d01a211643b9876f0e9e3d2c04b80050159037e0c08d2d0852374a065c3f707f2032a06ec5491ba1032e96b8d04813f282c393408385c20b8c0c58dc51b7a34b413b825f01f501ce09e8d7280d707ec16f8dbc8057326c06f840d0a2d00760398c9b1ba2450472e8e2109c617fc00e4021867a0dca00dc0370b4a1744343801308ba3d6c91e8237188e006c42588b51f6100667f780190b5616b42cd84df115a23542aa888f10cd006626f8272802700842d585ad0b4a11cc1d285fd1d8a004c00c8f13115a10542aa8fcd0ada01ac06287710216121c07e82d08033004c01085ab0b4a11cc2fe83e700920114762850923b63c4c06280cb1055004e00984730aaa006473a80470036011401085a50b1a11cc1d28ec509be1a7474582ef1fca0a9c15a8f5f018a20ac40d88231042205c407867902c900660108473002616b420a855501ba04ea009c0210b5616b4456808300264bd401085a508e6006c00c85472346485200cc015003211cc041801308da036c01085a5203200ac0eb87da8107036c22e8151013d004e01085ab0b5a169423983a50bfa3b1429881011092011400d8019008e39d404184df0d3a151c8d188f900263c4c7f2841706720ad41ec8201105620bc40e8a051bde205a041c021020218fc239845d0d46424412080830a99040601085ab0b5a1a5c34c88ad005701140238b98804311cc2fe92ef183200ac0b084170042018400d838502121a1c268402188e63064015816125de008406e85fd0c8e189c080866702620a7491592a521161602098d2ef08e63064015816101ba0a64425854c82031a7c08086a08213017402f8061100d00869778473183200ac0b085fd082e155c27484e70042017c00d8e8b100e00da010d2ef08e600ac2ab84e909ce0a6c60c81610bfa105c06e884b041247841c280211fe100ae16c86a7005601740a5805080570b647dd84730a1217f4323862708c63c64762853100560b5a065c81b105e205c5af881c80574bbc16c8473054208bc35385090bfa191c31385d51832118c78c83a51d8a0fdc22e85310aaa031450282eb05360eb41b7819d07ae057c20992112186235c17191650262032c0158d3b1a2637f408440cb9a4633a46bb80cb1af104c66b08ce51ac6032c68f402b81d245240988719095e336c69a802b1a1d06765028cef0756458420d802506e2091475180fb0d4e493c0ce82db063201320cec19d05ba235c026833b0e6245b20afc2eb01f60f5c1be82fb02fe060c17e815f05e50bf65029077067e379a17dc8d71d961a7c026831d12da25f44b88b5f12dd0bae023804905d50b662a3846308e60e9426f8a5f0a123c64762853105b2042c023814305d7208c502857885b3118c2398f1909be142476285310bfa191c31382d782860b464e980fb13fa26d44ef907f06610a8697785fd0c8e189c2aa90911f0907de31886da81eb03d40fb424f898a093a13dc563055a0e2213cc4df0aa109ce0228e6284e32314343857305ce2ab41658b7484cb47a4595822b000509562298e76842718b40f885870b16300410983c90f76052c41e80d504ed07de0fb8142849b111c379423d857e030a11bc5d1118a3d6c1b6923c846301442a7420d9332030c1188a2d041a48bc583423186562662106c317133105962ad869504e61f6207dc94f01f60c644b140fb81f625640b28689041a3dcc4a8420da1422594106895b01f625640b2830512ae1a4c4a7833d0a4a1b3c3fa877d055a4384118895509163e3485f895c8463253c18a893081f7253c8508965067a08344ad85b10f0e1dfc29090e10462254c4aa876d091a0c4c11b89570d2603ea11bd0a112ca253c87083a112be0c1c1324231a1422594106895b129e0cf42d8879b25262552106c94f0632150a07dc51d01f508060618033055a231a0fec693105214ac2478e2683ef030c422803283db088c5fb41d9a1d610f4315873482171aec085805109be031485081ed10d60d1428c81d91afa0a8430a828b03ee271c33d8ec10b1a235c1d741f785a20cfc81f8de709ee14ac1e9867b137107b635d810b00a2137c06290a10a8a07dc28c81ed06660fc41388b5f07a907de35d805109be031435b831906520b944b341ed8632264a0ecc9fb13a2270c5af89dc8217042c2cd8621221207b2085c6bb00a2139c27481d9052a07dc1a2810b053617720fbc29b153107b635d82d900a2139c0ec84e905361aec54c41d980a21514327813b8d3a28ea085d09b0402405a078c625116d03663088ef480a34284020c04100a2143c28580d9021603c446a911304560d14795893f139225c44d589bb13361a1401c8c471eb6276c34f8e4503b227641c690b106f206fc6da410b80a2036488980c281b30104028850b02ce278406c80f1930e406498740d98a1627741158345056a3f7c285893f0c2226ec287899b0d661a1434f90190b1a1574146921b01e22762045ca0714b101068508051221a04ec085816700a2143c28586b30d0a406434f86a305fa0574020856d1c9e049c11884950926476c06c843503fa022c30480d6808301044bf831312d101060fb868303da27444c7852b0d260cf4154804083db18441898278827701442878167134a)) (q (ReplayFast.packedGroup 6 0xd46968065019e01ac6ab8dd300f2063c6e283571b86053c04987c50e3a1c5c3ba8727034a2ae406980cb01f9024e002806880f3010c6b9806b002a36640678d8b15b2458a035cdd303ca052400a8d99008635cc096800500d6341443686fd09520fe43308dc680d7010c6b980351a5a00546cc806501a6293444d83cd1b92371c2589185217a2e72021c0351a5a00546cc819106a500d600a8d99006a362c0218d73031a0d4a021cdd3002a366401a8d8b00f237448c08d570266010c06080a7000a04440cd8093029e025404f869d034a375429b8dcb076a37248478dc7077601ac25e4095875a0f1c2e18dc88127005451d40799ba600546cc8dcd0272010c00285350e061cac7a78079077a025a03cc0151b32010c6e681390a6a1c0c3958f4f0e52336c3938f4b006a362c6e880c1000a326464a8dcb239e341403c8095012608a48c585f7042e187c3e183b9012f1364034c4a90005010e01a8d8b008635cc6e980151b323744002813d1572473c6e58537024e000a021c0151b32374401a8d8b000a010c8c08dcd0092372c8e78100809304b429c83bd000612a408b8c8309b1010e00a8d9902f2355a015c02b0e4500d600a803502a6029c0ca4035802a00d402182e11475010e00a8dc50176097c1718dbc807700546cc802b8e3600aa01ac0151b321f7c383871b006a00ac6b94035806a005401d82e3017500ee1748035814e00d41a78276806b03ec00a816f1b3100ae096907c802b00546e9401d818603ea00ac0151ae6019400e8dcd029a00d46c580ed005634b402180d5114a226c03b8dcb1b920f342588dc7230a1d6c38f8118805700746e680151ae6001401584a9096237241e385748057029c01a801d1b9a00ac1e883cd078e109a015c0151ae600d46c580ed003a37340a68065193600ac03b8c43017a372c214907b0e0e1c6c08a87c5025e355c6e184d3218d00ae01a80151ae6362c07680050092016c6e4842d00561c7406490b31b8500ae3848757231645bc3f28d051b9600ac6e34035812e060469680351b9610a4068801d1b9a00546b98065025603a44948dc900920f1c38a8d0520f2462a01ac1831b8a0604696801d1b9a053400a8d7300ca038c1e8889b149e01dc6e48dbd04ee12c412f8ea710a9007600a8d73000a12b40348d8b0302060c696803b028a052c6ab87c5006a1c6438e8dcb19b61c2405f801d1a0902fe0028079017e462c211859507ee025473f80c2807701a46c582c7007501a600a8d73095a03746e580151ae603b403487190e1e038c00290b31a7a370c09a8d5681bb12b429989068077060c6e281811a5a00546b984ad099601946ab80e9006a372c071803b00ee293c1398dbd04ee097c42a407d881e104c6e5846f1b8d019603e806506ba3662064c015022635ca03ecdc300da017c03a884e8057001448290b90c4a00aa03dcd0502f63662039c4ad1ba501960028d248077355c1d683d107960f146e68dc721ca372409b8367085a12ac1c787550e1e041411e8106802b00140c28d2d027e06ac01d8d5702fe362c0758dd3000a036c0718d0500ca372c00a844309da37441fb8512807703bc8634015830a34b4068807d0852056405640059ba200146b980151b9a151c2a2813d1b96355c0398ad9031634b426f803a80e701ec00a8dcd0a8e36640028d73027a355c09985451b96033c6e98531034a1c9c39687530eea01cc26e84bf1b9210948c891af22f60d946e3407b895201ce0028d73002a37342a385451b9604f46ab803b1a5a06440c58ad90a6236640678d8b01d604cc0d2872919b601ec39687750e4e1c846e986d900e6281203dc5451b96151c6cc80051ae6011416a84a70a1248f436f40739b8a362c6cc8dcb019e108c96780b7016603ec0398d0500f60cec0ab4073a30e467c1fb91831b8d00ee6cc8dd3000a35cc298803b1b1606348508073010702140a18e81018501ce0028d73031a020c05d403b826605ac3344015800a35cc02284cb00a215246e980150956372409e80051ae605fc6c58dcb077a374c09f84cb1aae00b409b80eb0192341406d8185007634b4068842920f61c1c388847703ea01cc1e190e50209032601680051ae605fc6c58dd31b9604fc06481710352061401d8d2d085241ec8c687071b8e11dc0fa83c2802b00146b98045099601440bf8d8b000a35cc02284cb00a215246e58dd30a62061469680d1085201f405687071e9e00546ab81371eb101ce0b98d56802b01cc002c0051b32374406e8dcb0a8a037c0288015228204060bd8d0481bf00146e880dd1b9615146e68dd3095a0144139881a81bb037c06e80051ba2005c02840df81be037207ec89b1b91037e8308689193612748af40dd800a3664067812d0a62355c06e8ab91406069206ecd57000a3664067853101ba37348b480051ba2374c6cc85311b16037c25484b11b9203f48c380d3031e104c2878dc51b8e0d5c6e1814f113607d40628a5281fb00146e98d99019e04b42988d2d085203f413f81a481fb00140bc8d9881bf00146cc80cf025a14c43e287170e4e05e40d240cb9252032c8bd40dd800a111c2658554800b37442a38dcd1ba600146c580ed0a6203746e583bd11a1032e69683f7230d025e1638d56800b37441638d57000a371c06e8dcb0a8e374c6e684ad077a060469680d10b86) (ReplayFast.packedGroup 6 0x2a4c00e87e30279007600e80ad150e00bc1828a88805f387c781803315162a140078a91015a2a1c8508a950a424ad47938be11505005e460800f803a003c54480ad060a2a1a007c00f152600740198a8b21422a542908a8502ba0362007c01d00662a2c8508a950a42057447980ad150e00cc54590a1152a1484308801d01f606841df8a830d660afc542814715020f940ae90650b62111c22a84570dd63f2c20081af099e1a440178a8d0656280484b81d11fd6003c00b402f8f5a1edc3d785e50cfe43d42c78cc3005e15aa0aec0ad177a2a1a0a3c66d02be2a32056d0a1152a00cc54581471522128c3fc86eb01f6068429280ac828f00cc54580fb028e2a4c0d090a1152a149401c81af1e4e1fe437580ad815a14f2021c635051a010a019d0a10a6200cc26f816701f5051e19780fa806700cc07d413d86523a5453c832d151a479c50040ad899a2a12055c3590009015e189896a80634c0c061401582f20054018805712fa0f9405585d51d46018a055c48500c70c4c4c940578d6613ac01889650c2a0f9431a8689055a40dc22982f9202e158c4e39281059e3e4c0dd858d0df634a44f8862b0cfe015c2238354806318d435984eb1d8a00c430480c30d12425c15690370a1a04f422982c305f2405c2b1928106d6130c167834505de3e4c234904d1a523bcc73881e304861324149828b02e6133455440318d6627ac00180c307420ab4055903706d607cc10388c6802b3b5c0bc86850d6613ac31a8609002a030c84b82ad05f240dc80b850d1f26095426182cf250241346948e710c56090c2af817506b60a4a00ac6850d6613ac07d833f0516051c7b986b309d63b1401f8423031603ec19f85b10f36148414586850c2205ec35e80150fee1fec26587ad0dda1a9417a836302ba14e424688b90c7900b61d089da802b0a2c19f86110b62148435e879b0dd61dfc29d87f70a7a115c22a8e910f5a068c0ae848d09de17042d983e304c2098c90280ad0e0e0054016803100c505ee07d828b067e16340bd8599031a1fdc3f987ad1dba1e242d9818b0a4213bc246815c831b1af436689da82f705ec35e818b92e20c4c4c3417b85161fdc3d687890bca454c4ba41479d8a1acc27580fb0d0a184431a8609212e0ab417c90370a1a3e4c12a86a5027a0b3c1778d2903b6064c7388ef3042a239c1308e8f16ad00061f686850d66425c1569021000200ec12a836b059e017c3528843016e051a0bcc1792606030c4b441799dae0c9c8a5417385162a82055c2f7039602aa0b8c1c7008505be18a898282d70a34061893a82c305940b08a97051618d40218ef922322dc20b0cd7d02c22c120b2c165221a2dba0b2cef916e1058618b899682bf0f7422883fa82b3049c92d415182a22ca418b89ba82a326ec76b832b147d053e0458042829b0d3c15681272075052604480fa827f163484c80fa82770cf41158982826b3f5c4df41338c3a389203ec28b0009005e00b807c8263005c109412f802e08c2095c01703d9048e00b82d28083005c020410b802e042a028c01700a1023600b808c8243005c1594007802e001a08fc017121d046600b8418822f005c1ce4115802e116a089c01708fd03de00b80f6821f005c5fd4109802e0c02083c0170529041600b829a8203005c14740fd802e2442077c0170f2903ae00b88b281d3005c09040df802e0a1a02cc01700b1037600b910081a7005c45040d1802e225a044c0170111032e00b887c8193005c43a40c7802e219a060c01704ad02fe00b82c0817b005c42740a3802e212a03bc017108d018600b87ba80bf005c3ee4029802e00a202ec01700ed01161a680a2802f005c02280c280b72db429d40478fee4a7a00bc0bd1056446402e805b00be01843ff8017206e0e4a022c047008a0b3205ec047008a0c644058345056a0bca05dcb970c520bb204fc6132619025e1428946812b06d45524093851603ea03fcc8d00fd01f61f287ef00fa243203fc45107ba247203ec1cd0446087c21f812280f70e0c03c810f132101e6087832900e70c644b340718c260f6c226843080d7113c30983ee80d3076c0054065a5da01563d6929501f501268ec86be807f00fc0014043853e001201fc03f12b61b0c40f88770d6a262201fc03f221a279a01fc2590c6a0a2c0029119053d00ee359856309f6425a01ac1db023d005601f8f96800b001400a8d99006a34b40218d730076373402a8d05018e01246e58dd11ba614d42568065086e102c6e383b900f601c2032c03b1b9a010c6e980151b3214d400284c70005012601d8dcd002a36640218d73000a012202ac03b1b9a00546cc80651b9614e402a4065806a01fc6964055800a01a401a8d2d230e019438f87910e3a00ec6e680151b32010c6b9812d007a37446e9807d0a6a015426c40658076373400a8d99008635cc0968073022d00ee00a8d9900d600ec6e585371ba500ee00a80351a5a01944528149029e370c05d8d57008635cc01a8d2d002a3664002818f1b162b646e98dd100f210dc1fb840f1a0a128401d86fe80f3010c6b98dc909620b14829406b808635cc01a8d2d00ca01ac6e588a50292053c6ab91491aae370c01a8d2d002a366438b872700f2031c682807f80fe45046e84079808635cc01a8d2d002a36641ab870d1b8a063c6c5406b802a36640218d73025a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c2f3812282b308ac1518a0482830ad43088ead16ae1b2c07d833924d61ce200ac6110f66010c00a80b1067a3c0401f87c9002e032c09f85e70282149c0a391f90f0a24fc88c89de828324e488c89b4827f18e494a813e81971b343088f0113621e1429381408163005c49a898102920ce419f80fb043a02d406c852d016102d631681f11c2e0564140839f016a032a0a4c6111e021e14058c527130e47e44c440158f66010c0a483a10d9a00fc3e480170d8e251404480fb252a17a42f3801513e900b60a486cd016200b436685b7060a0c4c4bb40b1930e16dc0d74043802e1844006869325b63b2475a92b906720cf407d89351302261c13e821d07da263488a403f8e82184422380430162003434992db1d923ad495c833d007e03ea058c0b102920e840ae4149867e05220aec0170d9a045e0d78945063244644fa40b18162036408b86cd13621e14227814193b647e44f24117867a1b244c08895089e11344c3898923da25fa06ccb571e4e4452058c447002e15dc06c81171d5a2d5c07d8339067a050449a85a10162049c05e8c00822f13b4363851f024e137c2b691db1c9e06a40f583990ce602f446340d9888e184406c898713560cf42278f0113ae10a4093856d09be0fcc26381a7035207ac07d8117048d036606c8ead16ae03ec19c812706d247da06cc01701b2113c226842923f226244ce894107e649cc07d40d993020c1402b4043888e005c30890f3008620a41a2822b23ea24f2021c6110456272434980d8802f0cb411780431afa005c05dc22f0085005e00b858d21320c544c88e6121bd00fe4c0925d130d005e2f5828d0f121f2476e87c71c3e02ec0ae815f0f961d4418a822b024e0d3c86b8967065217c44c8898b01be46ec01f8017035d057e76484230c221b1c006822720ba49d40a98a0513921b2c1ef865882bb02ec2f5828d0f121f1c70f87cb0e860c54117815f02ba059c4c089a9044e49d496d89aa82cf0ce4308827d072e1b240b381af09b605a42be41678c2218d42708eaf0406483406c415f817617ac14687890f8e387c18a891f0d9a1a4c09d815d81120e9a0a3c03f13d102ee11785eb051a1e2405d87c71c3e03ec19f92b90fc2076c39f8611042e098c75686ad0cae10142158635053e0c54192815d028e3ba42cc896b19264a0417c827a82bb1b3411581ae81771f1c70f80fb25721a4c05d41479dd200bc4b54141a132445209cc9132132385c0ac827d06e247ba006c00d027225ba09ec27d01f504e618989848247274c88c80ba81b31b1c36592b901f6417493b815b140a18cc05c8123088102ee021893c80e348bc006c00d07d6274a006c98526060c5449e400180021fcc37287f7001a03ec03889d30bce0362006c0010fee3a44308800d130a0d148fa893d067e099c0ed909b064a25ba006c00d0632274a006c315223224f2000c6c70a62003407d80bb16ae1b344738527139e43cc4d489850c56086c09c89d30002491449e837b002904e605d8b570d8e14c447390f307d502ee1af800d8c220d3c09e8139072e3c5c006827d2132385c0f8865313a626a42c685990716426c2f3844f1dc202ec4e6896f139208341aa9273037e24f209cc6c70a6204e209ecb570d9a149c09dc9cf04fa26a2000c6110d8e14c43fb800101f600344e783970d9a04e647390f3067a2612000c7f70c6a1b1c2988ead11ce149c87989a9130a0c4c4b7831505f21f34000893c801b1acc006827d1c2e24f48f88371122609744b7831b130901c609c89cf0f5a18440a0858d0b1e27347c58cef00e2083488c893d027604f475941418f5a1edc30890e309b608341c59119127a17ac09d8639027b26a422383e50de504e63d68139213223d4106413b8c22113c75941398c0e1acc316813907d21434240822501a104e63b586110d8e14c44e488e704fa385c4d4838b220501c63d686110bd21144759893d043a4a2449e86090f5a438c2c684510bd21dac3b182590c22273c59689cd0d16057c17389c919de1a344d4852707b601c405483fe81b32f7c4dc40cd88a217a4308879f0f8e1f8c29d853f0c7a18e47d283c1027203340ff90428083152402040ad8082153a029c0530652036488c80ac81b3030c4fe40ad80a6030c04fc3251295014e061897c80470a144a5401d803a00cc02980232452291419589c280470074029802300662af454f833f02a2054c115883b1749014e889803280474434019801d00462ed2019c01d221a030c4e1401da232398400e80e7065626fa011c34d1d01007631a801d069605c200ec01d0aca008c017c2bb178d008e523832515c500760a8801d0aca008c2c7802f0ff21bac3fb85e5006635f4029833f12a9014e3d681c7013e03ec49d89c1134e085c12540338b1a14840619285080100be29086b316ae128c19c802f01860abc29488df0a05008e29085e500461f2c3e387511c3e3c5c5ab84a30ca615ac0dd8033018600ba019c6b3055e140a011c61121c618ec98c81610c0e071c1468335146d007613281511d8a00740b5816107ba008c2b280051e5a030c49d896d068641740df81531b660504017c13b1371008e31a8170803b3b14308863502a235f40298e81260e413c116829f00460ce40c1815300a2206426f915f12022adc4dc4017889e1a44293860c801f003c5488a85002e) (ReplayFast.packedGroup 6 0x25ba039c06512e242844be852100e63c9c4bb86bd214202fc4be407380e61cdc4bd40738fe642844be806512e214843f3896c80cb42844be806500e605344bd4073827e0194931816300f1019609f90a112fa01944bd8073027601944bd813f07463d8c00c801302161cf44b68c1f12de25a42a38975030a0de46fb8df3095a35d2039c06512f642844be897900e614244b680f712d101ce0328979016a25b44bd90a112fa19dc039896e80cb04fc1f690a112fa14342858969016a44344bc802d002e17a422887f700ca24ca09fc13f12f605544b48043221a25e20aac13f12f61434850897d029b1cdc4bc8149802e4464499413f827e25bc0a08148827f42844be896b029a02d4764852f029204fc4b6414d92d605244b690a112fa19ec00992e512d105264bc804312d205249458078829325e4021896907d225ac05a807912da08e477b896e828f179c409896c8277189405a896d0cf605044b784cd1c661a4c29289711f821adc1f68e49088e04ec4b48faf12ea17e40a3848082770fb435b862509ae051c4ba85ed027640120a3c037117a06cc11f84d482834434039413f8fe61b943fa877d0cf61f9c74a897112ea1a1c2e8807906ee073c2c9896e82770ce4151813a827b04f44bb407392f608ac039413b867a259a05fc5770b3602fc1af41399346010c4fc4135805a005c3fb80e712761ebc15b8e9c82633df404bc29f000a024e07d8093012d04a680c845311b902564808094822f062454c40e5822e0c82066c0e50199048e1568138808b0e1c02240798d7601e2008c5ef002101062a2804082330ad408c40e9811203a208ec6890d6e130c0904117822e0c8c18f8a72822f289c19b8b6481b3137c25a40d191de1452066c6410a2e101c208403d81da00f406790ca816b000c11581288163068419e906480af04cc18484f08087428406c802d016202a402180570fee1fcc3fc87630f6e3b7437286eb1f4a033405a84910d6e17a441691c713de0ddc068905504e20e2c2c6859909b627d2068c4cb09be4be40a340cda56a277a05ac7f30dca1fdc3d6876b01624284054804307b6184c02b85e907ee18d431c8fa50b1a274c2978d5d085e27d41c580b50b1207bc06840b18152010c02b89c5005a1fdc3d680cd137214bc058864301f503363fb87ad087616343f986e51dc626ec35b881510220fdc24880cd0a4e099426f90fb233609c409a40cd89520f6c30987f71c3e1dac066842f04ca0e2c87d40f7802a3e9206cc0a900ae036402140b180860f6c30980570fee1fcc3b587ad0dca10bc21d8fa50716163405840d98bd227f44e38b3b1f4a036419689f10fd616344a5876325d6181205ac0b51c1103662f481d51f49032e00b893a817f42644bb40b19f66463a054d10b2142229c30086090b8a1aec02183db0c26015c2f483f70c6a02d40588147198232f4054828d0dde00143e492170dce08d468840a99296149c05440b18c0218242e283db0bd2142c04780b1129614b405440b18d5e180430985e9002e27c44e381b90432085c0588992816b11f45a380408153184c4a5802d0fee1dac3d6842f26120e2c2c685851535023e49f801713c1010e02190a1136d010e02b85e90c2200b43fb87ad008604fc4d8404380ae17a43088043136a00b43fb87ad0c72163431e8283252a03ec3b18017127218243428b2d135e391c1bb8609011e4052021d0a1008626da038c163017d015e2268071136e015c77f815480e311340218057889a42844db844d136a005c0ae4043802a3e944d340158fc61b9470f8014807f0d3c12c802d0fee1eb43088633011202e4006803f00864c04141829100ae4bb4038833d01522e2c31e84471e0902a665284ea80e3261c4c88b5f1305015e00686110b96176c1ec83e50ac2015c7d3898680af005c19e80570a560c6418989df260625c202bcd3101523422021c03f0112003400b8611127e24d4295848f00860f647d34043802e02e4319802d0fe63b747ab8937062624cc22082ad069e117c232909b1822079a01fc08904fa0d3c01687f70f6e005c31a83ed0d1a24ac1c591fd007e251449a857f0626076c84d8932807f497434683c507da1adc05c8633043a4c0427c80f7049e42ec0d38050805b005c30880151dba00fc07d802d00ae0ce419e8071017202d4006893500864b6c10e93010e86261c14187cb09ca49742f18eaa816b00fc058cd7d01f501c601f80fb005a005476e805702be0cf419c86c7130205640a040578c221b3475a869302be04ea016c03f01f600b419480570d9a0c646be8967029a06ba02bc02d065200fc07d801706720cf41158089074e24d44b3821d060a02d44c3852d01b100b601f80fb005a0cf41158089016100b601f80fb005a108c09380cb069e04c484c8c01032e435434e811c805b1b3401f80fb005a26d477e89f4805b00fc3088f0101f61a145bd807109da073c0168057130101c636380df0112147a01fc017067e01c401f811706320c4c091814902bb446449c4149867e01c401f811706320c4c0918ead002e1e142938147029247e44b84149860a4c0c49f4123936a25ec3c2830513bd045e08b8071007e0cfc0a48980822f08ac038d2b90d26005c49e8071223225bc19489d2807f0cfc366801704560e8408b4015802a35f400a822b007e1f2407d92b9252a)) (q (ReplayFast.packedGroup 6 0x116061804180ae0102007c33d067e003a020d307008240642a3856d011e01d498390190a8e01840209323260601f42768531010a020c022901d209e08b40c7915f20ce0c34476408f80ea40642658061260e010499193030d1201f473086b30116025c4f682ad13423b44295852d13a226cc25d88b080eb01849818075011e025c00b8d7d1269023e98390190a8e4c8c981808f209e08b48c0817c811f4c1c80c85470082023a03ad3072032151c0209323260614c4181809100ea034a048c061260e40642a380412606398409a8303011f14c403ac56d01090186983804126464c0c0308057012e27ec04780b920ce4072030c06101b20c5c981807d1cc214c406f808514562ccc5ae809100ea1c9206fd30726464c0c740904f045a0d240c18051053e28348c08ab681b34c8c981832b1469032e01589e0811f010c069408b8196270a03ec7d700fa022c5a6831713c101f603e816d0117022c061805713ba3b5c047408b82da4c1c98193231d02413c116911300820d240ad8183025e025c14f808b22be2ada03ece610a6201f419e80df057e4c1c98193230a1601040a880e101ce24fc5178379010a20e42b68483208206a407780d9030e3772070c31500f9037e03e87d7261d01f603e87d70186261a03ec531260e4c0c2858987010a03845a480df00f90386030898680fb003c14f807c81bb06bc137800e81a7269400b8936819f030c00b409b8026015c28c402980520fa4284860b013648da04ac095000901160618085008a056c8278142819b030c82781831d0102a605489b2818f415c8a291e51176046a062c99b0086277205fc5230a3a26aa02bc7370d0a015c00486a280eb1634820406d80ea01b42ef805d01ba038205ec02d138502de01689ec81670cf449a40a7a23224d2001c0a5000502863f487f51f7d02063bc877d1c3e1fa47df40738a8e042a00fc0c3004d0026053800903521894235814b01a6306478280728013029c0a580130012152400f80d31eea306404085190a0e058c17c807a81031a14087406180324434062401f8352029a004c0a703521cdc053814b08ba004c00c80d31eea0314789800900c2145c05085d30c4e188400f850501f648445028013230e11742a68dbf1a7e033412d8dce80c3029c0a58061041e031c2a64061814e052c0698737003203143278479018e0424105844914fd0026053814b1e261cdc00c80c501a63dd405981830a9a05fc0c0808109fe11e45028061107e359c6bd8e0b1a7e37846e78dbf026e0022053c0a7025d02ce22e8206814f11ec23c80bc8103153423c855101fa018497940738c9e191c2ff909080cb48f41c083cb0a99015e88685470216151427384e90996004c00c8073010227144e989a300ca122c08280568103020403985470216151427384e90996004c00c8519138a274c4d1848b0a5e015c4da8107020a1cf43d580fb129227bc053861d067e19fc1bc837f093e1dec3a0408180e6151c0858f1313f901ce00c80c480cb3c4c4fe89c513a625244d186930916015c08380fb0f9e18743a2833f03b61fdc3fa8b911d223cec4fa837f0386029c07889b480af1e7432783b313dd00f67b980e48057277400b893e804f00ac4bd8065004e25ac4b890a112fa25b488692b512f21e6c3fc802c805701944b8802b12f242844be802712d614b40a3402b8056009c4b5806512e242844be8013016a2fcc01e402b804e25a40218979005600f60a0896e8057009c032897112d60f7c850874b12f9009e0328971214225f40398081016a1484013896f0d26123c7c8879f007a259c4b685150a261334303853d066a03ec30e833f25be3e9c2d883e30f0e3bec076802b02ad00f6059896907ca42844be806512e2020405a8521004e25bc24786931f221e7c211880512da133429d853d088e033c05b838b07621bcc07d861d00ae0d0409985b10fee1e1c7488efb025a00f48df828920e502de26686930a422fac0fe87810b764c82059c06512e242844be802712de0f747d3861d0c2e04f2013c127074225dc850897d00ca25c404080b50a423c9c3fb87b7004e067c03987f90dd614f426584c70716136c2c684450a7e111c3fd86ed0a260f9478286a5028203ec17a8979067e0b22013c3a112ee009c1158966804f42844be806512e2020405a85211e4e1fdc74886170112043407d834100ae054c0ca8125014e02dc0599073022a0a0c142802706320a2c499897b12f217fc09586b30c4a135c2b4856114cd020603990a1008202044b7856d010225bc0d480d90102049c4b7408180e601944b890a112fa02044b4850f12da2d7c4bd4081817e259c0328971091e42844be852b1eae04ec4bd8149010225e209dc79b0ff21e5c79d806512e2123c850897d0a561a4c342802d067a25e42cf84b312ed02fe8508073008201944b8897d017e25e4312814d12f617ec287864712da25a42c6822b12de14ac11d813a829b02fc4bc8149045625ba0a4c06512e242844be8e330cf204ee39e8974817f04ec3f986e5017d04ee850802d12f902fe03980bf12f606f497440bfa14201944b8897d0a1e25a44b6802d002e1fcc4998edd257a417a039d0a112fa01cc4bc80bf029225ea05fc1bd00e625e4850897d002a4ba2039c073016a1cdc4bd806512e242844be80130e7a00644b4867d0382) (ReplayFast.packedGroup 6 0x6bc0038039003e0af4008402b8056014c007c0450056008c002800f13aa008c022800f005617dc4c980330002144c88c82f9221a040c4fd80fb01260a7c03f400f891a1acc3f6852125fe0cf4007879b024601f2015c0052232000401986b31efa00ac8868057005e158c17c8f77178a18045e3402fa23201d2015cf131efa446414f80948023123497f87970efa1e643db87630a421b1c33f866d06f200449348233080621cc01c886e80470084018806113410086000803301f1007e88c80e7005e2d62003d11900a1001601580210672001c002801f223200cc04b8259016a081495d90b31a36038c6cf80d51c12350446d82b8800b17ec01a80070056008419c9119000a008c07d86270c9a192400f8339023e0812011c33f004500ae01980b5095200044738e67017d001e0108339000e00ac36d800709520084000803311ce00ec01991191c2a3a2414f83391b520d5c96580b91bb2315c17182a5087900ee01991191c2a3a2405a8a57007a074a015c03322323854744829f00420ce425480010c6218b431991e304ea295c1d48921033226ac4db89b302a62ffa003c021095244640008033000e189c31086250c46478c07d85b507520cfc0428e00800f17ec01586470d0a1a7c0038f228057008419c91190d5216ac0158e81004e010407d82970075010619f809e80570ce488c802b01ad00ee34281188043000401d84a90066239c0108de6807700ec0008041004244640fb814e808300843544031a23200c201ed1190066017a01dc021006602d428e8de6806b443488c81308057446435988d70b4a04a2010c021006602d4292802b091e16c43c3879b007613bc78783d9007a00cc05a848f0d26149488c8097006a13345f5831500b60e2c1268938807b446401d83030bf6045a01dc02b006602d401085250b621e6c24784ef07c60f842de83d91e1e236434986cf0fea3dfc3c3877f09524464359803b126a25fc4c080170c0e263c2318c350c4a00e4108826900960a7201dc153091e00cc05a8001209e007401384cd1df61a0c41884b701da21a415586e0806b4464045403181a62682015c02100024464886802a804344641a2835112960c544c9401f9bce02ac6d4400385620daa000c00101860c148798031000200d401080030076007c0d0803d162e2874293806a807b184418a8a390a4e113c05840318062000601a8021000600ec0008003007600d4886801f00664b8c23e88d30122010c29386850a2201c44bf833d007a0c4c09f403d9bbe23c426580c8806b00f418b8034807b00d40618021221a00f459e816324520cac528403d814a00d6010910d006a1efc4e84035806a44344c7403580424434001803b067a00f4293861b0f4a1fdc3fc876b0dd6274424892e3006a43241c58ed91c6900f6886801f136500d688689a080434434001803b0d8e00cc35985250d26010403381e1010600844a3898f1d920c6c3fa897905f20ab479d89c3099a070c77d8a6f0222048c177803501f50086010808303c244340208685007900860f0806700824434001803b1d921fe437581a11c3a2c3c0108164810700ec033808301863b243fc86eb212e14340f08041221a000c0d083171c3a2c3a041c06700824434001803b010625e484b89c30a1a20d44d04083a21a01040f0808280cf0104886801f00ce43cc5904067800600ec886801f008226cc0108b7e80831a147b980410122023401d80030a4a1a4c78b87f90dd6443400f8033034243cc033853e808300ec001910d003e113c04789030081023e00f803b000614943498f170ff21bac047844f034215042668160811f010c0d08e1c811b1f3401d80030a4a443400f808f07220232047c03b0f9a000c292910d003e023c0464091a21a007c0548994811f2ff40108994811b18440b0804108a202c2001c033000500ee019803b0007000c05a403b8076428400f87cd134a010c88689fa80bf396c0d6403ba14206840618689003e00cc7b9910d08fa05dc01d8031018e023467b8163049100ee06186891ee6033404686092386017c01d80c30d123dcc01980db0c324b5c859812080bf00cc69290af221a030c3448f73214604042fa8c8522ee0d840a287590b5e2ab473b403b8c12094c53382230076017a046c32b062e28aa042c9b713ee0e344ea4075853e1074002406393a201d44ea401f80c6007c35985630932125c074808505f20ab434486b3202e0aec12a8bc705de180413581c8810b0214031801f0d66158c27d849705f214341f686092386023415d811d0226026424d408580c64c1c00f406380c60afc061910d21e6020e189898e80c7399c15f80c321e6018c00b8313014d00be067822f005d01f63fc8eba80c33df405d4057845e41aa028c60100a2466c21940518b3216247fc8eb0808b00cc05a40419386010c0b04033a14200cc0228ec50d0a40b40698057134100ce0228685008201f4276803300a201840298083010a026c4e840858d0a01f4730852b11fa1e6c3fc81f900ae02da041c26d205a01d2030c03300a2010402986c50c12011403e806104da01d600b893c80c31b143048737008a010403e8e61004e27b44e889470a561bc2019c03300a3229c26f84b900a100ce0208e6100fa01144e3805709da00cc3578027130626fc00680bd0552156434086930fa5))) (q (q (ReplayFast.packedGroup 5 0x3e009845d0ba200dc2d28f5b079a1a8400d8fc70595000e00190a11325000e022800d001e260402680331d921fcc37280490006263c7eb86a10b4a262a001c049001e01140068033002a02d4012810b009a010c1948017003a009c49a82ad13062d7c4c386b723fa3e4c73b8003093a00a2024c03306520be401340458066005405a8025021609e2012c015016a06a40038005055a406426f84e7004a028c0848374801f003c80c8004801f003c0068045002a02d47338993006601cc4c18b5f130e47f493181d90302154a007c015016a399c022803309be02b40268329004e0ab426f81a9034e003c084805d00da1a92022c015016a399c4c9846b131e00cc230897f01ee260a00ac045002a399c4c94045930200544c98033008a263c2f3844f130649bc3f58f7d00a9011600a8f13132500560198015008a0074024832d126901164c18045001a149400a80330cf6028479d8beb07163f04724844703be263c27a89870dd2249c4c04045808a00564c180330096263c00a926e80971a440d78693001a00cc794889f1ee203ec19f8f9b130e0c141948026809300cc4c1867b09ea261c022800d0a4a077c24584cd0102263c24f84fd06ee03ec2e8861d1316021c1cd4045809a260c01984f5130e14441568078803b0074197897e804b00940d48e5a804b0514613854b0a8e028c02286191c76431c0e680251d160772022cc270146051473e8c47184e151c86380250a96139c05181451cfa44a4079804b00ca146c022805900922c7c66984c08097146c2108a4900de1304268404992462682022cccb058e14c42a380f48003000453f4041800204e201ec001070500ee0008142807300044ef403580022522019c001132100c600089c4805f00044fa402b800226d2011c0011345008600089f8803f00044fe401d80022c42008c00113dd003e26e83951d360614263400780022a62002c07b000300149838689000200cc0684005818600d40038005223224f40039119000224fc01980b5000e446449d800f000e446411580b3126a16c435e879b0fee4a4c74889390626009c0938089221a0ab417c82ef01f601a44a3400f800e44644a54007800e000400e816e800f107c000803301f2001c00089dd051a001c0078011000a007c0108001062a2cd47338b4d0c224c2c3e38e1f01120e8406e402180020c54584401f800e00040624011800200cc18a8b42801f001c010800f22320d2c000814e801f008400391190002032a003c0010066001c342800f068e144c024400f800e008400291190456018a003c023091a0114007802b0fda148497f87990f361ebc3fc833d1e4e) (ReplayFast.packedGroup 4 0x8ac01d4009868a0b0a001d0a1000600f400480b5002a007c0038003067a003434985250d9e1fdc74887ad001e235c010858d002200ac009800b01f5004e00a803f003d00462278525009e22ac2f2802f04420042006c009001a1a2480c82f9055a0c1412a80d119a50026001803d0012003426f90188013005400480130042428400f802d0fea1df43fb87ad1d221ebc0038003007a182c00980212032235c27384e90b1a00c4245800b01f608740808017002207340e880a3013a094200bc4cb0bca19fc2b381bb01fe1d92005c00b240a076c2f288af0021002600a8009003e399c00b80408013006c00a80230006007401c86b70062002401e8021000e00b43fb87af11ae40442c68018803b005400e8009004100760068003067a00540f480308037000c26f90190079006674e8010802f000c01e800f88ba0b92004c0130006005c00a8023007a1a2400780090d3a0bfc2738c4300ee193a007c00f0026391435186a10a8e310c2d680c11245005e00b846b025e13a40758006802f004c00180170632008a00bc00f00320034001801500560f6c00885590bde005c07d801b1e26007a00dc3db0c3614bc19e929f0fee48b401a81b71a66111c2c6859b015e00ba00bc6b10436187c19d8f130f72011c00f400f8d0e003a00ac3190005)) (q (ReplayFast.packedGroup 1 0x2c92c800308d1001606190190e16114a001c1c50362001c178400180020024001400180023b5c0024007868a001a005c00b0401000623380008017) (ReplayFast.packedGroup 0 0x80c3206e001485085310076049c06182ad0d120be480b86a123b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26485 : (runProg 6 (evenMask 217) (s26485,get4 s26485 0) p26485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h78 h79 h91 h96 h106 h111 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26485 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3982 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),Z5059,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1948 u46 46),Z5994,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2784 117),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4380,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1181,Z5223,Z1181,Z1181⟩,⟨Z2079,Z6442,Z2079,Z2079⟩,(R u57 Z2955 57)⟩,⟨⟨Z459,Z4634,Z459,Z459⟩,⟨(R u124 Z1436 124),Z5417,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2344 u111 111),(R (R Z6805 u64 64) u128 128),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3380⟩,⟨⟨(R u79 Z733 79),(R Z4815 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1760 u106 106),Z5717,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2645,Z7301,Z2645,Z2645⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4028 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),Z5108,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1976,Z6102,Z1976,Z1976⟩,(R u117 Z2833 117)⟩,⟨⟨(R Z276 u78 78),Z4420,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1232 u96 96),(R Z5276 u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2158 u46 46),(R (R Z6532 u64 64) u128 128),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4704,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u30 Z1509 30),Z5538,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2404,(R (R Z6900 u64 64) u128 128),Z2404,Z2404⟩,Z3441⟩,⟨⟨(R u32 Z774 32),(R Z4845 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1808,Z5752,Z1808,Z1808⟩,⟨(R u124 Z2700 124),(R (R Z7478 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4158,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,(R Z5150 u106 106),Z1105,Z1105⟩,⟨(R Z2027 u111 111),(R Z6218 u46 46),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z2895⟩,⟨⟨(R u4 Z339 4),Z4526,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u30 Z1294 30),(R Z5330 u106 106),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2236 u111 111) u123 123),(R (R Z6671 u64 64) u128 128),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u68 Z580 68),(R Z4761 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1568,Z5558,Z1568,Z1568⟩,⟨(R Z2479 u64 64),(R (R (R Z7035 u64 64) u111 111) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3538⟩,⟨⟨Z885,(R (R Z4863 u78 78) u106 106),Z885,Z885⟩,⟨(R u4 Z1838 4),Z5798,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4270,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1151,Z5174,Z1151,Z1151⟩,⟨Z2058,(R Z6338 u111 111),Z2058,Z2058⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z377 68),(R Z4582 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1373 91),(R Z5380 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2275,Z6736,Z2275,Z2275⟩,Z3323⟩,⟨⟨(R u79 Z640 79),(R Z4780 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1623 32),Z5579,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7155 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3674⟩,⟨⟨(R Z941 u27 27),(R Z4882 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1888 53),Z5846,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2752 117),(R (R Z7791 u46 46) u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3988 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),Z5066,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1959,(R Z6014 u46 46),Z1959,Z1959⟩,⟨(R u117 Z2788 117),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4393,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1187 32),Z5227,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2083,Z6470,Z2083,Z2083⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4656,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1473,Z5524,Z1473,Z1473⟩,⟨Z2376,(R Z6853 u111 111),Z2376,Z2376⟩,Z3386⟩,⟨⟨(R u79 Z739 79),(R Z4819 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R Z1764 u106 106),Z5724,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2663 u123 123),(R (R Z7306 u64 64) u128 128),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4042 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),Z5113,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1986,Z6122,Z1986,Z1986⟩,(R u117 Z2843 117)⟩,⟨⟨Z291,Z4482,Z291,Z291⟩,⟨(R u57 Z1242 57),Z5284,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R (R Z6628 u64 64) u128 128),Z2189,Z2189⟩,Z3105⟩,⟨⟨Z546,Z4718,Z546,Z546⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5543 u106 106),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2412,(R (R Z6958 u64 64) u128 128),Z2412,Z2412⟩,Z3470⟩,⟨⟨(R u79 Z793 79),(R Z4850 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1816,(R Z5761 u106 106),Z1816,Z1816⟩,⟨(R u124 Z2707 124),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4174,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1118,Z5157,Z1118,Z1118⟩,⟨Z2031,Z6234,Z2031,Z2031⟩,(R Z2907 u128 128)⟩,⟨⟨(R u4 Z346 4),Z4534,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u30 Z1305 30),Z5334,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z6686 u64 64) u128 128),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3230⟩,⟨⟨(R u68 Z587 68),(R Z4766 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u79 Z1593 79),Z5562,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2495,(R Z7065 u111 111),Z2495,Z2495⟩,Z3619⟩,⟨⟨Z899,(R Z4868 u78 78),Z899,Z899⟩,⟨(R u68 Z1854 68),Z5809,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4282,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1157,Z5179,Z1157,Z1157⟩,⟨Z2062,Z6350,Z2062,Z2062⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z389 1),Z4594,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1384 91),Z5386,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u124 Z2287 124),(R Z6761 u111 111),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3335⟩,⟨⟨(R Z650 u78 78),(R Z4787 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1689 65),Z5586,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2581,Z2581⟩,Z3683⟩,⟨⟨Z950,(R Z4887 u78 78),Z950,Z950⟩,⟨(R u117 Z1905 117),Z5862,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2756 53),(R (R Z7796 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4009 u78 78) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),Z5079,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1966,(R (R Z6028 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u53 Z2808 53),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z248,Z4400,Z248,Z248⟩,⟨Z1211,Z5231,Z1211,Z1211⟩,⟨(R u121 Z2121 121),(R Z6482 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3010 57)⟩,⟨⟨Z493,Z4670,Z493,Z493⟩,⟨Z1499,Z5530,Z1499,Z1499⟩,⟨(R Z2395 u106 106),(R (R Z6873 u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3415⟩,⟨⟨(R u79 Z748 79),(R Z4824 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,Z5731,Z1788,Z1788⟩,⟨Z2672,(R (R Z7392 u46 46) u111 111),Z2672,Z2672⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4122,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1077,Z5131,Z1077,Z1077⟩,⟨Z2001,(R Z6154 u46 46),Z2001,Z2001⟩,(R u117 Z2847 117)⟩,⟨⟨(R u79 Z315 79),Z4498,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1270 121),Z5294,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6646,Z2207,Z2207⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z555 4),(R Z4751 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u30 Z1517 30),(R Z5549 u106 106),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2454,(R Z7006 u111 111),Z2454,Z2454⟩,Z3489⟩,⟨⟨(R u65 Z840 65),(R Z4854 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),(R Z5779 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R Z7536 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4190,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1125,Z5161,Z1125,Z1125⟩,⟨Z2044,Z6294,Z2044,Z2044⟩,(R Z2911 u128 128)⟩,⟨⟨(R u4 Z353 4),Z4550,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1330,Z5339,Z1330,Z1330⟩,⟨(R Z2263 u60 60),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R Z3235 u64 64)⟩,⟨⟨Z595,(R Z4772 u78 78),Z595,Z595⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5568,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z7079 u111 111),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3641⟩,⟨⟨Z908,(R Z4872 u78 78),Z908,Z908⟩,⟨(R u68 Z1862 68),Z5821,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4298,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1163,Z5186,Z1163,Z1163⟩,⟨Z2067,Z6378,Z2067,Z2067⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z418 65),Z4606,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5393,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2318 u46 46),(R Z6776 u111 111),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3351⟩,⟨⟨Z657,(R Z4791 u78 78),Z657,Z657⟩,⟨(R u65 Z1700 65),(R Z5670 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,(R (R Z7201 u64 64) u128 128),Z2608,Z2608⟩,Z3690⟩,⟨⟨(R u91 Z961 91),(R Z4893 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1914 117),Z5954,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),(R (R Z7807 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4014 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1032 53),Z5103,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1972,Z6078,Z1972,Z1972⟩,(R u53 Z2818 53)⟩,⟨⟨Z257,Z4408,Z257,Z257⟩,⟨Z1221,Z5254,Z1221,Z1221⟩,⟨(R u121 Z2128 121),(R (R Z6491 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u124 Z3093 124)⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4690,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5534,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3424⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4840 u78 78),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1799,Z5745,Z1799,Z1799⟩,⟨(R u124 Z2694 124),(R (R Z7433 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4142,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,Z5139,Z1088,Z1088⟩,⟨Z2016,Z6186,Z2016,Z2016⟩,(R Z2880 u64 64)⟩,⟨⟨(R u79 Z327 79),Z4518,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5305,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2215,(R Z6658 u46 46),Z2215,Z2215⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z564 4),(R Z4757 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1553,Z5553,Z1553,Z1553⟩,⟨Z2472,(R (R Z7026 u64 64) u128 128),Z2472,Z2472⟩,Z3501⟩,⟨⟨Z859,(R (R Z4859 u78 78) u106 106),Z859,Z859⟩,⟨(R u4 Z1833 4),Z5792,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2727 53),(R (R Z7545 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4246,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1129,Z5168,Z1129,Z1129⟩,⟨Z2052,Z6322,Z2052,Z2052⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z367 68),(R Z4562 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1339 u94 94),Z5369,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2267 u60 60),(R (R Z6710 u64 64) u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨(R Z621 u15 15),(R Z4776 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u32 Z1614 32),Z5573,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7127 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3649⟩,⟨⟨Z916,(R Z4877 u78 78),Z916,Z916⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨(R u117 Z2748 117),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4310,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1177,Z5194,Z1177,Z1177⟩,⟨Z2073,(R (R Z6400 u64 64) u128 128),Z2073,Z2073⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z430 65),Z4620,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5401,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2326,Z6788,Z2326,Z2326⟩,Z3357⟩,⟨⟨(R u30 Z664 30),(R Z4795 u78 78),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1729,Z5689,Z1729,Z1729⟩,⟨Z2623,(R Z7280 u111 111),Z2623,Z2623⟩,Z3707⟩,⟨⟨(R u4 Z976 4),(R Z4899 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,Z5970,Z1937,Z1937⟩,⟨(R u117 Z2780 117),(R (R Z7817 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z3984 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R Z5063 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1949 u46 46),Z6000,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2785 117),(R Z7834 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4382 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,Z5224,Z1182,Z1182⟩,⟨Z2080,(R (R Z6448 u64 64) u128 128),Z2080,Z2080⟩,(R u57 Z2956 57)⟩,⟨⟨Z461,Z4642,Z461,Z461⟩,⟨Z1447,Z5521,Z1447,Z1447⟩,⟨(R Z2345 u111 111),(R Z6825 u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3382⟩,⟨⟨(R u79 Z734 79),(R (R Z4816 u78 78) u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1761,Z5718,Z1761,Z1761⟩,⟨Z2649,Z7302,Z2649,Z2649⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4032 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1059 117),Z5109,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1977,Z6106,Z1977,Z1977⟩,(R u117 Z2834 117)⟩,⟨⟨(R Z279 u78 78),Z4470,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1233 u96 96),Z5278,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2159 u46 46),Z6578,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩,⟨⟨(R u79 Z532 79),Z4706,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u30 Z1510 30),Z5540,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2406,(R Z6914 u111 111),Z2406,Z2406⟩,Z3445⟩,⟨⟨(R u32 Z777 32),(R Z4847 u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1813,(R Z5754 u106 106),Z1813,Z1813⟩,⟨(R u124 Z2701 124),(R (R Z7482 u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4166,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1108,(R Z5151 u106 106),Z1108,Z1108⟩,⟨(R Z2028 u111 111),(R Z6222 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z2901⟩,⟨⟨(R u4 Z340 4),Z4528,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u30 Z1299 30),Z5331,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z6672 u64 64) u128 128),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u68 Z581 68),(R Z4762 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1590 91),Z5559,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7036 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3540⟩,⟨⟨Z887,(R (R Z4864 u78 78) u106 106),Z887,Z887⟩,⟨(R u68 Z1848 68),Z5800,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4274 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1153,Z5176,Z1153,Z1153⟩,⟨Z2059,Z6342,Z2059,Z2059⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z378 68),(R Z4586 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1375 91),(R Z5381 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u124 Z2276 124),(R Z6744 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3327⟩,⟨⟨(R u79 Z641 79),(R Z4782 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5580,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7160 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3675⟩,⟨⟨(R u91 Z945 91),(R Z4883 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u53 Z1891 53),Z5848,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2753,(R (R (R Z7793 u46 46) u64 64) u128 128),Z2753,Z2753⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3996 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z5067,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1961,(R Z6018 u111 111),Z1961,Z1961⟩,⟨(R u117 Z2789 117),(R (R Z7843 u46 46) u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4395,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1191 32),Z5228,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2086 57),Z6474,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z490 u106 106),Z4658,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1495 u94 94),Z5525,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2377,Z6856,Z2377,Z2377⟩,Z3390⟩,⟨⟨(R u79 Z742 79),(R Z4820 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z5725,Z1765,Z1765⟩,⟨(R Z2665 u123 123),(R (R Z7342 u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4044 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),Z5114,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1992,Z6126,Z1992,Z1992⟩,(R u117 Z2844 117)⟩,⟨⟨(R Z302 u15 15),Z4486,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1244 57),Z5285,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2194,Z6634,Z2194,Z2194⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z548 4),Z4720,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z5544 u106 106),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2413,(R (R Z6970 u64 64) u128 128),Z2413,Z2413⟩,Z3471⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4851 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1817,(R Z5766 u106 106),Z1817,Z1817⟩,⟨(R u124 Z2709 124),(R (R Z7488 u64 64) u128 128),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4182,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1121,Z5158,Z1121,Z1121⟩,⟨Z2032,Z6246,Z2032,Z2032⟩,Z2908⟩,⟨⟨(R u4 Z347 4),Z4538,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,Z5335,Z1316,Z1316⟩,⟨Z2242,(R (R Z6688 u64 64) u128 128),Z2242,Z2242⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z589 68),(R Z4767 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1594,Z5564,Z1594,Z1594⟩,⟨Z2498,Z7070,Z2498,Z2498⟩,Z3620⟩,⟨⟨Z901,(R Z4869 u78 78),Z901,Z901⟩,⟨(R u68 Z1857 68),Z5812,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4290,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1158,Z5181,Z1158,Z1158⟩,⟨Z2064,Z6358,Z2064,Z2064⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z392 1),Z4596,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5388,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2290 u106 106),Z6768,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3337⟩,⟨⟨Z653,(R Z4788 u78 78),Z653,Z653⟩,⟨(R u65 Z1692 65),Z5654,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R Z7170 u111 111),Z2582,Z2582⟩,Z3684⟩,⟨⟨(R u91 Z952 91),(R Z4888 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1909 117),Z5865,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2757 53),Z7797,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4010 u78 78) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),Z5080,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1968,Z6034,Z1968,Z1968⟩,⟨(R u53 Z2809 53),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z249,Z4402,Z249,Z249⟩,⟨Z1212,Z5233,Z1212,Z1212⟩,⟨(R u121 Z2123 121),Z6488,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4674,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5531,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6875 u111 111),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3417⟩,⟨⟨(R u79 Z752 79),(R Z4825 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1789,Z5734,Z1789,Z1789⟩,⟨(R Z2691 u60 60),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4126,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,Z5132,Z1082,Z1082⟩,⟨Z2004,(R (R Z6166 u64 64) u128 128),Z2004,Z2004⟩,(R u117 Z2848 117)⟩,⟨⟨(R u79 Z316 79),Z4506,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 Z1271 121),Z5296,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,(R (R Z6650 u64 64) u128 128),Z2210,Z2210⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z557 4),(R Z4752 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u30 Z1518 30),(R Z5550 u106 106),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2459,(R (R Z7015 u64 64) u128 128),Z2459,Z2459⟩,Z3493⟩,⟨⟨(R u65 Z843 65),(R Z4855 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),(R Z5781 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),(R (R Z7538 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4198,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1126 u94 94),Z5164,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2046,Z6298,Z2046,Z2046⟩,(R u57 Z2914 57)⟩,⟨⟨(R u68 Z361 68),Z4552,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1336 u94 94),(R Z5353 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2264,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2264,Z2264⟩,Z3237⟩,⟨⟨Z599,(R Z4773 u78 78),Z599,Z599⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5570,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z7081 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3642⟩,⟨⟨Z911,(R Z4874 u78 78),Z911,Z911⟩,⟨(R u68 Z1863 68),Z5822,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4299,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1164,Z5188,Z1164,Z1164⟩,⟨Z2070,(R Z6386 u46 46),Z2070,Z2070⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z421 65),Z4608,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5395,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2319 u46 46),Z6781,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3352⟩,⟨⟨(R u30 Z658 30),(R Z4792 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1703 65),Z5673,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,(R (R Z7237 u64 64) u128 128),Z2610,Z2610⟩,Z3691⟩,⟨⟨Z966,(R Z4894 u78 78),Z966,Z966⟩,⟨(R u117 Z1917 117),Z5958,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),(R (R Z7811 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4016 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),(R Z5105 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1973,(R Z6086 u46 46),Z1973,Z1973⟩,(R u53 Z2820 53)⟩,⟨⟨Z264,Z4414,Z264,Z264⟩,⟨Z1224,Z5264,Z1224,Z1224⟩,⟨(R Z2131 u106 106),(R (R Z6492 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u124 Z3094 124)⟩,⟨⟨Z523,Z4692,Z523,Z523⟩,⟨(R u30 Z1505 30),Z5535,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R (R Z6882 u64 64) u111 111) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3425⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4841 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1802,Z5746,Z1802,Z1802⟩,⟨(R u124 Z2697 124),(R (R Z7443 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4146,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u30 Z1090 30),Z5142,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2024 u111 111),Z6206,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R Z2881 u64 64)⟩,⟨⟨Z330,Z4520,Z330,Z330⟩,⟨(R u121 Z1279 121),Z5308,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z6666,Z2217,Z2217⟩,Z3158⟩,⟨⟨(R u4 Z566 4),(R (R Z4758 u78 78) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1555 32),Z5554,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7028 u111 111),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3503⟩,⟨⟨Z864,(R (R Z4860 u78 78) u106 106),Z864,Z864⟩,⟨(R u4 Z1834 4),Z5794,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4258,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,Z5170,Z1135,Z1135⟩,⟨Z2055,Z6326,Z2055,Z2055⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z371 68),(R Z4566 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1368 91),(R Z5374 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2268 u60 60),(R (R Z6712 u64 64) u128 128),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u79 Z637 79),(R Z4777 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5575,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7144 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3651⟩,⟨⟨Z917,(R Z4878 u78 78),Z917,Z917⟩,⟨(R u53 Z1874 53),Z5839,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),(R Z7773 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4311,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1178,Z5200,Z1178,Z1178⟩,⟨Z2076,Z6422,Z2076,Z2076⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z431 65),Z4622,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5402,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2328,(R Z6789 u46 46),Z2328,Z2328⟩,Z3359⟩,⟨⟨(R u30 Z666 30),(R Z4797 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1734,Z5692,Z1734,Z1734⟩,⟨Z2634,(R (R Z7287 u46 46) u111 111),Z2634,Z2634⟩,Z3708⟩,⟨⟨(R u4 Z980 4),(R Z4900 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1945 u46 46),Z5974,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2781 117),(R (R Z7822 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3985 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),Z5064,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1950 u46 46),Z6002,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2786 117),(R (R Z7836 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4386,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1184 32),(R Z5225 u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2081,Z6462,Z2081,Z2081⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z462,Z4646,Z462,Z462⟩,⟨(R u30 Z1450 30),(R Z5522 u106 106),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2346,(R (R Z6828 u64 64) u128 128),Z2346,Z2346⟩,Z3384⟩,⟨⟨(R u79 Z736 79),(R Z4817 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1762 u106 106),Z5721,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2660 u123 123),(R Z7303 u46 46),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4034 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),Z5110,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1982,Z6110,Z1982,Z1982⟩,(R u117 Z2835 117)⟩,⟨⟨(R Z280 u78 78),(R Z4474 u106 106),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1234 u96 96),Z5281,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2161 u46 46),(R (R Z6600 u64 64) u128 128),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨(R u91 Z535 91),Z4714,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5541,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2407,(R (R Z6916 u64 64) u128 128),Z2407,Z2407⟩,Z3446⟩,⟨⟨(R Z780 u15 15),(R Z4848 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1814,(R Z5757 u106 106),Z1814,Z1814⟩,⟨(R u124 Z2703 124),(R (R Z7483 u46 46) u111 111),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4168,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R Z5153 u106 106),Z1114,Z1114⟩,⟨(R Z2029 u111 111),(R (R Z6230 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z2904⟩,⟨⟨(R u4 Z341 4),Z4530,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u30 Z1300 30),Z5332,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2239 u123 123),(R Z6674 u46 46),(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u68 Z583 68),(R Z4763 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5560,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2491,Z7062,Z2491,Z2491⟩,Z3596⟩,⟨⟨Z895,(R (R Z4866 u78 78) u106 106),Z895,Z895⟩,⟨(R u68 Z1851 68),Z5801,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4275 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1154,Z5177,Z1154,Z1154⟩,⟨Z2060,(R (R Z6346 u64 64) u128 128),Z2060,Z2060⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z379 68),Z4590,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1378 91),Z5382,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u124 Z2278 124),(R Z6745 u111 111),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3331⟩,⟨⟨Z644,(R Z4783 u78 78),Z644,Z644⟩,⟨Z1659,Z5582,Z1659,Z1659⟩,⟨Z2560,(R (R Z7162 u64 64) u128 128),Z2560,Z2560⟩,Z3677⟩,⟨⟨Z947,(R Z4884 u78 78),Z947,Z947⟩,⟨(R u117 Z1900 117),Z5849,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2754 53),(R Z7794 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4004 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),Z5072,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1963,Z6022,Z1963,Z1963⟩,⟨Z2806,(R (R (R Z7847 u64 64) u111 111) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z225,Z4396,Z225,Z225⟩,⟨(R u32 Z1197 32),Z5229,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2089 57),(R Z6477 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4660,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1496 u94 94),Z5527,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2382,(R Z6859 u46 46),Z2382,Z2382⟩,Z3412⟩,⟨⟨(R u79 Z743 79),(R Z4821 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1782,Z5728,Z1782,Z1782⟩,⟨Z2666,(R (R Z7352 u64 64) u128 128),Z2666,Z2666⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4046 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),Z5129,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,Z6140,Z1995,Z1995⟩,(R u117 Z2845 117)⟩,⟨⟨(R Z303 u15 15),Z4490,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5288,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2196,(R Z6638 u46 46),Z2196,Z2196⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z551 4),Z4730,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5546 u106 106),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2415,(R (R Z6981 u64 64) u128 128),Z2415,Z2415⟩,Z3472⟩,⟨⟨(R u1 Z814 1),(R Z4852 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z5770 u106 106),Z1818,Z1818⟩,⟨(R u124 Z2710 124),(R Z7508 u46 46),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4184,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1123 u94 94),Z5159,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2033,(R Z6278 u46 46),Z2033,Z2033⟩,(R Z2909 u128 128)⟩,⟨⟨(R u4 Z351 4),Z4540,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1328,Z5336,Z1328,Z1328⟩,⟨Z2243,(R (R Z6690 u46 46) u111 111),Z2243,Z2243⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z590 68),(R Z4768 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u79 Z1595 79),Z5565,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2501 u111 111) u128 128),Z7076,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3633⟩,⟨⟨Z903,(R Z4870 u78 78),Z903,Z903⟩,⟨(R u68 Z1859 68),Z5816,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4291,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1160,Z5182,Z1160,Z1160⟩,⟨Z2065,Z6370,Z2065,Z2065⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z398 1),Z4598,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5389,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2295,Z6774,Z2295,Z2295⟩,Z3339⟩,⟨⟨Z654,(R (R Z4789 u78 78) u106 106),Z654,Z654⟩,⟨(R u65 Z1694 65),Z5662,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2585,Z2585⟩,Z3686⟩,⟨⟨(R u91 Z954 91),(R Z4890 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1911 117),Z5868,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2758 53),Z7801,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4011 u78 78) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z5081,Z1023,Z1023⟩,⟨Z1970,Z6042,Z1970,Z1970⟩,(R u53 Z2810 53)⟩,⟨⟨Z250,Z4404,Z250,Z250⟩,⟨Z1215,Z5234,Z1215,Z1215⟩,⟨(R u121 Z2125 121),(R (R Z6489 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z515 u15 15),Z4686,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5532 u106 106),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z6878 u46 46) u111 111),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3420⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4838 u78 78),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1796,Z5736,Z1796,Z1796⟩,⟨(R Z2692 u60 60),(R (R Z7397 u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4134,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u30 Z1084 30),Z5137,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2009,(R (R Z6168 u64 64) u128 128),Z2009,Z2009⟩,Z2859⟩,⟨⟨(R u79 Z321 79),Z4510,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5297,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2212,(R (R Z6652 u64 64) u128 128),Z2212,Z2212⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z560 4),(R Z4754 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u30 Z1519 30),Z5551,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2461,(R Z7019 u111 111),Z2461,Z2461⟩,Z3496⟩,⟨⟨(R u65 Z845 65),(R Z4857 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),(R Z5785 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),Z7539,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4220,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1127 u94 94),Z5165,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2047,Z6302,Z2047,Z2047⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z365 68),(R Z4554 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1337 u94 94),Z5355,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2265 u60 60),(R (R (R Z6706 u64 64) u111 111) u128 128),(R Z2265 u60 60),(R Z2265 u60 60)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨Z609,(R (R Z4774 u78 78) u106 106),Z609,Z609⟩,⟨(R u32 Z1611 32),Z5571,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2505 u111 111) u128 128),Z7109,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3644⟩,⟨⟨Z913,(R Z4875 u78 78),Z913,Z913⟩,⟨(R u68 Z1864 68),Z5828,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4306,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,Z5189,Z1165,Z1165⟩,⟨Z2071,Z6394,Z2071,Z2071⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u65 Z422 65),Z4614,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,Z5396,Z1394,Z1394⟩,⟨(R Z2320 u46 46),Z6782,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3353⟩,⟨⟨(R u30 Z660 30),(R Z4793 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1706,Z5675,Z1706,Z1706⟩,⟨Z2611,(R (R Z7271 u64 64) u128 128),Z2611,Z2611⟩,Z3692⟩,⟨⟨Z970,(R Z4896 u78 78),Z970,Z970⟩,⟨Z1919,Z5962,Z1919,Z1919⟩,⟨(R u53 Z2762 53),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4020 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1053 117),Z5106,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1974,(R (R Z6098 u64 64) u128 128),Z1974,Z1974⟩,(R u53 Z2821 53)⟩,⟨⟨Z270,Z4416,Z270,Z270⟩,⟨(R Z1229 u96 96),Z5266,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2151,(R Z6518 u46 46),Z2151,Z2151⟩,(R u124 Z3098 124)⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4694,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u30 Z1507 30),Z5536,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2402,(R (R Z6883 u64 64) u128 128),Z2402,Z2402⟩,Z3427⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4842 u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1803,Z5748,Z1803,Z1803⟩,⟨Z2698,(R (R Z7460 u64 64) u128 128),Z2698,Z2698⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4150 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u30 Z1093 30),Z5146,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2025 u111 111),Z6210,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R Z2883 u64 64)⟩,⟨⟨Z334,Z4522,Z334,Z334⟩,⟨(R u121 Z1280 121),Z5309,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,(R (R Z6669 u64 64) u128 128),Z2219,Z2219⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u68 Z574 68),(R Z4759 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1557 32),Z5555,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7030 u64 64) u128 128),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3505⟩,⟨⟨Z879,(R (R Z4861 u78 78) u106 106),Z879,Z879⟩,⟨(R u4 Z1836 4),Z5795,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4260,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1137,Z5171,Z1137,Z1137⟩,⟨Z2056,Z6330,Z2056,Z2056⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z372 68),(R Z4570 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1370 91),(R Z5376 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2273,(R Z6728 u111 111),Z2273,Z2273⟩,Z3318⟩,⟨⟨(R u79 Z638 79),(R Z4778 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5576,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7148 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3671⟩,⟨⟨(R Z938 u27 27),(R Z4879 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1879 53),Z5842,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),(R (R Z7775 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4374,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1179,Z5201,Z1179,Z1179⟩,⟨Z2077,Z6426,Z2077,Z2077⟩,(R u57 Z2953 57)⟩,⟨⟨Z436,Z4626,Z436,Z436⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5406,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2330,(R Z6790 u111 111),Z2330,Z2330⟩,Z3373⟩,⟨⟨(R u30 Z669 30),(R Z4798 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1739,Z5704,Z1739,Z1739⟩,⟨Z2635,Z7295,Z2635,Z2635⟩,Z3710⟩,⟨⟨(R u4 Z986 4),(R Z4903 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1946 u46 46),Z5978,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2782 117),(R Z7824 u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z3978 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3986 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),Z5065,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1954,Z6006,Z1954,Z1954⟩,⟨(R u117 Z2787 117),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4388,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1186,Z5226,Z1186,Z1186⟩,⟨Z2082,Z6466,Z2082,Z2082⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z464,Z4648,Z464,Z464⟩,⟨(R u30 Z1453 30),Z5523,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R Z2347 u111 111),(R (R Z6838 u64 64) u128 128),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3385⟩,⟨⟨(R u79 Z737 79),(R Z4818 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1763 u106 106),Z5723,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2661 u123 123),(R Z7304 u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4036 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),Z5111,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,Z6114,Z1984,Z1984⟩,(R u117 Z2836 117)⟩,⟨⟨Z281,Z4478,Z281,Z281⟩,⟨Z1235,Z5283,Z1235,Z1235⟩,⟨(R Z2162 u46 46),(R (R Z6626 u64 64) u128 128),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4716,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z5542 u106 106),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2409,(R (R Z6945 u64 64) u128 128),Z2409,Z2409⟩,Z3469⟩,⟨⟨(R u79 Z791 79),(R (R Z4849 u78 78) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1815,(R Z5759 u106 106),Z1815,Z1815⟩,⟨(R u124 Z2706 124),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4170,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,(R Z5156 u106 106),Z1115,Z1115⟩,⟨Z2030,(R (R Z6232 u64 64) u128 128),Z2030,Z2030⟩,(R Z2906 u128 128)⟩,⟨⟨(R u4 Z345 4),Z4532,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1302,Z5333,Z1302,Z1302⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6678 u111 111),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3211⟩,⟨⟨(R u68 Z586 68),(R Z4764 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1592 91),Z5561,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2493,(R Z7064 u46 46),Z2493,Z2493⟩,Z3613⟩,⟨⟨Z897,(R (R Z4867 u78 78) u106 106),Z897,Z897⟩,⟨(R u68 Z1853 68),Z5802,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4278,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1156,Z5178,Z1156,Z1156⟩,⟨Z2061,(R (R Z6348 u64 64) u128 128),Z2061,Z2061⟩,(R u121 Z2934 121)⟩,⟨⟨Z387,Z4592,Z387,Z387⟩,⟨(R u91 Z1381 91),Z5383,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u124 Z2285 124),(R (R Z6747 u64 64) u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3333⟩,⟨⟨Z645,(R Z4785 u78 78),Z645,Z645⟩,⟨(R u1 Z1663 1),Z5583,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R (R Z7167 u46 46) u111 111),Z2576,Z2576⟩,Z3682⟩,⟨⟨(R u91 Z948 91),(R Z4885 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1903 117),Z5852,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2755 53),(R (R (R Z7795 u64 64) u111 111) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4008 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),Z5074,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1965,(R (R Z6026 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u53 Z2807 53),(R (R (R (R Z7850 u46 46) u64 64) u111 111) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z228,Z4398,Z228,Z228⟩,⟨Z1209,Z5230,Z1209,Z1209⟩,⟨(R u57 Z2095 57),(R Z6478 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4666,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1498 u94 94),Z5528,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2388,(R Z6866 u111 111),Z2388,Z2388⟩,Z3413⟩,⟨⟨(R u79 Z745 79),(R Z4822 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1787,Z5730,Z1787,Z1787⟩,⟨Z2667,(R (R Z7387 u64 64) u128 128),Z2667,Z2667⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4048 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,Z5130,Z1076,Z1076⟩,⟨Z1998,Z6146,Z1998,Z1998⟩,(R u117 Z2846 117)⟩,⟨⟨(R Z306 u15 15),Z4494,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1268 121),Z5290,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,(R Z6642 u111 111),Z2198,Z2198⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z554 4),Z4732,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5547 u106 106),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨Z2418,(R (R Z6991 u64 64) u128 128),Z2418,Z2418⟩,Z3488⟩,⟨⟨(R u1 Z817 1),(R Z4853 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1822 4),(R Z5778 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2715,(R (R Z7511 u64 64) u128 128),Z2715,Z2715⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4186,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1124 u94 94),Z5160,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2038,(R (R Z6290 u64 64) u128 128),Z2038,Z2038⟩,(R Z2910 u128 128)⟩,⟨⟨(R u4 Z352 4),Z4546,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1329,Z5338,Z1329,Z1329⟩,⟨Z2255,(R Z6694 u46 46),Z2255,Z2255⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z592 68),(R Z4770 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5567,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R Z2502 u111 111),(R Z7078 u46 46),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3635⟩,⟨⟨Z905,(R Z4871 u78 78),Z905,Z905⟩,⟨(R u68 Z1860 68),Z5819,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),(R (R Z7682 u46 46) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4295,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1161,Z5183,Z1161,Z1161⟩,⟨Z2066,Z6372,Z2066,Z2066⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z415 65),Z4602,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5390,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2316 u46 46),(R Z6775 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3341⟩,⟨⟨(R u30 Z655 30),(R Z4790 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1698 65),(R Z5668 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,(R (R Z7172 u64 64) u128 128),Z2607,Z2607⟩,Z3689⟩,⟨⟨(R u91 Z958 91),(R Z4892 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1913 117),Z5871,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),Z7806,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4012 u78 78) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1027 53),Z5084,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1971,Z6054,Z1971,Z1971⟩,(R u53 Z2817 53)⟩,⟨⟨Z251,Z4406,Z251,Z251⟩,⟨Z1218,(R Z5248 u106 106),Z1218,Z1218⟩,⟨(R u121 Z2126 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u124 Z3092 124)⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4688,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5533,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R Z2398 u78 78),(R Z6879 u46 46),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3422⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z4839 u78 78) u106 106),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1797,Z5737,Z1797,Z1797⟩,⟨Z2693,(R (R Z7422 u64 64) u128 128),Z2693,Z2693⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4136,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u30 Z1087 30),(R Z5138 u106 106),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2010,Z6174,Z2010,Z2010⟩,Z2878⟩,⟨⟨(R u79 Z322 79),(R Z4514 u106 106),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5303,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2213,Z6654,Z2213,Z2213⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z561 4),(R Z4756 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u30 Z1520 30),Z5552,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2463,(R (R Z7021 u64 64) u128 128),Z2463,Z2463⟩,Z3500⟩,⟨⟨(R u65 Z854 65),(R Z4858 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1831 4),Z5789,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),(R Z7542 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4238,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1128 u94 94),Z5166,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2050,Z6318,Z2050,Z2050⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z366 68),(R Z4558 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1338,Z5365,Z1338,Z1338⟩,⟨(R Z2266 u60 60),(R (R (R Z6708 u64 64) u111 111) u128 128),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z620 u15 15),(R Z4775 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 Z1612 32),Z5572,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2506 u128 128),(R (R Z7117 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3647⟩,⟨⟨Z914,(R Z4876 u78 78),Z914,Z914⟩,⟨Z1865,Z5833,Z1865,Z1865⟩,⟨(R u117 Z2747 117),(R (R Z7704 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4308,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1176,Z5192,Z1176,Z1176⟩,⟨Z2072,(R (R Z6398 u64 64) u128 128),Z2072,Z2072⟩,Z2946⟩,⟨⟨(R u65 Z424 65),Z4618,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1422 91),Z5399,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2321,Z6787,Z2321,Z2321⟩,Z3355⟩,⟨⟨Z663,(R Z4794 u78 78),Z663,Z663⟩,⟨Z1712,Z5676,Z1712,Z1712⟩,⟨Z2613,(R Z7275 u111 111),Z2613,Z2613⟩,Z3696⟩,⟨⟨(R u4 Z973 4),(R Z4897 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨(R u53 Z2763 53),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4024 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),Z5107,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1975,(R (R Z6100 u64 64) u128 128),Z1975,Z1975⟩,(R u53 Z2822 53)⟩,⟨⟨(R Z275 u78 78),Z4418,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1230 u96 96),(R Z5273 u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2157 u46 46),(R (R Z6530 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩,⟨⟨(R u79 Z526 79),Z4702,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u30 Z1508 30),Z5537,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2403,(R Z6898 u111 111),Z2403,Z2403⟩,Z3430⟩,⟨⟨Z758,(R Z4843 u78 78),Z758,Z758⟩,⟨Z1805,Z5749,Z1805,Z1805⟩,⟨Z2699,(R (R Z7467 u64 64) u128 128),Z2699,Z2699⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4154,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,(R Z5149 u106 106),Z1103,Z1103⟩,⟨Z2026,Z6214,Z2026,Z2026⟩,Z2892⟩,⟨⟨(R u4 Z335 4),Z4524,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,Z5329,Z1288,Z1288⟩,⟨Z2224,(R (R Z6670 u64 64) u128 128),Z2224,Z2224⟩,(R Z3205 u128 128)⟩,⟨⟨(R u68 Z577 68),(R Z4760 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1562 32),Z5557,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7031 u46 46) u111 111),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3536⟩,⟨⟨Z882,(R (R Z4862 u78 78) u106 106),Z882,Z882⟩,⟨(R u4 Z1837 4),Z5797,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),(R (R Z7627 u46 46) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4266,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,Z5172,Z1146,Z1146⟩,⟨Z2057,(R Z6334 u46 46),Z2057,Z2057⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z373 68),(R Z4574 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1372 91),(R Z5378 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u124 Z2274 124),Z6732,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3319⟩,⟨⟨(R u79 Z639 79),(R Z4779 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5577,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7152,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3672⟩,⟨⟨Z940,(R Z4881 u78 78),Z940,Z940⟩,⟨(R u53 Z1885 53),Z5843,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),(R Z7784 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4378,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1180,Z5204,Z1180,Z1180⟩,⟨Z2078,(R Z6434 u46 46),Z2078,Z2078⟩,(R u57 Z2954 57)⟩,⟨⟨Z440,Z4630,Z440,Z440⟩,⟨(R u124 Z1435 124),Z5407,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2342 u111 111),(R (R Z6792 u64 64) u128 128),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3375⟩,⟨⟨(R u79 Z732 79),(R Z4814 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1750,(R Z5713 u106 106),Z1750,Z1750⟩,⟨Z2639,Z7296,Z2639,Z2639⟩,Z3713⟩,⟨⟨(R u4 Z989 4),Z5057,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1947,Z5982,Z1947,Z1947⟩,⟨(R u117 Z2783 117),(R Z7828 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R Z3980 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26485 ok26485)
