import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s30948 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 3959791659) (lf 8412553066105004310580) (lf 3959791659) (lf 3959791659)) (node (lf 6107521035) (lf 1022425978070679588) (lf 6107521035) (lf 6107521035)) (node (lf 62129856913489) (lf 936849882931986464) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2885804043) (lf 1026916381478387758) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 1144031965579558970) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 1022425979815510078) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798647) (lf 882796790993616934) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243022085866012676) (lf 126458199597158) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 93696104730989123407855638) (lf 16107880560) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778321) (lf 1153035863212032012) (lf 778321) (lf 778321)) (node (lf 3260685) (lf 8117504248913009967172) (lf 3260685) (lf 3260685))) (node (node (lf 19327623184) (lf 102266124582956) (lf 19327623184) (lf 19327623184)) (node (lf 1564855) (lf 1022413882368851988) (lf 1564855) (lf 1564855)) (node (lf 909421) (lf 1153030366190682132) (lf 909421) (lf 909421)) (lf 3391803))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 119858847760436) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 1022431475763118118) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789224625) (lf 936857579513495584) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11610988683) (lf 1026919680147488820) (lf 11610988683) (lf 11610988683)) (node (lf 16174686381) (lf 13690847308) (lf 16174686381) (lf 16174686381)) (node (lf 1108003719927611542) (lf 1022438075651555408) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050675347548) (lf 999895880608219184) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416393365) (lf 1080989263820882020) (lf 12416393365) (lf 12416393365)) (node (lf 9076653868811560468630) (lf 139653278580836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 140747018076174) (lf 1876069) (lf 1876069)) (lf 3277079)) (node (node (lf 99517145063587) (lf 9371972904725949218860) (lf 99517145063587) (lf 99517145063587)) (node (lf 17248493745) (lf 1022408384944848918) (lf 17248493745) (lf 17248493745)) (node (lf 1941675) (lf 8117315072439892623382) (lf 1941675) (lf 1941675)) (lf 3260743))) (node (node (node (lf 1105927) (lf 783720902088310828) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907596) (lf 8412634131997808754742) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232238784583) (lf 140749300326448) (lf 52232238784583) (lf 52232238784583)) (node (lf 811059) (lf 7674638258362913259556) (lf 811059) (lf 811059))) (node (node (lf 1140973581) (lf 1026920779524898870) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 131955086458956) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 1152999579327774732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457101795695841518534718) (lf 7674701319752812838968) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14698373275) (lf 1135039056419192944) (lf 14698373275) (lf 14698373275)) (node (lf 33539064422427) (lf 124803965255692) (lf 33539064422427) (lf 33539064422427)) (node (lf 57731273252903) (lf 1153030365788028942) (lf 57731273252903) (lf 57731273252903)) (lf 3162407)) (node (node (lf 88859811120682653817520134) (lf 8043618181331607306286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6778626117) (lf 124804905009178) (lf 6778626117) (lf 6778626117)) (node (lf 7315693613) (lf 936833390257373210) (lf 7315693613) (lf 7315693613)) (lf 3342673))) (node (node (node (lf 1187973) (lf 1144008872278605868) (lf 1187973) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 9298239977124063477814) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178579145) (lf 107758783856700) (lf 132505178579145) (lf 132505178579145)) (node (lf 1728691) (lf 8117423166527531106340) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 1026932871938015239) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 1135033558256894030) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832853197) (lf 7674593209172499939340) (lf 14832853197) (lf 14832853197)) (node (lf 3293443) (lf 1044949469739221052) (lf 3293443) (lf 3293443))) (node (node (lf 10403111055) (lf 95669054717996) (lf 10403111055) (lf 10403111055)) (node (lf 1423205656064114740) (lf 124804099473422) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 57731273498665) (lf 8117306064141126238228) (lf 57731273498665) (lf 57731273498665)) (lf 3244337)) (node (node (lf 3825606697) (lf 9298194936729743179822) (lf 3825606697) (lf 3825606697)) (node (lf 127008023060679) (lf 124807857881120) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523751535) (lf 90163980304416) (lf 8523751535) (lf 8523751535)) (lf 3391845)))) (node (node (node (node (lf 286727) (lf 3457393) (lf 286727) (lf 286727)) (node (lf 12550774955) (lf 8043699249423435006004) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 1022438072698765348) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510992432) (lf 104457765879840) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476770955) (lf 11678048302) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672337) (lf 125356808634426) (lf 62125695672337) (lf 62125695672337)) (node (lf 761877) (lf 1044959920871243838) (lf 761877) (lf 761877)) (node (lf 16577781975) (lf 1153025969352065062) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1753223) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 8486529214475047567450) (lf 105015777091751) (lf 105015777091751)) (node (lf 761889) (lf 6124985643284297842702) (lf 761889) (lf 761889)) (node (lf 3211535) (lf 1153042464039993412) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 9298077842039919706156) (lf 11476967587) (lf 11476967587)) (node (lf 2089151) (lf 1022421578950361108) (lf 2089151) (lf 2089151)) (node (lf 909411) (lf 8191345242015231868948) (lf 909411) (lf 909411)) (lf 3244349))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 126455917625396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 140752723427366) (lf 130306155323589) (lf 130306155323589)) (node (lf 8892402629997261095088) (lf 1044949469739221024) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13758505101) (lf 12080685108) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 8412697194487219961932) (lf 1466419) (lf 1466419)) (node (lf 52233044189211) (lf 140751447810128) (lf 52233044189211) (lf 52233044189211)) (node (lf 114852565098911132447113276) (lf 1153029268558086192) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1270046982567772170) (lf 1144039658604183652) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 171527639580724) (lf 138553901154406) (lf 171527639580724) (lf 171527639580724)) (node (lf 107598678076773038304280612) (lf 7674593210272011567118) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195163)) (node (node (lf 99517413531813) (lf 9298239971626505338924) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750240546992) (lf 124804636573718) (lf 140750240546992) (lf 140750240546992)) (node (lf 1958059) (lf 8117396137233185439766) (lf 1958059) (lf 1958059)) (lf 3440973))) (node (node (node (lf 581639) (lf 819749699107340332) (lf 581639) (lf 581639)) (node (lf 26941189349415) (lf 1144014369366589494) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104501263) (lf 101161714024504) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056437) (lf 828752495416639524) (lf 2056437) (lf 2056437))) (node (node (lf 2214731789) (lf 1144014369970962486) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 9372081008709192351820) (lf 33538930286613) (lf 33538930286613)) (node (lf 1810525) (lf 1153006176397639692) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106302) (lf 8191291218610912624696) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14698111115) (lf 16912449543) (lf 14698111115) (lf 14698111115)) (node (lf 94905178115550791936065562) (lf 1022418279878557708) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 131407277777063) (lf 1153042460416114702) (lf 131407277777063) (lf 131407277777063)) (lf 3309863)) (node (node (lf 8486285992611741450374) (lf 112161863598126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 1044959918455324698) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175177957) (lf 7674638252865355120666) (lf 16175177957) (lf 16175177957)) (lf 3359067))) (node (node (node (lf 1253521) (lf 819750793317302279) (lf 1253521) (lf 1253521)) (node (lf 105015240155303) (lf 8043699252721969889338) (lf 105015240155303) (lf 105015240155303)) (node (lf 1080978823225868432) (lf 114355853721660) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1024117) (lf 1153029267752779812) (lf 1024117) (lf 1024117))) (node (node (lf 5570207763) (lf 1135019265209892940) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296319140) (lf 16912449614) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1826911) (lf 8191147079233580695564) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 140752387293244) (lf 3514795) (lf 3514795))) (node (node (lf 14966546575) (lf 810742496161595436) (lf 14966546575) (lf 14966546575)) (node (lf 34638576148527) (lf 78071969841166) (lf 34638576148527) (lf 34638576148527)) (node (lf 1621357445551800360) (lf 7674638249566820237332) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3424565)) (node (node (lf 11879653543) (lf 138550143057966) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 138003473989664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927759) (lf 855775192826560544) (lf 7449927759) (lf 7449927759)) (lf 3408231)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 11745452171) (lf 981883680853704756) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140421) (lf 1022413883576811558) (lf 51132727140421) (lf 51132727140421)) (node (lf 141303419363505) (lf 17180360736) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13624270987) (lf 1144009971924451374) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 131953878499386) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609976631447) (lf 1022438074846249028) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040507) (lf 1153035864956862502) (lf 1040507) (lf 1040507))) (node (node (lf 12282175639) (lf 14630821978) (lf 12282175639) (lf 12282175639)) (node (lf 100617327796375) (lf 131956025983066) (lf 100617327796375) (lf 100617327796375)) (node (lf 827491) (lf 6124994650483552600078) (lf 827491) (lf 827491)) (node (lf 3178773) (lf 8560280156475442823248) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 1144008871808450604) (lf 1351717) (lf 1351717)) (node (lf 140200551866543) (lf 1022431474555158548) (lf 140200551866543) (lf 140200551866543)) (node (lf 811083) (lf 747680004065984534) (lf 811083) (lf 811083)) (lf 3309887))) (node (node (node (lf 106501) (lf 3359103) (lf 106501) (lf 106501)) (node (lf 97318390292645) (lf 138550545711156) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 124806381404208) (lf 121509793800333) (lf 121509793800333)) (node (lf 974965) (lf 140752253059104) (lf 974965) (lf 974965))) (node (node (lf 43433863553039) (lf 1144013270459334708) (lf 43433863553039) (lf 43433863553039)) (node (lf 12282405043) (lf 9371927886321861476428) (lf 12282405043) (lf 12282405043)) (node (lf 104576584825608357357895706) (lf 140752723869788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975708) (lf 1153035865627951152) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269907) (lf 15436144742) (lf 1269907) (lf 1269907)) (node (lf 12416639157) (lf 139654083887216) (lf 12416639157) (lf 12416639157)) (node (lf 128108474179749) (lf 1153022669206519822) (lf 128108474179749) (lf 128108474179749)) (lf 3211553)) (node (node (lf 8412490009117514285188) (lf 9372080991117006307372) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624713411) (lf 1022438071759241238) (lf 13624713411) (lf 13624713411)) (node (lf 9224444023323630321834) (lf 8117423158830949711894) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408207))) (node (node (node (lf 1630343) (lf 1026915281966759980) (lf 1630343) (lf 1630343)) (node (lf 26941189316623) (lf 14362787894) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 936849884207251512) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 8560118002699601379364) (lf 2056439) (lf 2056439))) (node (node (lf 5436088337) (lf 1026922978548154426) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 138552827412558) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869901) (lf 855760899175350284) (lf 6241869901) (lf 6241869901)) (node (lf 141304359002353) (lf 882809985133166652) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14832328853) (lf 17046683655) (lf 14832328853) (lf 14832328853)) (node (lf 1126004372998013082) (lf 1022424876948422668) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 135805189808295) (lf 828743699054985236) (lf 135805189808295) (lf 135805189808295)) (lf 3457325)) (node (node (lf 1384489) (lf 1135002771931119662) (lf 1384489) (lf 1384489)) (node (lf 1026932878448541828) (lf 124806381305888) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16980484325) (lf 7674701303260138422298) (lf 16980484325) (lf 16980484325)) (lf 3490139))) (node (node (node (lf 1646745) (lf 837765197262700590) (lf 1646745) (lf 1646745)) (node (lf 131404458762415) (lf 117660227059770) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 122052435230780) (lf 1728595) (lf 1728595)) (node (lf 958517) (lf 1153043561404153892) (lf 958517) (lf 958517))) (node (node (lf 12013707411) (lf 126452897726542) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296204436) (lf 14631485530) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 69825364451407) (lf 882782497342455820) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211529) (lf 8117504245614475083838) (lf 3211529) (lf 3211529))) (node (node (lf 14966841495) (lf 9371756731943835041836) (lf 14966841495) (lf 14966841495)) (node (lf 1432179320012849198) (lf 936826794463068174) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 132506789388489) (lf 1153022669609173012) (lf 132506789388489) (lf 132506789388489)) (lf 3522871)) (node (node (lf 12416524453) (lf 8412535051706494795828) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 17181925408) (lf 15638012103) (lf 15638012103)) (node (lf 7449731119) (lf 96761050169376) (lf 7449731119) (lf 7449731119)) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3539315) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 981902378591273012) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 1022421580158320678) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 141303419347121) (lf 140750239547424) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9887652990688889487364) (lf 918833288956182580) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686383) (lf 139650460008506) (lf 16174686383) (lf 16174686383)) (node (lf 135804116066455) (lf 1022431477910601798) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 1153022671488221232) (lf 2089211) (lf 2089211))) (node (node (lf 14429905047) (lf 1144034161180262490) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 9298194966416557129828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876195) (lf 747675606019473422) (lf 1876195) (lf 1876195)) (node (lf 3293461) (lf 1153043565162250332) (lf 3293461) (lf 3293461))) (node (node (lf 88253503491431971867082756) (lf 1144031964640034860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325175) (lf 140752723279892) (lf 17114325175) (lf 17114325175)) (node (lf 1958125) (lf 140747554947094) (lf 1958125) (lf 1958125)) (lf 3195205))) (node (node (node (lf 1155205) (lf 3473791) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 8043618185729653817398) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 936845487771353136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 8560036937906308562980) (lf 974947) (lf 974947))) (node (node (lf 11745239183) (lf 918834388467810358) (lf 11745239183) (lf 11745239183)) (node (lf 12550856883) (lf 8855473095452583051340) (lf 12550856883) (lf 12550856883)) (node (lf 122610379350219) (lf 639588115048153100) (lf 122610379350219) (lf 122610379350219)) (node (lf 14093884496544902529118) (lf 1153049059767681072) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550627475) (lf 16107044869) (lf 12550627475) (lf 12550627475)) (node (lf 12416622745) (lf 1022395190134030348) (lf 12416622745) (lf 12416622745)) (node (lf 8707908163813707907236) (lf 1153025967741452302) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3195173)) (node (node (lf 1368103) (lf 9371756733043346669614) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 1022407285701640218) (lf 14161633475) (lf 14161633475)) (node (lf 7584194637) (lf 1153035863883120662) (lf 7584194637) (lf 7584194637)) (lf 3178833))) (node (node (node (lf 1187975) (lf 11543814188) (lf 1187975) (lf 1187975)) (node (lf 34637770711055) (lf 125356540198966) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965261) (lf 1044959920468590648) (lf 7583965261) (lf 7583965261)) (node (lf 2056419) (lf 990882084149493796) (lf 2056419) (lf 2056419))) (node (node (lf 14026940559) (lf 1135009369605242938) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740197) (lf 1144034160575987790) (lf 101716973740197) (lf 101716973740197)) (node (lf 1024093) (lf 140746883858444) (lf 1024093) (lf 1024093)) (node (lf 141304291885296) (lf 140750642249788) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 120956615032972) (lf 1144052852877934716) (lf 120956615032972) (lf 120956615032972)) (node (lf 68723570860085) (lf 1022439170599796748) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076843046387410583718) (lf 140747420729364) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457327)) (node (node (lf 7046766631) (lf 125356003328046) (lf 7046766631) (lf 7046766631)) (node (lf 12027736546106338197510) (lf 15234203680) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980484269) (lf 1153042461221421082) (lf 16980484269) (lf 16980484269)) (lf 3408225))) (node (node (node (lf 1006739467) (lf 117659422203950) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 1144016568389845050) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 17180680252) (lf 14430134467) (lf 14430134467)) (node (lf 138554908639412) (lf 1153018272770555942) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14161207443) (lf 1105998) (lf 14161207443) (lf 14161207443)) (node (lf 65425170178103) (lf 15302574180) (lf 65425170178103) (lf 65425170178103)) (node (lf 17114587351) (lf 7674701295563557027852) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 1153042463637340222) (lf 3326217) (lf 3326217))) (node (node (lf 122058542629014) (lf 9371765739143089799212) (lf 122058542629014) (lf 122058542629014)) (node (lf 12819325103) (lf 140754333843470) (lf 12819325103) (lf 12819325103)) (node (lf 8855486620552901755048) (lf 140747420958740) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277113)) (node (node (lf 15637881001) (lf 9371765743541136310324) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 90166597746724) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 999895880608120864) (lf 17114718439) (lf 17114718439)) (lf 3359083))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 548869) (lf 548869)) (node (lf 3959808043) (lf 102266661453876) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 936838889090973732) (lf 13758980291) (lf 13758980291)) (node (lf 62129856913457) (lf 999900278654697504) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2885902347) (lf 1080959577006932014) (lf 2885902347) (lf 2885902347)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (node (lf 680005) (lf 936853182742134846) (lf 680005) (lf 680005)) (node (lf 17114783975) (lf 140748628918310) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147925139) (lf 131955757736048) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730988573316399126) (lf 16913186940) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778273) (lf 8191345237617185357836) (lf 778273) (lf 778273)) (node (lf 3293453) (lf 8191291225207982391364) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 9371783753541599313964) (lf 1335331) (lf 1335331)) (node (lf 17114325175) (lf 1022418280415428628) (lf 17114325175) (lf 17114325175)) (node (lf 893027) (lf 8191291198819703324692) (lf 893027) (lf 893027)) (lf 3473723))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 33538393350157) (lf 9298140896832749518900) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114897932) (lf 1022438072832983078) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419117745) (lf 140750776483872) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 13758472331) (lf 1035926877187244039) (lf 13758472331) (lf 13758472331)) (node (lf 16174686377) (lf 1144026463994495052) (lf 16174686377) (lf 16174686377)) (node (lf 1108007568553853078) (lf 1130524466708447312) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020088513050675347516) (lf 140749300006960) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 101165338640532) (lf 15301910628) (lf 101165338640532) (lf 101165338640532)) (node (lf 1515577) (lf 9372081021903331885156) (lf 1515577) (lf 1515577)) (node (lf 59930430971941) (lf 7305649321597894688782) (lf 59930430971941) (lf 59930430971941)) (lf 3293463)) (node (node (lf 99517413499043) (lf 126455380754476) (lf 99517413499043) (lf 99517413499043)) (node (lf 12752191664) (lf 1022413882503069718) (lf 12752191664) (lf 12752191664)) (node (lf 1958115) (lf 1153012774138593302) (lf 1958115) (lf 1958115)) (lf 3293511))) (node (node (node (lf 122887) (lf 783720902222528556) (lf 122887) (lf 122887)) (node (lf 1062944631225090188) (lf 112162400469046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523106831) (lf 140752723509296) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 8191147092427720228900) (lf 679987) (lf 679987))) (node (node (lf 2214731791) (lf 12214902838) (lf 2214731791) (lf 2214731791)) (node (lf 6863008549520194945170) (lf 9372026965513663807564) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956933029609626) (lf 7674512144379207122956) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304358953183) (lf 8117423177522647384120) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12550627475) (lf 1144046255808168048) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 1022407284762116108) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 108203214782563847118798886) (lf 8117504219226196017166) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211559)) (node (node (lf 127005338427555) (lf 102266258800686) (lf 127005338427555) (lf 127005338427555)) (node (lf 11953940561512599404548) (lf 1022421579353014298) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8389501005) (lf 140747823382554) (lf 8389501005) (lf 8389501005)) (lf 3375445))) (node (node (node (lf 1253509) (lf 1144008872412823596) (lf 1253509) (lf 1253509)) (node (lf 97318524510375) (lf 138550679928886) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178579089) (lf 124807723647036) (lf 132505178579089) (lf 132505178579089)) (node (lf 9224480056518695862450) (lf 1153025969217847332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 1035940073541779532) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 1144040757645852750) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353243) (lf 1153012773467504652) (lf 16980353243) (lf 16980353243)) (node (lf 3416479) (lf 140751447654460) (lf 3416479) (lf 3416479))) (node (node (lf 12819062935) (lf 9371729710346070769708) (lf 12819062935) (lf 12819062935)) (node (lf 1423205656064114732) (lf 1022407284896333838) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 62129454227497) (lf 1153011674492731412) (lf 62129454227497) (lf 62129454227497)) (lf 3260721)) (node (node (lf 7046832169) (lf 9371981913024715604014) (lf 7046832169) (lf 7046832169)) (node (lf 127008023044291) (lf 114355853721632) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584211023) (lf 936838887815544864) (lf 7584211023) (lf 7584211023)) (lf 3424613)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 8412634130898297126964) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 1022439172210409508) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510795824) (lf 114354578489376) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624254603) (lf 1135002772669693998) (lf 13624254603) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 9298185936127558189114) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 565269) (lf 140754334236734) (lf 565269) (lf 565269)) (node (lf 16577781943) (lf 1153029267886997542) (lf 16577781943) (lf 16577781943))) (node (node (lf 1252030384766599174) (lf 139652339114110) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105015777091735) (lf 125358956118106) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241787937) (lf 7010429358823966933006) (lf 6241787937) (lf 6241787937)) (node (lf 3244303) (lf 1153035867104346182) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 9371864818334892130348) (lf 12013838499) (lf 12013838499)) (node (lf 105015911309487) (lf 1022424877485293588) (lf 105015911309487) (lf 105015911309487)) (node (lf 1007727) (lf 1153042460818767892) (lf 1007727) (lf 1007727)) (lf 3277117))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 9371981916323250487348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 140754334040102) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445818464107209818288) (lf 140751447654432) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13758734477) (lf 12080021511) (lf 13758734477) (lf 13758734477)) (node (lf 3691421747) (lf 8486484170782192386124) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 140752723771472) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304224653533) (lf 1153030368069730352) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1270064574753816586) (lf 1144039658738401380) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1405154423445291048) (lf 139653412798566) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 107598678076771388835266596) (lf 1153012773601722382) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244315)) (node (node (lf 125905692598437) (lf 9372026947921477763116) (lf 125905692598437) (lf 125905692598437)) (node (lf 17181376688) (lf 1022424877619511318) (lf 17181376688) (lf 17181376688)) (node (lf 1859787) (lf 1153022669743390742) (lf 1859787) (lf 1859787)) (lf 3457357))) (node (node (node (lf 1171591) (lf 837764097616855084) (lf 1171591) (lf 1171591)) (node (lf 34637904994347) (lf 981902378725490742) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644900102929465414) (lf 124806918275128) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007267) (lf 7231952429390097743908) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 918836587491065914) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 119861129461838) (lf 31339638464533) (lf 31339638464533)) (node (lf 761947) (lf 738667307118886924) (lf 761947) (lf 761947)) (node (lf 9445881521099733975230) (lf 1153035866164822072) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14698373275) (lf 16912539772) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 76972458213388) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135805324288167) (lf 1153043559927758862) (lf 135805324288167) (lf 135805324288167)) (lf 3326247)) (node (node (lf 8486322021408760414342) (lf 9371864819434403758126) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 918844288368394372) (lf 140754333941786) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16980517101) (lf 1153018271965249562) (lf 16980517101) (lf 16980517101)) (lf 3391835))) (node (node (node (lf 1384593) (lf 819750798753185838) (lf 1384593) (lf 1384593)) (node (lf 97318524477583) (lf 8412634134196832010298) (lf 97318524477583) (lf 97318524477583)) (node (lf 131955422757008) (lf 124808529051708) (lf 131955422757008) (lf 131955422757008)) (node (lf 8389566517) (lf 1153030367264423972) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812127763) (lf 14362386510) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319124) (lf 17046683726) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6376087631) (lf 1153018271025725452) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 140753058463804) (lf 3547567) (lf 3547567))) (node (node (lf 14966841499) (lf 8043591158634331406380) (lf 14966841499) (lf 14966841499)) (node (lf 69823216705591) (lf 124804099702798) (lf 69823216705591) (lf 69823216705591)) (node (lf 1621357445551783976) (lf 1153018271562596372) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3473717)) (node (node (lf 12416524455) (lf 139649654702126) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575462789254) (lf 124809468690464) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449927727) (lf 936839987327189024) (lf 7449927727) (lf 7449927727)) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 12080234548) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 1022418281623388198) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507191877809) (lf 936853181466918944) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13624369291) (lf 819754097288069172) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914660876304) (lf 9298239979323086733370) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 118211661586583) (lf 1022439174357893188) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007707) (lf 1153042462026727462) (lf 1007707) (lf 1007707))) (node (node (lf 14429659287) (lf 14630469639) (lf 14429659287) (lf 14429659287)) (node (lf 105015642742935) (lf 138553095848026) (lf 105015642742935) (lf 105015642742935)) (node (lf 843875) (lf 1153003977508569102) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 1153042464845299792) (lf 3195157) (lf 3195157))) (node (node (lf 29140078370853) (lf 981902378054402092) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 1022438071625023508) (lf 17114325179) (lf 17114325179)) (node (lf 811051) (lf 828744798566613014) (lf 811051) (lf 811051)) (lf 3350935))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 97318390292621) (lf 139650057355316) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1022424879364341808) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 140752387293216) (lf 958563) (lf 958563))) (node (node (lf 9961448974183116652550) (lf 837769595174993974) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550840499) (lf 8855464088253328293964) (lf 12550840499) (lf 12550840499)) (node (lf 104576584816600607743361050) (lf 1044959923018727518) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153060609606910172) (lf 8191345257408394657840) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269899) (lf 1135033558995271782) (lf 1269899) (lf 1269899)) (node (lf 12416639145) (lf 9372081028500401651824) (lf 12416639145) (lf 12416639145)) (node (lf 134705543946405) (lf 936826793187835918) (lf 134705543946405) (lf 134705543946405)) (lf 3244321)) (node (node (lf 8412526037914533249156) (lf 6715425586424339398702) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161584323) (lf 1044959918186889238) (lf 14161584323) (lf 14161584323)) (node (lf 1941613) (lf 1153025968278323222) (lf 1941613) (lf 1941613)) (lf 3440975))) (node (node (node (lf 139271) (lf 1035922479140667399) (lf 139271) (lf 139271)) (node (lf 34637904994319) (lf 8412697182392592056374) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465229) (lf 1022431476971077688) (lf 5436465229) (lf 5436465229)) (node (lf 2023651) (lf 1153022670682914852) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 1080966174076698682) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 139652339056718) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369947) (lf 936825693675978764) (lf 8389369947) (lf 8389369947)) (node (lf 17249067261) (lf 936853181466918972) (lf 17249067261) (lf 17249067261))) (node (node (lf 14832328845) (lf 17046757502) (lf 14832328845) (lf 14832328845)) (node (lf 1126002723126591642) (lf 1022425976460066828) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076870068535266394310) (lf 81367887249428) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522861)) (node (node (lf 2751782949) (lf 1144009971320078382) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878649892996) (lf 138000520839200) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906676941) (lf 1153025968546758682) (lf 15906676941) (lf 15906676941)) (lf 3539291))) (node (node (node (lf 1646761) (lf 918829990421299246) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 981886979388588090) (lf 131403519221903) (lf 131403519221903)) (node (lf 745555) (lf 124809468690492) (lf 745555) (lf 745555)) (node (lf 16980549861) (lf 1153049058962374692) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 131950321729614) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1135026967227105370) (lf 1499191) (lf 1499191)) (node (lf 140202699612375) (lf 936825693676208140) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227913) (lf 8560226103384309628990) (lf 3227913) (lf 3227913))) (node (node (lf 14966841487) (lf 6863008545114027376684) (lf 14966841487) (lf 14966841487)) (node (lf 1432213954964701230) (lf 1022431474152505358) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 132506789388457) (lf 882786895388966932) (lf 132506789388457) (lf 132506789388457)) (lf 3178809)) (node (node (lf 15637749925) (lf 8855256909476329340980) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 1022408385884373028) (lf 14027399365) (lf 14027399365)) (node (lf 16175194343) (lf 855780690384781344) (lf 16175194343) (lf 16175194343)) (lf 3228009)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 14362771508) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344237589254090412032012) (lf 1022424878693253158) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057660081) (lf 936856480001851424) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9887797105876965343236) (lf 117659824857140) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879686313) (lf 9372080998813587701818) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568553951430) (lf 1022438074980466758) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056411) (lf 855780690384879664) (lf 2056411) (lf 2056411))) (node (node (lf 7896026202252887867526) (lf 1035953267547095140) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 9371981942711529554020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892579) (lf 792711602964267022) (lf 1892579) (lf 1892579)) (node (lf 3162391) (lf 1153049062720471132) (lf 3162391) (lf 3162391))) (node (node (lf 88255274378863047984037892) (lf 119858310889516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819308721) (lf 1022401787874983958) (lf 12819308721) (lf 12819308721)) (node (lf 1941731) (lf 738672806287671318) (lf 1941731) (lf 1941731)) (lf 3162439))) (node (node (node (lf 1220741) (lf 3506559) (lf 1220741) (lf 1220741)) (node (lf 792728653582860428) (lf 102266795671606) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 1022438073504071728) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 1153012775078117412) (lf 974931) (lf 974931))) (node (node (lf 11745222795) (lf 100064618463286) (lf 11745222795) (lf 11745222795)) (node (lf 12282388643) (lf 126457528238156) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350171) (lf 6493893502061884063756) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544902529086) (lf 936849882932019256) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698111123) (lf 16107217008) (lf 14698111123) (lf 14698111123)) (node (lf 833265998702641304) (lf 1022398488668962828) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9003056068993060733092) (lf 7305793436785970806798) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227941)) (node (node (lf 56628540203047) (lf 8043600166933097791534) (lf 56628540203047) (lf 56628540203047)) (node (lf 8338874188302428700867) (lf 1022408385213284378) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584194605) (lf 8191345243114743496726) (lf 7584194605) (lf 7584194605)) (lf 3211601))) (node (node (node (lf 1253511) (lf 11543085063) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 126456051843126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418129) (lf 140752723574840) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056371) (lf 999889283538452516) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 1135009369739460666) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740181) (lf 15301640270) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389369933) (lf 7674584201973245181964) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 140750776483900) (lf 3162371) (lf 3162371))) (node (node (lf 14765211796) (lf 6641611587432091074604) (lf 14765211796) (lf 14765211796)) (node (lf 68723570860077) (lf 1044959917515800588) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870067985174806694) (lf 738671706776043540) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522863)) (node (node (lf 3288670245) (lf 9371972905825460846638) (lf 3288670245) (lf 3288670245)) (node (lf 1468229558381068294) (lf 124807320944672) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15906480301) (lf 1153043560733065242) (lf 15906480301) (lf 15906480301)) (lf 3490145))) (node (node (node (lf 1812045835) (lf 117659422220334) (lf 1812045835) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 981902378993926202) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 17181728828) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 7674674288259443916838) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 138547525812302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 1144039664040001636) (lf 31339772698647) (lf 31339772698647)) (node (lf 139652943790294) (lf 1153025967607234572) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178765) (lf 1153043563148984382) (lf 3178765) (lf 3178765))) (node (node (lf 122058542629006) (lf 7527109346167288709164) (lf 122058542629006) (lf 122058542629006)) (node (lf 1564859) (lf 124804502126612) (lf 1564859) (lf 1564859)) (node (lf 1049465172316979368) (lf 1153025968144105492) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3309881)) (node (node (lf 1400875) (lf 7527109350565335220276) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 124805576097828) (lf 5302231115) (lf 5302231115)) (node (lf 16040911023) (lf 140749299908640) (lf 16040911023) (lf 16040911023)) (lf 3391851))))) (node (node (node (node (node (lf 90119) (lf 3408241) (lf 90119) (lf 90119)) (node (lf 11745468587) (lf 9371783757939645825076) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 1022431475628900388) (lf 14698520779) (lf 14698520779)) (node (lf 62129454063665) (lf 1044936275599491104) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9597722763) (lf 11678031918) (lf 9597722763) (lf 9597722763)) (node (lf 26941189365801) (lf 9298140900131284402234) (lf 26941189365801) (lf 26941189365801)) (node (lf 5570600981) (lf 1022431477373730878) (lf 5570600981) (lf 5570600981)) (node (lf 17114783959) (lf 7674701309857208188966) (lf 17114783959) (lf 17114783959))) (node (node (lf 12147957909) (lf 1753093) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957927) (lf 17047404670) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376005665) (lf 1153042460281896972) (lf 6376005665) (lf 6376005665)) (node (lf 3326221) (lf 1153035866970128452) (lf 3326221) (lf 3326221))) (node (node (lf 2617548835) (lf 8043699245025388494892) (lf 2617548835) (lf 2617548835)) (node (lf 1564847) (lf 81370504724500) (lf 1564847) (lf 1564847)) (node (lf 893003) (lf 8560226080294565445652) (lf 893003) (lf 893003)) (lf 3506491))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 125356405981236) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082829) (lf 1022439172344627238) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445818464107210014928) (lf 990906273405468704) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 112711552835723) (lf 1035926879402246196) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686353) (lf 14362968140) (lf 16174686353) (lf 16174686353)) (node (lf 9076798001593970114710) (lf 1022439175163199568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675216444) (lf 7674701315354766327856) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269787) (lf 15301640199) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 131956831289446) (lf 31339772813353) (lf 31339772813353)) (node (lf 57731139018789) (lf 7674584203072756809742) (lf 57731139018789) (lf 57731139018789)) (lf 3326231)) (node (node (lf 125905692565667) (lf 9371981911925203976236) (lf 125905692565667) (lf 125905692565667)) (node (lf 17181425848) (lf 1022418280549646358) (lf 17181425848) (lf 17181425848)) (node (lf 2056431) (lf 1153018271696814102) (lf 2056431) (lf 2056431)) (lf 3342663))) (node (node (node (lf 188423) (lf 810742499852582956) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 9371864823832450269238) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232238784527) (lf 140749300523056) (lf 52232238784527) (lf 52232238784527)) (node (lf 111830139851395718072385586) (lf 8560081973902582349860) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473615) (lf 12214919222) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 138552156323916) (lf 1482805) (lf 1482805)) (node (lf 9224362949183415074970) (lf 1153002877862707212) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304358756543) (lf 1153030368606601272) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14698111123) (lf 16912449541) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 1022408384273760268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108203214782563297027211302) (lf 1153035863346249742) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227943)) (node (node (lf 127005875364007) (lf 9297996778346138517550) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342723) (lf 1022424877887946778) (lf 112713432342723) (lf 112713432342723)) (node (lf 8389500973) (lf 1153011674895384602) (lf 8389500973) (lf 8389500973)) (lf 3424597))) (node (node (node (lf 1384581) (lf 810743599364210734) (lf 1384581) (lf 1384581)) (node (lf 105015240155307) (lf 139650191573046) (lf 105015240155307) (lf 105015240155307)) (node (lf 131955422757064) (lf 108858295500860) (lf 131955422757064) (lf 131955422757064)) (node (lf 2007157) (lf 7674728330355460833316) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 13691297868) (lf 1812111379) (lf 1812111379)) (node (lf 134702322458773) (lf 16107044942) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353229) (lf 7674638245168773726220) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 999920069864292412) (lf 3449251) (lf 3449251))) (node (node (lf 14966546583) (lf 6715425585324827770924) (lf 14966546583) (lf 14966546583)) (node (lf 1423205656064065580) (lf 1022408384407977998) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 13282160193960349040680) (lf 747678906030800916) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3309873)) (node (node (lf 7046897705) (lf 131953073193006) (lf 7046897705) (lf 7046897705)) (node (lf 963880284776317062) (lf 124808529051680) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584210991) (lf 140748494503968) (lf 7584210991) (lf 7584210991)) (lf 3457381)))) (node (node (node (node (lf 286731) (lf 3506545) (lf 286731) (lf 286731)) (node (lf 11745452195) (lf 112162266251316) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 1044959919126413348) (lf 1679437) (lf 1679437)) (node (lf 132507192074417) (lf 120952453562400) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403045515) (lf 1144009971790233646) (lf 10403045515) (lf 10403045515)) (node (lf 91882494582086001678942224) (lf 9371972912422530613306) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6241689621) (lf 1022425980218163268) (lf 6241689621) (lf 6241689621)) (node (lf 16577650871) (lf 1153030367398641702) (lf 16577650871) (lf 16577650871))) (node (node (lf 152833659912198) (lf 1035947770123173978) (lf 152833659912198) (lf 152833659912198)) (node (lf 101717107859607) (lf 9371972930014716657754) (lf 101717107859607) (lf 101717107859607)) (node (lf 663585) (lf 7674512145478718750734) (lf 663585) (lf 663585)) (node (lf 3260687) (lf 1153043563685855302) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 1026915279751987244) (lf 11476983971) (lf 11476983971)) (node (lf 12819325111) (lf 1022425976996937748) (lf 12819325111) (lf 12819325111)) (node (lf 909387) (lf 1153049057888632852) (lf 909387) (lf 909387)) (lf 3309885))) (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (node (lf 90673421238057828838834188) (lf 131953475846196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 1022418282294476848) (lf 121510062301325) (lf 121510062301325)) (node (lf 9445818464106941382832) (lf 999920069864292384) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7527046280383705464964) (lf 12080701492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 119860458373196) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961290) (lf 1022439175968505948) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445872513900345131228) (lf 8117504237917893689392) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1270064576834265106) (lf 15435874309) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 171527639580712) (lf 9372081023002843512934) (lf 171527639580712) (lf 171527639580712)) (node (lf 130307766132933) (lf 7674638246268285353998) (lf 130307766132933) (lf 130307766132933)) (lf 3277083)) (node (node (lf 125906229502117) (lf 138550008840236) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 1022425977131155478) (lf 4765294659) (lf 4765294659)) (node (lf 1859755) (lf 140747555176470) (lf 1859755) (lf 1859755)) (lf 3490125))) (node (node (node (lf 1237127) (lf 918828890909671468) (lf 1237127) (lf 1237127)) (node (lf 26941189349391) (lf 1026938374999277622) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364581849158054887438) (lf 1022421581366280248) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007251) (lf 7674674287159932289060) (lf 2007251) (lf 2007251))) (node (node (lf 5435957261) (lf 102263641718842) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 125358687682638) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869901) (lf 792710503452639244) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099197104318) (lf 8191345261806441168952) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 120409073868947) (lf 17046683653) (lf 120409073868947) (lf 120409073868947)) (node (lf 1126004372998078634) (lf 124803965485068) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 128108608413863) (lf 1153049057485979662) (lf 128108608413863) (lf 128108608413863)) (lf 3375405)) (node (node (lf 8486322024707362447494) (lf 1035923578652573742) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8412634141899923931268) (lf 124805575901216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177933) (lf 1153022670011826202) (lf 16175177933) (lf 16175177933)) (lf 3440987))) (node (node (node (lf 1646737) (lf 837765197128482862) (lf 1646737) (lf 1646737)) (node (lf 131403519221927) (lf 112162668904506) (lf 131403519221927) (lf 131403519221927)) (node (lf 131955422724240) (lf 120952923586620) (lf 131955422724240) (lf 131955422724240)) (node (lf 958565) (lf 1153035864822644772) (lf 958565) (lf 958565))) (node (node (lf 10134659219) (lf 14362402894) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 1144052852273938510) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8523604059) (lf 7674674273965792755724) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 1153029269497610302) (lf 3383707) (lf 3383707))) (node (node (lf 12819030159) (lf 98967589650476) (lf 12819030159) (lf 12819030159)) (node (lf 69823216705583) (lf 1022424877082640398) (lf 69823216705583) (lf 69823216705583)) (node (lf 132506789404901) (lf 7674674278363839266836) (lf 132506789404901) (lf 132506789404901)) (lf 3424567)) (node (node (lf 15637749927) (lf 9372080992216517935150) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 127558583386144) (lf 13490512069) (lf 13490512069)) (node (lf 8523735119) (lf 1044926379994693664) (lf 8523735119) (lf 8523735119)) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 1135006070466002996) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 91266109374502) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507057856689) (lf 990896377800671264) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7453250302387237781643) (lf 837768495663366196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702701) (lf 9372026955618059157562) (lf 11879702701) (lf 11879702701)) (node (lf 122609976533143) (lf 1044959921273897028) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007675) (lf 1153049059096592422) (lf 1007675) (lf 1007675))) (node (node (lf 12282159251) (lf 14630838362) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 139652607492186) (lf 135801968320663) (lf 135801968320663)) (node (lf 811075) (lf 693632410088325134) (lf 811075) (lf 811075)) (node (lf 3227925) (lf 1153043564356943952) (lf 3227925) (lf 3227925))) (node (node (lf 55528894308389) (lf 1026938374328188972) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819292335) (lf 1022439171136667668) (lf 12819292335) (lf 12819292335)) (node (lf 614443) (lf 855766396733489174) (lf 614443) (lf 614443)) (lf 3547567))) (node (node (node (lf 303109) (lf 3408255) (lf 303109) (lf 303109)) (node (lf 97318390243469) (lf 9372080995515052818484) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 936845486160740400) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 140753058463776) (lf 958547) (lf 958547))) (node (node (lf 9961593089371192508422) (lf 837769590141796359) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12148170915) (lf 125358016593996) (lf 12148170915) (lf 12148170915)) (node (lf 104576584825607806998102042) (lf 140752723886174) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1139548161054703836) (lf 1153042462697816112) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1532059) (lf 1144040758115811430) (lf 1532059) (lf 1532059)) (node (lf 12416639129) (lf 139654889193596) (lf 12416639129) (lf 12416639129)) (node (lf 9003074085041039229124) (lf 140747018305550) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277089)) (node (node (lf 8412526040113556504708) (lf 6862999539014284247086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 140754333909014) (lf 13624729795) (lf 13624729795)) (node (lf 7584194661) (lf 1153030366324899862) (lf 7584194661) (lf 7584194661)) (lf 3457359))) (node (node (node (lf 335889) (lf 1080958477495304236) (lf 335889) (lf 335889)) (node (lf 61027123601455) (lf 8486484158687564480566) (lf 61027123601455) (lf 61027123601455)) (node (lf 62127843434573) (lf 1022438074040942648) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023635) (lf 882795691481989156) (lf 2023635) (lf 2023635))) (node (node (lf 9731956877) (lf 12483338298) (lf 9731956877) (lf 9731956877)) (node (lf 93091568007182266614972436) (lf 14630469710) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725718605901) (lf 990868890009731084) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249067249) (lf 140750239547452) (lf 17249067249) (lf 17249067249))) (node (node (lf 14832279693) (lf 1144052852743716988) (lf 14832279693) (lf 14832279693)) (node (lf 9224227823600260169882) (lf 1022431474018287628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266394278) (lf 936830091722489876) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359023)) (node (node (lf 3288670247) (lf 14362722350) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 124806918242336) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 8560226083593100328986) (lf 15906676909) (lf 15906676909)) (lf 3318163))) (node (node (node (lf 7379454317793767374980) (lf 95666437734446) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105872015) (lf 1026922976333381690) (lf 105015105872015) (lf 105015105872015)) (node (lf 679955) (lf 127550328954940) (lf 679955) (lf 679955)) (node (lf 16980549813) (lf 6789194543922755797030) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111059) (lf 131950455947342) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 1144034166481862746) (lf 34638441930791) (lf 34638441930791)) (node (lf 14967070935) (lf 999876089398919180) (lf 14967070935) (lf 14967070935)) (node (lf 3260681) (lf 1153035866567475262) (lf 3260681) (lf 3260681))) (node (node (lf 104463940632718) (lf 100067101294636) (lf 104463940632718) (lf 104463940632718)) (node (lf 1432213954964668462) (lf 1044959917650018318) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1080992019110461640) (lf 936830091722719252) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211577)) (node (node (lf 12416589993) (lf 100067638165556) (lf 12416589993) (lf 12416589993)) (node (lf 15638012101) (lf 1022413883442593828) (lf 15638012101) (lf 15638012101)) (node (lf 17114734831) (lf 936845484885409824) (lf 17114734831) (lf 17114734831)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 33538124898341) (lf 1135024765922148404) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827885064449117683724) (lf 1022425978204897318) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 141303419314385) (lf 999906875724562464) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 81000834017446539126980612) (lf 981883683873701940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030833321) (lf 981896874993238092) (lf 132503030833321) (lf 132503030833321)) (node (lf 999917328870719638) (lf 1044959921408114758) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056379) (lf 882802288551755824) (lf 2056379) (lf 2056379))) (node (node (lf 10268893333) (lf 1035953265466703879) (lf 10268893333) (lf 10268893333)) (node (lf 9076626847213796245654) (lf 131956697071716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1859779) (lf 855761998686978062) (lf 1859779) (lf 1859779)) (node (lf 3211543) (lf 1153049062854688862) (lf 3211543) (lf 3211543))) (node (node (lf 88255274414891845003001860) (lf 9298140892434703007788) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248542905) (lf 124804636344342) (lf 17248542905) (lf 17248542905)) (node (lf 2056429) (lf 1153011674626949142) (lf 2056429) (lf 2056429)) (lf 3211591))) (node (node (node (lf 1351813) (lf 3539327) (lf 1351813) (lf 1351813)) (node (lf 1062946280693907620) (lf 9297996782744185028662) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 1022439173015715888) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 6789194542823244169252) (lf 974899) (lf 974899))) (node (node (lf 783705509597364358) (lf 117659959091254) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282388627) (lf 9298194953222417596492) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 639588116927201292) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902398014) (lf 990893079265771576) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12550627467) (lf 16107044871) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 1022399588180606988) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 1153029266276384782) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260709)) (node (node (lf 88858040197222780681601030) (lf 100067235512366) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 1022418280818081818) (lf 1613893) (lf 1613893)) (node (lf 8389501029) (lf 792718200034033690) (lf 8389501029) (lf 8389501029)) (lf 3244369))) (node (node (node (lf 1384583) (lf 11543830572) (lf 1384583) (lf 1384583)) (node (lf 91277957880799342247591950) (lf 9298194941127789690934) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7583965201) (lf 104460248924220) (lf 7583965201) (lf 7583965201)) (node (lf 1859795) (lf 140748494700580) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 1144016568389681157) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 1135032458745249870) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389369933) (lf 8191093036038052151308) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 990906273405468732) (lf 3195139) (lf 3195139))) (node (node (lf 14765211788) (lf 6715398563727063498796) (lf 14765211788) (lf 14765211788)) (node (lf 68723570810925) (lf 140752723214348) (lf 68723570810925) (lf 68723570810925)) (node (lf 1908841) (lf 7231862348601457147924) (lf 1908841) (lf 1908841)) (lf 3178801)) (node (node (lf 3825541157) (lf 8855473078959908634670) (lf 3825541157) (lf 3825541157)) (node (lf 118210990497987) (lf 138001460477984) (lf 118210990497987) (lf 118210990497987)) (node (lf 1957999) (lf 792723697592205344) (lf 1957999) (lf 1957999)) (lf 3514795))) (node (node (node (lf 2885787659) (lf 981880385204600878) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959783715651726) (lf 14362820666) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569923) (lf 17181925436) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 8117396146029278461990) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 139647037456462) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 15436791910) (lf 34638307581975) (lf 34638307581975)) (node (lf 778333) (lf 7674728317161321299980) (lf 778333) (lf 778333)) (node (lf 3195149) (lf 1153049060707205182) (lf 3195149) (lf 3195149))) (node (node (lf 122058542596238) (lf 963872586381869100) (lf 122058542596238) (lf 122058542596238)) (node (lf 17114325179) (lf 1022407285298987028) (lf 17114325179) (lf 17114325179)) (node (lf 1080992019110232232) (lf 7674728321559367811092) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3326265)) (node (node (lf 3154485291) (lf 837768491972378676) (lf 3154485291) (lf 3154485291)) (node (lf 6107537483) (lf 1022421580024102948) (lf 6107537483) (lf 6107537483)) (node (lf 17114718383) (lf 101159096746016) (lf 17114718383) (lf 17114718383)) (lf 3457387))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (node (lf 11611234467) (lf 963882482523537460) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 936838890701586468) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992464) (lf 140749836845088) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403029131) (lf 11677319175) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688749) (lf 9371927876426256826426) (lf 62125695688749) (lf 62125695688749)) (node (lf 761925) (lf 1022438074443595838) (lf 761925) (lf 761925)) (node (lf 17114783927) (lf 8117423167627042734118) (lf 17114783927) (lf 17114783927))) (node (node (lf 810731505810817156) (lf 1753221) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957911) (lf 1144052858179534972) (lf 101717107957911) (lf 101717107957911)) (node (lf 761937) (lf 1153043559793541132) (lf 761937) (lf 761937)) (node (lf 3162383) (lf 8191345268403510935620) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 112161729380396) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 124804502355988) (lf 17114325167) (lf 17114325167)) (node (lf 892971) (lf 1153035863748902932) (lf 892971) (lf 892971)) (lf 3522875))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 90671650296583557193433100) (lf 9371972909123995729972) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510062301381) (lf 1044959919260631078) (lf 121510062301381) (lf 121510062301381)) (node (lf 9445818464107210014896) (lf 999913472794427424) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11611021453) (lf 12080021509) (lf 11611021453) (lf 11611021453)) (node (lf 8855234388183685070992) (lf 1135024767532761164) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1794139) (lf 1044959922079203408) (lf 1794139) (lf 1794139)) (node (lf 14020088513050138345532) (lf 1153025970023153712) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 50031738707979) (lf 15301927012) (lf 50031738707979) (lf 50031738707979)) (node (lf 1405154423445291048) (lf 9372026979807314968678) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 107598678076773038304280644) (lf 1153011674090078222) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162395)) (node (node (lf 125906229436579) (lf 131952938975276) (lf 125906229436579) (lf 125906229436579)) (node (lf 17181425840) (lf 82470016352278) (lf 17181425840) (lf 17181425840)) (node (lf 1958091) (lf 7674674279463350894614) (lf 1958091) (lf 1958091)) (lf 3375437))) (node (node (node (lf 319495) (lf 810742494416699399) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 12214452278) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 140754334122032) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023669) (lf 1153018272636338212) (lf 2023669) (lf 2023669))) (node (node (lf 5435957263) (lf 1144014369366392839) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 139651667968076) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956382669815962) (lf 1153003977374351372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099734106334) (lf 8117504242315940200504) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12550627467) (lf 16912523388) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 1022413881831981068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 131407277777095) (lf 8191345238716696985614) (lf 131407277777095) (lf 131407277777095)) (lf 3260711)) (node (node (lf 6715398561535624495238) (lf 9371783754641110941742) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125907840311491) (lf 1022431474957811738) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315497005) (lf 1153012774407028762) (lf 7315497005) (lf 7315497005)) (lf 3473749))) (node (node (node (lf 1646725) (lf 819750798618968110) (lf 1646725) (lf 1646725)) (node (lf 97318524510351) (lf 9372080996614564446262) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912656949392) (lf 124807857881148) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389566565) (lf 8117450188125295378468) (lf 8389566565) (lf 8389566565))) (node (node (lf 3422724115) (lf 13691314252) (lf 3422724115) (lf 3422724115)) (node (lf 828761849185206420) (lf 1144046255204073550) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 138553297944780) (lf 8117360102938608271372) (lf 138553297944780) (lf 138553297944780)) (node (lf 3482023) (lf 140752253059132) (lf 3482023) (lf 3482023))) (node (node (lf 12819062927) (lf 7527082324569524437036) (lf 12819062927) (lf 12819062927)) (node (lf 1564735) (lf 1022413881966198798) (lf 1564735) (lf 1564735)) (node (lf 1621353597059760168) (lf 7010510426915794632724) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3375413)) (node (node (lf 11342766245) (lf 9372026949020989390894) (lf 11342766245) (lf 11342766245)) (node (lf 1035937878814244998) (lf 124809334456352) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735143) (lf 828753594659684384) (lf 8523735143) (lf 8523735143)) (lf 3506533)))) (node (node (node (node (lf 548875) (lf 3539313) (lf 548875) (lf 548875)) (node (lf 12550791339) (lf 9371864822732938641460) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921869) (lf 140752723410980) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419363537) (lf 122052099407904) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11476787339) (lf 1144009971319816199) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914795126800) (lf 126456320278586) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308438262308438036) (lf 1022431477776384068) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 1024123) (lf 8117504232420335550502) (lf 1024123) (lf 1024123))) (node (node (lf 152835740327942) (lf 14630469637) (lf 152835740327942) (lf 152835740327942)) (node (lf 135802102669463) (lf 126458467762266) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585318752055590944) (lf 1153002877996924942) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3326223) (lf 8191345275000580702288) (lf 3326223) (lf 3326223))) (node (node (lf 12013854883) (lf 11543363628) (lf 12013854883) (lf 12013854883)) (node (lf 12819325103) (lf 936830092997951508) (lf 12819325103) (lf 12819325103)) (node (lf 909355) (lf 1153006177068728342) (lf 909355) (lf 909355)) (lf 3162431))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307602444) (lf 9372026952319524274228) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 96763667513392) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818463007429755056) (lf 1044956066809085984) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1171471) (lf 1135006070465789959) (lf 1171471) (lf 1171471)) (node (lf 3959873587) (lf 9298140910026889052236) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 1044959922884509788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975724) (lf 8191291214212866113584) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1270064576834265098) (lf 15436128358) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 171527639564328) (lf 138554572243056) (lf 171527639564328) (lf 171527639564328)) (node (lf 134705812644005) (lf 1153018271159943182) (lf 134705812644005) (lf 134705812644005)) (lf 3178785)) (node (node (lf 6641602578041397330052) (lf 139649520484396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13356277955) (lf 1022431474689376278) (lf 13356277955) (lf 13356277955)) (node (lf 1663147) (lf 7674701301061115166742) (lf 1663147) (lf 1663147)) (lf 3359055))) (node (node (node (lf 1368199) (lf 117659287986220) (lf 1368199) (lf 1368199)) (node (lf 34637904994343) (lf 1035945574254034998) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465358) (lf 1022424879901212728) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007219) (lf 8117396144929766834212) (lf 2007219) (lf 2007219))) (node (node (lf 3288604689) (lf 981886982408585274) (lf 3288604689) (lf 3288604689)) (node (lf 64324987297813) (lf 1753166) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369947) (lf 76969840738316) (lf 8389369947) (lf 8389369947)) (node (lf 9408965512754617893054) (lf 1153043562746331192) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10403094669) (lf 17046741118) (lf 10403094669) (lf 10403094669)) (node (lf 1126004372998078618) (lf 1022421578413490188) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 131407143297191) (lf 738671705165398036) (lf 131407143297191) (lf 131407143297191)) (lf 3440941)) (node (node (lf 8486322024707295297670) (lf 11677581358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026930679425286276) (lf 124805710135328) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177901) (lf 140747823611930) (lf 16175177901) (lf 16175177901)) (lf 3473755))) (node (node (node (lf 1384601) (lf 837765192095219719) (lf 1384601) (lf 1384601)) (node (lf 105015240155279) (lf 9371864826031473524794) (lf 105015240155279) (lf 105015240155279)) (node (lf 1080978823225868432) (lf 124809334456380) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7852564533) (lf 1153042461892509732) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403094675) (lf 119855827861582) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 1026940576170016858) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8523604047) (lf 1153022669072302092) (lf 8523604047) (lf 8523604047)) (node (lf 3178761) (lf 1153030369009254462) (lf 3178761) (lf 3178761))) (node (node (lf 14966513807) (lf 9297969755648862617644) (lf 14966513807) (lf 14966513807)) (node (lf 69823216672815) (lf 1022425976594284558) (lf 69823216672815) (lf 69823216672815)) (node (lf 132506789404873) (lf 8117396136133673811988) (lf 132506789404873) (lf 132506789404873)) (lf 3473719)) (node (node (lf 11879653541) (lf 6863008549512073887796) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 17181728800) (lf 14027399367) (lf 14027399367)) (node (lf 8523735087) (lf 140748628738080) (lf 8523735087) (lf 8523735087)) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 1144013269854961716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458639373) (lf 124805710315558) (lf 51132458639373) (lf 51132458639373)) (node (lf 141303419347153) (lf 999903577189629984) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1155085) (lf 837768490630152199) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 138550948364346) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653068439) (lf 140752723673156) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072827) (lf 8560118009296671146032) (lf 2072827) (lf 2072827))) (node (node (lf 14429642899) (lf 1135026961925505114) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 126459138850916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 811043) (lf 1153006176531857422) (lf 811043) (lf 811043)) (node (lf 3277077) (lf 1153049061915164752) (lf 3277077) (lf 3277077))) (node (node (lf 55528894341157) (lf 14362705964) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551833775) (lf 1044959918052671508) (lf 140200551833775) (lf 140200551833775)) (node (lf 109412288176133264657432618) (lf 936831191234117654) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178821))) (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (node (lf 130304007577765) (lf 837769591484006454) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 1022431476434206768) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 747687702123823140) (lf 958515) (lf 958515))) (node (node (lf 9961593105863934074886) (lf 837769595309211702) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12148170899) (lf 9371972922318135263308) (lf 12148170899) (lf 12148170899)) (node (lf 122610379350227) (lf 140753059471464) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089087) (lf 1153043562209460272) (lf 2089087) (lf 2089087))) (node (node (lf 1794203) (lf 1144040758250029158) (lf 1794203) (lf 1794203)) (node (lf 12416622761) (lf 16845135932) (lf 12416622761) (lf 12416622761)) (node (lf 9003074085041039229092) (lf 7674701296663068655630) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178789)) (node (node (lf 8412526040113757855876) (lf 98967723868206) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161600707) (lf 124804904779802) (lf 14161600707) (lf 14161600707)) (node (lf 8389533805) (lf 8117504223624242528278) (lf 8389533805) (lf 8389533805)) (lf 3490127))) (node (node (node (lf 1188972292932157444) (lf 1080958476085460999) (lf 1188972292932157444) (lf 1188972292932157444)) (node (lf 34637770743823) (lf 119858981978166) (lf 34637770743823) (lf 34637770743823)) (node (lf 7583965263) (lf 1022439173552586808) (lf 7583965263) (lf 7583965263)) (node (lf 2023603) (lf 936838887815741476) (lf 2023603) (lf 2023603))) (node (node (lf 11879456911) (lf 12483354682) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025196665124454420) (lf 1135026961187029070) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 761933) (lf 999876089398689804) (lf 761933) (lf 761933)) (node (lf 17249050865) (lf 990899676335603772) (lf 17249050865) (lf 17249050865))) (node (node (lf 10335977612) (lf 1144052852273938439) (lf 10335977612) (lf 10335977612)) (node (lf 33539064504365) (lf 1022438071088152588) (lf 33539064504365) (lf 33539064504365)) (node (lf 8781695141208057757862) (lf 999880487445200916) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408175)) (node (node (lf 3825541159) (lf 119858445107246) (lf 3825541159) (lf 3825541159)) (node (lf 1468216364241534982) (lf 6644269088) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 16980484301) (lf 1153035864151556122) (lf 16980484301) (lf 16980484301)) (lf 3375457))) (node (node (node (lf 1138699) (lf 95666571952174) (lf 1138699) (lf 1138699)) (node (lf 7010555477762724118670) (lf 12482887738) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698602707) (lf 127558583386172) (lf 14698602707) (lf 14698602707)) (node (lf 16443547829) (lf 8560081975002093977638) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 1089614) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 1035953272982913124) (lf 34638441930775) (lf 34638441930775)) (node (lf 17114587355) (lf 140746884087820) (lf 17114587355) (lf 17114587355)) (node (lf 3293449) (lf 8191345265104976052286) (lf 3293449) (lf 3293449))) (node (node (lf 122056126677134) (lf 9297978762848117375020) (lf 122056126677134) (lf 122056126677134)) (node (lf 12819325111) (lf 140752723230734) (lf 12819325111) (lf 12819325111)) (node (lf 1080992019110461608) (lf 990873288056471572) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3227961)) (node (node (lf 15637815465) (lf 9297978767246163886132) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 1022418281489170468) (lf 15638077641) (lf 15638077641)) (node (lf 16175194287) (lf 990888681219162144) (lf 16175194287) (lf 16175194287)) (lf 3342697)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 33538393350181) (lf 1144031965176905780) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947084) (lf 936839988602601510) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303419314353) (lf 140750642249760) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 9887797121270329483268) (lf 1026919677798285319) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879686289) (lf 1026932871938031692) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568553951382) (lf 140752723689542) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 936845484885508144) (lf 2072701) (lf 2072701))) (node (node (lf 12416393367) (lf 1035953267681312868) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651826838) (lf 138553766936676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859747) (lf 936826793187606542) (lf 1859747) (lf 1859747)) (lf 3227927)) (node (node (lf 88255274414894044227608580) (lf 125355869110316) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17248542897) (lf 1022407285433204758) (lf 17248542897) (lf 17248542897)) (node (lf 1941707) (lf 7674593214670058078230) (lf 1941707) (lf 1941707)) (lf 3227975))) (node (node (node (lf 1613957) (lf 1105925) (lf 1613957) (lf 1613957)) (node (lf 8707655931444491223180) (lf 9371783759039157452854) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784587) (lf 1044959919931719728) (lf 52232238784587) (lf 52232238784587)) (node (lf 811091) (lf 792723698397610020) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 981884783385329718) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 9371981929517390020684) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029675210) (lf 7674485122781442850828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544365527102) (lf 140749836877880) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14698111115) (lf 16107233392) (lf 14698111115) (lf 14698111115)) (node (lf 34638710399003) (lf 1022401787203895308) (lf 34638710399003) (lf 34638710399003)) (node (lf 1892455) (lf 8560181040999756775438) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 88859811084653856798556166) (lf 9297978763947629002798) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6778560579) (lf 84669039607834) (lf 6778560579) (lf 6778560579)) (node (lf 7315693645) (lf 855768595756744730) (lf 7315693645) (lf 7315693645)) (lf 3260753))) (node (node (node (lf 1646727) (lf 1135001673023848492) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 131953610063926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716465226540220432) (lf 124807320944700) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1859763) (lf 7674701308757696561188) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 1144016568389681159) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 15435874382) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103053766861) (lf 1153011673955860492) (lf 139103053766861) (lf 139103053766861)) (node (lf 3260675) (lf 999913472794427452) (lf 3260675) (lf 3260675))) (node (node (lf 14765162636) (lf 6862972516317008347180) (lf 14765162636) (lf 14765162636)) (node (lf 1423171021246464044) (lf 1022398488803180558) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 62129454243941) (lf 7674584206371291693076) (lf 62129454243941) (lf 62129454243941)) (lf 3211569)) (node (node (lf 7046766629) (lf 126455514972206) (lf 7046766629) (lf 7046766629)) (node (lf 127007083520195) (lf 124807723647008) (lf 127007083520195) (lf 127007083520195)) (node (lf 7584211047) (lf 828752495148040224) (lf 7584211047) (lf 7584211047)) (lf 3375461))) (node (node (node (lf 1812062219) (lf 981880385338818606) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715618958) (lf 1135024766324801594) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 1022424880303865918) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 8560118003799113007142) (lf 8523800631) (lf 8523800631))) (node (node (lf 3556941843) (lf 125358687952996) (lf 3556941843) (lf 3556941843)) (node (lf 93696104730989123407855654) (lf 1135033564296872038) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376103969) (lf 1153029266142167052) (lf 6376103969) (lf 6376103969)) (node (lf 3244301) (lf 1153030369411907652) (lf 3244301) (lf 3244301))) (node (node (lf 999903581216882830) (lf 8043618180232095678508) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 12819292335) (lf 1022408384810631188) (lf 12819292335) (lf 12819292335)) (node (lf 1080992018976014504) (lf 1153029266679037972) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359035)) (node (node (lf 3020251171) (lf 8043618184630142189620) (lf 3020251171) (lf 3020251171)) (node (lf 6107553867) (lf 1022424878559035428) (lf 6107553867) (lf 6107553867)) (node (lf 1974385) (lf 855785088431357984) (lf 1974385) (lf 1974385)) (lf 3506539))))))
set_option maxRecDepth 524288 in
private def p30948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x132c51084051f6d3c8e34e85af04260854791477790361dda826c135206d1dee3ea877aa09715342bd50498bc21f22823c5e10d7141162fb862aa0871ff42cb50418bea1b1a81fc5f704f140f634286c6a0031a7433082bf05824004263503b8d3a13043308354904b1b8c412503988aa182a7ebc69307fa170c7eb46ed8dda208c35150378d3a083c1bc8350a06b17b45095033841e16c23e4c6930c6a1f247f75023826a40a21c8c69d041e0e442fe9022a05f176c8175031841240be05582408f931f2435c86ed0c62208c350502d90661f227f7c693096212bc2c68feea0571a4435f50278bda1afa7acc69d1eb13fae2fa86cc8fb719fc35e46358d1e20c441a86ed0dc6208c3e586348dd31ba43ed4fa580ae3e941974635896212bc2c286350d413ec62f0867f0d711e065068759a01a284a372c37b0dca16bc34e813506a11b9637286e7826a1a747f546e5826a083c4db878114421a4c0499027146617bc81489f50cfe0dbc360883710721b94373876d0eb20dec10789b7204e28cc81489f506de19fc2f781fb0d3a0d3c154817902f60424057830104be0c8c7d850298d3a0ae41c6834ea04f16a434e8393204a195c1a750158b8a405435c50258d3a0e4c36747818d3a1e0279ac69d06a5024e0499025146616bc79a47559f5a1d52812c0930b521a741be84e90d9e1a1450d50238d9e0d3632b834c8127286c0498a330d0a13a434e83930d9e169c509902109d62882810c69d02963fa280fc68d02320c82049c69d06f6024c1a644a39006182a24ec4a30caa127280ec5ef0d2219fc1b786ba81270afc79a809320373f1c5104f358d3a3cd450950198d221a843ad90178d2219f42f386baa02b1d6c35340939426102420585af0d3a22b44548093005e0b041aa84ef072628ca809c1ed03ce14da808c51b0a3e07227dac41f1f6a1e9c31f87fb8dda1fe42cb47578b2e096c3fd88270ead403e2cb882310661fe23e8c6e90fa140362e184d5200d402e2e290089feb1a747fa500989a6401e2788691200a1a8441186ed0f9220c47a7500589e20ffc2f686910c6218d435c846b0959400e41387ca829b102c800409381260534800c409005d3ffe2038403005d3ff635c846b88d61f2a7fdc4570c153fe61b3836f13ea0ae47a9c69d1ea53efe2ed8fbe9fef115c3034ff582720d4a7f9c55f0a853fc63f588369fdf18ec35c4fed8a3a147c0174fe38bae174c5188fe314493fae1bd83509fd311dc27a84c69fcf20ac7f2c80b0f553f8e33386a29fc318247efc825104e20127eecf2910053f6e1fe86911fad3f6623984d109593f5e41a86e30f9620c4376882309aa1a8431a84ac9fab17847e9c6910d753f46346811906353cd627484f114421e0650d814b1e691d6e7d688308a8b0ffc50944478a261e043c186e30dce1d5c3f487fd04c2151422385968dd71bac3ad4fcf86ce0e8a3f5c81d0fd53f360fe828704b53f2e2d48599047916962d485a506993cbe79785969f933dcc5124fc789e2284a7e2c5970f9e3f0e40587fc9f830a8411e4fbf8156090a7dec2af06853eee2c385950c1609342274fb984060abc1a546b98d221ae27dbc4d714193ed6256841f1f671f2441987a69f630a0c1d14faf8f923eb641988229f57202c3ac4fa981da041a7d3c32d00ae3e963bc86f590021bd27d1c2bd0cc603e418d4549875e0f9a136c04f0a9209b40e442f1807a079c0c381b285cf0b9c32782f09f43013c0f48269038d3e7e4108730825f11dc260412d825e002c0964f9d81920602078c0f301e2198a7cdc2b306993e66158831a9e3f1a2c78f4f9787de11a27cac6570cc2126a7c9c03b024201d27c8c187036206bc33b82ea9f1f061c0d84f8980a23e227a1c35b1e853e360278205040e07227c5c1e903ce08f27c4c3b507c93e1e34e82090b613e160f083269f07003400081dd03313e0610285db080a16c27bfc3ef08d93df602883f100e93dee1ce839b1bf53de61fb861d0af91ce641087389eef079c027818703951e6e40f879a9eeb17f41c386c89ee71a5c2e886730d5d3dc61fb80749edf0dec7b341498f5a165c37487fe828b05140a4802e9edb20cc3bf4f6b8d220abc33f834b1e8e1aea235c6e310691196232806d08d53da622983fb083d3c8679084c69ecf1a7479b4f6586460e8a7b1c5d904813cfe288866f0b823cfa7b0c2b305dd3d7e34e813506f63cda7aec17904de05da7adc0970322090a29ac5190a693d661a783510c9e168435a4f578746064414182289eab1a6c20284c49ea704d41a74f51823205e27a7c6910bda0ffc35c863b09593d3634b85d7080a1ad432684c49e970f1c0174f498cd617141ae86a2868f1a441a34f438d223d0c3768823068a1e043718835068f1af435f86310b021a8a1a2c3450c6e0d1a7a3c8351e8b209c3c04f438d221dfc41883450c7a1af27a0c2ad06853cfe0cb852a868f0d1c2c386a29e7b1a741a64f3b87ea15f279cc6910f921f2c37686e3104620d435085810d713cde10483509e671a4435e88350dc61f2c1fe85c71e6618fc2564f3588ee131a799c6910bde07f435d8f318b2e20d4797c8270ff53cb61c486cc9e571a4c23984d309593ca641988309e4f1ba441d4f25898a19841a94f23898a3c8623e847f005d3c7e28d85fb038a156a2bbc6870d9d15d62ba80730aed) (ReplayFast.packedGroup 6 0x4042857c223043e337a36dc6db002542b604885b0a1570fa428e83b70cc511ee23c847b005d42a6708850d1dc5429e2d685ab012a3fb2793c15f02b6021c05645438bce150a3dbc6910bda113c3608f270f6d42961da83e6a147012c027827aa14317040cb8228a13f0fec229844e95ff19f457f49e18bde179c4f04ad789de13b456b509d80ba007c0d9509b809a013c19046ed8d1e1bb284bc5130bd61a0484b5099840642461b69090a12f06ec2a15095807200f48498845112a0d74425509385420912848c5ef0f6b1a3c3da50618cce16f4288868f0fbe1d9c411852b05ae12343544e378cce16f4351c68f0d45366e7248d9b05f638da7d6c76b0ea3202c3a846a58d1e1a927a0c2031e811ed63518fad20c11dfe40587b48ddb1bb43bf508f8d2a080c1b483429ec300ec01e8f60a11b3eac3c1508b832e2fea844c1d3184d41b68368056a10f099c1378354a10b015c836809ea1070f0473450818bea1b2283fc381063141f627c9040a0f73ecc20c47e590161f9283cc4cf09da4052379c81b0de6015a3dec7bd00ad415e02b9057033141de3f1881d105141d608f8074a0e709a40e4471b903e1c6a409c82710261912838cbb505f630aa832d0650e3d1c4e4108712a0df25c41ac8982a0db2bcc378506b81c60432569c4eb09da2b4a565caf509de2b2a557c4cb09ae2aba7cfc1810dfb3e7c37e49c586de27124dfca3d137e299a834c8370edb20743b650678cde205640e88150c891c1e40f8706a0cb206c3994ad195a22c1a831c36914cd2bce41086fc95a32b44579505f86d626fe1b689be908b0d6c1ac8844a0b31bf4410871c959b13c456650578e721bc23dec6f310361ef2495c04b05011cee40d873a925324a4495807495a313c45684fdb854a0a8c03a4f378bee09f2796cf2b0cd21614350483188ee0edc1f247fd9fde13142d8847f08fa082c3fcc207005d1f4e09a8f368dc70b0415f8ffe8d571e1c3ca87d28b3b1a6434185f90d91151634a836b0fb5107620e8a030dc628cc35585a10b3a16641be834d869a1b2220ec5451462175c50690670a8a28c42ec896d0402174451285110bae28342e58a2d0d2a16cc50985e308aa165c3fc88330fbe1e9c401860b0cda0f04295822108391fb63ee87b68d771e543c345458d76151435fc7fd1465151635d84e90a8a25b42ed8a0d0b9e28b42f086bf10621ae235fc54512da173c51685e10d7613a42ed8a0d0d2a1fb435f8831906220cc41184db20ad1fb633e8a290cfe27d42d0859920b11aee2a2896d0bb628347968a3309ba415c4158823101620cc3f688310d7618f47ed505986ce0db44db81c50f570a5413c46bb8b9e28b42f085d5144a144434a85a10b321aec1b3836b06da27d44db82950f5609e27edc6ab0a8a25b47968a3320b222b450d8fdb0cfe27d41c08119074e0a5414f817902fa04cc05e4fdb8a8a25b42e78a2d1e5a28cc2f086951fb61aea82cc36706da26dc82ac295074d406e14a827c9fb715144b685d5144a199c28885db141a1a54418883710662074411881520ae19142388fda9e5b1aac2ce85991e593fce3b78fe390161fb27edc59f0b3a132426a84bf144115162a2883310460d6c34a85b320ae3f8c26d8a0c9f87165c7e187828a8b151451081370b3e16747f48a1a9f7b1a541b58fbc8a8b1dfc100835b0d2a1aac2ce85990a8a28cc3fe86cd20b20d9c7de89f48ffb13e450d454584021a5481a87f90b661d6450685d3144a14442a285968f5706e40e28ff314511aae82a8a330d5628843d58a2d0b9a172c506875914611eae82a8a330f561aac80d47aba0aa28cc2f086e314061a442d085990f561ae435f8ff90cf619fc1b3836d145227d450d89b7038a046413c83a1063d1eae82a8a330dc6280c34885b3106220cc41187ab141a176c2eb8fe312da0d6c51847ab9072202c3fe9055146617843558a210dc6280c34885b307fa3f6c51885d10bb228944b685110402165a355d05514661b8c50187ab0bb225b410085cb145a17842e88a250a22175c50686ab20be1a442d983c10cda418c22c906510661fe42cb906787f6284a832c5110fbe1e9c29582250845418e5128a0d078222a476b83d307e63b7422a8a128f57415451887ab12da173c36c506190621dfc453c6910d7618f41a147aba0aa28cc3718a0304020d6c82f90571056202c3d587e50b6622ac453866920c216342c485e10bce28b42e685c9141a28941e084190a4e14ac2108569819a077c2b487f50faa1bde37b8056a0c3208c419877f20aa28cc3718a030d22167c2ce8a1b20c218f41a481251fd1418623b883120aa28cc3718a030d221ae435d84e906d627d408c868d093d417e82f84771435417e2ce84c90b3e04dc262505d9eda208a82dc609050609e282cc59d0b320e642bb50578d2a16cc35086a70cce0d6c51285d512d941562ce85990712286c27c86850d9d414e0a09036a0a305047b347af90661eba7fcc67d0bce1ae27f7c5ab0cba13127dbc6351fdd1b8e09a86e3206e26da792c5cb0dae1aba3e5c3f500e91b9628d85f30b611b8e3728093144213d450d43538d3a3c8c1a98f25057e0b040a6409388e6024c7fc85ef0d22408c4fa867f0d8220d437187cb1f6e15142564727903e1c9a827c7350deb1bd402b4fb789921a7445688a9099628840a58f231e4a)) (q (ReplayFast.packedGroup 6 0x45b60e28320a2d7170c35351698c7616342565167907620b481586bd0b0218c435051658572198a8b1c5d90d5d458615c83771e79457e0cb866f0a51457631e86c0a2b70d6440b45a58cd21a921a6c6d306fa16941a686aea2b319d43575157857607228aac2050481454e102827ca2a3032404f514f88e612ba8a6c3c10a5542f633b90bca2971a843ad86bca2931a2433151478cee14d28a2c591095944ce33585c52265450e2ae9096a2830214017513f8bfa443a89ec5c50d4127762f789dca2530de4894513b8cfe2cc289cc1ad0a6d44de7f89096a26b1a040dd90971fe73fcc17f513386ba1aa2898c5130d022052897c2b3069d18d631a86bc9f6b17c47da512d842a0d42895c55d0aa944a61078f8ea24f02ac2ed9125840a0a5412051238f12448638a8100a23f1bc4411511d81a2413e8278180a23716bc120511983d6073288bc4b1222b0ffc572434d8b3216841a645a58c8e193c2d286c8a2270acc17550c7a18e1b3a888c39f0d9d443e1c386cea21b1c4c377510b835a175429e51098cd2424c7d787e0a20f16143505105880a43aa881c14121f944062ec86b4a1ff082479e50fd880a138426247bd8f7a117a87dc835104a1a8287cc5bd0cce1a8287bc4e50d6943d61048f8ea1e7068c11e50f188e64392877c3b307951b1e34185f90d8d43b61bc90c0a1d7176c0558438a1cb19a479cc4d3104e3ce4256883521c943a635090e78b021ae2872c58d0d71438e2ae83d50aa543863e884aea1bf050479a50d78aa615642cc85fb1fd2435c0e350dd8eb61a8a86dc18b035d43660a08352a1af061c29b50d5875e0f92869ce2b1c46110c69050d183da071a867c66921250f262e983c90a6943364098834a16b174485a50cb83f215e2864c2091e69431e2d48350a18b09f413f820d0395430e0ec86f2a183083c79e50bf8dee1d941484fbb8b7e3eea85ec1ad05d142ee7d786a8a173171435450b783ca075c2a14827a006209441350b58ce614d283ec4cd20f942ce1c386cd8bfa1b32849c4db210f170c350508589ca175c359507d87fa12b283cc1ef036d41ce0fb8578a0d711cc821c3ff0959405614f829b00e93f6637b876505253f362e184db20313eee1e085269f73080c1a54fb583fa1fda7c8cf2f0fd13dae3e884ac8fc30ff43f044478be2111a7a7c6931f693d0601890848ffb1a6c3fe4f2d8be23eea790c68f202920ce3479078904f1a3c79648218d363c8240fc03d1f210d163478344869b1a641a6481d89e23d3a40dc36b1ed5150e289854290331a7484348178d2a3d02408c04520d5202e34c907c9013173c8494801809e41ca3ffc5e51f991fce1b48fb88fb71a443ed47e18d263f62293c5110a4d04060198100833700d40cd419d806a06720ccc03503310f0e01b83c2813b00c404e40998062026204dc0310135027e018809e821b0114086410f808a043a085c045021502ce02180b2816b010c05a40b7808602da0dfc047037d070602381c0837b011c0de419f806a067a1ecc04907b10f6e02483da87af01241eb46bd8d221af23eec8270fc11bc641986f080272004009474790021d1a39ec8010e791c0640087008ec720043b1470d90021c323dfc8010f7d1e8640087a08f3f206c3f9474590361d1238fc81b0e3d1c5640d87148f2b206c3cf47718f2a1dc23a9c7950ea51eb63ee87ac8fef202c82147f5901620223b4c81d0ed11f1640e87c48fc720743f147938f261fda3e0c7930f811e963c987a48fab1f543fa47918faa1e423c6c7d50f191d963ea87648e931f543a4473f8faa1cfa36ec8210db91e6641087988e53208439446db903e1b6a3c7c81f0f1d1d0640f87408c8b206432246f9902e1912378c8110c89165e3ff859680af1be402b46ef8de2015a36fc6ef00ad004e36f80128dc31b8400946dd8dba004a858c3c10b7e19b421080970486064429547878f0e1e54852c83d0d81409e348902686871a541a1434b8d2a0d2a1a4c69506911a8634786a08d531a3c35446a78d1e1a9a360c6910d8112c634984b0896b1a4c25a44ad8d2612b2257c693095d12ce34984b28a531444294452b8a2214aa840c0512149410634c9080a063176c818483180a220c23e9c69d0fa53fae34c8fea9e4b1a5c792503d8d324102809c699207909b60f4826c9fd314648094fa980763ea22a4c0510a913e6e34d8fe8825f1a6c0974f8f8d3a3e6a7bcc1e71f1d3dd60fc8f789e9b1a647ba41c7809e071a0e4c04f0391072e02781ca839f013c0e743e980a20fa21f3c05107cd0f9602883e487d701441f546cb8d321b2a364c6990d911b3634c86cc8d8f1a6436346cf8d321b3a2bbc6990aed073602781cc836300f40d844c38d36130a260c69b09810d5634e8354898f1a6c26344bf8d3612fa262c69b0989137e26f8f4c8d631a5c35843bb8a3a0eea05ec04b0179156e28d855a8237013408d40ad807202b2083c03b020d14de28c85368a77146429d45598a3615622abc51b0aad155628d85548aa7146c2a941af807a06ba0dbc03d036d06ce01e81b2836b00f40da43cd807e0f321e5c03f07950f4601f83d0879f00fc1e743d3807e0f4a1a7c69d069d0d4634e83509e931a3c7a445398a3214e229ec5190a791ad634b86b48d671a5c35946af8d2e1aba356c6970d59427601e909c9fdf1a6c7f75011809e) (ReplayFast.packedGroup 6 0x11c0228c1717520c340e552ab8cbe146428f864b06460bac0d982f100e6074495692ab170d4ab694d92c105924a9c5c08047019e3f642ff91e125594b061b28789257f1ddc19752bd807a00e412152bba5524ae68918364a55f16b432f85190a3e192c120823d24ae4aba95bcc770cbe146428f864b058a0ba41b291830f162d6c38092b581924ace03d8098a563146428f91a6a55f0bac0d952ada536146c28c8575254e011c9568b91172e2e0406986051fb14ab616492ab8916318a942d28514514aa69548b87058e2df2954c2c905962fea953cc1705922dfa952c50d18d54a8e0ef81d917e5415e0c29056a54303240688b54a53f1bcc37786ff061f1c4c187529d88620f4294dc033006e2e2a94cc2df24b54a5e2868ca6a52b011c0218b64a527021405e428d8c0a0a32948d291187e0754613529183c60764608528f994a2fac2808be4994b14342818ca4a51b14345c8528b8e420432865c62121954a269358730a50f09445ba52858abe28b2941c70701654a06296872ea4b7146428f925aa4ff3db43b3527d8a4a2f7a93dc049008a2eb293cc0cf1fb149de329865d0a3614741f384a0a4c749d49318be6a4eb14342848ca0a4e7146428f81f3036549c62458c96a4df122c5ef526d8a3214741e7428d84a20a32935caf3013149a6655850d17dd499e21383f307990a7614e81f90c4d499617d8b9ca4c7141c5f252578076495a930c3f301ba10ac237525f97ee149462751e181ba478292ec0dd08cd496e0f881b2a4b30a5c313525781de021c7f6525587ee1884929c0df08d944e633986b4a09719dc89c42e5808a0b946894b778dee1dec7c2453385e249441dbc5d50a690b960248d41076e14cc33b8b7707e20fb46a682e51a792dde33b80471a5601246a088ab1a7a2ddc6a682e5924a349c24582e51a1d14ce7d48d0f009235042458d3d07da3ea468780491a820ebc2994b7783da412a492c525124922ae1d783ce8a670edc0238d2b23d634c4455848b059634f46938533079d15462458d3c876f0edc690454f8926126433143eb83d6072a1dbc0471a5601246a08b7916ee14342818d451a960fbc8de84951f120fac015802d076e15342a785510cc60c4408d806f00d2071c7bf84670b9a189c13192489f5304747d45251830e06ba927c2bf04263cf2868c55b21a2154a926c53d03e614d2750c5d3078e14f272dc5db048533d667a8e5b04423a82925c3a50c460e8a1a9c14109c20d4a924c61b0c2616c20bfc04d009605fa923c14b2002052c9228354a003198480052458b5e084c10a8820a4570f0491550e588e613c487252438cfe3f4a920c405097d48fe0f881b6a47b00a40d9462fa1ba1ae2316c62f0b3218b225ec661096e12f47918354a477133c91cc6a11f5e410a91bc4f30d9d4006263840b20014086810814b0b5e0d528b2c69d22c948d635d883d1fa50a2e065828b01322bcc3af52339fa6163c1a152318d12154a917c56d0be6189237cc7f70df148b63f287cea457149c20c92298f5a1f9a913c4cf20861f4441686a6a44b0ac433152238bc216e422c8606a44308041a1521f830e071a90ec65705d1483e9078838a43706b42ea823ca4331f7440252179e523f4a90ac2b702060baa909c2450482068c105802ea423157c293520f8fea1822906c66b06b21a8a905cfdd0d714826092834aa40f11dc87e51398baa44e2902c4d9240719a43504771a12e06ec3f787710605480626584d9133947fe0618180a3fb0b2c0cc51fb823647e607c80f70cc547de1eb870f8f4a1c3a0e1c20d038647d62fd8278a3e714b436f443d8b32169c21b4435887a167c21a51f1857e084c79a51ef82020c9c3bd8718a3db15040df51eb823e07ac186833a8a5b1c6c08544298a5a10a41e645478a8e0f9a8f4c5a10b5e10e28f3c2df020d479633b853c911f1e94392486f8bf21b3a146c6f70eca0a32434c88f10de0dac43451e381be11ba8f0c42d08dd477e06e846ca3bb042c00881bca38301fc8e0918ea20b138488251db8b32169c21c51d980e601ac23651a58b6e46928ebc68b0bf607142aa51d58b3e16bc11e51d3866e0e8a8e8c5d9239f19d435a431f884a10bc2d84317863e195c18b51cd81c6042a8e5c05506571dec19551c99fc61be28cfc0d5233d471e29883cea38b14bc0d9430f8202002c04c4307861e0c1c33151c38dfe02628e0d1b5013946fe08b802ea37b12541f251bb833a07043a08736a3731cfc38c51b785f606140e051b180f246c28dacaf30e1146ce0348466a2f304048bc810ca36302d43848af3013546be03d809902561c9c37d48a79e523db445351ad8cbe194c18e46418c7219048d5cfd323533d1c1a151a783de06ca8d2cfe10d41468e0f881b08c6b133c2768634a34319a426c86a48f9700fc3e5519f810a02b28cec477093d466e2408662a33316047e951978d261a4458a51958c7a0d0a8c9c0eb0215464606280c31be9463e03f80b4a31b03440638d1a8fab030c2b5c6f70faa15aa8c5c5c50cd21a8a8c4c6711465461e101825ea30b06140cc5183846a06c28c0cb97059a30328bfc667203126562de85c5132945f601f8039086d45ee08091798e261c728bbc5ef0d810b4e3b482d2a2eb077c37a517386fa45ca85cc669217145ce1a783510cae16a436451718b7e45328b7c3fd0841))) (q (q (ReplayFast.packedGroup 6 0x34c8c648018cfa42da2a1c67d0a851fce0f488008ebb1a543f94291818a0a44941875ca43f079c90f426781ae099a172c04305c922ae1f688aaa5270354949486f8d0621ba885c67722154e161f790808a930fb42a44f79807a3de291ac36b246a3ef29aec20106d60d0a798c5131e62405a87dd0fb248544e615b935c9feb3ffc3718ff48ff3139489c413b8156146420287fd087616c409d813f078e1fe29c1c6bb105e1a929c0cf6d06854dfe2b883c89d4319dc0d68fbf1d42082c103802f056e040c177537d880a1384261537ba606154a405c68510151aae3558348a35716042c391aaa17b0ac419890bca6f31a2c2ad537789f221ba9bac1ef035d4c861e59321079d4dce06986dea6270fd4989537180e601c40e380290235451e0d791470361066e0c2819aa15b035c05e82672159185630a8237054d4dbe29881b2a6db0794379536b9ef2494433b83c8a6d3173c31453678dfa3e729b2c25125911d8e01f80dd085601d401083cc8e6b1d8c39a536381b202f2992c0dd26493dc60fb8f70a6c3037c0fb8621054d4d7e2159302a6bb0ad4017535b820e057a9acc02d03614b2e1d792caa6af036423353558b860ff426a8418a6a71a14820535189ca473a7c3d0c91f0e4d3e09e81391fd94d361fd8418a6973f7c305534985620ba29a3c3ef07cd09fe005810a84ef09fc2d48276a68b144c2ef87faa6871ac4359867508394d062e89138a67f43fc2ec864f0d694cf67c786750b421ad299dc83d20554ce615c837721fd4cde41587e50a554cd615c90c0a42316d4908533386623e62998c64f06354cbe2db920ca65b080c40d532b8daa4102994caf325f94c9e2e48536a64b10ac05652f7a5ee042a991c0790182026a990c5d30a6d4c7e0c281bca63b00c406892eaa637103404d42458bfe119211dc23b0b42091298cc10b262f223c1ed53158d1615ea989c5310af54c461ce8e9aa61f15340e5530d87e20f9a985c3f5079d4c260d783b703654c1e1f883e4a5034a040c05305a5e60402981c3af07da0f2a980c42b08cd4bfe066841301354bf603d809aa5f707e403a52f982160cb497bc77b0e454bd603c80c101694bce389873103014bc634386caa5df012437942c383160b0a976c015003601d2187caf3061d4bae022904ea5d30ec41e642d985b206ca973c1f90af50b8e08382db05c6198a045c089011616c2972c5310799471e1fa91c6a5c70964059525183ce49423cec73303010c4e1898fa0813b01e4209809c8f331e643ce52e187660f42557c4d9155d0dc619f8370884b0374212808b015908be07282cb0201089e1138587045d14be29782f0a5bf1d240e052dd805a00a41e78071020d4b6e01681b2a5b3009c05e52d783a606140ce52d583f207c429b52d388da119c968c5cd0875099e0478267017943561f690d49ee3037c7b852cf84d6072401280bca59b00dc37a52cb87e6109c1e552c980fe02ca963c5290fba1fa2962c50d16a94b0e2868c84a577140c65952b9811a3fb295bc50d178d1e2e2d6878aa553013402791aca4df04cc7f64bc38a1a314a5c1d2a917ee312c1668b82977b030c5b9478b84864ac412043658c0a2f921b1c5d90c961abc35a85ad0a32147410c84e507a21e2c1b18bdf06ca05541208b41013e2f944f8c62308c90d963c585d90c961ad42728b7b0a3214741e8926e813f104c066809e86c71e2c2ec864b0d6a16b410c869f0e061e341b189f10486090495882c506c927c60a98bb686c71bfc38a878b0bb2192c35786b50d3e27c40aa8bd916f603941b18bd5170f0b24080436397b21c0c3c68219073a0d8c19f8bda93e327c43c58b4093e31c0c3c680970bb216b4120824325620b143c582190d3e0d961b28bd88f1714642ec864b0d6a139428e83d10b5a4af4357851b0a3e08645c3929b13e2090c0f792b12572054416f81030f1631dc5e08c63169a312c01b80c9256a079437f86f3008e010460b90a704d607223c5c5d90b5a27c41218b8725621a7c32586af0d6a07bc95c82df02a20b1428d85192536147c10c92b7052a0e7c1b281c90f121e2c3bb870125864ad45de8bc325762eea961cb49169e2d1495dc1e505ea0c9a95bd2b717914ae632f864b07420baa951c7f50f9d2df62af8aba93e3146c28c85d90c961abc5c3929b0d6a139428e83d10cbe1a7c0a98155046a43245be89f0971314645124b7d8c96197c17785190a36147c10c83a1052a0a6c1cf81c921122df46258c59177a2fdc92f8c4d059a0cfc5004b7da5524a8c5be8bfb17122ee2951cc1717762e2607292ba96fb461439c873b0eea1e24193836505ea317a4f8c64b0cbe0bbc28d8519253614741e886530a3e2df45cb8b8b0a4a0e8414a829b073e2e0c0e4831917124aa45bf82f513e14226951908918194aae1669184a537187c2ba4b878a32176432586b509ca14741e885ad257a1abc28d82190d3e090411e8153014205549568b870dae15d25c3d2ab170e4a4494d92b917062dfc5c0925b008e033c16286f30f120d9295cd2b903e2122c62752b98a32147c0d982c525864ae407280e317354b0e0268fed01c24ae2960c7190f1a0d92956c5ad257a197432f85190a36147c325804f1f16072c1788fed05d60c3407d4b87a536146c28f8c771862312c5e08b8703c6033c0f8925b01ca0b1408087170dea) (ReplayFast.packedGroup 6 0x15b431354918be20fec3fd548f8bee1a6c2e6820ca81b0ffca06548d85420e9aa45c29904ed4196832810ea91316a4120524189c24902a43c5c90a6946668cc86a0a90b0a841d15483878e0eea09fc13f0816131aa40c5cf048117a628985e8a8ff16a4817509186b608042e29090a20f400c4129107276551f62e2914aa8f705048144b7783c22ddaa3ccfa902ad51de270939aa59f05ec96783a2a8eb0d6c8c5538386b24e0a8fac205052a47d2a39cfaf28294ebe2da87f68afb06bc9d7857ca59f07a496754718c9614647bc82e8a8df1a1c1c1932aa8db0ae40a090c8a8d71a3423b82bd823213d424f42bb85760af2a32d465246d04be09b812e87630ec497084c6a8cb04dca3254698b5e102420592bd005d519e27191d0a8cb169c279412f89ea04ba99ad3d5266913ce23b84f3098d518e01e803b05dd48de3429236a8c317bc86e537b8be64deaa2fc5130bd606ec3ab4ffd9ffa1f829bdc56d26f614d2a2ec7d10fc1362e6c5848b1e11516e278906aa28b20548019144a8b3485c4114f818d3617dc7c0545788d6410a320c4e91ff1164e2c98640a8ab05f40bc9453811a02f29c1d383102d51461ff8fb4a89f3b642458d78a71f17dc9c7544d893e127423c83e6a897144c1ff85e8a8930504897457789ee15daa23c4f90d955116343839920814f3627b839302964f32a21c56d0c51409634284f92049510627b92d3826e4df2106c40509c243f47f7847d08fe08342d8517d80ce00fc01c806125a645f2a1fc297040a40ba2bbc3990aed50f61f983d2a877025c11d543982ea1b140bb517b81c645ea9ded3bd21a150de9ed843aa85b132ca1654358bf2154a0a4c1492699443e34285fd221d50ce27c86cea21f13e488753d5807e00f429e5335a66a4f52a18c393284150be1c987d2a85b13ac835542b880a10e2a14c121020d504e0a0820f2825509e0bd8fa9233e055aa12c56d23ad508e04b815ca84304d4897541f9f5e43e2a0ec4dd09a62ac2a0dc5ab0cc5053615a814ca83344e433154178ba610daa0ac4d3229d4ece26993b2a8270acc79a54118c9a13129fac3c127e9503e1fd87f6a81b17c43fb540b809e01442ad54098b5e08fa3a3c1bd0e8e1c82a03cea115814f7623993dca80b4004864540383761ffaa00c18703914ffe2e98534a2f745ec08553fd81ca04029fdc033006e123a9fcc5d30a710836108820d005d4fde22a934ca7eb123c8b780fd012e055a300c3c10cda14441fe84d10b721f947f287f71f76180420c53f3872a45b29bfc67726fd4fc608182e6a3d302ac8f4902ea7df48a48b753ed88ee198a2f4c5e90ff545be268916e857b0af401753eba4a20aec80f519b80520aec8cd52198bc648629f4c59506914f9e1e78434a7cb071418c53518bae4d429f1c06f0afd486622a8606a257486430346ab8d564f2239fcfab0fea096c30481b922551b8639f86e0a7c317e43418554a7bf03bc08353c989a24f229eec3ff09654f6e2cf85af04854f6601e803904750e5e2fe83970aed103e207860aa7ab47949ea8536a7af0ecc9eac3f507954f4e06d80aca7a3171c3fb53cf8346090a81cc5e32071491692290011e693d2e33b8f4aa79b0d542d485af0d9e195426353c988e64f229e5c5250c1142c63f28fe521614f261fe84b2a78f486430443b187620f429e2c5e50c114f0e0af80db1e4d3d2e2e985351e9614da99ac1a7005d0e2e1c59334a78349349d783caa77f14dc29d83ed075e174c1e553bd80a20f8c01753bb83d607229dcc5a7098d4ede7e284b2a76b114421a51f5838a47d28b6c68b22d94ece23984b2a7630134025817c87730ee4240503ba07616bc261457d8afa14da9d7d24d00e60fd49d74fe99fd207229d7c1af0a6d4eb621a8439007e3ffa9d5c69308e6204a79dc5371e7614f27a5c1a71e95493629e924d035d4ea6107838f06a94e9e15093a58b9e18aa3b7c203055e06ec17f825b1f561dba9d1ce63044a33ea90ec647243943ce10390f2a7431574304539f815605727c4d1d71e3e0fc44188f8909894e762de86670a51053633082b7029a131a25fc4bf028a1304261847f081600ba25fc47d081212fa9cdc4050156176c21d5399856643229cbc40908160514017810302b54e560fc857ea72707f4850505b8bf6475c0e2855d20b54e462fb8205052e173c13c82f104794e06411858f27014e3e10285cf0b61469e2ed8e5b234e09029c6c137098d4b1e2da855f258e4e1a9c5c35d03fa0a1c7a490a1105f1d4c41750dda1ba3f4a7f9c68103763fcc9c35389a41a41748ad53878abe425a9bbc385074d4886156835724413d3e1fe8f4e9e631a4479850fb8b6e43ea171c12105c54abe2cd92aea55b166c956522789d6489a855c051215548d633f9234a6df13b453d51c1818247023b8c6810ee119062c48640903f079c40f535d855e4d72921c5e1248518560fb8614a6d700f49b5476387e61d8a9a4c33126910276063809ca557074c95552cf81ae4b3a14ec5cf053946c606091b0a3db07648f651fd83ba47f2413c4d3104d1fe62e987f8a6271a0c9bb530f83e64c4a972c1f326dd10a61fb8428a38b07cc8e242d983e20b62941c3f525c948be0f6930ea30b074c8c2478b8b361e2a8f3c12123cd151e1f88546a37b1724917519187de46f28c1c1ef230546360639190a16f)) (q (ReplayFast.packedGroup 6 0x209486791031569441e33b912913b256c4332864f0c8e134c1bd90f51f1e0d3c4cf85a9024a44f48838823106a40b480e941529be2c82ae3c67f29e95716867902f1569551e3239546ab8713dc89f55bb86620dfcadd55c187e207cc2bf55bf8b6e4812aded3c91f5e433aaddc64f0c8e4f92adcc64f1ea556de19387770f3956d61be9448ab6717dc14c8628ab6319dc33a8b1eab5f0cc4a5155ad8ef20c9aad5c5ed09e21ae2ad4d1271359274e2f185e513a5569e7ee8fd2ab4b157c58f55a38fc248b48b85481854240ba8b3c2a1290141f62668fd722ce1af43e8863b20f956862218db8a5f70fdc97d559f89c61acaacec6d32109566e0f2904ea5e31714902439987324bc2accc111066a0c6aacbc55d22bd565627a9240a07b1b5481e5593899e43e2ac8c4ed21e1563e15586711025563633f8ffd89da3ff2ac5c4ed2b1340acac3c8271069098e0f4818d04c6071a82bc1d320ad477638f874523b93e4603c80b29d5335ac2458ea88ae715cc3e5472d9f22425a009c0130e5a04a2a74d13306ba065ca748828ab0b1574ac1d39d20ee43e2836d06d2569486e1028297243556061fe87f6aaff161c35154d188065342a52c519294951c632f9470a8971a4ca2554ab872652aa8a6c66d22994d960629364a9771b54a5d54438b92510a8a4c69b229147d61bf91f4a2e319b48b84f5386f63d4a7ddc66d1f75457e2e0915eaaab172caaa42d983160b628f9c04723e555f6035846eaa370a54a8d557b80d615faabcc3fd099a107aabbc5cd0c4d55d62df9552a9770e24a5d55738d1217cc31386250aa60a941f08466aae3176435954358d0650d29cdc2a1273555be0928156853b0a8414e556d86ae26c29dfd21f277d3fae36a8feaaad71b541c48feaaad313dc273556787121b22ab2c64d2ac704dc87e556189ca527aaafc5d7239d55762398af4aab717449ea4447888e1d72a32c38928c94e6e81785a92735554e1e09552a8ff4f6434d84e128fd55662b68538aaaf0f048dfc82b1fca554a851c1371f3610242d385af0b3e13d423b813f05424af48df90a321e60e14a83802eaaab1b5c8ac414987f60522aa9c4532699554626b8ac8aa9f1fd47fb554d834a4752aa5d05d211d3fde2f18ff6aa930da44dc554787124caa989c38926255516055823aaa870ef42ae90b4aa831b4ca23c6850712511aa9fd42d15d9423e157908eaa7b049407e815aaa7704dc0bb517981c645e2a9cc203068540e62dc9038aa6f138c0975535875e0f3292cc5cf0bee4962a99c4510c5154c622c85b90c1554be2f086069313135c4c4552d8192413aa95c5ed2041531e27a94c6aa531b641d354438be6510a39ac7350301549e2778a9c8dc300d437092d6a81f170ca0755258a2216fca905523812e3da2a90c6950bde080c3fb551f8d2a08042dd87f6a95f0abc34a84cb09da11cca57551589de409aa2bd51509e2515aa8ec5d922b1546e102823caa3308142fb829704f1545e1c28278a0fb13b483e55158bda13c436049d18bde2742a89c38502f153d6157836b23561a8ca7a90dcaa23167c2d38626846f01ac034833a846308c411b85b093a317b44e8550f87563e841d2550d8be6155a8e4c5132392425a091c113020a0ce4091550b8ade1a242f983e10aa54dde14c9376aa1305dc0bc838525254cb62f7932caa0f04c408b8178aa0b028c099815caa07028c2038438a9fb174c7ff94fd005d531e23b869b0d124524a63849aa98701a4a615501826e056aa7fc11d023553f61e38432a9f7408441c54f98b924cd633b9334a1bb46ac86e54f788e6160aa7ac8230b1e3db47de54f38406533a8a4c51b229153c60d6910b086208ea918c5fb2461538600e94e0a8b317d4a2c54ef854240bc2d49458a9db173c313539b8b9a0a84a2c939b0c4d533e1a1905d0d51524e2f99492a8b3173c1508627274e0fdca6783aa8b07134c2c15199820e01bc0d94583a332160c2c494590d4151fea3f813aa7370a8427080ab205e4e6c40494eb840e4b92a74c76905a146fe9ec813708ee13d47cd813f0b5e10248ea824103464a4c0bb804d237d539e270939ea9cb138c86c502586a216a481251db8b32476a80dc5fd2035538e2db86a0a3b7476c21d83f308d9538602d8106a9bf13a436754dd89ee1b3aa6dc6d529b304d48b954d783ea3e4a87bc5d721ed535603482a6a9a70a8481854d188c20f1421954cf86720cdc7ed807508c618aa88fc511223e43e2a66c04d009605d2169c2d31051532e14a94b4a9931b4c7b954c7856a05341f18144a29311dc8a454c589c6527a14ec1f11f960a72a61c11328a95306801945aa1c70fec30390e308954dee2e5867326f552fe08f811aa9271724a4954bd87ee119a87dc5e121f552ee27b8feaa973138409754b784065242a5ac205243552ce2d3938ca9631a14a2354af8a8a451441b8589102952b6100835b28ea41741a153d18d2a0804810c3fb27a140060a584f5200240828ccc68f1026205441a8829233152ae27b9246a9530464346864d093d4fae339853d27d64932a53c5c10b2d451634986b9106e451441a54a58a3615d465b527f855a08040cb834924fe0b5a822c2992089528e1c08fd0a94320543e684aca93f172c36b86b2a93b3de418b549b9eda1f7aa4cc2b106620c62a4bc2110501525619883a4a927) (q (ReplayFast.packedGroup 6 0x48c61c283a2a42f1d6c8154fd18b7a48127c0c569088e16f49028f81104640b49189217104640b47c08fd1026e2c52995c153086548c67e88b14a42f3e0490b8ac70c9a43f290bcf81088e15a426c85bd219e20ac7f2955315d53a761108e9ca32b0d6ca7a515d86da40aa8a6c9bd06d6270a883c0af0506461a87ac0971011437e8118a46a07b40ac35e858f2329406e1fc859f0b7a0f049aa84190aba54ca0a4c3c102913f9e101940c9f03551c15e4779878216fc26b87788ceb0df499545698cea15a459a8b0309f219d415e8569166a191c81e45698cea15a4adc8a968f5f11cc1e084d1091d19de2e78fcb0c5515a633a864f220e19d458186750ad227a42238665203a0abc33f8511107220d47a293ab0eba2c4c0928f9b07f21014a928ac48ad319d457484ef0ad2409c33a9129152e193c33b45698cea44a454b864f106a3d142b4867786d6441a2b4c67522521ebc22382bd0cee2a5c7c08b13128e252c2b48a63055e0d2c092948e9f032ba41ff85ed0d221444a1687cf0fee1704ad447af8cea2b1422385bf078219dc28887ae8f931a442f683fb0fee1e0c41c915d06851ebe562869109ae2ba42f6877988a605222b4c6750c9e406a210c3fd09a216fc1e086910a22568c3f087cf0fca3f943fb8fbb084210642f385688cef19d433b89ad040207f454b912913d119de15e86750ef227a414b85cf0cee2c4c2c381fb088e08f41208191012e1ebc8178ac48f5f0f049f791708ef319d433b8b13099619d43bc8a630cfe080c54b90f506ce19dc589847328ae2ba23bcc67504062a5c1c690f48cef19d433b8a970c9e07ec86f46778b1e161c33a82bd088e192c3248203040227a44d68f81271e0a5c562867714c619fc1b591d50322453490b87de8cef19d415e820313d208044d6829706620dfc1d145278e7a1de215ec2bd0f921ebc56a43b1876244a454143b186d656bc52b42bd857a13a432692410f5e2b9422385270d6e19d436c82bd0f5e13a433b8aa108ca0f0422c8f05026e0ec222dc45b0846032c30547af8a4e13bc15ec6752462149c15e84471fce2b1426b87af15d13f9eab28fe6a463111c15e85b5240a149c15e85e110463ca47fc902b0d7219fc9188afd14a256ecaab836d13a948c629382bd0bc2208c79486b90cfe40ac1b3882b0fea3f9c35b86750db248c49fb84470b6a11643058283074d4fde32795af148548c632695949fcf149c15e85e1088e16d43e48675162648144118f2915e21f2429386b90cfe295c32795ae9e5b52cc521480d8b6a13741e08fe7219d1ebe2f085b50d2214441e0845507f64fdc0a487a70f5a3ca43d7880d1ff21ae42258f2d165219fc1ea89e91e3e298a15ec4470cea2cbc2de87c91622149c3268647240a208c7948ae50bda1ae4580867f057a297a3e4c527088e48c42de87c909a6209e8038ae48f93149c276852724621784413883520560d9c22385bd09a61f2409286652476193ca39834f14ed48c62938691088e144433a8b2f0b6a17842768ae907fe115ca1687cf0fa22c0c3bf87f50fee20ec2258ff71e5a3fe41ea855d13d248c4594507b8b6a132c1e083fd0fc2116483d54af8cfe52baaabd02314f9537e1c09494a96756bc55254738a4e19943278ae5159e56bc523836b21f5507e2f0902aa47711cc91d54159e9a27927f3cfe727ed4e1ea399204a6ab13747dd90770d51160e41590f88a4f111c28886750c9e191c2938b35165e0e242da8ae90bc6115c2c18b1309ee44fc43789e91652157c7fb88070fd64e1c883ca63203756bc58145838d260ffca1684eb0f9e1dfc3fb844f03f602bc7c78a97040608044f4901b1359149e2c19107088e50549aa85bd0cca11cc269852715ca13ac91c452789a60e2422385bd21f220ac3f287f5283e149c27c8acea95b03949824527888e1994323913f0d9e21bc4e785990b4e177456f855f0a4e182430383bd050e114421b80ab131d507e269844721f2208c816942ca82b16f45888ad5240a115c2f1882b0fea181c2af8b0f26262bc29aac4470b7a19d45579355155a2b54aab9204a6ab111c9aa84d3283d4d562698447282a0f043f090f910563f942809354a82b50b455053f588e64fd2883c583162a134c22390f92207208c8168fd1a85a2baa2c1c5831fa213d45824fd1888e16f42c1920510563f9426c864d1fa2554c9208ac69fa32bac2c1c64d0c8e0e2427b94b30d9d111e33b844714b20cc432783811fa22be2223c6772b6219948818a89055e111c5858473220e2764a0a94ad16420dac2c154ad8cee441c4ec844716161994ad8838509a611cc323913f265613a456d8b1d0b6e48e2a0ac6770cfe2c848878af8a20f19dc883867f0d022c8458b931315f1441e33b91031512080c1b495b1088e2c2c2698473055e1a3c332864729ee2c841c4932b15b62c742f883ff0b6e1be491c851309d221bc58b44478cee440c54495b10c9a111c590910713b240749968835024a209487e90cf1569441e33b910315120abc2238b210cfe56c41b594ad133e081414a95c510463ca47e985ed15b5111e33b8647088e570c4ec44478cee440c54495b10d1e1934323836904060e2427b94bb15b61b3c4378b1d0b4e2c5c2db84c70d0206ec0928446a20719dc8838b0b220656d459051038cee44a44ec9107161656c4326901d106a) (ReplayFast.packedGroup 6 0x297a2c2d13b2b1d083e10789e5072212c459887dd09da4cf49a883771582297c266913b1e65083e8948391041e4d0458e8219145a065c1bc8391268212c459887dd249e3cf40da864f1cc243dc2668ac089630e44ace84cb09620e4456087e10f9e3f945608ae52aea532458e4391872212c62758ae487232cbc2678643145a0e444d384b116621b64aa98a9106b2561c1b3836d2aad12c62588359285e2a42258c4cf0b0a2a44104837d06a2049488a941b0961161626785a5104640b436189e504064e1c2c28f2a8d87443c58043918c8628b459784cf0b8a209c2679133104617141c88a9104024e1a1c8d57f13ca0e1c267913326ba208c816903707221b0c7f8557f899e44cc415835d0b8a07f4a0a8ae4aacb1f7454854158d26489c31f940ca70f0e24ab2535da82a1a145804643965e4d744d385c50c862a44159957f06fa0d3c0929386aaff2cc4aa9c7dd2afd190e9ae89a7165e190caca8b3106d6554c52f5595965e4d744d3864306ce0d6c10085c5099e16944119565aaca21bc592944b15c9190e1ad8201099e1694411902d1eda0d0c321904315c9561e59888130eb61692abfd5871025559627c8b00a6bb2cbc9ae9564904f209c5985565899e11cc57286692471555e82a89e4a6bb24fc49d85bd0b864d72846c5eb2119554e9df8b00aa9f0d6c100836d284717bc3da4f318bce08042e38f30a8373ebc2d2540783ea0a9a8d5c2bd217a4d248d58b1ca6bb501c58e51178caa198487ec3812b311e663cc83da868b1f741a28a908fbb41344f2836f2046297a1a2c83521fa269c1a28201106a3d1441c875126a213945169341055a0d5c58e83490b82065c092942304591d7684286d3166243dc32687dd26a228b41568813106a3d1491089a7224e27943ae8fb89027409c57247dd89d213b49208b108ebb049487e80ab0fba1d7459747dda24e27942f794e72b162c421a2c345165d1d76272815c868b3d14334834506b61f744d38a5f224e2794101875d024a204a1a2c825222e269c1a281252afe204a1a2d0fd104a3d141a25117904a080485c881309a63cb609b8b10902720944098a5f0fba3cb48c589a69e5b20947a28f2d145a0ab41a190fd86da449c4f24f2d927e24ec7508e3716391f7641287dd127e24ec1ad8359134e28b419885db01560af415890bd242a0ba458e8191034616f42958fff077a3cb421d48139e8a1a5449f893b0cfe0abc7de935d06b2269c5168ea1163a144440993ab08e243f45884ff1824a17f436784e902822c4426791168a87405c7f8854287d30fbc1f45419857a1a6c2d5840b2831131e34d941b098d4d0e1ab9342a82319f436046b1826e138cacf859f28221ac2aa3c38520a94ebe28893aeaa671b4c35746ed814610ea211c6ed0691106e2118585083546a628d85190af53e067c088229fa7433c83b91708f6b1ed47e9863723513f4e7e986310f694d761ad935ca4870dac92155258da65472a53c5b70d4548ce33f9232a60f144434a8201294d15562e59158876b156c2aa83b5260d42361b4908f0376423412d47ab840a1eaa868c1f303610afe8f8834f06a2193c32b82c10b4216a410a924d21a20ebc0174213857e084c1aa54b7878e10ea257c4b1095e163431d86c08f5717f43d55485810e00ba8bfc5bd22fd4fb634d93eca7034d04a4f82bd239e4744198859928ae0ba28d5c19122e11e1e321863b06da1e1c7dc50dda35643749c086a29ea313d47a85473857a00f401d82eca8af3de42ad95c10aa94efe15895aea59f0cc4a4c8137259d435e2b690d7277e15523bcc5110ef100260048198a0af011c82b5209840648229dcd3b90d9d50de2ed9436a7ef553c41545838fee160a9f7c5f321a10ec628883b0a71f1a54a5b53558b7a48ea7dacfb51f75437e41490cea1470e041d1501b838e0cdca87500785e6487a7dad077219d3e06794901c9e5b132487c4569845a032c114432b86561c8a260d42d088f11acad543b18b823ed2170c39b0c590af68518569088e3e041708e3710463ca42de90df057a133c80384ed1ff2151456f95bb148d0af68518569088e3e041708e3710463ca432782bd15aa13bc81383b115e10af632785691f02111c1708e372146437c15e85f710563f942de86650c9a04dc87e9355098e13042648f2d15420a6480d4f2d90463ca44158fe509de554c2a28f2ca6ab13d42de84d9159e20ac7f295531549437e3268447057a15a47c082e11c6e20ac7f290a30b7a44a414c84d926a9428e170864f2146437c7a9938ea1bf15a42238f811c6e208c79485bd0cca193c84c854527ee56bc4ea50a38ad2111c7c082e11c6e208c79485bd0cca13bc4e7901d2132437c53b42e18ad256e4170938f06b6111c2de8f81240a208c79482bd0cca4fbc9fb94af203a25844eb90a313a94fde4de85ef06da40ac2778a46a7df15a4adc82e1271e0d6c15e864f066256bc1c09485132d4e3e2b484470b7a3e0490288231e52193c4e1901d147656bcaab42e18ad2111c2de8f81240a20ac7f284d92b720af432682e105324d569188331147619fcac88a83026e43f453b955314d90b862b4835b057a0a642b484470b7a3e0490288231e5220a43b6866505c20e149188323066225d433f94af06d60abc2a2899b060213a409b810902f10b8615e82990c9619249c791d505c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4aa432f864b05d62c740768fed0322194c28c9583014a3de483f40a5807a16b42cd8241014a2b924d0c5ad22c214642cd8b23151a0d6c7c589a0a0db07840678292a0a310ac1e64ff197e6149460d4ced8b56166c2648433028a2aba2b0c5190ac22c825abc1ef054206c22b0c93d0ac22cd44aa86530cbe146428f864b05460a6415081b1202226bc18c837715320ba41ad908b1465158649e8b3512aa15742cd85a30c524aa417985190a3a33b401f83f3079a109c215851b165625344a8856116ae133c0a28b1496af31545ab8c3b01963e9a676d2a919da253c57584d921f2208c816942d162a13840a24ced92aa15742cd85a30c52114456385ad0b363f4426c882b0fca3f941e09171083630cc0c88097044208fc4d74b1d8a3246b467682f0927b2cd449e8b1d0b3616b428c851f06660cc40d98a33047a26bc1ae908a95cb13240a2941c927b0c8c59a89550a320a0c19883a1054228cc49e8ae513420d7463d4ae5935e2a641ae8ae499c34d3c79a4a5f8ca6197c28d851f06361fcc8d649a7a4fa2f324acd2a517b125561078b2f12b2146428f89a7058a297c62c895506c606d4670495592b2297c62c89a7058a194c32f851912aa0c641788ce1981a0b1c63b495599c20ddc54d8ce112aa256452f8c59134e0b1495486530cbe146428f851d18ee0b241638357172e30344d882f10f160c740508c429fdf3ea45c14fbd86ae2fea4d3c5190a3615d44d34fafa552197ca3985ad0a32166c28f864b05d248548688fed1f17028412049a792b23384329865f0a36147c3258f8b146a0bac1748faf0352269c14a81c920fd269e67085ad22c22a6c4aa8c7712b24aa4329865f0b36146c28f8c3f04824abc5e4833f19120dfc0e489ed063a269c07680851fd93ebe32589590cbe0ba4670820f0ca6146428f89b128e206c418c81ef06fe30fc14389ec9f17256462c82f30cbe146428f851d0c960d8c51982e928e206c4613807303a207bc02383cf187e2fb464a80cf259a56b24accce1041e14642cd851b0c960cc492d8575165e30344ac8a3506c625c463b86af043e0e8461f49598a3614642ba820f165e0cc492d8c0d19c216b42cd864b22c231dc8c089591e661abc35a839d074205446448c3f1792087c19f89829e672c8c0cb89b092b331dc2d6859b06c608f4121895915360e6c92b8c89067e2f22796c2cb23dd3c3632f864b05d51bb62d5859b0dd93386107869f165e338276bd39d0fc620a47e841458a3e14740a24e618bca177c4f14ced8662194c2d6865f0b36146c28f831b235a0dfca388f8b0391338636c94a4993b0ab41ac82d097032e042458c3298b7303c62d82cb1731310e076802e9663146c28e930c965f146c5974145828a3fba597cb1d0abe2caa58ec51916412c463028c42960307bc0d8436597da0d945e84ae5855a19bc100819721423eb41684ac197be2d445e280c920d92a4690a80a11fd9297e28c851b0ae928b66008c9d0a4a32324f2c0f52571269e9438c26927f0b241658e588f331e641e1493d8b5a458249dc3f7235124e67d791a0871b38c42868f12857304d41c682b902324ea447ac061002a02f40ba42d385a61aa2479cd4508923c2a409cf151e1a110c6a546838bf21a0ca0547dd99c233e4676830903d6071a252c04d00a212923aec8f511e600ba361c1371f35190e0a593cd0cae19849dc4585888a46c21c8c5af0b4245f21bec2370745083e1a28ac107222a441078b11127e24ec1a9434587222a441bd834507222a441078b11127e24ec3ee94ab16610d161a289a707222a441078b11127e24ec1be84e929ca51245978a2d09b60d74a55958686fb0e44548820f162224fc49d9246868b0e44548820f162241441c88a91041e2c44a3683911522083c588893f1276539452f8367068a0e445488b2f0b86136c1be8b31227619a48a5434587222a441078b11127e24ec274834528090e461c88b01041e54dc58844f389ae55d21c8cb2f09e60e4436c820f16222c0423b92411582161477483910c862cc22c2c58510463ca441587e507222cc41ac835b145a269c8d58a5f0a8a190e2778ae48b0b24fc49d8fd12342433ca3a8b1d06b22b044d38ea1145913ce580820f09ea2c42258c4f30b4e48da1c8c20f162204dc1078b11160213cc2d38389246d0d16796820f89622cc42768391041e139456087e10fa220ec409956509622cc42768391041e139456087e10fa220ec7fc8b250a36204c1b387cf0fca1a5c253854506da297c4f2868b23ae47d478f81c50aba4c0ca4c8fbb163a1744339924d27d600b48cd420f89622cc427683910d264d0458e8511041e269c8e88a2d08e6190c41a90030b0a1f8452f8ac126720d143ae8a908c8712c41c89341163a083c4d3866d166213b44098ff90fba2c9454894af06da297c8fa89e4841f0e442588b3109da083c54886430d8628b40cb83570a4208642658e59036a06dc016802900e601bc1e78107104f3b5c2458d768d872cc42a28ff914be2c9434582b12701190e288820f152208042588b3107221a4c49e8939107216945169351158254ac57245a5906a3d1441b876910721d443f285c104020ab41ab866f032e457c7de822905a215a40f18fa6841f12c459884ed07221a4c3ee9341163a14441078a2d099611cc40988352006453c09285852052) (ReplayFast.packedGroup 6 0x1fbc18e926704c21d8c19e893b16ae0bd46254b578fde0c74593833d0ec6098449d80a5182e24ac7e7427b8a3e1fbc28c8b27036a499c13080a50a36073c8d58bf316ae0cf41b4827b16392d5e28d851f014a073c59387ef063a499c13083670b5a197c79e893b2336305a593c26106ce197c87f8a9904c2499c1b489eb04c20d9c3f780a5164e16b42cd829504792cbe2d185ad0096013c1404b278b4616b428d8f77256209e23f7c5ad04c20d9c7c78b270fde09841b3876307451fbe0c8831d24ce098428c851b1f0e0a843f7836915362a3c5468a950cce4b1a593c7630cbe192c174431d8c96166c18e86ae8fd3260c28c8a8d0ec6147c0da87e914090c761b1926704c21d8c28c851b063a1b5c2ba917d28e22a4662c82f5184d0c7628f83630a3206d493382610ec6029428d86d70aea45f462c82f5184e24ac18e4a35a5862f6a130c26124cd24ae28d851f03d2072a1c7ca35009e0e3a430c86117a90e3e2d185ad071e24ac51ac65f1fdd28ae01d851f0a3a0234077802e938f0abc10094ce926f05b407d427b93b6065c4b1426184c209ec49b8c5e934b030c4a8c8b1016524de052851b0a3e24dc60b8385039d24de3b18c4b05f62ea40b1816d17822f645b580c3259222c6383888d8e5e060213dc27b04c202942d6859b0a3622c44a6888d052a08f47bb8936911b16b432f89ed13720d6444689c6929b16b432f893b21da22364468f3492772d5c54d956d146922c63b185190b36146c28f864b06c61abc36b81b50aea45f4644839f063909ee13087630cbe192c174827b116124d65d08bb30a822eb2458c8b10c961d8c32f82e91f0e24d249bc5a30b5a545a49ad23113d522c632587630cbe0ba40c885ad0b361fbc45882409193561431448b18cbe51cc3258a908fdf0d8c28c851b05060a5415089db13da279c49d85bd1cc21fba13dc0a50a363ddc2d185ad0a32147c02e804b112206c414a827a90c349945e747efa78e4e723f4c19717ed098628d851f014a091c0e787e9185209840dd851b126a029412388c919c109863f482610a36147c0528247039e466c61447e984c2146c28f80a5048e073c3f481bb18320e7c54c8c17182216b432f8f3511621fbc5a2822310c11fbe60b87631826197c28c851f0c961fbc0a782eb036a25c410f8bf29163197c2d68f350ec6304c2cd8219257a09043f7865f0b5a3cd43b1864b1162053c88947ef829e4a9a3f4c2610a3624dc49a8ce1151d09863b1865f0a32146c325894d12a2098451583630dae26945978b270aea0ba41438f87187d09864a68203055e146c28f80a5048e073c2f581bb0ee2425c3f487ef1e8a1bac5e7834b04c22cb607591ff16371cbc38d810c9457253428d851916362cb42de93891456146c28c8b1b0ec6197c32582e903223b5a597c5190a362c6c4d28faf1455254612380a50a363ccc28d851f014a091c0e78c28929b146c28f80a5048e073c4a692411851253628d851f014a091c0e7876322fa2cbc36b9241182630640f2839f18222f3c60b80cf129a254459a835b1fb1490612391ab814a46aa3b1c0a507d61d8c1ce926724e249f41b49241183149f62d18763074216b405283eb073a09e44f552718cbe1d8c2d6839d1e7a2a62933c0a514c949062d18763074216b405283eb073a09e48d5c51b1e65466e54781bb138d278e34085eb06d21dba49dc5190a36278c4f3855f13b51d8e49d876323353cce5958a65037627aa3b1c51f0a3224ec2cd85a30c4e0a8c15081b10cbe16b41cd8f3d0c963c943128c0f135e31ec1128b5d16423ccc19c87631f81466e8be8cb6a22b445464c50cba1962f828becb2f041d453e1108f40a277146428e9266a22b329c2a08c20a1972f3c2a08bec993f327c65b508b8b7a199c99b90f887d7146c28f83eaa0ff146c28e83e6a0df088c1128bf4993f30a42a08c9e9fdf4d3c9d448c9919224dc0dd88909f8332dc64b8525181d33b64d38bec99c316b432f8ce0963b55245024a6794ce27e41ac8a3e92ab146428d83f7219524ee28d80a503f215742d6865f0a3215d42bd893b163a017c0338071067655544aa839d1e7a3f0459a8ced135e310c0c8958316413f064ac8b351f7b0d6c54c495583f224ec93440a592aa02943258f249f5f457ca4d92209f1707e449d4f878a32147c580493d97a2087c5ec40a5927a0292799cb571e6628d25abcb5720dd310e2d6859b1f812d5e1ae835b14092c7628c851b03f22c72458c5a30b56197c2cd8a0511623e1c4b84b23969a318c2098c6a963b0fd42bd4ae5a4e22e62446c88d11224d3a431cb4117a208845e6486190c621849a749a1848206c23c5c1ed03911d860f49010863b166c2d6823d063a30fa2b0c1dd03c22fd2052c0a512aa197c32582e92146297c15085611fde25c22b0c65f0ca6255485182990546404418c839f06ce0a842d69161014a158432580a50cbe0ba451a8a0506b631ea2b0c5190ac22a6c7998fbc8ac314647a4835d10462fec7b6819724422a3218ec64b0cbe0ba462c8c0d18ee0b1c10f8970814b4aa42b089550bfe0bcc329865f0a32147c28e803d014a4ac40d981b505e249cc0e88219063a316461f878b18ee2fb483687610eee0c9c16480a118862e5a052c9550a32147c5ab865f0c960bac01e92a90ac23ebc63b8b1d01da3fb44d08b35007a)) (q (ReplayFast.packedGroup 6 0x15e45a080cd17da0c3c5e681df0b4616b42cd83650c52218c11f88570a3214745608f408af3147428c83d117ca10c42838be6861f2fb41878bd503ca2cc45f285190a3e14742bc91831f0e2d0410c83d1115603342068be100923d022bcc5a30b360d94314820e861f2fb45988be50a32147c28e81f124b64a640d882c516f62c4494e8033043216b42cd8b4104820334187878f0af22f3a588c5ab21d62c425abc1f91f252b7628d928517111f0605b87c10a3615245f0844316622f9253ac13124dd263656e898d06b629d2435c54919311f0605b87c110d52d4628c851d09120f44650840d08624c8c5aa4b3187e649b250ac5190a362852435c5190a3a2f941f9886b079a2d0420691b0942b188483943eb861a0faa3e0c0b70a0e2f9c4fe845117de2fb406380430a3214741e8840d08622d04018807901361bfc382936d0f822f5422f83a106c927f628c851d261525a64fe8a1506b625a2588c5190a3a0f42560c40d07a128461ac8a109457146c2a4494d996e2c4465548bd85f622f2435c5190a3a0fcc82843e9a36a0262181c6530cba013402884a0851b017402f91a8816f0fa405b8b8b007616ac32e85ad0b36192c146804d01da05940b78fed012a028c0aa8c91098a2532146cbab06060a345e2430387d202dc5c5803b0ca6197c077832f026605ac7f68b6d18fe013c84d8b2f18360c0c17e886a929b1ad4557493780964502446c0eb25011fa638d888c851b2f7c146850919210a3605b8b8b02aa318c5a880c9051a3e7c95a429184a60a423b1c0ed1fd91c8630e857487d3324c2818bde865f012c515428f8a3614741f4428d843208941118bff1f0e30ca05bc28d016e313c07e81e103ba30cc1b98bfe851b0a3c1468bab01c61d8c0808ba5008a00cc886428d851e323c05b8c4f00660134197871716ce1c845b680430dde1ce41468bff059608bc0808bc501c200440cc89370fd22d4249bc51f0a3a00e4a42428d851e323c5b380b70e422db407e865f0c960bac05b80fd06e630cc02180330a32147c1789273036a306c64a821905191c861978717009a02dc627893717fe00f44f28bc501ca1c840804937865e1c5c49b8c33051e323c5b3804d016e313c01982cb045e04045e280070022279437780390e722d441108198926f02dc62780fd06e62ffc117816117890cbe1478ba5065d18160f4857984d64042197c28f191e00cc2d1859b0dea01240238043191a306c5b6832f00e60fc48088c9504d630cc3148605041d0cbe01986f5009241fc646428f816e0a3c5e280e5189e1d8c08087190ef615e419747ef80f6032c04c4763816e313c390c2c918c50a3e5ef80b701fa0a3c06780c9018630cc5a88b6d06e600e402589e5170645e45d5428f851e06022bcc5190a3607440f281e1192a30cc31083f70af10a3e05b8c4f0e660a3c5ff8763058a1c823b1c0b7189e03f41b98c3303c200cc28c851b0a3e14740d9807325de2d5a390c0b7189e03f41478bff06e630cc0f0838fa57e1cca147c7330eee0774165832e816f146c05b828f18662f7c3b18733071e32547ba8c96871f0a3c61981e317be033c1c780330de50c7603c8098851f0c743f787130a32147c1478b510072021c8c18bff18c60b3408080e101c63fb40268baa851f2dac14787ef0e422ffc18787e9844a318a1c7c047071e0fac60d431d978a03943f7871302020a3e162925b17fe0b3463140b781fa00cc32e865f0a3e147464780b71836011c5d2828f186607544a68c7f0fd209445b6804b16620c7401c8085126e00ba18ecb31016e306c1478c3303aa011c0198b51063a2b02598c28f186602dc60d8033008e2e940ea8c8f129a31fc3f4825102ce2db23f4c7e9191d25360ea8047049e1fa64a690be863b146428f82190442468c5ff428f851e2db43f48b5100f21fbc05b8c1b174a011c6478af300660c745ff932303a61bcc385845301691fa628f851923062ffc05b8c1b0fde1ce43898c63059a4aac10c8b31010e1fa2598c5ab0b364f4c21981530fd34ff45e2428f8fde2e94389804b0e422ffc1478039010a3fb40708c630ecb0b34080428f816e306c3f78739174a1c845ff8b51051e318a390c1f50fde146428f925b0362460c1628219061e2d42147c225255502de64781eb202202dc06980c7186609ac5b640b7816e0fac1868bab071e0bcc01986f50e42473205bc1eb2022091c28c851f0fd21c8c39087650e1a0a3c619826b16da3e4405b8b510886460c6468bff1662077c64a428f83d6404412385190a36147c0ed81e317fe32540d88575043217fc14747ef8e3a1fbc3f4c7e907d52e965b38c8e96d703245ef4b6781a22f7a5abc3e719192c9e0608f90929b146428d85ff0c0a15d464a47ef98361fbc61981d5008e00cc37780cf17bd1fbe1d08c968fd30c3417991cd17551e3e02381d90ddd0e3e023804518360c345d543738cbe192c17592b0863b3e1c10c80988607146c28f824704b2073c60d42818186033c5b3427b8abe083a130d0690605029628c851b0a3e029413087ef164e06d413d824716ae0dcc3c7872f05020c7460b81cb125601941c78a05151a260c0cb8bf5179a1d8e0678180863b09ec1238b270fde0c744a6428196ae09ec59387ef24ce09841b387630b4616b432f81b905fa0bd414087e9174a05841aa4b57964e) (ReplayFast.packedGroup 6 0x27f634682bd05624fb24f2c29527b12556339955a926f0af4158946290d708142ec92bc87cf012c02684e9072a05f2029c3ed2a69001e003800500a60b3489091c281b303641f792d907cd08be8fe91b9045d218634091c8903313c49aa478f8b7e48aa147c28f0f1e0a040aa89a117cd1e3e140852d811a0dc62458b7a865f00e428f851d126d0a3e140837101962f44296832f051e0dc40608281011a0ef428c851b0e521e3c40c82f312562e745b08bed179e432c17e8bdb15ee269c0b3929902ad20661b880c1050220643028b60903314b4394832f051e0a0402a808d10322f3c8658be1075a0f6c98c87a300224b7a40cc28117391e3e2968729065e0a3c1408a5f12561e3c28d90cb14b51e3e52f892b10c10cbe329865d065e12823b2c08d077a14947f8925f05f62e7a296c371019a0a045f2437185022d02197c3ef24ed0a0604680c901860a041b892a116721ca43028b5b168a28545a983ad0a8214b459e832f167e03ac1ed888f02190cbe0468a1516a60eb41978b3b262e2042296c0c906e20a04950872916b6030c59c8605168a28545a985410a5a012c4f287648a5b023428c851b007a14b448d476586e2032414080c3167218145a292a10e522d6c50a8b530a8216b432f851b167e2d3479a8a8f067e05b45a7452d8a4a2d0a1b8c28101a202fc1b8878f009602143028c6b184214b440c876502de329240cc51f0a32460c602808d077a16ac2cd925717224aac10c932b01591d961b8878f009600e40428fed0cba197c07d815524e914b606883710a3e0a0428c9183180a1e3c3028c21009600e40428fed01c21cdc39e87170eca2ebc296881905f632141cd8c528ecb31ac01c87630eca2e4240cc2fd0a590dc628f82810a32460c061808d0a361ca41b88b7516c6149440c804f12561fcc435811915f121ae046848b16be495c0ba481981860dc450a8b6f011a0a043948b750a3e14648c18b630a4a2d942a085190a362c5a1b8c371009600e404281311fd90dc60258039010a3fb414086050e52147c28c918300a602fc32f851b06e202f4123826f1032255450a886b13fa2fcc5dc8c0117fa1504547833f17f521ae070808d0b56197432f851b173603ec5cf8ba1175a24d40aa8185075a47b454784c510d61d0a50ac51b0a3a4d1a4fec08d12aa149404280bf017a0a0402580391fda1814329865d0cbe146428d864b0ec605bc08b84c7227e0a3c05289fd172a2dfc50a8b8c93fb021432980bf017a44fc052865f0c961974263808d0a4a012c01c8fed01c2181428c851b13fa0b346398c1718ce28565668541161127f602a851902021c4438b87270e7a4b5c0ce8bbb184a0034566812a92ab0a0404280bf017a09bc1238371009600e47f680e10c0a1ca428f8519230601545d98c27181a32243b18b97196e255408087110e824c7c1d08a9092ab2e5c28f8519230630341668c7690d7023401b85190a36061429286dd024e2c22394c3f714290dc604280bf017a147c14085192306021402580391fda038432e865f021203ec0aa886b0c0a0154123826f0e521c8c1b8874917762ee44aa931e8e5303840864371850209bc123804b0c0a147c28c918300aa1c8c38e87490e520dc44aa8c19182e0cfc265812c92ab147c28c91830072015405f82fd05f62ff4626818503ea255409081bf00ea32241f7854119010dc63c8874913fa0dc45fe931f183127f660b931f17f521ae140860500aa02fc6048c23030a02f4123826f190e0bf43a3c74702150a06067865d0cbe0a04588804b010a00e47f6886b0212268461d815302aa03ea4d0c487011921ae5d1816f0a0630f2187c1d103c6077c18747218a32146c39040b784de4a4a046c0b713fa02dc56085190a3a4a7404642758a32147c9489183211102360468b5103be09d40e881e3061e02dc560913b074249a2187c5ad0a32166c28f89a117e9023613a80b7158244ec04692690a1a0c3c06783a1186d0c3e13a80b710d60fac28c851d145600cc3778af307a202dc560913b011a1434652840d08622d54187932302d22dca515c08d0a1a09d405b8ac1227621ac1f583230a32147494e83d114562d9c5aa840d16d74ca43774b67806600d40188b6b16750fae42b83eb24f52d4604680b7158244ec94b4275816e2b0413a808d2276146428e83d108624b12515cb9102a22f1a13ac08d016e2b0489d929716ce4a3406480310ca600fc32e851b0a1a314c0f2830f10d6326497786ff16a249b45b9805f00e6279413a84a1222a2bf2435ca2b016d0c3e04680b7158244ec064851b256e21ac03d80310a32147497786ff061d2d9e04680c9006202dc560913b0a3214741e888ab081a054495b807b01361bfc5b392ef0a1a32625b3c50d16cd2e260f181db03c2303494c8c5896db07e43e54b6b96864a645a44b6783ca077c629929918091d8e02687629663074c6084ac1816e2cc45604b11819e03245a34ac1a4ea023242bc049008e30723e0c1d1202242223c7c0d1177909d6329865f0a36147c0e481cb04ea0c6a2bcc61d08d902363e080b70a3214745b0930b16620232187d31b07a102365f28579168203343c7830f179a18145e7804717da077c01a803f0a3214743778af3011a2edc56092fc811b18145e7804b0a3e147404689e5005e2e7407091f305fa059c5ed478f97ca))) (q (q (ReplayFast.packedGroup 6 0x219c432489b9d4633ac1128e4690fb1b4c436487984064232436c2b9129d212e2798fb3285921262e585f50c4d0d161ff8fc528590ae6424895505722e342f783450bb24f6495e820f12460a0c10485b511aa0db4425892f0abe483c80b484b90920d142ec92bd041223545c6836d12aa248c15c820f0b6a16a40fd93d9050617bc4258fd510721cfc3448906909721241a285d9257a082446a8b8d06da255449182b9041e16d42d481fb27b20a0c2f7867b0e7e20e459c941e868b21645c682b9068a0a1c1074345868a22a442c82b910922cfc030823f00ca0a9c01e81971c7e0d5c422c89911a90d1601d884916ca24dc1a28b8d0bde00e442c88c311aa07f4ab7881a872300f401f93d50a7616cc9d04377807200f485742b987220ae401e803f108a212442583570dae0ddc43688d9059a42144f243778722211442588492aaa2e340318039007a019436b886710ca0cec179837720524e8c43682cd19be37947ce872f0e3647346ce830d1c7609640b08d2690db00ec01c803d1ac608946624867807600f416382c91ac5219601d803d1ca60b346b8484b9092555445448498572251a422c2b9128e00ec01f86d7289d0e4601c803d16bd0d1601d803d2a3a4f641d082e685732e344338937108a219c4248669068a17844258287072213248d2855d05724e2c47f884f807a00fc9fc42b9908a219c15c889a87230e448b0484b9092211443c884f108a0ae4433484590ce19a41a285b710fa219449b886d108a212a436c345109219a42f085db0b6e00e401e803f04764f6c141843b086e1324228934b29c5219611f886710da24dc4324895a81210da436c23f068a21b4997882b0fea212443e88410bb616dc2f08039007a00fc9ec82830c1611449ed843690fb2e3443388490cd20d142db85e1007a00fc8488287126e225459e938b105623443fa85d3274214e2433c669068a226443e886721220a1c45c88b290cf21f444c8669047e21b4474886690fb22644248669047e00fc465886d10ce2104157867f06d653dca3b887c9197230c3348039007a22e4141823b10b122e642483450b6e178401c803f203a0dbc41c90fb0fea13249da860a913300ec01c813502ad21e601c803d0412396a439c36d11d521261a285b7047e2d3c488884910e6232c80e836d11724e2449b889890930d145a78911047e212443c886d2486219c08c8381047e23d409281372b7a21f2424c3450b6e178422c8b4f219e20ac3fa860b050600e401e901d050e2d4449b884896a30d142db85e108b22d3c48890cf10561fd430582870cd20a0c01c803d16a208ec4254b51868a16dc01c803d047621125a7c835104a56fa488c345047e244443c82b910ce3ec4277887492230d142f0901d204616dc01c803d11722d44867882b0fea182c1418287109308ec4244845908a4262475c20328451ed61ad87b4909b19ac454434596ce083c4618937047e2134475867d110a22a4497834511ca433c4118f6d1716235499c8859169e248c40cc5c916e90d1633485cd16ea23dc4918819068a2442426c8351e8a20948678b91126e08fc439889917163d24465933910992e4641a8825126e19a401c803d0b9a468484a916110120e44264913d10b123ae4618b8d0bde1ae41c084e90d6e08fc0309455023223aa5c6c23f11092e2e1b6915a96ff0fe421d4b67847e2d9c4424b75807a00fcaac4b67a03a20d441292f116c52d9615e8f6096c700e401e820f16bf202442c4b53a08e1d6ca714b5188b222e25a7c3c109ba18ba548cd570a1a360a515c13702ad279684188ca938f046418b48e98cfe4652304c5e10c1121ae1b5835b138d18be89990771e7d0f9e3e89306868b00e401f840509c24b4211fc23f13ca216211fc23f0cd228ac031806100ca019c317834507ce230c33f94f511aa21ac829891090d70194031806100ce0d141f388c3047e28ac33f90e511ed18be11f835d06b622a489488d4868b08fc2e28a2b068a230c33f90f1122218bc1ae835b1152504c46a462f945619fc11f86690c5e17b447b4345847e17143348a2b0d2200e401f837f068a1a8c41588230fca1fd47948ff9125e475c0e2868b0aba5264454915f1246509410785e1208e416c303863903f616842d784510ff610dc47b83fb11c90d161ae8937115108fe11f8a91068a21ac426803b007213940af423f95220d1401c803d11d2217c10285db052a08fa548c947068a2cfc47293511152065c9a888a915220d5c46a90f70c9e43b2548c03b007a00fc72a848b1ab50d165158061007600e401e803f00ce10344a38a91169e0f04435885911862d44894955511aa0d14173836b16a611bc22c8cfd044a39925a9c039007a00fc72a8ed119e20e6c74e4b518782018c01d803d007e019419d88a9032e392c6ae82c91ca92d3e4a38b3f92aa248a548c06500c6018403383e7152224dc59f4b458dae4dda47fc2b911fd2cfe4aa892311522444ad1819710d62162548c4e315212cf67a486a306b6225259dc1972b052ce627788f68c7718ec8234b1789de17b43174b118b9214f2584c51120cd2bde1118e42959b16dc3534ac19bbe0b346fe4a91807600e40af4a2b929e443c48348d991a2255446c490b80f203041f48f9087cf0f9c274868d0232127ca26866127e523ae48584ef11d50f9e1f3890700e9) (ReplayFast.packedGroup 6 0x24a600a90a69247005480a4921802a3c8a3fec0150ff9246e00a8fda922300547ff4907802a3fb2410c015104123fe00a8f7c805f00540174075802a01d247bc1d503c239ea47ac223043e336a475ccf704423972472d14d06de0db451d4393826a0e4c81248d98b0e163c90b86a091ab035c1be48d38be6435a422c049108921ae2e2886a802f0ab400b48d1806a415a465c4ed20f923263498fe6918719aca7448c18cd248ea370c0470dc121f6333887c849b115412648b98cd632721dac5a707691e1e2f787868f5f19b43d7486586ae2192424c0e5170d001e11280068da31b4442448b381864b22321c3930c851eae1c387aa915317844e948998b9a534244ac2bd2225221615e934891070af490a42e9857a0ba2177c2bd05dd19e615e867891030af48e246e1830a1b822e9c5d328fd21f6347911e90eb169c8ed42eb857a0baa436c68f281d219e348952a90cb19bc93f485f8cd64e0a42cc59f28d12156349940c8c031a4c300485189da3ce2427c0e3020121362a690aa8a5f0af4297484581a21bd2007c0e3001e4a2a420c8251e8a0ab49068587068520667c090868fbb0a5491847a18d12502a3b7c4cb09b2245a386c051009a1b8a37cc4d707823c02371c6470c9a1282322c5071c4d14ee3f0922d1f7512ae0c2822e85db0af41764469857a3ea2226c01525f5112e239867f0bc20dac9d586450df220d435d86c109560d2a1ebc03116d5003e38687a1016a003c1eb443585960c9a1eac1f105be48f48f343918d1a04642504383862e455c18d43778cfa2c3a167c0c925f90ae62f187f50efe1154871424d87f6178c22542498b9e090411d85a90322232211fc5bb03fa0a1c11441c9802a196c371903280cf00d48ba4065857a0adc17740638bb2018611d8241031206ca01fc39d21fd00f600a804d20e900ee33484d321764eca00cc03101924baa00ac015057a00641549462807316642d48242803300ec42280390646005449b81c90032199c2de82b9047e253c44288c304060da4a67835b10b22d8c9ec8ff307420e6c2ce892e807713640e44039802a00ec01e82e68033226446a8015057208fc0318061007600e400c803d007e0194033824d0492442c494893727b2071c46082e710120a0c1b48323272a24849f085e50706246a124c85903920d6c1268015126e0b3c40283770492248a1bbc015057a1794143839112450b3e7a2908f1185093600a82bd047e00f401f888123ca14ec88585b30b92210411f88830aba093441587f51fee21d2126d4750391092601e803f002a47942e4820e83930ddc4a340178cd60d64a794015802e083c47b806100ce005c236801511520ddc11f8039007a00fc2f18947110a239433585b708ae10d426481c90d421574415884f0fea248c305938b05061dbc42c41c989924fdc350401591ee2e340e4845300c2005c11f806504920a9c033840d08d2005405e88a900720b3c143824d04420f5465f42cf8b8e07f40308017047e019412482a70be20fec033840d08d222a41bb803b007a30e46b48e41186a0b3c1668f2f20422014415860b0d4625020e4c249002e0ddc42a81c910bd0f5611f803b0072006401e8cc319b63394165825304a21f72124c453002e0924454806100ce10342348015047e02f401d824d07aa34341668d3287ab0924126801706ee25042e188a90cd61a3c0308067081a11a41ea8257089a52444119092889b22a401d8b8f059a31a21eac01706ee25042e1886d11524e24a1788d2849b005c1bb89410b8622a4335868f0be20184033840d08d221b400a823f017a00e401e803f180639946928cdb082e421c4158823281e4e3c12b88d30726397a124c06100ce005c206846910da005411f80bd007a11541248c03180e349412683891cbd09362dc825304ae40e4a488802849322a401d8039007a09246c3823b1aea0e841638d6c849322a416682cb1d7622a41668039007a08ec1d08ee2839311542dc806100ce005c2068469115200ec01e803f0d1e19ac0e486a30d42092420b8e65059a35f2124c03b007200f466182cd19b5072622a85b90be20fec0308067002e1034234886d002a08fc05e88a90032019441588230efe1fd430586070aba09342268b7107aa5244a1a8249039234a2126c4550b7208fc01d8019007a0194129824d04a2524460f8c83171e300c0e38309059631423b7c5db11291b262d784368a730a1c9c944858cae3d4a1c1c6810edd005e01c803d10120ddc15c823f00c6005c00c8065129e22a442c89470daa51bc1ae884d038e0cec46182ab0706248c0cb8d9b288e046a1c1c377128e1a3c11f8885007600f401f85c9103214e4497855d0d0206ec8e48e81090a35921bbc87d10da0ddc15e946322b2195c4334377915221f44368955047e018c0308015003200f401f806500ce0b1442883771cba3b641658ebf067651bc1c1857f0b3a3b5477581c90a4a3a0c05e888104b234d21bbc851058a21f44368955047e018c0308039002a006401e806500ce2194166833b19be1a1ca3783830afe16743648e631ce607242cc85a91c764af405e81d9054e349c723825300f20ddc1454851858a21f4436895500c600ec01c803d007e01940338d7f1ac633146bc822510ca0cec343946f070615fc3648d8d0b3216a429292bd10a1219e2cc956690cb)) (q (ReplayFast.packedGroup 6 0x35fe11a93d29a33011c0218d189afb35f46bf81e303aa39fa6bfcd7d1cea076474b4d7d83ae07940f08e769acb07640f28de69abb37b40eb8e049ab7061c7d0430b861652fa699c16509351e360f481c68e334ff419f87190afb1e341af42bfa25a00ba0fbcf5f06f619cc79285d1249e04d481482bf03ee15f268ac20f1a0b116422b8aa08a6f1a2425041f7a5aa0e8c9ba81f70a6d340604b841a828f051c01742bf869e0d4415f86570b52502a15fd0371ece0afa006c2510019003e224800e994332846ed4cff80f601e468a44159a021054682841119fd105620984151e1134067828d01082e3c4a692cd2f08863aaa220c813088a11046a048eb9a1e110c6c0489b913642bc4754d0d8b12451267ec6c7151d219e1f9846e8d4f13bc2f685c306b6080479086a70c72219c4154cf581b6501a303c5b90fea3f9420c95430c0d33ce3358fcc8393197c0e447b584021ed2678cf6d1e520abc1b5923299d31b4c7a64ce58b8a553a670c20106b648d266ed1372039336e019929e998b14c49ac9282998703741f993008af30fdc2bc47058a620b646128662813b0eb4221809d07b21e94382426b84d642b2655c18704da013c1fa85311ef208c448892e8994b01bca6a495f897605d24aec95d12bd063e0c781ca9943375c2828dc2993b347c6f582511be91ab62cd86ac93f30ab415789f8932726642768992993319fc33e8a4e992f14346eb495f92be260a43cc28710f1325606b80749927381c2868eca992301340278316991f0aac33f914483db013c0f68074991b04641c14c879db250f4771444b855e112a60cc84b142d2e9633694ae95a711cc60c44f389e60f045d248f591ea2b4a642c5e50bc6177c4e64a1989da2862641c66d0ce2289a57bccf515ee087c1128ce895ef2bdc66e4c818a1a3c5263fc22518d714944cf4c6780da01cc1534ad39cae0884679496389da41ea4afc95f06de25ca4aec95d12c50bfe33f82fe95972b4c5654c6382ee544c05e456b8a4a15aa4bcca3f055628124b1c97906d2258a4aec36d06d6257262fc66b06b2571a625c36d10bd2e3e4208834961b0ad40d84ad988122e3a4ffc55f22bd0d364ff834d174228ca0a1c2c102860d3a01fc2b3273200fc0a8889493ff0dec56c834d268213243398f250ba227fc2728b1520461f4c162924f249a4f0401083bd158e0ff434982c5231211cc4d7820f14ca171c22c82ab08321ea48988b2b026a413415f4ad9869a2c8456c8b0d069a312c5634c4f812e0a0c7b14c4b869a27fc58a83fd0bb2082426890b10f9e4f240928f6e961b13948189085073e4cfa56cc9ff069a312c6278c5f161a065c1a689ff161a139455891710fce1eb42798ad898bf0d345908c4b0992313c0cb85c1069a314c2728ac698a70ff41e091712b461f9c2808c518f5a1062627c34d135d313634993b6989704d41bd8f58987b09ec8959210987348a420d49ff869a254c5a8401786d2005a4b5c96b06b627fa61ac35b14d930cea05893096130ab45844c298cda19c451249dd8bce17844ee4c2587ea2c761d983ce81e713140798106936b2c741b5836f13693086064888c983f07d40f8823a983b03947964c1b980e0ba415a81c6970f038c5c3440f8b721fd420787f690830d64420458d89c644022c4c58d0b12528260cc38b09da438260bc38b09da5172608c4ed07161af481587d122d1301e15882e88e8f00cc06786de801b07548ee870b0166002c00687468fb70db48bb46b383de0ba22c7c67f07161f442768691099611cc256858d0b221b04ac78834871713b441d941f0716083a210c3ef26ad0e2e1c584ed1076108481585ed15d11086276883b105a133c210438b8dae0e2c2e586b28b032a5c4d692211461108681386bd205618c42c086a115d10e2e276883b205617bc3ed9027182e20b42c78c110f0a2ba4aaa86d708420e2c5149221180d108660b84ed107620b42c790270d7a40ac57486d7099211cc318858d095a1f343e293fb0cf6507c27293770841305e41d84ed283e083a443c3810749163eac58581240910862c785ef26f6221c4e4842113b10e2e2768c110fb60e2a608c5e728210e2e54789df0716296a603cf730b961abc52d89a313be0af4601c37f2721014e02992e1093530060d38fe897ff079ca0043e98b961b5c3154395a5ea01e41f4408b811602b20e2c39502323c7c0e285fb22da0f8c15d80bb292d2ff62a58f7697bf0a1c9e24bc58d2656021e4c0df24aa0f242364bbd81564f6c8754bbb85f622325dcce731cd6150471d4227844e20aa5d7c0db054d2eb61c092ce97571f1486f4ba9806a00dc337852a974b48a479f42278ea2089a5d1c2d71f5a08b25d0c2b31ea52e7e12988b297370bec8bd4b95a5560b3439e8717109d29d616491ee802b005453a4763802a1d8a5c8c01519c1051600a8144857f005415f4b8f802a50621a9c01506a52e3600a939a96eb0054a774b71802a4ef25b5c01528b12d9e00a94c696cb0054a7e4b63802a491a5afc01524892d4600a94e48577005415d4b4f802a400259fc015291d083600a820c967b00547a54b39802a4f0a25fc015097d053600a814c93cb00549cb49d3802a3fd24aac0151d41253e00a91388277005409d4947802a43624a0c0151ee112f600a84bc926f0054909447b802a11ea497c0151e4d) (q (ReplayFast.packedGroup 6 0x3892584c6951611385e7ba8edc9c1b3dc47064de19c2e142477b42218442378278cc06d00e2041c4974f0f9ece3b9a1c6cf9f07193b967be8f189c1b38342818ee49dbb38342868edc9c4b38942818f0e9c4b38b42808e248c8b13f43224f7189fa3dc27d9c46308c201d27d8c0712365185e3078616831306240f791469eeb14247ba4f099e1200dc7188d491e363c2473780c30ad7077c2b54fad840e00ba787c50d1e1d3c6671885031e313e862848e189f3f14242838e2a8c8b14243224f7d89fa3df2732c0c31cc93e4630c808a8c2f185c7c7c0dd01153e062848dfa9efb142471944b587161f4425a496f933e2c244b74f758a0e382a7b8c5091c1d3d9e2848e109e67183c7994f61953228cc59a885f13d53d664c789cf19ca29da7a5c59f0b4e18aa7a3c9ed20c62a6a71cceb31d9a1cd47164d678d124fba561cac308a62b9a685c1e303b6075471c424f849e359c1288d0a9e73132c26b8aac9c3702341de80ab1c35343627684cb08e6343279ac5f527493cce30b85b08e6b1cd48364ce799ce37dc0658cd499cf033c0648ce69e5f138c0a24f2d835201d2793c6bb26753c8e1c587d128b53c862698f109e3f1a4433e90cd1ff13c562fb80b922a53c4e4258a8c927324e4a164f11a00a1a94411902d1e033ca440e47db9e8e1f6a76cc5ed0ef11f262f685c7040248843e486bb0c724292768c84b133d2ece5f68ca716b64c745d944399da210e2203c40701793b5e22c845715453b4620193e69d8f030c4464ebb8b6e3f8456646cb8b6e4122138c6850d95099613282710b613ae62db934b15993ab67cd840b01790ade1d683da81f70adc07d4e5581d63952752c0eb02191ab63568ad319610aee15d831a95a7051455741cfa232073a4fcc4cb15a525e64fc897897bf16ec5ef4ea18b6e3fda21ac1dd08693a7e0e991b6998b07cc662419b83a6066a74ec4032905190e27b86429d2f16fc9fa473f8bca1cfa22dc5b908b504ee2ea813a87af03241eb42d38cd60b4a5b8c68916e12dae36a8b6a841b1a6c1064b67857a2d9a4e9c5af13a53a3e547855f151503d60be93b101ea00ba356c64b0d59368627c901298631a14a19453388923aaa17bc53318610bd617b82f51b4114a689585289d0323947408a9906d22992740c8e513d539fe1988de68c133f547ee86089aef16642d082789adf494486d831892a332ec6a38eb31a0625447164cbd8186032465e4ccb843e088c66541cfa43e073c15a82e891e707bc4794d619aee35bc1638d609cfb00cc7d34e7b8bc23264905860a96fb16d42dd899e91e72c340db481396fa2ad2015c02b079d110622088f31025376e0ee81d71c7532ee6ed8cba9cef030c0648cc09ceb381c6cc82fb1bdd12061d984809c0b06340e34d2d9a5a3ae26edc0cf1bb5350e2ed82409a5b39e42a08eaa818b34b4702400d9a863ab4062800c9ce707848274db7840208a229ac59f0a6900366db8ec71d1e00346a14e61810e02b2364c5a10d91395e25d84e69ca338840aa8d9a9c8b101c04a4e3da3f2459408d4e218b3616ac2194e1b8b3616ac21d4b0d961a0baa15fd24f02860afa586cb0d05cd37ae32f865d1cc1253e4a782ea9bcf03b4a7f400d85f60032527c51b17aa2e745e790cb05f6293a618cc311ca238f40ef8e969bc7166c2d68242847308cc11c85b09aeb167c88d4be18b32522204ec08d21962d845f28be1013a2d025aacca7180a31fc5aa4d6d88ae284a6a9c457148d35464d6835913011dc61b487709a9f00cc8274ac19582353c6a882c71aa5357e6af8d6d1aea0b2c72b4d5f9ada0b241638d5e9b8356945944daf936e0a1c4b64da78cd6529a6b6ce4d1ada0b3475d4305860a198c2d68da69863394472243658bfe146c2ba836490c733b4431899e968f023411d8b47186230fc63f8bf49b4f09f48084d9f9b3e3b046d782fb1d09367e6e08da705ea367a6e0c2f705fa39ea6cbc2f705fa39f268fc2f705fa379a370ce1b1a3e365c7008dc11c1638a46f18e211bd601fc07582c70a4a0eb43704e6580fe02d2730c0fb120d396e3438e409a2301146884d2d819e34b26c8c2f51b2138167028d2c9cab1fa40864e53a0ca0602702c0d31c0939460f181db03c214cc728495180f23e744a88731050e49aa722ce450a6707442998d7c9c8b07740f28e449c9700dc8274d11808e010c6884dc98e720672560cac105920b2c6f04d699b9235a474f87191d4932062818c809a6734cc2504e478db20e9271fc1e51f491eae3d592929acb034471f4d5d9aca357264ac04b1929390e97680ac99a706a419b82e6997f07bc0fa82e68e031c4438b87070e024bd422a9322997732ec68d80c1199932e665f8cd3019a031c65c4cd399a6030468f4cbf819203440618cbe9c8344fc9494e3f81863512696d18d216e34b2684c3f31a1132ee06480c31975389e2f0952f1932569a684c0dd1a1138160628d1e9bfb10ac94143ed80a20fb403a418f831e3ddc1774ded8a1a14247884ddf823e377a458c04f1161377e186811a98d708846354ddb818a032c65c48b1929e00bc0c382ee816b22c405a4d09a5da4c9250fc0490de9001657980050131093e12782531a11286650c8a1e9baf13b42778ad493770dac1b689ba9b37166c2d584369b1b033436f86f30e0e1bfc97a84530135360615e82dd0cc5) (ReplayFast.packedGroup 6 0x3acc71680cf1c710ed627d864484cb0a842e788090482307c10381b2836f4dbc5688359143102a62b98de081130f24232400d81520e3409b815b02ba10bc26f800d07420e740908089233e05d40768de70662041a044c121268247441ea91d501e5003609b842f09be4d040ae815b001a0e8c044919f27a600948c184c31f5205d2044c15b0d360a5488085d923a219347d484c502ea169c856400d826e10bc26f934102ba056c054838d01120e7c0068575036e099405680250046434426181071e324f8a132c06d2af506de88086470c9a13148ea852f076900360548645011204dc2178171070205cc1c2838d073e137c9a084e904ca113400684c50c9a1ad42cc85b3036e083c6828997160a27541438e7a836f11fc32a855328ae20c42618f18801b137c9a0815d0d36167c2d38409239e1ad404583d10c8e01b403583e5036e154c0e6820f1a0a1b84284800c889b137c9a091010c8e193426291d5243e0ed41078d051026135c006442f81520e3404486d8880b3b5c56143b79de2141c2848e12863f0af491242739ec608ec8e88207233109966f68e290a0e38ba054c0890d36160409b84df29ce3d549be815b02ba193432a847f09d24984054842f1efe099409091e7020e113429e86d9066e0cc48fd831f073633d40ba827304190c7e7878451074e0d9c1c28b05076e06e4702831f0bba40ac41c8fab041e265c3ff89d4876f1564202847d076d101659284051a5911f65be8e27132a3702202cb250d82087c5dc42659eaa11fc0ae80a308fa00bc21780a902b61014a73869b0fee0eac1d2826518ce32943b581068fef137c36c476b856a041417481ef00e91b0659289ab135226547fc46658bbe30f2307d199020a3cb22c0c08908c902d606180b48ae7140c27e8e14897f057c8f3823a88e31364aa8443381ba39821dbc9dd20550b5663391e28113251c04441a187e60fbc1dd4089a93e022420285cd034250ac1c684332a0644143228e17015213a416a8137167e3d540ad86610caa11fc23e810525260edc2b98b3c876f0ef42e683cf26160edc6f3817506ce0e741cf82e90c5206442ee8b0308e23ef44d74471a05620e441a87e5104a1fdc2de866d0a550ede1c08331180e4daca4c42d5834219142748089080a173421983bd2856385c8829503293e24ec09b8b3f1eaa056c32684710caa11fc23e80fd1f5203cc01792dd252605d488b836711a6326435e8837106a1f147a285810cd2136424741a1811204dc59f94e71eaa4df40ad815d0cc211fc23e84e9014610ac01782d5020a3ecc19b81a105d10b562308f55106219543268405293e03cc88b81211efa4ffc16a83ab0c26154c5818f0f132a199449d42d58c1e154c3608b02811304dc0ae815b0d3602241c683b7233e0b5425f839d02ea39fc7d442d58c220b5225fc13702ba0edc044864502b6385ca4f923107460d9c1c08171097e2c0c261876b16091fde978899e8ed7487c8cf8f5909b200342298c35130d130e174921d0cc22b6426244bf8c8a13a470b869b127612fc2cf83f90b4e022c0358069020e00a40e38b031dee19a446c89670fee3dc41da94430cf651f44cf44bf898a03cc32684710caa11f4038806f00d20f9487780ad004a06bc9f78c990d7a20dc58884bf0cd23b744b38a8e897f32643488a7f12de0d5c51843b7811204dc0ae815b0b9e0a8405384bf0242130c1db87fc8987169c8ea936907aa15c45ab44bf826e0a842e780890c8a13a470b949f24620e8c1b38381097e130c3b591d5243e2c142d393690aba47540c8866913120ed4a21867b0d7a20e441a87e5104a4e748498a0a931319a47b88a6b1ff11dae33485cf0ffa1774535902b09b23d82261d49f160512fe0ae80a121e6220c4f2802f08fa131216ac2a51f21022609b815d02b6527c2ff869b01ba3ec4661925d07de0fdc55e82d5015a467c2128617004a008c04484c5098603cc8f392490c9a19549bb84e929be406c99383a727de379c1b384bf0d83265458286659932273225fcb3515fe278436088390fca344478784bf1e123e0410f8988897f2ee44fd42d582ba49741fb8fb102b6173c15082d50c4e54441dbcfcb05be03ca16ac15d0542173c191925d07ee0fbc6618451012e056c07e949f0c1e0e743fe83f923aa27940c891e707aa3ea401483b7097e191c33284e902ea154c05782d5160a1dac5478adf0bda113c3d987691172286a3b5cff90bce20e441b8a070efe1da422788b914e10b565828aff143a2a9c26b8a7f055a0b543b587671fca3ca4873841e957b04dc0ae80dd0d362af405684250c2e022492483aa957b492c1b3815d24ba0fdc1f7807319863ec40ad949f0b9e0a841d5860f0ffa47544f28107160600a425f930909d2191c1c08553160a326435e8f67171e29f24f2d0f313c927ee55e91711631259e4fd8fcd2032259c2e2897a932b20d4412899524093df630e86210755273635c8ff90bda17bc4e64f75866a0ccc03a4f71951e0d645144f678cd2281c7fc8a28940f20d44129093140d29ae41a8825212629aa77bc9fb1ee91fde348851121f216f441587f70bda3d62778cef10a1a385276ec35906b625b24fdc4db12ce27ec1ae897a92cf0d641ad896694d728341ac8a6c9417282c1ac8a6a9c4b386c5574c6f98de14245ec4cb1996214245f746458c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d7463f8c0e914731ec5cc82cd181d227e28c851b115e227c8bf88a2973b023401b8fa518a92e3e10f822316852dce14089c59c96023239ec281097d18164e2860510ad12fe95b8b6f00f6089425f471385022dca004c08d006e0a0494692b716de039408087170e261cf400481dd1785002600486ee96e74a34a5692b680cf0a3c6048caf1762019c945493d979a33b449e899e937f378c0468519137d2dbe2868c0496c714246574b57811a14645a68bfb18d631da59ec05f00b2119a592c50318e5032e1408bd101962d0258dce5702a6131204fc08d2566027c5e34b19a58a2d02588cb610a1a2dca57fc08d077a166c28f81f1228d0c261408be501a62f42182c3090609158657f856103b62fda4e2c04900862dba4dfcbcd17b22d0463f8bec8fff26fc3ff89c495ff15846164ad183b607545f9446f80be01642374abd8a822402211c4230662172415e8423180e4ccc18b868b1801072e03a950b0395189e2d1859b157a189a561cbcf173a0a3c046803724f61bdc3a490cb1d3d2af67c5862a955f17dc8624aa78d1a0c7c2488f988f7b110c3de4a7f8a1a3bd2538c047008634642868d2894d70a8c7d94a5b892e379a50fcdff05f637a250ec3ef13f528669d3862d0be64b9a505c07100e60cea503c42d08c927ee216925c93e31b141d149e5847653ac1204147828e0afa4f0c1d9143d27761c0833a85771a3415d49cda94a316c56e46519cee194466c49a993360a1c4eb425f8bde097a4cccb1509d62baa4cad2071f363d2ca5e9510932707940ef8e48931300dc01a8e668f1715343c542f59b2e0bd46d449258cfe24924bec661094125be98786c891a71a341c1488791a6221a4b3c5ff1fb22f4c5e88f3292a3094c85f4445818e11148c749258cfa296a2a4c0490086348c69d89251a7d01b62a48407086e01b484048f79466280c5108c29295e27d2203c407086d23666c88d928443333c1108df091a7140c2808e0a80c3176c03047d9832e170411647d788ae143c3ec87d720063c022f4c2010d2a17a2443cedf0a1a383a43cc36d1e4e54e2433c2871d71212654b89ad041e27a453188791651052e1bd814a8a5316d429448318cd6286a0e4c5fb0391209e33f8a5086fb0a7c1be422b8b760a1c0fe822a902f144c78f41498a2205223ffd05f1e8d1ff608f91fa8fef0abc89a434f8f0617e439f417f86f60d3c3278f248297052c0bf8b62857316e415c47dba97a49623b5c6d322c509de8f582768e6b0dec89746e186f605d2360c36d0fb6205a283d12f20520cea27ecc910575118e28384fd08c5063e0f5818f06751ad6019910d1091194673b80c11a41131604683bd1b3512f625e84c480d301c4034460f8c46219a2d3cc971b8511fe640847e8b03076c0f088f724a239322b9c3f321dd156603d807f19810a4603f82908aa7167c2d3862884230844722446388c63aca29ec2b105d5137e5f0936888ff38cc2808e2a879335fc11a802526e9099e34d84b904ce16c211cc613079106de06d8239011506860d091e0801b00345c8847f011a0ef4325859b0d6a31bc00a815b02ba14f42a986ed120e040c0db84fb09bd154e8cf84fb02ed14f671280a117ce241c3b182810302038458d8bb089bf32b42848bea88ff0514006417782f605dc1c08de687a70f4c413444d87023dd41d144238662527460343e5994a0e8a1eac3a30c320e921e9c487091235ca1e8c3d307a201cc96d40858cd60ab4211400d810a0f54006815d02b61914a4f84652abe3ea4a844273a39e041a006c3d5010a00343228e0d293e4d040af80ef089a11fc26f850704e60f92226c15f01de1914a4f84df09fa113226fc0ef01be137c083955f08c9137e038846c889b1134706934104e6118c1f2c223132d0586232864480d301a4236400d829e0f543228085293e49840068acb02c20f92219c23511e502a606180e305924c12031d34123a2018a042c0a9010a0f54772864509be0e7c1d0815b0866379a26fc0850152056c6f3838107460cc47d4447d81860b24a564433a4961b64443442f97d214346514085815205741ea864501ba10bc0428c62885f02a41ea81768637194432d831a8793186c1508f8e876b188c92940a9801a02a41ea83b50c8a3b94217814f08fe14f4706840d0a0e088c56583c91c5910be322815f085610ba1dac3d50c8a383477283b5001a10cc5659201089a088c29e84638a1237e2219c3d50c8a02a4215814f001a2b2c0b0c5091aae123470e40a9826a0f541da86450866118c23f8e0d1dca003423e816702c202a426f822313e2141e75985031bed137e4c98e2d1b7603244cc897d06d6394a23ec3d5076a1914219846308fe057c7068ee5001a11f40b18de709be088c283853d8c461b62283c3a31d660cc40db44df932638b46a380c900f212fe944818088fb11fc772817d073a0e7c23e822315963aca23fcd030a06335223ecce7132638b47668eb312a21cd2231c00d155d11362848cd6876b0ed41ea86d91dc90f269b39150876b00341da82a10b9e0f242318461015652040af88091aea082c10380ef087600bc86a83b31d3a183a1e4c2a1001a0f241ea847d155e330c226447d82be03bc25f444d829e10be56583e59e0e122c6c443d5801a13ea0dbcad1036e28641ac8a8087930034925816b155e0a842ff82191596) (ReplayFast.packedGroup 6 0x2e3c6068b9716b646040ed800719b506ce08a80090ca619742d6865f0c9606cc13e836302a640bc26384e68367045432581b30cbe273400486530b4619742cd8153098e0c145c185ad0b3608f432f82eb15ba30fc63b8c0d07d6087c42341b3822a0024329865d0b5a197c3258153098e06cc13c827c8367197c325865d0012194c0a984c7022a27342d1859b03660c16314842d0dae139a0d9c115139a0a442d6859b047a002432981530b460e7436786d909ca06ca13cc363205e139a08ac9cd0e4202569478009801204543948a150c0a09e4182815502a20dc431183731f0e086414a84650ec202542068bb9051e3d044e28b4086e7002408a8279060a055439489bf0502197c1748a150c0a023401b8fa914be14721b8c729074a22bc958888306e10c1613c8009022a1ca450a86051e1a0dcc182862317062b745f68c59181a0a040ee89c4860b09e400481150e52147c28d83a50fe62ee41b98a150c0a05c425f42798012045439483a116ba00241d0811517621ca428c851f23060cba03bc59b0c9601da08ac0090cbe14642cd851b0c962e4418283630d5e3e1c94d83e905d23c9408a815502a23ea44df828f04f1045632f82e9011a2e0c08a8add137e25346538c59181a2e5c5ad828103ba104c11280071e810c165c88009011a0ef41f4801502aa0544728830525623e1c44182a109ce24a40b984f71c8d0c1604683bd00122e441f480151ca205440aa8305061114764958bc0861326fc1848c7713261d92184c73d163100561828015022b0dcc7868309073e054c08a44bf851e271444943eb98ee2fb462c8c0d172e2f2414081dd0d6904561b98b83011a0ef428c811512b228d419f871319da28021f4c009060a0fa40aa88e087d30e8428c851f065e460c5d8432f811a0ef432f85191f820bbc4518a248613168c2cd8624860b146428d929b24d1045695b8bb680ef0e843574009801201dc0aa815109ca0c14184864b02290c265c8859b0c961abc1b185190a3e0c241d1832f036a040c1b8c17312510cbe2cd85a30c52197c28c8b47129a0ba42b08b8f1f52027c5d943098b36168c314808d0a324a645a3894d171e0e7404f8c89194e2d6c4528bc8860b01dc17bc64b0a32146c792857484f3256425f8b18814b2e3c04fc5190a36267c13d89a280ef00240aa80cb0b5a166c12081511722023401b85190a3e1474052809f142a0bdc1d582790bfe0c140da81b11ef20b14081807303a2215c01789290dde01dc9ab8af3081a026c5ad8e3f16910c162d6859b0482023401b83bd0a322d1c2b08b57171e267c7ec804914590bde004815517220544052809f0196146494c8291168e2e2450a83eb1389027e2d1859b0c52027c13c8934813f166c2d186290b5a090428c9299168e25345c48b8f10b6027a052c5190a3615d40528f8b1ef902962d6859b02aa090428f851921a2146c2ba855d02a213242d1865f0c560bdc1748561013e011c1d186d506ce02942a1889f151e214c7d7891c85ef146c28c859b0b5a0554120851f21a2054497383f107d6027c28f851921a20bdc5e881db17990bde5b781db0a1a30da04fc0cb011a00dc3778af312b22c64837809e852316b42cd823d011a0ef428c893c84fb197c28c851f12f606d200acb1b02ad0026046865f0a32146c28f864b00120d8c00a82eb036a2e0c792857515ba122c5cb41159e4a119200ac00906c6273408a84e5073a14b400a81b395fe168c2d6851b0a3e055c8cf827d27761f0494a8b72822b168c28c851b0e420fa42ba4009802a166c2d18009139a045413c8629142a02341de864b0cbe0bac17b85190a3e055c21681b3233e06d42a48b7306e106ce4e6811504f2055c2cd85a3001218a432f82eb0a32147c62181b300e627ea13cc9f10db1045600a8009139a055c1ce8115142a10b41f5846504f22bfc92d821901420b14956929116e62f645bd8ac3176d09e62ff85ad0b3608f48cf8f370f822dcc5e88bb717b60a445b04115939a00242d185ad0cbe166c31486d9022a0bbc57f902f2ad104564e6859b0b46002431486d90612055c1ce808d006e16b4ab48b9923d64a4413c9293252a413c2964009939a02341de865f0e422c6c08a82eb24e62e0c2968009254a2dbc10f8b80822b14644e6839d0e42197c28f8115058a0bbc868821912b22b9438c8a34822b055c28d85190aea27341ce92e707e20fac0fc85ff0e4216b42cd9273141608f4182919f065e04545cc43058612023401b86530b46197432c864b060a2b4451a8b1112a2413c5e847198e321c4c5db46278a3614642ba86270b46166c7be862a95cb4a345bd48e1a5320e844574765937e02341de851916461d944708b4c95a32b445988bf4939b02341de8ae48c4b18944e64ac38e322f6a4bdcaff05d52536262808d077a146428d8b230eca31dc4098ab2812b16ac2d6876302de025249ac5a30a32166c28d862b0aea253410748a1914231ca452c413067e25ea450c08d0a3232cc5ac8c7f181502765b9809c91272ee45ea8ac317991d960468bfb0a4a31da176d2a900a2013c026865f0a32146c1b982ed1706224c45088a50eca24d462c8c77170e2e5a5e0d04f17732ee40f281d918252ee662c81d7184d2d365a683d717812ec600a81569733028c0a98dea96bb4a640aa88af9bc6023428c8c7b196e)) (q (ReplayFast.packedGroup 6 0x410c67587cf059e4f4495a4605892a435475445d580fe35ac072872f0e4e04ac1ff85ab0252080c3988af30be216c46d28dfb188a310475381711d6e141422484a91d623aac75a8a1d19d60b3c95a85c71f8648822d8c5b10e5e1c6c75245b1a3fe37ea2d6c2fb232516ae6fd88b30e0e1cbc06181811bf5168e2818eb689ff1dec162832683db0fdc0f6443789fe3ad21e3c5091d6908260fc88fe827304e409a91f0827b341c2818cd8827340c405585db027208248d389d31ede534c14f813d005e0f1c21b85a30c9a3dfc74e45a3878e176c044843682730b0409c90c88b3707f4143873e808700c4021458b80f2032405a8f9d134a1cc439985f115e61ddc9918099064e0fec0fe85c703ae1d5a2c4c253134915ae69582fb1a25146e0f4851a8a3314644b5835d06b225fa28cca85133a0d5c51142298b8a146441782288ac313441fe860103f642c22a7c7dd052a08142ea8323047a064445c454981860344227454388ee2b647cd452d8bf22eb2293c36f0cfe518228fc4cf1f6d147618a8a5a86534bdc194451ba43e306a28cc5c50d45131e2f187fa84f7276413d89de8417082c7d644c586b626ba18cc64f063112fe2e185bd155112f6a3c8178894b17142e18984888f19fc52a443586ae1f221f5c819146d0fa634e81351ea60dec7b79037074a0e9c32b8661058233d41718156876b179443343958bc256221b9c64719d10dc628982030e5900160028aa686cb00143fe41b7800a06da133c00504cd0d8e0028d808473001411c432f800a3cca18fc005063d0c3e00286168613001471e426b800a09aa183c00519550c160028704811700140454231800a08c2181c005060d0bde00289fc85db001485642e3800a0b8a16ac00524910aee002854e81e300140784297800a3e8a149c0050b610a460028662851f17142e1898a851b13c4223906a850326ec51c901d138109f63ad941e84f3009c0168409104109d62938434828f493c0a341b58cd2538a0d9cfdf24310516198853c8277324415d408586b2021208ac5ef10f103d625e903a81c3132c629408d8d360232065c0df0c1d03060608394814b0a5c78a40438086363204fc66d1d2d025604a9144813b03d40bd40958b161622046c4e10275019e26d86a6801317143da400783ba3072002c005011a0ef428c851b0a3e001c02e804f00a20a340048be721962fb448f89a703620d8c49984db1c36238a004c50900110056292891e80130054003c9a1011a0ef400280070a32498c04a851f142a326c024848b1726386c37689070ec6038408181b500cd001e00380091e5e3ce2004c00515a5001e0028519013a498c04686530cba166c50a8007013e122c1e08b9315f20024250409f800a14645f38503011a0f0458f9109028a2c2a003c0050a3614649318be7142a326c02482811962023401b86530cba001c4098aa50c46122c2508c3b172615ac0f18fa918120b1494c8b9c813b02540028b6317d90256002808d077a025471087211961025600280950e421ab204ac00524c50056181828d00a2013c002851b195e308c55e8c9a8013473c7d440078a3614644098ab304f62ae2002c005009e0a3402e851f0a32001c1b181b121120134147805b00b2010402f808d006e13947218094800f001402f8007002a0ed4002804d051a0a3c027804100ba023401b85ad0a32166c28f92910012055412081b1012b413c4df4009800a005400380090daa01de02c805f08d9002600a80050012001c18186d900ee12ec27d4077800a013c1469291009a0a3c02d80590082017402f808d006e16ac2d68157085a413c721821912cd00560028303051a0144027851b193e2402003c005051a017404683bd0b4614642cd851f24d2001c314801502aa054472882a1074206c418440158b36168c002828d000e18a4934804d00120a3c0278041011a00dc58d815704ea1bd438b83a105d9001e002926900120a340288059009e0104025805d0b5a197c36c80070d8a2cbc79e807707420a9c5dc80150432055404e4077809a0a34147804f0082023401b85192522413c1b240098ca619742528908800f0c0c48140058cbe14642cd851b0c960024002809502aa054400383630d5e13947c3929b137e027c03b862305d20b547d48f5c813f0d8c450859b0c961abc36b808d0a3225342828b54800f002432980950b46029404f8006814b00140aa81b2813f188c04f4095812a0d8c00280090b36192c06584e502aa1abc94786d7011a0ef42cd851f014a451c039957c814b02341de851910c62d1c59280a52575032e17b8095812a0014004808d077a194c32e85ad0a32166c28f80cb02a209040d9827904fa4a648a381b51ef20e8c0e882c5020624a450a849b10ae05b408a91ad0a06293a13ec5ad0b3609041488503114109e604a81b30e42189a0d9c65f0c9619740048653000a054426384c509cd045604680371f4a315a04ac155000b00145d84007996a140c5f74005800a0024329865d0cbe166c3258153098e001c04a8623085a1abc27340078a32147c8c180070cbe0bbc08a8b8315ba2fb45cb8bc9050252b208ac5190a3e460c1d0832e813f444436c40078e524a3a002c08d006e16b428c859b022a06cc12080cb04fa0a445a38b57171e267c003830f013e14942ff8b4305261d7c0029278800f) (ReplayFast.packedGroup 6 0x178c1fd8455089d095e2e185ed0d1e136c27790931056208c7f2877f1e523da484f90270d72242c12b863929210f1e297829086e325941ad89f683930b6c049ca3103923f241b88a21078e024c16d8a31039217042df896d141a1394ab843c785b628c40e4837114420ff48428a0c86e30b6c1e38a3081270b6c51881c9012625b4ab884e51ee62834512884b1425024e2658473083a024c51984ed1ed6105a049c0931406080416d8a310d2a072485983990d8e26dc4fa8a290bd60da41b8945f0aba0a0c14386d1041d1076265847309d212b43e886bf082f0b6c51881c90126280c1c5836d136e2d14842820f141a3dcc4b18a2485b7024c50181c9082e083c20e89b7070a4154509896d08ae0d6c16d84651dc50b6e16d8a21026e481c50d441d882e083c20e8a0d09b606d4415820f141a11642f280931406080c0e48a1308ca32a4436441d882e0b6c51088ad083a25b421bd10528ee0fcc05591d924a6174c030441d85b628840498a0319ca5104519441785b628840498a03039222b4a5d8a33026e105c5068b8d167e126216dc2db14660724a238a1a85b7024c50182db136e0db42f7958a85b71d645069127083a25b2049c093209a26da049c1c9115a024c510835316a20504a3d894716be2834518917313ea132427485c30cd228cc33f836f2295024e0e4809329b228ca0e4c1c912da0b6c7af8a0283930724107843714421b5c36a8a31146610762e290091425072616d8a03086e288428e858b1466072441c85331821072621b8a210bfe162c36c8a3305b6280c0fb8a2512c628342dd82190fea35b451285e105b6280c20e88ad0c1654bc6d7855f039228a22c5c2db14060e4c50d41c986f207248604533a04641344fa836f136d128e2ef84572896128a16dc2db0a3b10dc2658a2085b710dc51082db141a0ff428e8a310da61b5c519820f08b217842a886070a6628922a8c4ed0f9e20e431d84ac8a67144428e8a310da628cc36b820f0bc211642dc843714420ff43498fe50fea4ebca8f95790c1607ec627896c85b71474518853312da0804272843714421a4c36986d71466083c9a085e1144a284c1ff93af05b514ce28e8a3109ca0cf421b87f901564404323864f0da623dc0ae815f21fa4f7a28ec4371442147451985330daa083c2db88c1142514ce2758a128a3b14741ad896d086e288481a8551136e0db47e385328aa310dc51091270f0114ce21b95891441147629986d5041e14744db910f1435147621b8a21099e2b3441585b70a3914ce21b8a2114663c84509451d9426080ca0a4437915a04dc21b944109c2481c0064499936e33944b64437878e10dc36c9465143510de1e38a31141a22b436a8a33082e280c1bd8b4f1435105e2e184db026e286c7cd8a13219e019c415896d1fca0a84a918d74878f138c0978a1a861729fc70c42db8f9e20e440e421181460842167c531184a0d8a15dcd351a42007c02e82db0576349c0d7909d04320b3c6608e7729c2343c2a8804f1a560b942988d4d03b23d04206830a859f0b6c15d8d2700ba007c0d7804f1a5608d406081d5019e0b3c1728d4e8617008402f83ca85770b6c0268d1300a235040278d2b00b6017401a81d3061634f41e394e11a1e2e5415d82190e2e34244228d44878f013c69582db009a344c6608225172a0b3a185c04f1a56074c01a804d1a260b941858cc11cee08947a086ef172a105c5798d0f1a924ad40a88d1686170c2c68782db29c10c2e0278d2b03a600d40268d1300a2350402d805900ba017c5ca82bb04321c5c7218845078e351216dc04f1a560134689805b00b2017402f82db1a1e0c2c73b80cf1aca030424c8d27172a086468484371c850f1e21683c68933016c00d805d046a35fc6848437885a34f41e3c48d1a910c2e162804d1a260b6c687884f0e2e00cc0288d41009e34ac01089e11a9a0c2c69391c70aa10c2e162804d1a260b6c687884f0e2e00cc0278d2b05ca074c37a42db8616013c69582db1a620b7c69381d3006a01349758d12825b1cac096430b9cee033c0a780c105b634c41cd94cc85b7013c0268d130ad60b6c185917b1a1d0c2e16d804f009a15ac69581d71a260c2c0a78d1706563a9216dc323003e017416282db1a4e06bc185823507550c2e690804f009a15ac6898e771ca50b6e1638d34859f538468742bb859a213a095c047218504a68fb918e818337ec0608d2f02520aec6e541299bf604ac67580c9025239546d2412b9bf604ac0608d2f059e467c06a8dfb0a123ad494987db140d0b3e6fd850d1d6210b41e342bb82d2168a095c50d1d6104a66fd80c11a5e05bc2d140c18182372c6fd80c3078e04a475b81651b4a05446b587e9102104a62818dfa818303042d88da4818304ac0b88eb7025203b46238fa9057a0b3c0aa8ceb086e479c16d830b11360aec29980c0886f04a4167815519d63ea4162812b02e23adc076811d06ce37ec6238c4518823a648ff8e650b161cc422482f315e63aac08d92b5092612641b1889a859f37ec0958171086e3ada095c1290b5604940578c471d4e05ec0ba82591cf20ea428e80ed1bbe124417141299bf6030c9798dfb1cca37ec06181810b5617c46b58dfb024a4ff42d88da501ca01fc0578c410e5e1cc43938af3025204ac23985d506ce05ec27486051a4a3ac475484891986))) (q (q (ReplayFast.packedGroup 6 0x16402f846d0042006c00f812509d2005435b8041026e05ac027805b026a23bc466804b099e0072027c015003e006c0108041024a13a40b58557026a0174027836d1111013e027887103620dbc80f88b680bb0054813883520063d14025851f119d012e2ab80151e86012c1a58fb903f65204421404b809e0aa431e901f0c6a15fa020c12509d2005447d813702d604d448b855711b60ffc44582730f0e12d200fc015001e0164025804d00be05d427a8367070a0e04236802100ba007c47d891707161f443b7945a803f003c02c805f08da014400f8d670bbe13a400a804b0a920aec41b88350eda0054020883f11f224c446b8889118a21040dd8cdd01620abc71f82fe80bb003c02c805f08da00842ff8051003e359c1b384e9002a11440278041073e0e742bc85491afa249441a883b104a1ba44a5883f122a23e44988889118a133cac983ff19ba143c3ea87b680431b5c00790850e1a3c94237401d8d7620f43c287d1095d00564a9801d0daa005200ec953001e242402c805f101611b200dcb3d001d005603b800f802a003c0568943003a006c00f80210eba17b402e40ad91f2178c02ec0ad0a82105400a804b057601442ef90d31aca060439787070e36017422183851ca60bec2e8839b018209449b280b3112221c4040881a80bb0bf413f92e2802b02b40278683002a017406390b3073223c443b88bb03760e2474440c789f223b202ec0ad002a014402582bb0712110a00ac36729622422007c0ad05c20054007805b20821a1c2ef8387117621dc1b488cc80b723f402d855710ed016e1b685df1199003e05682e1002a003c9a988ec801f005447e801505c217fc05680210096017c15d8ef5001e35ec2ad840d08820f2c776400f80ba0b1417080ad1dea0144777804b0576031c0278e89009a36cc02d80150bfe0104019800f109e3bec38887170e0e1efc4f086f5231e117c77e81d51ba6136c20680c11df2183425d83cc80bb0b840568ef500a23bbc02582bb018e013c744805b002a17fc020801f00ba0f648de94e11af600cc2bd845f0f7a1eec0ea81d315e603047319323035e08d467d457b80a23bbc0268db300960aec063800f1df615ec385918f1ba6136c4658ef909762434679889c8af7170c0268db30e2a213c33584dd203224c22adc0c708be1ee43dd870715e6463c9918dd3029e33ea1ecc02100be427473183d9079e3bb21ecc04f1d12074c01a80511dde012c15d8041075a0f62220c41108263be40aa8cfa87b3031c02b87bd0cd21e947e683d880b7005417080ad11f6172c8ac805b009e013402e8f250c8e193c190833b074909ce1b68440802b02b420a804b05760144170844304b209cc2ab80151115150602582bb00a201342a0427385c202b41394541ab4236d2139c41500960aec028844304b209cc2ab887a84e74d4c20a804b0576014422182590aae16ac2ef948d04e62244805884288873bd42218eee85b72e2c16d44418bbe236a170c0ad05c2014402584e9088223e220ac04b057601440278e8d08863a42170c2e10712254a1e6c91511ce3f5c7fc86bd0cf630ca170c2e111f2005605685cb22b23dcc02f8021079e007402d810700960aec0288015088623ac2458efe802b0f34010805f079e427478280151cd90f3602582bb00b6014402e85b10be61e8419d84150ba100560288f0b00960aec027805d00be15ec78b83cd00290b8617088f8882b013c0268db9117a3a421e6c4430a823a42170c0ad0bae0b841b39027106a209441c87e500b60164010805d00be252c49390f91c6e13242ad89310baa17342e788e7079a390c20a455b86460144027950d0be6156c2ae8657273a064416382e903910b861b39027106a209441c87e500960aec028804f0ba2252c4938e3705c224c4a8685f30aba4e9c1cd939d10ba087c06042e180ba017c29f857b05c1175e05691bd126217241b3902710723f8c056804b057601442ea85d1208a22241cd83810c5a450c46245d5815a175482288888bab0d9c81388391fc6200441f8051015a012c15d80410162413c86945d19d96110c76245499ff2409c47840ad815a17542a4820f0ba213dc48a88f90b6e13a446045d1815a1a7c2a486d88b5704dca664549815a1754274804b009a1b544a988f90bda16ac48a854911ce174446b81410dc117461fd85c30bda019c42e82570c6218cc333866b0d72249c16d883924365484444454992a6441442e8549026e2314a668ce106f6235a2d5c4cf2012403478885bd0b8a239c493885d29a60a848f494f111ae16861ac81c88aff233c45f932d10fd155e027804b2915152609b85aa84e72464467836d10fd06c6028804d0cae25f2056c6051296083c2ea86d300b20144027801b003e017402f860f12a6178447c82730b3216842d985d70bb217442bf86e711ce217405681b10aae235c1fd88f5126217a4401953084e7016c00e854909c609cca80454991f2254c2f0883f09d2010448a84fb07fe132c38685510fae43dc3bf87f50a92413c473922303c654c2307c45711f1181636b894a8bbf0dec09a94cc8bab0144026849d121116c6028804f0be64de22d5c38129990e1ea3785f50d06012c02e8299070e43122d1c4571d21162e2e191bf240914ce2f18ffa8a3b157489a44adaa961a9224cc55f0a5110761018778882f) (ReplayFast.packedGroup 6 0x130454f40658676003ca3385d9239e13240a2801b112a0b9c0d680650bc2068c22c828114a60ff460b855106962392140c33b001e519c00d82e7035a01942f081a30cfe093e7fe8b0a83470cec032800f00360b9c0d18191112a220c2ec91cf028a1324a33820988b217842dc866d22e20f0407085290fbe1f9c3f1855f1e521eb4403841b2a62025c14180a122aa2f841408b71088e3f52032c33b0b72003c00d82e7007f06b40c88063049d006e007801b032206b40d182d900ca00fc104833b0b72018c007824fa8ce031411ec0e1162908262ec800f22b2519c15e833b0d2e0e840508075052219ec34484590bc216e42ff8ffd161619b41e08665161d02860138023014202b201fc00f0bb245648e7801b007e06b40a2946726a208245568a4314da2e9455a4209801e4d440318ac68343038457a40c580c62c82032c5d9001e473c00d81ad05b2018c264946726a20af419d85ff0d2e119456584fb00ca360c27d8acb09163c0c97082910cf62b3c582828d15e1019622c8aa48037003c17782b10cc201942ec91cf0992519c8ac9351058a0cec2ff82190d3e0e741d08339047608f48ea8097014e054c0fd820b0342006c552811b08b235a4062844104120eea062c4590b720b1410c83730c0605e42748f4f15e1006e00782ef0cc217648ac833b0bfe473c1d091d500ca08f4105833907a208ec053804f0342054c0508fcb05620ad4a8d81c7073a195c9a882bd0d3e2dc41ee8f3b1f2a12842ba816f14e2341406282c5043235a468583730036093c6a78c9c87a3003c669800f0bb2473c0d48155053608ea1b9cd851dc2375496093fc80c75494007cf5f00c60dcc20e800f0ce6163458a400f86760f442f2837300c610742ff8a99162a2c8434a8203080a003c56344058ef22baa1e8c06306e6107419d85ff0bb22c5459089eb09c6449ca8d8ac7080a11941e886f8883b107427284c906e6018c19d85d9158e116c4f585e515d6147ea16884b0f9e147c590445b8a922baa20ec47306e6018c19d85d922024d048c48a990c8e193459085110b6a132c20e8ac70156449c4f585e5040600340ae81251a6631344558b7e883b132c239856107821f1c3e7848f2a7a4f221b9c3730da655c21b9c4e503920dccaa08aa486e719c427184c9067611641b98a8307fa1b4c7b98a8920f610742748cfc86e70cec27185d90ab6150c2ec857908b60dcca9945798da615e22bdc511078231442cb457984060cec2f283fd0d2a11642dc84e5099217fc2328ca9178a165c3e787ad285a10641e08ada8ab71a5436995331ee6191c5858f4d13ae1794101877915a9152622c83fd0bc650b41a587ce88eb50b4951853288b7276442589ce883b157c3c7434b8fea3f942dc841f0c16025c141915484833dac1c540638a9207240318a8308e619c419d85e10d6e13b42658c8f147602542ad8a6c812b132c27685e107fa41ec2a8851f1511018e0e48549067617842ec82ad069613b403183fd0b72133422c85511fca1fd428f841f2a6230a404b8283048207ec5e2863f0c720252031c4ed055a19c423994af102e1adc20e836d08b6139489380631d01116e5218abb23ea272220ec38b13f21f44092942d154213949cf434b8ce20cec15685e10d6e1a442ff8579161616d41a58a5700c6139455684590782199458791f515aa10744eb434b855a19c42bc8b0b067617842ec92430cfe0dac41c8837106a2c247a2847506962ab427280ab224e057490489d686971fd47f2821908b20f0426b832108b6106c0fd91af069515e619d85e10d2208643fc8f39155a11642bc8a57248619fc1b58839106e20d47f287f50c0e3d1491185950b2215741a58815216a11d41de845b235e106a2bcc7f91e720cec55684590bc2375c56a83fb0c0e20e482384c306ee47d44eb45498d6e15222adc4e500c50c5e60f823b03ce0c5a2abc1f9007901060208e010a02380a1f0cc1715e10cee10786d706760e04a46433b9ee64214a8e82a107560a74505833b1f6228621c8c6911db10c861e087e51fca45c47ad841a80c7176400691010c9e193432393412ae2474408c838129460c8419983a105e2018c11e80a71f1a11bc1f083908a93138c097800c8a8719cc3b540f181e2041a2a0c3230fb9147e26683fd08b2181a287c35b040208a2261c5ef22b912ee1ab86c086870abc1a144378a2216f42c1400f801e10da0e2c00f038904e60078138896b003c2a1420b801e082a13cc00f04f1051e0078146895f003c53541cb801e072a07ac00f01e9127600794d6801b003c006447b801e3eca237c00f1ee91136007844c88db003c261445f801e4eb2221c00f129d0afe00782be8883003c5b64353801e0d4a20ac00f16a10f660078b8c879b003c2e94399801e2dd21c3c00f16d50bf60078b6685c3003c5b242bb801e53e213fc00f266909ee007885884e7003c5a7420d801e08320a6c00f029906c60078954811b003c04641af801e251a063c00f128102b6007893680ef003c3e54075801e11ea02fc00f12450176007892080b7003c48d4059801e2442028c00f1f2500be007802e809f003c03a404d809a347c50f404d91b23652025c50d1d5d0106281850d1d9100866cc850d1b71007e2dd859a803b37e42808df480371574825827a802b17d4149400f92120144026849d001e)) (q (ReplayFast.packedGroup 6 0x134c2de835d22662cec01d882b0aba16541ff87e50ea2428457389ff05062b8c8eb837914920aac7b288c2812b134c9ee87d1105a56fa03dc065140a41344dc8065140a014c09c897103fa28bc2da8511142e21543e7942c80cb019451940778d260ffc2634065841e01dc19e85211906014c2068095127616d423980651362489c4c84065899601ec816942d00ca1d4441590b915d9019603d8f6d244211cc28882ad0d261bc410081970b6a1f6429c856900ca1c0c3c8837505f2230c576407b8402065c2da82ad0fbe1d348308ba922be15a44ab856300f502562da8077012a027c3a689af032e0d5c6db409f80a6132c27280770a4240b47b6942d013e41e44c8819706ae396204ac0770a42320c1418095205a3db4a16809f80a6132c27280770a4226440cb8357244239641b3923f074502563ef8767055a26bc0cb83571e7e122c16b407780a6003c2888077166616d489389ed012a23245764095801e1f3ca9f407780a601dc89389b9012a20acac940958b7a14444648a1680ef134c2de80530a42320c28883590d5220ac03b912713ce232457340778b7a0ab41ac85211906134c35488231eda027c09288290ed21f1441587f500a602ac239809502ae03f416982d7115201da04fd3e900750256893805280ef16d40c882cb0476123c14193ca80a7049c7af8127001e02540298a9b1756025403b847309a2049c0078053153603149e48125078219bc247809f0f523f943f1882b015a45c204fc4d1013d03161e0866f0f9e1f343e887e50f8a20b48b8848f015b0b348b5409580a629bc7af812680a7049c04a80770cde129c070852300a6208c056800f159250741ac86a8815b014c41187c30f4e0254070852500ee06542918035055a049c10c83fd03ee13448b787af0832033416680ad0dde2bcc959809900fa1aaa056c00f12ad014e03b8095055a03842918525024e02b481687e10cde144434984730de2031433d84e909a20ff429084a70a0210643d48fe50f8a20ac3d781f701fa0b34583805309ce0f4a062c00f024d02b60078ac9018a40b405640e180ee0ab4093866f094e068c2c3820301c2272c0078ac9283a0d6435488290ed2150416840e18346161c07040e581d2039425941a38346049c03b87df22e2071a0fbc4d506b245aa0e3c1c7001e2b220e3c2ad06b241820d1c077024e05147b682ad0cde129c0078ac90b7a50741ac86a9069220a4092876905ae03f4273815a824f068c563407b84020d5c15681970b8211cc33786f30dfe01ec032822d0e9e1d343b48b091eda0b4491082f91cf90196032809a80f708041ab82ad032e170433788651746049c04d406586ae01ec2008064834701dc0bf884b132105fe0cb81458b7e0382062c3ff154502b60568f2a812b025456340ad89d62a8a04ac0770cde0ff4268853b0a021e3a03bcc19141d01962398201055a21941a487830f0a1f943e88f3f091a12ca00fc37b003e50840fb401f80ca007c1a690231ea62e8432790f709da132c23985e1039230a46478a4320f6296200fc34d00ca2c2c336800f20463d4c5d086e7209a266c52b8657039216a44eb8197258e0dbc80e8b0f003e20e2032c13502fe083a031ca8314ee212c544403f85420f3200dc6472661003e0079351003600fc15894b280370cec0078063007e42f4a3385b90036221406281910479006e032803f001e17648e7801b02a24e640aa94670676449403b8095182e0db44ec4077a77e2bba032c03f001e17648e7801b02a24e64a338065110a06446eb95a31506275c56a8203072101962ec800f239e006c0aa9124807f176400791cf00360554892800f26a2019403b81ad032200fc2ec91cf003605449cc9467028a0cea032c00f00ee06b40c8803f00ca0cec2f0801b020617648e78155034602b4141820702a24e642649467041254c458587f507fa154201fc03f00ed068e03b81a3007f003c0319351158e0cec2dc803f001d068e00d800f00ee0b740d681910bb2473c0aa820702a24e6408184c928ce4d4415e833b0d2e17840328479052219ec0a28209049d05165218ab514da0abc14040778bb2003c8e7801b02aa456411d80770cc2068a03bc5d9001e473c00d815526a20cec2ff82070d2e4564082823b0552119401c82ed1972018c0818243041607ec9ed83d1038e05449cc80fd28ce0b14171805f073e29c403b910b07760f741ef83f1028a239416c40778bb2003c8e7801b02aa08ec34b8039040e456408282a905da0f440e39351067617fc232810314e20e7c14f82e31972018c0a89399058a01dc74082d98bfe119468a8ef31cbe3b0401a8e3e85530e8490e4207840e4f3a0d1c3a105d105160d1955d0289068e57d8af5034318043e387ae828b291455b8ab114de2afc4e5866d055e1a4c2af886080cb003c2ec91cf003605449cc946726a2068c19d401b801e519c9a8833b028a006c44a82e7032206b403281a103472a940d185b922e203843ef8a4b14f63ca492141a3954a1784577958d14990686032800f00360b9c0d6806315f60cec007935128ce018c00d82e70322019455285b903410196007806326a20194563800f26a20194a33833b028a006c44a82eb05ce06b40d182a90322290c140c66d0b6a1444348867f1a1a29a49218839106e1f9440a84830a55068e5208aa90cfe) (q (ReplayFast.packedGroup 6 0x3ba42818e10807b38440248dcf0a123b9c01e8dad02aa33dc04fc0c91ca9012670881510a123b9a01ece11007a140c774403d9c22012485480ad02ca05c46e78ed502de34d403f85891d4607d406f803d134a091c12c809f1d0502b60b883a4813f0c349b84049813e02b46bc80331c2202cc0898048813f027c7088c7d02ca05c40b785091b9e3b5469a8ee700fe42a42168a070b1208e4751409f815a38440b2817102de373c76a8d350ab216248548ea3013e513a056c497092238440598c7d01da031417180ac818b31f401a8e5d06c63ea2059c0c302de34d2056c11d00933afc24a8edb0092384473990a91d46031c82781e51dd502560678e7280b30164a0b406b881a3312000c001174e02545c280e3021a1c7428a851700022e9c04a8b8501c6031402286dd00d6318405683f319862d2c244807918da2da42139356812b02b40358c6100022e9c0688c6d2596319404a87a50e4a3a9405940d381de0572068c50917ad03160358c61015a00c45a5842b0a2624b4000935f0ae614dc48240958a2a144c1ed406b8a2a1444035848b07862e140628094819b13d48ce40c5890e31b42458b8500022e9c2898151177e03ac06580c518c9032e086888f056d0316035848b170a145428883c3081a121c6368bd700022e9c0a88bbf01d600dc022851708420fbc50e8b6908ce2d2c65e807f01be1b7436d8c2f0e121bbc37d87ef050a2c9a059c151177d0256634841308222d2c0aa8c6c80d701ac2458b8480d71e5c0358bbf17ae05442848c6c80d71c6c0008ea5174d00060358b85000203f2035cbd70002318404a8b370a2603b46f3806b18e205bc0b8816514b6124424a8b6918ba2efc63280c300fe0adc3ca870b25922e7c9718247185e30547d482e30a3501ae2818bd6800302b41f9806b000200cc0188b851696047402bc0dd009d00060008c75018a30bc0f18bd700ae02ca000cbd7018a30bc04a8b37000230540658c65019a015c0f081db18922fe40c3888117fa0c12066cb370a2600cc01a892d019a2e145fc854b005a0b3c97240578092033c28a851300ad033601a803117f237f45a540cb875e151c21480ca8003075400040cba45e15340c69385052501ae0628c2f17ae01ac03781d1019631d40f68001182902ce63283af232202ca065c1d1019e000460a81eb189203343cf879c8003033c0008b6902de02ce2818c708003011c28b851304a206fc3a087450dbe1c2c00080b2818b2f5c056850918da31e421380ca813f07d40884095813e3054074811f012a07640ea8c75018a30ba04ac0f9170a00cc0698c6101d2027c60a804705e6145c28981c10e9202540f880ff185e044463480d10ded04461f980df007903fe074809503e20bcc28b8513013e30540e087410e5e03e45c2803301a63184023937318d20fcc01e8bd701ba3e745a5409585e6145c289809f182a07043a187390a222fe40cd80e901f21d2c3c98749170a00cc0698c61023e011c37b80bf088231d42b28289012903e6074809f182a0bcc28b85130a2203b47d491e7058a2fe40e991ba81a703a404f8c1509162e1407680d303a6479c5fc40e981d22e1407c80fd8916318207ccc49013e30540eb82f30a2e144c0e087430e7203a45c280f917f214f43a58793019a31d41fa853125ca00b41e740f98a2e1444165819c81d3312417985170a26027c60a81d703821d2c3c980cd18ea2cdc0698c611f5203861fa8c07059e07cc298931481a70bcc28b8513013e30540e08741008e00dc36f848718da05545eb80c916950336289851103ca159a04fc30d18920bcc2898511013e31d40f285670f261df4196409f861a312418a831105e62cdc28b8511013e03a418a8311166e193407c80fd01c230bc04f830d18920bcc02480ff18d2034c0668c610766471c6038bf91f5200d45c282cb16ed03fe0248bd7019e033463093d70766471c206842b17f2453c5a540f981c230bc04f830d18920bcc28a85130926319402483db0f461e6c3bd8f85058a3ea45c2874717ad038608c809f061a312418a831105e62cdc28b851101c203a6148831f0a5e3ea45fc8b85059609d40ce40e1862a0c4459b864d01f203a407080fd98ca0fc442640e981d231a4068c0d117ad03a605f811103d90386024809f061a312459b85170a2203346308307180e2fe47d48035170a1bbc1658dc8819b012428a8513006e015e02b87a507b5027e1868c4906222cdc04f81dd03c203e45fc8c2f030e09b408c80cd103e047406240cd846209ec1dc40c5818e02b6634850d17ad027e59b81d703ca077460a8c7517f20c4418a83c6812b30bc1d08c7881071124094407b8d92391203bc5ed09de113a032c5b90366433a029c143028d004e00980532ac2440cac98b3480771a4c1a240138076004c03d806500a601dc54c8139166a26bc4f584d306ba44cc417853880ef00ec009807b00ca014c2888a951666279c09c85bd09a626ac0fe913310562154573403b80ca0d3454c4013894e004c00f80651531004e03d806500a6025454a8013224e2a6c2da893b00760ffc53c40139536134c54a85b511be23742908c830a22449c4c1893b032e44cc59d862f1052208c2ae855f077e1da454791d712f20b5c07f8a7900ee020c0ff8012812b014c09c8b3500f640dc092809f135602544c8409f824a) (ReplayFast.packedGroup 6 0xb360ff81b1219e2a92144c3a50d3604dc1d183d502f60a6412cc61105d9091e0539166843719a427784d916a5015e7e5823b0cee0a74a7683f700ad078e24e82a1125d07861f1853683bf0464089838d1dca05940b8816f1bb23be41728d4900fe38c42c480c124aa3c6c0f089a5048e09649298e9307e6487c4c480c3134a413c123825903be3a4c90f8e6e83c338c42c489a50182091c12c82a324aa12bc30d8e932ae607320e8c1e103c607441578a5883c7321431b8529059a0a24157821a83c3078415781e2859b321424c42cb9a3a143469b42b989ee13d400642ab8d3613d41b242679ba214346df41b78c2218640db41438c221864133400f801e050a074c00f01d10aa600785188527003c4244129801e04a2148c00f08e10a2e00795288513003c7474285801e3702140c00f1aa109d6007898c84db003c4b44251801e24ea127c00f14cd092e00789d08487003c56b423d801e2512118c00f129108b600786d88437003c52e4213801e2c7a108c00f135908360078ac48413003c57441ff801e2c0a0fbc00f152d07d60078b1283e7003c53141f1801e27a20f6c00f1669079e0078ae083c7003c53041e1801e2a4a0edc00f13ed074e00784e683a3003c54540f5801e19e202ec05d042603d41aa840908160b0401741a192be05f20cace090a1a3b4a096c6f3025906260ca8d6082ff01340af4149801e2ca2088c137041900ee0888ace803b0074281803a828b457c52c411189d62bc2080c03d06b651141c4859d074a52341d38323134625d414189e281ff07f43a8840f045502ee09980bb0421039619882b10d160dfc9f240d1846a2eba062c1ef1add02061d6879880fb361c2458f0480c7018c7bb833108de15c417840638ade15b40df82f0809708d40f78425175e08e416a861b0856062201dc04b1bf1007e08181568027130c4ea400f801e54dc00780630da6074a007c0630dae083c36980e50026007c068800f06d60db44cd8a5713ae080401d8aad15e217848cb81c506ee2c3c0ea8ad5208e144ca7d403b803e039400980d106da275c1b58a57001e266c487891300c61b4c272935121ee4d0400681c916160714a5485a50c822c3a00fc00f00fa00ec550898f00c600ec00780130dae039400f84e526a243dc9a08c2914ee11cc276820f0bc2132c0e48c8f06ce0d5c56d81971cb20bc491f80c5148d00ee03186d7041e01f407f800f0102004c2f084cb051a18e401d40ff801e16ec5be87f9130d020600980e5003e018c36b820f0b0e165408084570996154407f877f0fea01dc29980810b1104064c7820114ed01f603186d7041e004c2f080e50b7211641fe84cd0aa23f943fa9579244654c40f1810100fa092c10d828a820313341fe85510b7217845e286391ff9004e03186d70da62c540098b15158e040410740e580c61b4c36b820f01ca2c540098ac702032bac2f1851e8027018c36984e526a24d040098b2081cb007c03186d7041e1b4c072810101a2244c4878aad001e13949a8899b2682072458585a501b10406007838b0fa250b453b84ed07161f44a1680630dae083ca0f88351e8a263c91081c926a22a82072cc1700c61b5c10785e10da60344007899b03aa507c41c87f52a6226a41f080e5161e144c9e88ad481cb1a242fd82b915a903660ea941e81a3007c541406381a2018c10740d181b2072406881d10bfe42140078101130d03667b9800f210a15548ac820f0b32039406c8987133e41ec27484ed132e404c4d740e58aaa083c358908502022ab206cc0d1040245642d985990aaa083c0728f73210a537c0a28ab501b2290c288866d1b42044456341458aaa083c080c459041e0344358800f210a11940a440e58d624214068800f293e083c79c8f73007a4d0c4c3899b133e41ec2818e3081a303447b98a89210a29b400789810b8e0f043588a8309a20ff434f8145032e00f40e48361043a08942aa878922de083c38a87a7034240b4072810082931a547b98b7d1e7205245508ad5131e2b6c1fe820120f615ec27481d5159e177480941499e723dcc5be85e302fe0524768899a82931a5410085e31ee605245858ca9007505fe79c8aad130e2ad427583ff07ce41aa031d4c52aaa072436b8063001e3dcc0ed81e115aa263c0bf8ada83c31b5c7b9800f2aaa07240f08b0b09e6266a0f0c00f0dae3dccaaa81c9109607444cf41db8dae3dcc007908500c61a54556898715420ffca168ab50f9e0ec49bb89c880c7007c8428a6d1ee6018a0eacdd71331074e271800c83a30d5c01e41c788a2140454841bf86720cdc02741b383d6079c17441a383ea1aca0cec67d10a1066e414883721d101a62ff8068832b24fc72782cd1d79063609a815c809b04849ef40158d320052024c04d1b3e142c0244147a2460d7a0a1c6d9007904e61ac803c82531ffc7a340e181c214f2093c4dd0b1503662728aa480db036403641118d26112a086c37b0a0d01b6949806c81ff13c43eb40fd8d3a0c2207cc56b1a6103be176817481d303a4067c69f019e0d741ac897281d325dc51e835713ed034620a801e819f0dc44f7404985ea0122062c647063102ce1738cbf086606b415340ad815608ec5de943707e6017a024ce8705ea36c417d8ec2807b42a40248451007a35e4a2784890916330c7738427190e3dcc72b81568093))))) (q (q (q (ReplayFast.packedGroup 6 0xdec04281c90076146c633805900ba11fc0108c9302d6169c2ac80eb065239d42b582fb0b4602d202ecc6724a5016606d80b302aa477c1c6403f807a08642ff83a506f602140e48ca518ce05cc0b68c9503de068c90e8661093e004a01dc005007e408c02c86910bca0a1c2dd85ff00ca07240428089045600ec1b682ad00ba48842c9811510061e0c07f860b1f5616148c3403b80260a1c2f285bb204607dc7a4882b0fea182c4118f29010a1a440fe803b151e3fe49a2843f14ed0226042874d0ea201744158f4903ed02161ae835703ed019611694de80b3001401f828703da408c54c806500b22212032c00503da00fc8118a9906b60a1c2dd81c91b4e20ac3fa853315d5016633481910a1d00fe02c800513d607c42f0800906ce0d6c100806510561d442dd8089039202140928013023200fc0bc408986623d5c442406583e23d240e48ba128ea270a01fc03f139d016681189c2807f00144f581f10b7640244eb84f500250016032808d0d0e0e2434c82190bfe039408882bd06620ac4999831f2932301c14b81b317fe3de40d3886f000a00fc0b283a3090202245d7805903a60572088c1c906ae0d7409540e583fa1794143808d0712039429f81110392073c0cb81930272369c41587511f561fd41158bdf2a6215742b393e10fe206e4579932304b904e61c4808d01ca17e414386870b76537409c41cf87120234072811103920a1c2dd823f0ea21d4c415880f1e9214cc104411190de1a6419880050025039608880e5050e02342dd81c90256369c41587f50a66408c53b412ba04607da088c08d0d0e0e2409340e5811a03940888148824f52645ff8884822307f414385bb0412128c009946503e90396adf882b0ea208ac26c83b508b2117422b8fab050e07f43348229006a06442f28ebb0b7622140e4808525fa46c437f812b04b90236032808d0222049c072866909b212b46a983b4824f02340328287071216ec1ad81270bf2004c91b8139841211d40fa412780ca02341ad81f306d20d5c0e485e5050e0e242dd8149039e06eca0186eb101e37a4286860a82231a1400940e5811a0cf403281fd050e16ec10c85ff03e60a4c1b4834f06850236072808d14ed04065d081c8811b019414385bb0a662014412808d01cb0e4c009408d8b7648140fb4065939e07c4adf8823002640b4a32942d13ad00ee2ff9313001d004e0ff810114fa0194582803b19ca2754033820f0bc23384528808d10561fd400991d70aba3a84567408d8076049c8c581fe80272bf4289810114fa00ec0328b0500ce083c2f0951f159e4f441ff8aa500262bc2033c1ff00760194582810114fa33944ea85c5024e019c57c86671c6e571c4158a510fca023457e867d162e2b3a046c0e523ae565c0e4406780ca2c14093810114fa07fc0338a5118be33c40e488230599019e2e481ff00760194582810114fa33944ea85f7024e509457e85e70cfa20cc5788111154a019c567403b932e019401d808d045a04e2046c10114fa019458281ff0392317c5288831024e023457c85bd10e6300c4ea408d820229f40328b0503fe049c0468aa50b8621cc90689d5105208163b4854e811b0194582810114fa02341b6912713a902360808a7d00ca2c140ff8c5f14a20ab409390dd0cfa2bf42f99425011a275457884d310bd049e0808a7d03fe0d641ad812680cb040453e81ff00ca2bc410286d5041e16dc167803b0392092490642cf83fe133c0808a7d06b642e4124c823205a50b4567420583fe2bc4267810114fa0e24567859d07fe2bf409c85c506b617a441190b88273040453e81ff007604e40e44065820229f40ff868f00ca27541018389288213dca5d8acf154a21bc10785c307f6433c57e93451045049e01d81c880cb510456781ff154a52ec10784f72b86191c32a8065024e20349c6855d077a14d457c4101974204045828205285e265a102c1ff02022c142428675041e16dc0e4868f06ba3d24000882b209a190c56789d528a22bc2080d02314a204047af8996820307fc41881c90b8a0d74293904d13a90176101836d0bde229a01fc6870aee13dc296403b932e00ec10781ff0b6e00fc902882b1fca01740808451040a2be42888249154a449caa2903113aa064453e908b077a51dc57888c9159d081688581ad24c208ea080c1ff0b6e48144158fe5040a040457c81b1221606b455283bd1a0208ea080c101154a09261e08fd308360644a1d4101815640bcaa286c903220402102c457159d04061de908a80bb07fc10785b7240a20ac3fa82830a662b3a01dc9970076265c02e86d5160a00fc15085cf03fe19a41028af904920404055855d154a18a47e981911f9508160ff81b1296a42f455289d510322942080c2491f6a02ac552405d932e0a840ff83990cee3cd455281ad160a2be4567866704ad00ee02e803b15f10176150904b035a18747be833900ad00ee5d08451007e07fc167882b10463f94794810100ba08145528387002600ea102c3c11fa6106c0c890f48203173ca1f820506422a9202eca7d03fe27542618b050daa040201fc4d903fd004e01f8823002613a4969403f83fe136433495bf1fa244f41078af9007e265a009c4e1160a3ca47fc8afd026e2b3c2f690270d720d9c413805d1f12004c53e42cd83fe0b3c57c82cd28ea265a167cfd103fd) (ReplayFast.packedGroup 6 0xe6c173839f019500a62d691cb0e450046059815b0472319c8f0400787020e141cf80111c76027c6ed8003007a0e6c1bd80071b3a0bec07482c505ce00a4193814f02ce1ddc73b879c800f000c0038c67073e05c4738850524a639b2003c09f073e00f415282a3006e058c0b68171000d00de1bd839f002238ec001809f007a0e6c6ce82fb01d20b141738037005100461bd82690736146c008839f007a006604281c880230e7c001803d0736004419e801903d209a460d804f8502072200cc381073e38ec04f8003007a0e6c4ba82fb1b3a058c0b681711b8a349c73891ff00fe030c282804f1cda036c00382a323b10046001809f073e0e241cd80191c760e041c2837b12ea0bec6ce803d1306270c0dd816302da05c454781cf1b8a00440bb8e711f52399434484f1096a25fa00cc381073607a41348c1b03720e7c04f8003007a0e241b389750f1a02a46b1898123e2059c00c801081530b240a3895b12e2038c073901d0cfe0982001c37b0005004601e8d27058e0d7c3c4873b002246140c1950f1a55020e01e8de5058e0d7c3c4873b002246140c1950f1bdd013e398804f15e6026466f404f83ba00f416387310e662bcc39c877700223e0c8c283270306026467182f32a1d0066061814f03021bf400c4011858e07740cc40079a4e37140e78e711cca04742828449009e39b41f78e6a80070a5414d8219013e0e7c01e839b000e000c6cc8de5058e077404183270ee61dd438d87390332004408540839cea306c0cf40199a4e0c7466f400380320e7c001803782d605447724019800e000c0b3809f073e00f41cd82e7034e367469380a91ac5001e0b18003853e0a5414d8219073e0e6c00382c527e22214174921d18360b9c3308105009e006408d816d02e2000c6e18de51bde348471991850e6e1c1c2228e2b07de126a001c39f052a001c00c816d05ca0e6c173810502e20a6c14f809f1836376c0cb904f006e00d40018e691b8a349c738808307da39aa0cbce77019705547724019852a001c04f839f07360a6c60d8ddb058a086400c8de51cea032a00cc29b000e0e6c14a809f073e306c6ed82c5043200a401a80cb0032011c17d88d12a5a331c061929301f100661cf809f000e0e6c14d82951836376c6d1801919c608cc1738fbf02aa11b479c8e9281970c9c3b987750e361ce40cc91850022042c6d140299bb636746e28e3b05f60cac2d6400785420a7c14a829b0432027c1cf803d07360e040038197033e069c6ce8dc5008a03ac17d8e3b04c6543c0e6802d005214fc0e482c9064a358c0838fbf00e20f2c7348037019644747358f971cd9069e04f839f034e00f20cfc1b30079065e04f839f02da3ea40cb8dc31bca356411784ab03060c4c6f74197807a069c0e7400787020a8414a8219013e0e7c01e838906ce0a0c127819702da3ea4003819f039f3714693847d1ac5065e1c0839f007a0e2412782a1052a086404f8367050606cc0cf8d9d1b8a065c610929319bd067e16389f303b627bc4d985e10406067a0d9cde5034f0b1c0e440079ab2370c0038de4833f077419387750e72067c8c28fd10eaa096a0cbcde51b3a349c7638dc4813f0e6c1cf8e07013e33bc0cb816702c634c46d580c303021cbc38d8811029e35c20cbc39b073e069c6d58e0702e2065a0d3c39b073e373470381a702e62cb469841a7873e0e6c084809f2a1233ba04fc39f0736381c2818ecf02e205ac6d5809f1b99065e2818ece81a307bc06841938416350a0a0c869028222d41b688c6828321a41b7836911bd02d61bd813506a208542d782bf1ea6198432b864f29b62e847af904d027205ec0ba8141092a09cc1dd80b503a5050627d82ab1bce13841d193d302ad04e646a80bc82572a0c8048a7682231a3464641018a063c7207fce071c7e38d2044c08905be08ec7bd80fe811337c416f823b199a377411282c5066225d40ae8101199a32ec7bd8088820305a423140ff82a233346f882df1bba08946f98dbd225e0cfc4c040899be6346c03c890b01320da42be8702800307b40448b15099e04d481b873506f63d7c4f581c906a226bc1ae913303f61714000882b10aa2baa044c1410e6a0d4c0e48ac7028240dc4f581af099207b42e1868f06f63d7c1a889af15d607ec1ae913307f617c404440e588aa0fec41588231fca1dfc3fa8f29269a107c20b824d2072409c7fc8253164e1c3c15b40df84fa56fa05acfa902ae10c40ad40b382ae10b40ad408d898a07b2044c001201d0196420883506b240f482e8346807f00ec01f89a9042219a426994e3104640b4a16898e807f00ec02e8987007e5194009405da972004a01fc03b135e084433489610bfe13748678819104625d47b6902300ca0b6c4c0403b800a00ec01f828713d607c44de85e119c2270c02e803d06ba040202ec00500b317fc116403f800a17fc1168219007600fc02e80590bfe0304a038ba1046d01761ce839b0181016610c803f000a00ec740805d00b2072419b83390bfe02246339407074233d464a80df1c323bd49d18cfb1a720b7c3808d7b02ae14144278efb02ca36ca044c0050bfe08b4060405d807a0e741d08e9a80b3001401d8e81007e08642ff82c5010a08dc01e9407262100fe00285ff045a03041d2803f02e208642ff8c6724a611fa01fc0c1007e00f410c85ff074a)) (q (ReplayFast.packedGroup 6 0x12a010c021006e004401486b70542000c01a800d1bce06840a18023806242a2010c04f000600840ba811900cd008601b82a105320a94001802102de074c211869b017a008c0838121074a0f5412c4037809e0a8414c82a5000605ec0bc919f02ba055c25e81d3023a03b402280370235013e0088029026e04cc0e9838d0742191435b803503a60a64151800302ca0edc740804d8d1a528c46984fd0cc20782025c619009500467d8800324960a8c00881350219004602786230006492c01486b7054200440e98f39006a2ce401081df02ea0134a4a8ef90d6e0a647404011809e184c30d800324960a8414c82a50d3604dc15c84f501160bb40ba8157096e11a41818010809f188c309861b0532000c77281d30d360bb409b817a808b04dc756817a806f0cc4144403583a60032014c0030052009401a83a10c46184430c803703a60a8414882a50c8a385c022815d009710bc045404585420a64001813502ca0944211851b011a012451f4037806a0e8400184f5051100d601a8299054a011401b81371d59011601a84f508fd00de01a812f0d3608e4515800302a213d40bd403580060e94012829105420a940e981e3071a18841f983ef1dca00f40ef86e3290e00840ba813515d62b1c58a808d1e250086150919f004100a601482a1160a536c018c99703fe0d6c53e4029807a1b54582400b9c2e0edc074812900162572012c6d526a500860b4815c803304a44ae803d019e002e1ae89b48013492c5608d5f0a160622003c019009d000e1c080210012001c0b18003046a055c16e800a8043001c0018009046a058ca3c40119bce055a004c00702e20e7c0b180030012002c23f8fa902ae02cc1e4400b800e05c41cf816d05ca027c1cd82c505d60414772815508fe04f432880c7006203fcacd81008013001c0b8839f02c60e141bd80030cb6195c33080f705860d8c0ab803708fd001e0088003001208d414a8219073e027c1cd80210ca2002c0038cd91a4201e404c86ff0e3e043a005c235043206040058e5305e60bec90f8ce280171cc4579872f0e360264005807902160bcc90f80f88043000c0048235073e008401280c902e604f2012c39f0006008402a81670022027c1cd80071b8603ac97c402182ce00440018009046a0a5410c809f073e0e6c010800719b2370c07592b320b2042a010c02119922eec446900719c500860c0873115e61cbc38d8099256a002c085838105f6487c6e340118006002411a8219073e366466380c903021cc45798099256a01e46c781671a25002604f839f001200846d181d7008e36640088025198d00861c28021000500261c28003001200861c0921e8013027c01081d703ca015400483850022000c1cf8e9519c64d8474880291a56060403c873115e64bfc04d806b1d1500a61cf809f0042075c1c281e51d2a30ac00181ef01ae0a9c30a860d05d900860048045070a00441cf809f0006008417982fb243e338c012c0312a5900860048011073e027c01086512b6e0e7c01e82c506f60092010c003013e0e7c01e816700420c9c162937523e200961c080e880431dcc3bb871b0e66464c7ce8cc880130e14008839f013e000c0f7803d0736001c01080d702ce0a9c6e180eb00120dec1c0810b01d213fc391400983ae00247bc8dee80430e7c66c803117e2000c04f839b0ca20084715802503ca075c71a8def030e487c9288bff1ef21e2c070853f0a42388c70f841301010096022839f19b219440188fa7013d0086022809f073e4d8471a81e51f4d00461c280110006027c1cf802505e6487c0109071006d008601082fb0a1a3a42012c00325260e7c0128bb5006e0082012c00301a200441cf80250052021c01a9361006e4c943249486806b35947294029806a00a401bd361009500d65bc8ec7179500a66b2888d0b4d00961cf839b20f223cc58080251afe055408284af071900461cf809f00060e6c6cc8007070a0344008814f1b8603ac08587230ef600a483c8f79058a37bc0eb83268053027c001839f00124be2008c00301a2027c1cf803d0736356421980e314ea00260f281d71c6a37bc2b68bfe800f0bcc6ad8e74800700441cf839b000e301c17482b52a1e000c73a817102c60534719838903a9000e0088007073e00f41cd8c0700060ba41598de512ea0ad4a878def013e0774163838906ce0c9c0c287730e8207040de85eb147607cc0048a6480230e0404f839f007a001c001839b0022020c19e804e8023004404f839f007a001c6f282c701250046003839f1bca00f410e809f058e000c1c4836705060d6c008837b070a094407489c3203a20e47d5825f016209b2008c39f007a0d6c0038de5044a336404f82c703ba00d4001837b112e004471884d3055204dc0968dc28023054c0aa8dc30d6a3562003c39f0022027c00381dd007a0b1c1c78180802300441378167017e0e040b6817300521e340128c62805300440b681670192027c003839f007a0b1c01b8cc719c6332417d8028806f02dc008c0c30702027c1cf803d000e0b1c001839b0ca235945bc838500fe34ac0088d1301f22e6c8e58d0f0e46053c8c98d168023000c1cf8b79070a058c008803680ff10940f4826305aa2eba008c11d002100de1cf81711a96058c68b8003070a0dec2128b79007a00dc008815501e6352425482a8806f) (ReplayFast.packedGroup 6 0x13b4265824080cb008c4e14047a20a51dc1f980ab09c21a6c09b95630c9a195458e80690362030a005c047001600d61c480348017011c002c389000a002a023cac70046011c53686b700ca0d9c0728aa501ce0714a3580e9041a03ac55085a11e4103ae106866906ee2aac5048a9d1ff20d6458b8837097e081425240e989da549a073ca6d00ca0db44e440e58662525402c80e480970024025406581ce2a9403293bf008d01961068a6d00ca0722023c04714da08345218c5f0391011e521820d09b208343348a6d06d619fc43590fb130e039c8a5819b0b7a1fac55a94cb008e412c4e491431575039e2778aa081cb002485140e389de2c12070c03700a9036e08180fa81af0f0426e8418813b05fc0ae400b80260274887803b0016266a04ec09d0026443c01d80d70016263a06bc5b709d6230204ec013221e002c064409193d64e2454c408f81224d8c047809c806b002401a83a681ab09dc0ba40d185920102048c09126c5033e0d282e0819719f40a440c980760842023c0472095031e27780e4818b05144ba40c381e2056200dc5ff003500a62ff8028801717fc0054015802a083a033c067041d0026004820e80af015c10740bd848e083a031c063041d003e2ff800e816f2abc10740b5a07e083a012c025041d02ce0e5820e8163265410740a9ab66083a052c4df041d028e2a9820e813f3d2c107409d865e083a04dc265041d026623d820e811717fc1454089861e083a043c0a5041d02169bb820e810754441074081aa16083a03fd577041d01ee33b820e80f35204107406da886083a035c3d9041d017e1cc820e80b70a741074055a08a083a029d519041d014615d820e809f5234107404da926083a025d369041d0126404820e808f15b410740438bee083a01fc5f3041d00e62e7820e806f173410740358daa083a018c62b041d00b6316820e804704d400d800906f63d4c89780150582056ca1483a28037008c00d40298fa604d4a1083a5205208dca0383a6804750c41c98022804f11e40f0402580122862011c48507121a6481181351ebe53648268f5306a2193c3308215027250e407e836507c9002e1c4800a80430eac00183a4801713e4005400589ee04dc002401b845a0fa2005c0050016054c05581608017002c0998004801721bc002868504e21b3c2fe8be10742002a00cca91038e140c6aa400b97c20a7ca2980392986017c00c81a5013a01d4005401997c200e414f829b2986017ca2a81090222064414185dd003221d42648151003610f44438041078a014c221802103920b240e3401b88a23dfc7ca90ff004100662328645008a074a008c2e915ee140c0448ccb044100164378019186216648878feb02f612c49498179003605740e9806d0992045c0898107057a04640848011004600941d191d305be3cec1078005007e2df44cd8475131d009606b82a71f2a068a011c5dd0b324a4c0d88be100720a0c14f8191252600842288407077a083c22b820921162b6a010c20f00420a140f981f1029207dc0e88770804306d42db934a803700640bd910f2526055a00ccfeb02f605e4008801902ae4a4c010815b140e221c00d8006804305ec008801902ae4a4c36685fd1c82195c06a8e5b02f221bc34c82eb023e0e840c78d770f56022c0ad842d0062221a00dc7ab23d61f7200cc17b02f221bc6f383970d0e396c09384bc80231214863400b87ba34ca004c2a10006002400a80110daa009400540118022173415082990546000c00c80210742188c308861f004604649df868d2946271c088801b06360134062866104d6542c0f080a302664c8403d40238042188c00480150532000c0118e810329008e004801505420a6474080070042187c30886230742006400880090b9a103415082990546000c091851b00b64dfc586815102aa099c011850d17ba33446ae82ed19fe010c16540239c263b047798cf91d0a079402383d680430a640088009002a00641508003007a0084740830b095e048c00340198032002400a82a1053229f44ea8b0519ca265a010d495000d006600480150022138400c84e9048655ac0f640198532000c00c802503fd00660fb820903e207b42618835200650b40fa4015a04602d2004c0210542002400686d5001700c401e40098022541401082a105320a8c1528003004a0024005802300b5002e151800305320044004800b2a160444925802500423a041db400b85460a941d0802700a1002600894b90006009400a950500420a8414c82a50506056c0af8125012e00a401b805b022600241d0846f0032002c7d0842b1b150026012924b027607240168009032249440248034806f000c01282a105320a8ca858461004e0e84088800a806b25d407482271e9100b60fa812913f207b2014c2a508860e840df802788c20e3200ac0112a0a00842e682a105320a8c1528003005a2264201821700b600540068113004600a409182a126ea009a014c68d08de0c6c3728382804f0a8414c8003039200241d0838d0032322c16a402382260144082924b009a002a010c0110b9a0a64001869d284204d41a8815b0b523ea407740118542000c0089023016a0634029802727a5004600882a1054a013c01b8021125e055c0e984b90d3613d40db8022804300dc027801105420a9401084f503a63ce41c6815d0c22))) (q (q (ReplayFast.packedGroup 6 0x1c006c00100120032012c10b000a136423993bf0cd2008c0ce81c914ee2b7c6258359038a010a006c079015602944f286c8800b00340fa8025000a132c104942d08d64efc07b84ed00461ae400381f7004e18f408a81c503e100960fa8025106a400ca168208801b07d47af80f7001a002c0e98f39005a00840938c16805b000400493bf21460274053844d0102009e01d8208801b00047af8009224e01e4055800d0b52012401393bf070204648518317066a026c04c804b00da25ba013c127008d001607b85ed0bce0014125402581ee13b410480f70bda1ae433f81f2804300041c2800900720e8c8938053010e546c0f581870166018c7d880a8801f000401a8027004a002400783a7004200f41b3832306b20d6c0e48339066e0cc40268835104a433c005803700be02644ba802d00aa00c42ae8961007e1fdc4d1404daa2a15145234043939e3c844eb40358002009c0278a770bda002400783a7004200f41b39515106a209401a804325e22602021c00106720024034805721f206b45444035800219a40039093001601acac58a82804f003c01381c9007a00be1ac835d02023d7c07940278002042c0078ba1007a04041ad80f300d2017c00583fb0002013c0808009004200f4042833906b6043c07985f10406015c01a81ad0219009601e800100120304274800f074e008401284ef09da013c1c08ad525a604dc26c8acf1f3609e4058847f0b3e16bc205808301ba08dc05e855d003e09fc075402589d2042c275802501e613ac07f8001001213a409b80e31f3602c423f80dd1ae90096000804f00120304007821906b6088c08880f90d86027c212813c802f170c00b917101d230e2007c00101ee016400794df010a082400183ff0185003e0008009001e0e041d3400f80b203dc10483ff001e000c061400f8002016407b820907fe00240128043070a0ea411b8a0b001e038403f845103f2009c05b80af00ee0184a6087b0804f00040048385075208dc5058043001e01fc2ab855d01c2114405d954700b2013c07b820907fe024c01281c3009a016c03b80af01aa05f409880fb004e00ba02dc0f70f661fb43f1838b018a0dac0fb400f804a119c0074059804a07d2027c00100120dec1d3402583fe000401284f5001203dc0e482f7029607cc0fb836b055e0bf436180850292008404181f106461472012c025000204dc00482c5009e0e141d480d5017202c4033404f8002005409b804f07023d44033404f81ee07c402784ef0411013e07b81f703e619fc25d4025804a084200ac001002a06ba012c2c5000201ac00580090042013c02d89dd00e23ec40908209005a01ec01284530a6201f2023c0f71e46082201dc0f701960a32014ca83133623a452b401bab2219fc523401781da2964078801701dd003e0e9838c800b07140f340038046049a000c059003600a400081f7000a07c4010836d0646003c0f992430cfe0abc41b876d05fe0c040dd81090292000c0058c17002607d434480cc800700a42f08059003600040fb800503e203241b6800f03e64cb4092924310723eac01083230cfe0abc41b876d0602042401d8003008e02ac0fa823b02ae163c16f81c880770e9c8838174801f016400d800103ee00140f8820300520db4064803b0702022c141800f0016011c05581f501b233ec06189f910723eac12f83ff2381003e000800500b2006c0fb802903e20db460b801328d607d2002c00100b2006c1c29547074a003c00281f2801f0e14014801b000207dc1b58e19064619fc1579243106e1db417f88390fea551c10885bb047a08c42f083a70506182c30481d9223900160028007001d00a600080f6803741341bd80288003004c00d8669000204042db806f026e52e427a805900160914682810b240a328465485e3105621b41a0800e80df006c07f85b7099e1a84411902d285a042a02ec97519c20d6c52b8f21148d006e02c805d0036004c27a824508fd017602e801b825a136400d806f0cd22d4c06f80130cfe0ddc1b68a5700e707144eb406f8d96006c1ca833f001d006e2db806f0016006c00994b9025501be00d84dd00e619a40378007294e16dc0638a7680e701bc4c0803b070a001451d867f043629da037cf5f0b6e01bc0058047025501be3348f5f0432095c53b4069801a136c005406189b2132c0fa402b81ce003605584c900c201bc039800d053602b40d5935b0bb602ac6ba802b0875018605584c900c2034c0af406181561324030815f00120034083807100d2176c0558439177a540c06740618bb602ac00684c91aea064ca5b8060801b00342648f390156176c10380e5020a040c056845f05be06a404c805900410396055815e801b1324097800c800b001407240e3800a038a048c0050121003e002800e811700140454059800a0162000c00500010236002808c81b3001406c412d800a0752094c005051d049e0028128801b00140064123800a0a4208fc00512b904760028140823700148cb4113800a2992088c0051501043e00289ea821b0014590410b800a2baa080c005153103fe0028b1481fb001459540fb800a13ea07cc005150d03de00281ec81e700144d740f1800a2a32077c00513b503b60028a2681d709d4ac1821f131d03a61de83c128ee002a01ac68f086d0016002803481cf135c00540c388e6) (ReplayFast.packedGroup 4 0x9441a8825219d009680b951515bd0046000800505ee007c01192070016005436185af09ea09e40a68477027e00241b388e502f6541c05a919f00a23de445886690022095c4c74023826e001200fc00101ee001423b8669000e002c09185c3212620ac7f2813709ea1b0c13c813f07f2042c2298f69012e007c02880d70219006e01c90f3001b0004004813709ea1b0c6ba827b022e5422003d4b9000b008c0028007001a19a4013801b005252bc01285ef137900a600d8027000a19a4006800709b2008c4eb8c4b039200a452b901d103220d4005882503623f44585401b804e0014334800d000e008c01080290cd252bc00d85ed00b9009e0068007000a008c0138021005a564433f8a3a805b19a4014402780ca17bc541802591ca562a006c001001a008c00380ff000a19a426c811b001211cc0808113005e023415781c90072008487980a1021e01d401280fd007e2dc4098811701b50096340886110fa1574825810c801b001407f89390215001e00380ff000e2b5400293bf0cd213640118007001a1a944118f2909de54547fc8a8306da01cc587400d800219a400482a92146086401c83350666009412b800b01320032012ca1114e5001e0008005277e19a426c8023001211cc012893909d648e488485b32146002c19a83330132)) (q (ReplayFast.packedGroup 3 0x2400d86690b86480c41588230fca3ca4012951500da273c40c80c48037082410884ef086a07da00bc1c90016039c229810b139e0824625866907d500360008011000a003c004801b073a04bc27a86c3039235d40aa800d08a2071c0688886801b000400280090036008436191d5001a062caa680f52292004461481911aea025c1fc94b9001600ac1b38017004a20e441a8fe5104a107c84985bf0425005e00b80f6803700840088005026e13d40bd837d1d59004600080050012006c00f800505ee008c903800b0d86005425a83f90d12004410881f703e605241b58f3080230014011801f240e12d4344800b0022) (q (ReplayFast.packedGroup 2 0x3c002869b0006023c0068011011204dc27a94792a75000e000800d0022001400480070016039c00b813709ea1b0c1fc80a30aba006c1b38003023e04740bc80450d1e170c9018fa9017e08dc411801d003201042c08033217e02540fe825517c61fea00dc0e70016072400d80f70252024200dc0010392) (ReplayFast.packedGroup 1 0x9800528d6001400a8001001a00440028007026e13d41c2942702f1000600294b90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30948 : (runProg 6 (evenMask 217) (s30948,get4 s30948 0) p30948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h44 h48 h64 h78 h79 h94 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u48 (R u44 (R u42 Z2243 42) 44) 48)
  have u36 := (R u48 (R u44 (R u42 Z2253 42) 44) 48)
  have u60 := (R u48 (R u44 (R u42 Z2254 42) 44) 48)
  have u12 := (R u48 (R u44 (R u42 Z2255 42) 44) 48)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30948 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1032 53),Z5334,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1891 53),Z6374,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2865,(R Z7438 u80 80),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z187 1),Z4230,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1181,(R Z5558 u43 43),Z1181,Z1181⟩,⟨(R Z2131 u106 106),Z6574,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3014 57),(R Z7589 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z4604 u43 43),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1364,(R (R (R Z5811 u43 43) u60 60) u124 124),Z1364,Z1364⟩,⟨(R u48 (R u44 Z2459 44) 48),(R Z6873 u64 64),(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,⟨Z3376,Z7804,Z3376,Z3376⟩⟩,⟨⟨(R (R (R (R Z779 u12 12) u14 14) u15 15) u32 32),(R (R Z5112 u60 60) u124 124),(R (R (R (R Z779 u12 12) u14 14) u15 15) u32 32),(R (R (R (R Z779 u12 12) u14 14) u15 15) u32 32)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z6122,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u53 Z2721 53),(R Z7157 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R (R Z5394 u60 60) u124 124),Z1088,Z1088⟩,⟨Z1949,Z6426,Z1949,Z1949⟩,⟨Z2904,(R Z7468 u80 80),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z262 78),Z4292,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1223 96),(R (R (R Z5660 u60 60) u103 103) u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2239 u108 108),Z6658,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3179 u64 64),(R Z7649 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4678,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1393,(R (R Z5861 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2560,(R (R Z6945 u64 64) u80 80),Z2560,Z2560⟩,Z3427⟩,⟨⟨Z892,Z5182,Z892,Z892⟩,⟨(R u96 Z1650 96),Z6182,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u117 Z2741 117),Z7223,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3647⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,⟨(R Z1126 u94 94),Z5448,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1982,(R Z6489 u64 64),Z1982,Z1982⟩,⟨(R u57 Z2927 57),Z7506,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4346,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R (R Z5702 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2344,(R Z6730 u64 64),Z2344,Z2344⟩,⟨Z3237,Z7699,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z635 78),Z4714,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1455,(R Z5970 u80 80),Z1455,Z1455⟩,⟨Z2623,(R Z7021 u64 64),Z2623,Z2623⟩,Z3498⟩,⟨⟨Z941,Z5227,Z941,Z941⟩,⟨(R u42 Z1729 42),(R Z6254 u94 94),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2760 53),(R Z7301 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4186,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1155,Z5504,Z1155,Z1155⟩,⟨Z2068,(R Z6537 u94 94),Z2068,Z2068⟩,⟨(R u121 Z2944 121),Z7535,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z387,Z4491,Z387,Z387⟩,⟨Z1329,(R Z5745 u103 103),Z1329,Z1329⟩,⟨(R u78 Z2383 78),Z6812,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3325,(R Z7757 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5070 u60 60) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z6042 u80 80),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2670,Z7091,Z2670,Z2670⟩,Z3547⟩,⟨⟨(R u4 Z987 4),Z5305,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1799,(R Z6322 u80 80),Z1799,Z1799⟩,⟨(R u53 Z2808 53),(R (R Z7401 u80 80) u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3829,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1058 117),Z5355,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z6386,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2881 u64 64),(R (R Z7444 u80 80) u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4244 u60 60) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1198,(R (R Z5574 u60 60) u124 124),Z1198,Z1198⟩,⟨(R u44 (R u42 Z2149 42) 44),Z6594,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u121 Z3039 121),(R Z7604 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z493,(R (R (R Z4612 u43 43) u60 60) u124 124),Z493,Z493⟩,⟨Z1372,Z5823,Z1372,Z1372⟩,⟨(R u48 (R u44 Z2467 44) 48),Z6888,(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,⟨Z3384,(R Z7814 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),Z5136,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z6134,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u53 Z2726 53),Z7167,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1098,(R (R Z5409 u60 60) u124 124),Z1098,Z1098⟩,⟨Z1962,(R Z6446 u64 64),Z1962,Z1962⟩,⟨Z2908,(R Z7477 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4302 u60 60) u124 124),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1235,Z5681,Z1235,Z1235⟩,⟨Z2299,(R Z6669 u64 64),Z2299,Z2299⟩,⟨Z3183,(R Z7666 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4690,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R Z5866 u60 60) u124 124),(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R (R Z1417 u12 12) u32 32) u60 60)⟩,⟨Z2582,Z6965,Z2582,Z2582⟩,Z3443⟩,⟨⟨Z901,Z5188,Z901,Z901⟩,⟨(R u96 (R Z1657 u80 80) 96),(R Z6194 u94 94),(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R u117 Z2745 117),Z7244,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4130,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1130,(R Z5463 u103 103),Z1130,Z1130⟩,⟨Z1995,(R Z6493 u94 94),Z1995,Z1995⟩,⟨(R u121 Z2931 121),(R Z7512 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4368,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,Z5707,Z1300,Z1300⟩,⟨Z2348,(R Z6778 u64 64),Z2348,Z2348⟩,⟨Z3259,Z7720,Z3259,Z3259⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4723 u60 60) u124 124),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1472,Z5986,Z1472,Z1472⟩,⟨Z2646,(R Z7033 u64 64),Z2646,Z2646⟩,Z3505⟩,⟨⟨Z966,(R (R Z5255 u60 60) u124 124),Z966,Z966⟩,⟨Z1750,Z6286,Z1750,Z1750⟩,⟨(R u117 Z2780 117),Z7337,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4195,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1160,Z5524,Z1160,Z1160⟩,⟨(R Z2079 u103 103),(R Z6545 u94 94),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7545 u64 64),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4506,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1336 u94 94),(R (R (R Z5750 u60 60) u103 103) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2401,Z6826,Z2401,Z2401⟩,⟨Z3337,(R (R Z7767 u64 64) u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z746 79),(R Z5077 u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1564,(R Z6061 u94 94),Z1564,Z1564⟩,⟨(R (R Z2691 u36 36) u60 60),Z7112,(R (R Z2691 u36 36) u60 60),(R (R Z2691 u36 36) u60 60)⟩,Z3566⟩,⟨⟨(R u68 Z1002 68),(R (R Z5310 u60 60) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,(R Z6336 u80 80),Z1815,Z1815⟩,⟨(R u53 Z2818 53),(R Z7414 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1065 117),(R Z5365 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1935,Z6402,Z1935,Z1935⟩,⟨Z2894,(R (R (R Z7452 u64 64) u80 80) u94 94),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z214 65),Z4252,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1207 u32 32),(R (R Z5581 u60 60) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2228,Z6614,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7622 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4638 u60 60) u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1381,(R (R Z5832 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6904,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3412,Z7838,Z3412,Z3412⟩⟩,⟨⟨Z864,(R Z5147 u103 103),Z864,Z864⟩,⟨Z1594,Z6146,Z1594,Z1594⟩,⟨(R u53 Z2731 53),(R Z7189 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3611⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3880,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1103,(R (R Z5415 u60 60) u124 124),Z1103,Z1103⟩,⟨Z1968,(R Z6454 u94 94),Z1968,Z1968⟩,⟨(R u57 Z2914 57),(R (R Z7485 u64 64) u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z291,Z4312,Z291,Z291⟩,⟨(R u121 Z1265 121),Z5686,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2319,(R Z6698 u64 64),Z2319,Z2319⟩,⟨(R Z3207 u94 94),(R Z7677 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z4700 u60 60) u124 124),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u96 Z1421 96),(R (R Z5870 u60 60) u124 124),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2602,(R Z6991 u64 64),Z2602,Z2602⟩,Z3470⟩,⟨⟨Z913,Z5192,Z913,Z913⟩,⟨(R u65 Z1692 65),Z6218,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2752 117),Z7261,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4166,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,(R (R (R Z5478 u43 43) u60 60) u124 124),Z1135,Z1135⟩,⟨Z2030,Z6509,Z2030,Z2030⟩,⟨(R u121 Z2935 121),Z7520,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4398,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1310,(R (R Z5723 u43 43) u103 103),Z1310,Z1310⟩,⟨(R u42 Z2353 42),(R Z6784 u80 80),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3292,(R Z7733 u94 94),Z3292,Z3292⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4727 u60 60) u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1497 u94 94),Z5998,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2659,(R Z7071 u80 80),Z2659,Z2659⟩,Z3531⟩,⟨⟨Z970,(R Z5266 u103 103),Z970,Z970⟩,⟨(R Z1763 u106 106),(R Z6302 u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2784 117),Z7364,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4200,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1164,(R (R Z5533 u43 43) u103 103),Z1164,Z1164⟩,⟨Z2083,(R Z6557 u94 94),Z2083,Z2083⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7565 u64 64),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4536 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1340 u94 94),(R (R (R Z5793 u43 43) u60 60) u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2415,(R Z6840 u94 94),Z2415,Z2415⟩,⟨Z3352,Z7783,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z750 79),Z5087,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6077,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2704,(R Z7127 u64 64),Z2704,Z2704⟩,Z3579⟩,⟨⟨(R u68 Z1010 68),Z5321,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R (R Z6348 u64 64) u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2822 53),(R (R Z7424 u80 80) u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3841,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R Z5382 u43 43),Z1076,Z1076⟩,⟨Z1945,Z6414,Z1945,Z1945⟩,⟨Z2900,(R (R Z7460 u64 64) u80 80),Z2900,Z2900⟩⟩,⟨⟨(R Z249 u14 14),Z4266,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1217 96),(R (R Z5585 u60 60) u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2235,Z6630,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7642 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4648,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1389,Z5855,Z1389,Z1389⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6933 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3418,(R Z7850 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z885,(R Z5164 u43 43),Z885,Z885⟩,⟨(R u79 Z1598 79),(R Z6166 u64 64),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u117 Z2737 117),(R (R Z7201 u64 64) u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3884,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1118,Z5423,Z1118,Z1118⟩,⟨Z1974,Z6471,Z1974,Z1974⟩,⟨(R u57 Z2920 57),Z7499,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z315 79),Z4322,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1274 121),Z5698,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2323,(R Z6716 u80 80),Z2323,Z2323⟩,⟨(R Z3232 u64 64),(R Z7687 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4709 u60 60) u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1432 96),Z5954,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2609,(R Z7008 u64 64),Z2609,Z2609⟩,Z3489⟩,⟨⟨Z917,Z5207,Z917,Z917⟩,⟨(R u65 Z1703 65),Z6238,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2756 53),(R Z7282 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4178 u60 60) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1146,(R (R Z5496 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u48 Z2044 48),Z6526,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2939 121),(R Z7527 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4414,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1316,(R Z5731 u103 103),Z1316,Z1316⟩,⟨(R u48 (R u42 Z2360 42) 48),(R (R Z6792 u64 64) u80 80),(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,⟨(R (R Z3311 u112 112) u124 124),(R (R Z7747 u64 64) u94 94),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4732,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1507,Z6018,Z1507,Z1507⟩,⟨Z2663,(R (R Z7081 u64 64) u80 80),Z2663,Z2663⟩,Z3540⟩,⟨⟨(R u4 Z980 4),(R (R Z5300 u60 60) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1788 u36 36),(R (R Z6310 u80 80) u94 94),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u117 Z2788 117),(R Z7394 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4218 u43 43),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1177,(R Z5541 u103 103),Z1177,Z1177⟩,⟨(R u121 Z2123 121),(R (R Z6565 u64 64) u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7577 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4544 u60 60) u103 103) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1348,(R (R (R Z5804 u43 43) u60 60) u124 124),Z1348,Z1348⟩,⟨(R u79 Z2446 79),Z6850,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3359,(R Z7793 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z5101,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u96 Z1581 96),(R Z6100 u64 64),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2715,(R (R Z7136 u64 64) u94 94),Z2715,Z2715⟩,Z3585⟩,⟨⟨(R u68 Z1016 68),Z5326,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,(R Z6361 u94 94),Z1871,Z1871⟩,⟨(R u117 Z2843 117),(R Z7431 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1038 53),(R (R Z5337 u60 60) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),Z6377,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2866,(R Z7441 u80 80),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z192 1),Z4238,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1182,(R (R Z5563 u60 60) u124 124),Z1182,Z1182⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6577,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u121 Z3036 121),(R (R Z7596 u64 64) u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4608 u43 43),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1367,(R (R (R Z5814 u43 43) u60 60) u124 124),Z1367,Z1367⟩,⟨(R u48 (R u44 Z2461 44) 48),Z6878,(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,⟨Z3378,Z7805,Z3378,Z3378⟩⟩,⟨⟨Z811,Z5114,Z811,Z811⟩,⟨(R u96 Z1586 96),Z6126,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u53 Z2722 53),Z7160,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1090,Z5395,Z1090,Z1090⟩,⟨Z1950,Z6434,Z1950,Z1950⟩,⟨Z2905,(R (R Z7473 u64 64) u80 80),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z263 78),Z4295,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1226 96),(R Z5662 u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2240 u108 108),Z6660,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3180 u64 64),(R (R Z7651 u64 64) u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z4682 u60 60) u124 124),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1394,Z5862,Z1394,Z1394⟩,⟨Z2573,Z6952,Z2573,Z2573⟩,Z3428⟩,⟨⟨Z895,(R (R Z5184 u60 60) u124 124),Z895,Z895⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z6186,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R u117 Z2742 117),(R Z7226 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4124,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1127 u94 94),(R (R Z5451 u60 60) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1984,(R Z6490 u64 64),Z1984,Z1984⟩,⟨(R u57 Z2928 57),Z7509,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4358 u60 60) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1282,Z5704,Z1282,Z1282⟩,⟨Z2345,Z6742,Z2345,Z2345⟩,⟨Z3243,Z7701,Z3243,Z3243⟩⟩,⟨⟨(R u79 Z637 79),Z4720,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1469,Z5974,Z1469,Z1469⟩,⟨Z2635,Z7023,Z2635,Z2635⟩,Z3500⟩,⟨⟨Z956,(R (R Z5232 u60 60) u124 124),Z956,Z956⟩,⟨(R Z1735 u36 36),Z6258,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u53 Z2761 53),(R (R Z7306 u64 64) u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4188,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1156,(R (R Z5506 u60 60) u124 124),Z1156,Z1156⟩,⟨Z2072,(R Z6538 u94 94),Z2072,Z2072⟩,⟨(R u121 Z2945 121),(R Z7538 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4496,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1330,(R Z5746 u103 103),Z1330,Z1330⟩,⟨(R u78 Z2384 78),(R Z6817 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3331,(R (R Z7758 u64 64) u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z743 79),Z5072,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1524 u14 14) u32 32),Z6046,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2679,(R Z7094 u64 64),Z2679,Z2679⟩,Z3548⟩,⟨⟨(R u4 Z989 4),Z5306,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1805,(R Z6325 u80 80),Z1805,Z1805⟩,⟨(R u53 Z2809 53),(R Z7405 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1059 117),Z5357,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),Z6390,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2883 u64 64),(R (R Z7447 u80 80) u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z4248,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),Z5575,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z6600 u64 64),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u121 Z3040 121),(R Z7611 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z4618 u43 43),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1373,(R (R Z5825 u60 60) u124 124),Z1373,Z1373⟩,⟨(R u48 Z2469 48),Z6892,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3385,(R Z7822 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),Z5137,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1590,Z6138,Z1590,Z1590⟩,⟨(R u53 Z2727 53),(R Z7169 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1100,Z5411,Z1100,Z1100⟩,⟨Z1963,(R Z6448 u64 64),Z1963,Z1963⟩,⟨Z2909,(R (R Z7478 u64 64) u80 80),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4303 u60 60) u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1239 57),Z5682,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R Z6670 u64 64),Z2310,Z2310⟩,⟨Z3198,(R Z7672 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4692,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1418 u12 12) u60 60),(R (R Z5867 u60 60) u124 124),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2585,(R Z6970 u64 64),Z2585,Z2585⟩,Z3445⟩,⟨⟨Z903,Z5189,Z903,Z903⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),Z6202,(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨(R u117 Z2747 117),(R Z7247 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4134,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1131,(R Z5473 u43 43),Z1131,Z1131⟩,⟨Z1998,(R Z6494 u94 94),Z1998,Z1998⟩,⟨(R u121 Z2932 121),Z7514,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4374,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,(R (R Z5717 u43 43) u103 103),Z1302,Z1302⟩,⟨(R u48 (R u42 Z2349 42) 48),(R Z6779 u80 80),(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,⟨Z3260,(R Z7722 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4724 u60 60) u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1473,(R Z5989 u94 94),Z1473,Z1473⟩,⟨Z2648,(R Z7035 u64 64),Z2648,Z2648⟩,Z3506⟩,⟨⟨Z967,Z5257,Z967,Z967⟩,⟨(R Z1760 u106 106),(R Z6292 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2781 117),(R Z7342 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4196,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1161,Z5526,Z1161,Z1161⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6546 u94 94),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2953 57),(R Z7551 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4518 u43 43) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1337 u94 94),(R (R (R Z5751 u60 60) u103 103) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u48 Z2403 48),(R Z6828 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,(R (R Z7768 u64 64) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z747 79),Z5080,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1566,(R Z6062 u94 94),Z1566,Z1566⟩,⟨(R (R Z2692 u36 36) u60 60),(R Z7117 u64 64),(R (R Z2692 u36 36) u60 60),(R (R Z2692 u36 36) u60 60)⟩,Z3568⟩,⟨⟨(R u68 Z1004 68),(R (R Z5311 u60 60) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1816 u103 103),(R Z6338 u80 80),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2819 53),(R Z7417 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5370 u60 60) u103 103) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6406,Z1937,Z1937⟩,⟨Z2895,(R Z7455 u80 80),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z219 65),Z4256,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1208 u32 32),Z5582,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2230,Z6618,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7629 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4639 u60 60) u124 124),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1384,(R (R Z5835 u60 60) u124 124),Z1384,Z1384⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,(R Z7839 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z875,(R Z5157 u43 43),Z875,Z875⟩,⟨(R u79 Z1595 79),Z6154,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u53 Z2732 53),(R Z7191 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3881,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1105,(R (R Z5416 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1971,Z6462,Z1971,Z1971⟩,⟨(R u57 Z2916 57),(R (R Z7487 u64 64) u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4314,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1268 121),Z5694,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2320,Z6702,Z2320,Z2320⟩,⟨(R Z3208 u94 94),Z7682,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4704,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u96 Z1425 96),Z5871,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2606,(R Z6995 u94 94),Z2606,Z2606⟩,Z3471⟩,⟨⟨Z914,Z5193,Z914,Z914⟩,⟨(R u65 Z1694 65),Z6226,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2753,(R Z7264 u64 64),Z2753,Z2753⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4171,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1137,Z5482,Z1137,Z1137⟩,⟨(R u48 Z2032 48),Z6510,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2936 121),(R Z7521 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4406,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1311,(R (R Z5724 u43 43) u103 103),Z1311,Z1311⟩,⟨(R u42 Z2354 42),(R Z6787 u80 80),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u96 Z3294 96),(R Z7735 u94 94),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4728 u60 60) u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1498 u94 94),Z6002,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2660,(R (R Z7072 u80 80) u94 94),Z2660,Z2660⟩,Z3534⟩,⟨⟨(R u4 Z973 4),(R Z5267 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1764 u106 106),(R Z6304 u80 80),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2785 117),(R Z7369 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4206,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,(R Z5534 u103 103),Z1165,Z1165⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6558 u94 94),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2977 121),(R Z7566 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4538 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5794 u43 43),Z1341,Z1341⟩,⟨Z2439,(R Z6842 u94 94),Z2439,Z2439⟩,⟨Z3353,Z7785,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z751 79),Z5088,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1577 u15 15) u32 32),Z6078,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2705,(R Z7129 u94 94),Z2705,Z2705⟩,Z3581⟩,⟨⟨(R u68 Z1012 68),Z5323,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),Z6350,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2833 117),(R Z7425 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1079,(R (R (R Z5387 u43 43) u60 60) u124 124),Z1079,Z1079⟩,⟨Z1946,Z6418,Z1946,Z1946⟩,⟨Z2901,(R Z7462 u80 80),Z2901,Z2901⟩⟩,⟨⟨(R Z250 u14 14),(R Z4278 u43 43),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1219 96),Z5586,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2236 u108 108),Z6638,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7643 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z543,Z4674,Z543,Z543⟩,⟨Z1390,Z5856,Z1390,Z1390⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6934 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3422,(R Z7851 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z887,(R (R Z5169 u60 60) u124 124),Z887,Z887⟩,⟨(R u96 Z1637 96),Z6170,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u117 Z2738 117),(R Z7205 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3885,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1123 u94 94),(R (R Z5428 u60 60) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,Z6478,Z1975,Z1975⟩,⟨(R u57 Z2921 57),(R Z7500 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4328 u103 103),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 Z1276 121),(R (R Z5699 u60 60) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2325,Z6719,Z2325,Z2325⟩,⟨(R Z3233 u64 64),(R Z7691 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4710 u60 60) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1444 u124 124),Z5958,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2610,Z7009,Z2610,Z2610⟩,Z3491⟩,⟨⟨Z935,Z5214,Z935,Z935⟩,⟨Z1706,Z6242,Z1706,Z1706⟩,⟨(R u53 Z2757 53),Z7287,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4179 u60 60) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1151,(R (R Z5500 u60 60) u124 124),Z1151,Z1151⟩,⟨Z2046,(R Z6530 u64 64),Z2046,Z2046⟩,⟨(R u121 Z2941 121),(R Z7528 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4416,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1317,(R (R (R Z5740 u60 60) u103 103) u124 124),Z1317,Z1317⟩,⟨(R u48 Z2362 48),Z6800,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3317,(R (R Z7753 u64 64) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z5057,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1509,Z6022,Z1509,Z1509⟩,⟨Z2665,(R Z7085 u94 94),Z2665,Z2665⟩,Z3543⟩,⟨⟨(R u4 Z982 4),Z5302,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6314 u80 80),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u117 Z2789 117),(R Z7396 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4220 u43 43),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1178,(R Z5551 u43 43),Z1178,Z1178⟩,⟨(R u121 Z2125 121),(R (R Z6566 u64 64) u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2999,Z7582,Z2999,Z2999⟩⟩,⟨⟨Z436,(R Z4548 u103 103),Z436,Z436⟩,⟨Z1349,(R Z5806 u43 43),Z1349,Z1349⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6855 u64 64),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3372,(R Z7795 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z5103,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z6110 u80 80),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R Z2716 u124 124),(R Z7144 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3586⟩,⟨⟨Z1023,Z5328,Z1023,Z1023⟩,⟨(R u53 Z1874 53),(R Z6362 u94 94),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2845 117),(R (R Z7433 u64 64) u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3827,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1053 117),Z5339,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),Z6378,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2878,(R Z7442 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4242 u60 60) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1183,Z5564,Z1183,Z1183⟩,⟨(R u42 Z2145 42),Z6578,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z3037 121),Z7599,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4609 u43 43) u60 60) u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1369,(R (R (R Z5815 u43 43) u60 60) u124 124),Z1369,Z1369⟩,⟨(R u48 Z2463 48),(R Z6880 u64 64),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3380,(R Z7807 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z814 1),Z5130,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z6129 u94 94),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u53 Z2724 53),Z7161,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1093,(R (R Z5405 u60 60) u124 124),Z1093,Z1093⟩,⟨Z1954,Z6438,Z1954,Z1954⟩,⟨Z2906,(R Z7475 u80 80),Z2906,Z2906⟩⟩,⟨⟨Z264,Z4296,Z264,Z264⟩,⟨(R u96 Z1228 96),(R (R (R Z5677 u43 43) u60 60) u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2241,Z6662,Z2241,Z2241⟩,⟨(R Z3181 u64 64),Z7654,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4683 u60 60) u124 124),Z599,Z599⟩,⟨Z1396,(R (R Z5863 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2576,Z6953,Z2576,Z2576⟩,Z3430⟩,⟨⟨Z897,Z5186,Z897,Z897⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),Z6190,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R u117 Z2743 117),(R Z7237 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4126,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1128 u94 94),Z5453,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1986,(R Z6491 u64 64),Z1986,Z1986⟩,⟨(R u57 Z2929 57),Z7510,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4360 u60 60) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1288,(R (R Z5705 u60 60) u124 124),Z1288,Z1288⟩,⟨Z2346,(R Z6747 u64 64),Z2346,Z2346⟩,⟨Z3247,(R Z7717 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4721 u60 60) u124 124),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1470,Z5978,Z1470,Z1470⟩,⟨Z2639,(R Z7026 u64 64),Z2639,Z2639⟩,Z3501⟩,⟨⟨Z961,Z5233,Z961,Z961⟩,⟨Z1739,Z6262,Z1739,Z1739⟩,⟨(R u53 Z2762 53),(R Z7319 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4190,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1157,(R (R Z5507 u60 60) u124 124),Z1157,Z1157⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6541 u94 94),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2946,Z7540,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4502 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1334,(R (R (R Z5747 u60 60) u103 103) u124 124),Z1334,Z1334⟩,⟨(R u78 Z2394 78),Z6823,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3333,(R Z7763 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u79 Z744 79),Z5073,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6050,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R Z2689 u36 36),(R Z7097 u94 94),(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3550⟩,⟨⟨(R u4 Z990 4),(R (R Z5307 u60 60) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1813 u103 103),(R Z6326 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2810 53),(R (R Z7410 u64 64) u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3831,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1062 117),(R (R Z5360 u60 60) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z6394,Z1924,Z1924⟩,⟨Z2892,(R (R Z7449 u80 80) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z212 65),Z4250,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1205,Z5576,Z1205,Z1205⟩,⟨(R u42 Z2154 42),Z6602,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z3041 121),(R Z7617 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R (R Z515 u12 12) u15 15) u43 43),Z4632,(R (R (R Z515 u12 12) u15 15) u43 43),(R (R (R Z515 u12 12) u15 15) u43 43)⟩,⟨Z1375,Z5827,Z1375,Z1375⟩,⟨(R u48 (R u44 Z2472 44) 48),Z6895,(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,⟨Z3386,(R Z7831 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),(R Z5142 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u79 Z1591 79),Z6142,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u53 Z2728 53),(R Z7172 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1101,(R (R Z5412 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1965,Z6450,Z1965,Z1965⟩,⟨Z2910,(R Z7483 u80 80),Z2910,Z2910⟩⟩,⟨⟨Z277,(R (R Z4304 u60 60) u124 124),Z277,Z277⟩,⟨(R u57 Z1242 57),(R (R Z5684 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2316,Z6690,Z2316,Z2316⟩,⟨Z3205,Z7674,Z3205,Z3205⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4697 u60 60) u124 124),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R (R Z1419 u12 12) u32 32) u60 60),Z5868,(R (R (R Z1419 u12 12) u32 32) u60 60),(R (R (R Z1419 u12 12) u32 32) u60 60)⟩,⟨Z2598,Z6976,Z2598,Z2598⟩,Z3446⟩,⟨⟨Z908,(R (R Z5190 u60 60) u124 124),Z908,Z908⟩,⟨(R u1 Z1663 1),Z6206,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2748 117),(R (R Z7256 u64 64) u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4142,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1132,(R Z5475 u43 43),Z1132,Z1132⟩,⟨Z2000,Z6498,Z2000,Z2000⟩,⟨(R u121 Z2933 121),Z7516,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4380 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,(R (R Z5719 u43 43) u103 103),Z1305,Z1305⟩,⟨(R u48 Z2350 48),(R Z6781 u80 80),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3261,Z7727,Z3261,Z3261⟩⟩,⟨⟨Z644,(R (R Z4725 u60 60) u124 124),Z644,Z644⟩,⟨(R Z1495 u94 94),(R Z5990 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2649,(R Z7036 u64 64),Z2649,Z2649⟩,Z3527⟩,⟨⟨Z968,(R Z5263 u103 103),Z968,Z968⟩,⟨Z1761,(R Z6294 u80 80),Z1761,Z1761⟩,⟨(R u117 Z2782 117),(R Z7352 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4198,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1162,(R (R Z5529 u60 60) u124 124),Z1162,Z1162⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6553 u94 94),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7556 u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4520 u43 43) u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R Z5752 u103 103),Z1338,Z1338⟩,⟨(R u48 Z2404 48),Z6833,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,(R Z7775 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5085 u60 60) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1568,Z6070,Z1568,Z1568⟩,⟨Z2693,Z7122,Z2693,Z2693⟩,Z3575⟩,⟨⟨(R u68 Z1006 68),Z5312,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),(R Z6342 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2820 53),(R Z7421 u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1069 117),(R Z5371 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,(R Z6409 u94 94),Z1939,Z1939⟩,⟨Z2898,(R Z7457 u80 80),Z2898,Z2898⟩⟩,⟨⟨Z225,Z4258,Z225,Z225⟩,⟨(R u96 Z1210 96),Z5583,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2233,Z6622,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7632 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4640 u60 60) u124 124),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1387,(R (R Z5836 u60 60) u124 124),Z1387,Z1387⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6917 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3415,(R Z7841 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z879,(R Z5159 u43 43),Z879,Z879⟩,⟨(R u79 Z1596 79),Z6158,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u53 Z2735 53),(R Z7193 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3882,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,Z5417,Z1114,Z1114⟩,⟨Z1972,Z6469,Z1972,Z1972⟩,⟨(R u57 Z2917 57),(R (R Z7488 u64 64) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4315,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1270 121),(R (R Z5695 u60 60) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2321,(R Z6706 u64 64),Z2321,Z2321⟩,⟨(R Z3209 u94 94),(R Z7684 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4706,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u96 Z1426 96),(R (R Z5872 u60 60) u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2607,(R (R Z7000 u64 64) u94 94),Z2607,Z2607⟩,Z3472⟩,⟨⟨Z915,Z5194,Z915,Z915⟩,⟨(R u65 Z1698 65),(R Z6232 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2754 53),(R Z7277 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4174,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1138,Z5483,Z1138,Z1138⟩,⟨Z2033,Z6518,Z2033,Z2033⟩,⟨(R u121 Z2937 121),(R Z7523 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4410 u60 60) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1312,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1312,Z1312⟩,⟨Z2356,(R Z6789 u80 80),Z2356,Z2356⟩,⟨(R u96 Z3299 96),(R (R Z7740 u64 64) u94 94),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u78 Z696 78),Z4730,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1499,Z6006,Z1499,Z1499⟩,⟨Z2661,(R Z7076 u80 80),Z2661,Z2661⟩,Z3536⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5282 u43 43) u60 60) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R Z6306 u80 80),Z1765,Z1765⟩,⟨(R u117 Z2786 117),Z7386,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4210 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1172,(R Z5536 u103 103),Z1172,Z1172⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6561 u94 94),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2979 121),Z7567,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4540 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,(R Z5795 u43 43),Z1346,Z1346⟩,⟨(R u79 Z2440 79),(R Z6845 u94 94),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3355,(R Z7786 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R (R Z5099 u60 60) u124 124),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R (R Z1578 u15 15) u32 32),Z6094,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R Z2713 u124 124),(R Z7131 u94 94),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3582⟩,⟨⟨(R u68 Z1013 68),(R (R Z5324 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1860 68),Z6354,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2834 117),(R Z7428 u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1081,(R Z5388 u43 43),Z1081,Z1081⟩,⟨Z1947,Z6422,Z1947,Z1947⟩,⟨Z2902,(R Z7465 u80 80),Z2902,Z2902⟩⟩,⟨⟨Z251,Z4284,Z251,Z251⟩,⟨Z1221,(R Z5655 u103 103),Z1221,Z1221⟩,⟨(R Z2237 u108 108),Z6646,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7644 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4675,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1391,(R (R Z5857 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6937 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3424,(R Z7852 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z888,Z5170,Z888,Z888⟩,⟨(R u96 Z1639 96),(R Z6174 u80 80),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u117 Z2739 117),(R Z7214 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3886,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1124 u94 94),Z5429,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1976,Z6482,Z1976,Z1976⟩,⟨(R u57 Z2922 57),Z7501,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4336 u43 43),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u121 Z1277 121),Z5700,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,(R Z6721 u94 94),Z2334,Z2334⟩,⟨(R Z3234 u64 64),(R Z7693 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4711 u60 60) u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1447,Z5962,Z1447,Z1447⟩,⟨Z2611,(R Z7015 u64 64),Z2611,Z2611⟩,Z3493⟩,⟨⟨Z938,(R (R Z5219 u60 60) u124 124),Z938,Z938⟩,⟨Z1712,Z6250,Z1712,Z1712⟩,⟨(R u53 Z2758 53),(R Z7295 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4180 u60 60) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1152,Z5501,Z1152,Z1152⟩,⟨(R u48 Z2050 48),(R Z6533 u94 94),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2942 121),(R (R Z7530 u64 64) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4417,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1322,(R Z5741 u103 103),Z1322,Z1322⟩,⟨(R u42 Z2365 42),Z6803,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3319,(R Z7755 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z5058,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1518,(R Z6026 u64 64),Z1518,Z1518⟩,⟨Z2666,Z7087,Z2666,Z2666⟩,Z3545⟩,⟨⟨(R u4 Z984 4),Z5303,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1793,(R Z6316 u80 80),Z1793,Z1793⟩,⟨Z2806,(R Z7399 u80 80),Z2806,Z2806⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4222,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1179,(R (R (R Z5556 u43 43) u60 60) u124 124),Z1179,Z1179⟩,⟨(R u121 Z2126 121),(R (R Z6568 u64 64) u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3010 57),Z7584,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z440,(R Z4552 u103 103),Z440,Z440⟩,⟨Z1358,(R (R (R Z5808 u43 43) u60 60) u124 124),Z1358,Z1358⟩,⟨(R u48 (R u44 Z2455 44) 48),Z6857,(R u48 (R u44 Z2455 44) 48),(R u48 (R u44 Z2455 44) 48)⟩,⟨Z3373,(R Z7796 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z5106 u43 43),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 Z1583 96),Z6114,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2717 u124 124),Z7146,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3587⟩,⟨⟨(R u53 Z1027 53),(R Z5329 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1879 53),Z6366,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2847 117),(R (R Z7434 u80 80) u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1056 117),(R Z5354 u43 43),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),Z6379,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2880 u64 64),(R (R Z7443 u64 64) u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4243 u60 60) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1186,Z5565,Z1186,Z1186⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6586,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u121 Z3038 121),Z7601,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4610 u43 43) u60 60) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1370,(R Z5816 u43 43),Z1370,Z1370⟩,⟨(R u48 (R u44 Z2465 44) 48),(R Z6882 u64 64),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨Z3382,Z7812,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5135 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1588 96),(R Z6130 u94 94),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u53 Z2725 53),(R Z7162 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1097,Z5407,Z1097,Z1097⟩,⟨Z1961,Z6442,Z1961,Z1961⟩,⟨Z2907,(R Z7476 u80 80),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4301 u60 60) u124 124),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1231,(R Z5678 u43 43),Z1231,Z1231⟩,⟨Z2295,Z6666,Z2295,Z2295⟩,⟨(R Z3182 u64 64),(R Z7659 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z619,(R (R Z4684 u60 60) u124 124),Z619,Z619⟩,⟨(R (R Z1415 u12 12) u32 32),Z5865,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2581,(R Z6958 u64 64),Z2581,Z2581⟩,Z3441⟩,⟨⟨Z899,(R (R Z5187 u60 60) u124 124),Z899,Z899⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R Z6193 u94 94),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u117 Z2744 117),Z7242,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4127,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1129,(R (R (R Z5461 u60 60) u103 103) u124 124),Z1129,Z1129⟩,⟨Z1990,(R Z6492 u64 64),Z1990,Z1990⟩,⟨(R u121 Z2930 121),(R Z7511 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4367,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,(R (R Z5706 u60 60) u124 124),Z1299,Z1299⟩,⟨Z2347,(R Z6763 u64 64),Z2347,Z2347⟩,⟨Z3258,Z7719,Z3258,Z3258⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4722 u60 60) u124 124),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1471,Z5982,Z1471,Z1471⟩,⟨Z2645,Z7031,Z2645,Z2645⟩,Z3503⟩,⟨⟨Z964,Z5234,Z964,Z964⟩,⟨Z1744,Z6270,Z1744,Z1744⟩,⟨(R u53 Z2763 53),(R Z7331 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4194,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1158,Z5508,Z1158,Z1158⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6542 u94 94),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2951 57),Z7542,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4504 u60 60) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1335 u94 94),(R Z5749 u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6825,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3335,(R (R Z7765 u64 64) u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z745 79),Z5076,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1553,Z6054,Z1553,Z1553⟩,⟨(R (R Z2690 u36 36) u60 60),Z7098,(R (R Z2690 u36 36) u60 60),(R (R Z2690 u36 36) u60 60)⟩,Z3563⟩,⟨⟨(R u68 Z999 68),Z5309,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1814 u103 103),(R Z6334 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2817 53),(R Z7412 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3832,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1064 117),Z5362,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1928,(R Z6398 u64 64),Z1928,Z1928⟩,⟨Z2893,(R (R Z7450 u80 80) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z213 65),Z4251,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1206 u32 32),(R (R Z5578 u60 60) u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u42 Z2161 42),Z6606,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7619,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u43 43),(R (R Z4637 u60 60) u124 124),(R (R (R Z518 u12 12) u15 15) u43 43),(R (R (R Z518 u12 12) u15 15) u43 43)⟩,⟨Z1377,(R (R Z5829 u60 60) u124 124),Z1377,Z1377⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z6900 u64 64),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3390,Z7837,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5145 u60 60) u103 103) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u79 Z1593 79),Z6145,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u53 Z2729 53),(R Z7187 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1102,Z5414,Z1102,Z1102⟩,⟨Z1966,(R Z6453 u94 94),Z1966,Z1966⟩,⟨Z2911,(R Z7484 u80 80),Z2911,Z2911⟩⟩,⟨⟨Z281,Z4307,Z281,Z281⟩,⟨(R u57 Z1248 57),Z5685,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2318,Z6694,Z2318,Z2318⟩,⟨(R Z3206 u94 94),Z7675,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4698 u60 60) u124 124),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R (R Z1420 u12 12) u32 32) u60 60),(R (R Z5869 u60 60) u124 124),(R (R (R Z1420 u12 12) u32 32) u60 60),(R (R (R Z1420 u12 12) u32 32) u60 60)⟩,⟨Z2601,(R Z6981 u64 64),Z2601,Z2601⟩,Z3469⟩,⟨⟨Z911,(R (R Z5191 u60 60) u124 124),Z911,Z911⟩,⟨(R u65 Z1689 65),Z6210,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2751 117),Z7259,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4154 u43 43),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,(R Z5476 u43 43),Z1134,Z1134⟩,⟨Z2001,Z6502,Z2001,Z2001⟩,⟨(R u121 Z2934 121),Z7518,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4392,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1308,(R (R (R (R Z5722 u43 43) u60 60) u103 103) u124 124),Z1308,Z1308⟩,⟨(R u48 Z2351 48),(R (R Z6783 u80 80) u94 94),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3263,(R Z7731 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4726 u60 60) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1496 u94 94),Z5994,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2658,(R Z7068 u80 80),Z2658,Z2658⟩,Z3530⟩,⟨⟨Z969,(R (R (R Z5265 u60 60) u103 103) u124 124),Z969,Z969⟩,⟨(R Z1762 u106 106),(R Z6298 u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2783 117),(R (R Z7361 u64 64) u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4199,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1163,Z5531,Z1163,Z1163⟩,⟨(R Z2082 u112 112),(R Z6554 u94 94),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2955 57),(R Z7563 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4524 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1339 u94 94),(R Z5790 u43 43),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u48 Z2409 48),(R Z6838 u64 64),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3351,(R Z7781 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z749 79),Z5086,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1571,Z6074,Z1571,Z1571⟩,⟨Z2698,Z7124,Z2698,Z2698⟩,Z3577⟩,⟨⟨(R u68 Z1008 68),Z5313,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),(R (R Z6346 u64 64) u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2821 53),(R (R Z7422 u64 64) u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,(R Z5372 u103 103),Z1070,Z1070⟩,⟨Z1942,(R Z6410 u94 94),Z1942,Z1942⟩,⟨Z2899,(R Z7458 u80 80),Z2899,Z2899⟩⟩,⟨⟨Z228,Z4259,Z228,Z228⟩,⟨Z1212,(R (R Z5584 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2234,(R Z6626 u64 64),Z2234,Z2234⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7641,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4644,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1388,(R (R Z5854 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6931 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3417,(R Z7842 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z882,(R (R (R Z5162 u43 43) u60 60) u124 124),Z882,Z882⟩,⟨Z1597,Z6162,Z1597,Z1597⟩,⟨(R u53 Z2736 53),(R Z7196 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3883,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1115,(R Z5420 u103 103),Z1115,Z1115⟩,⟨Z1973,Z6470,Z1973,Z1973⟩,⟨(R u57 Z2918 57),(R Z7491 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z306 u15 15),Z4316,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1271 121),Z5697,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2322,(R Z6710 u64 64),Z2322,Z2322⟩,⟨Z3211,(R Z7686 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4708,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u96 Z1431 96),(R Z5914 u94 94),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2608,Z7003,Z2608,Z2608⟩,Z3488⟩,⟨⟨Z916,(R (R Z5205 u60 60) u124 124),Z916,Z916⟩,⟨(R u65 Z1700 65),(R Z6234 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2755 53),Z7279,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3686⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u12 12) u36 36),Z4175,(R (R (R u4 Z158 4) u12 12) u36 36),(R (R (R u4 Z158 4) u12 12) u36 36)⟩,⟨Z1143,(R (R Z5485 u60 60) u124 124),Z1143,Z1143⟩,⟨(R u48 Z2038 48),Z6522,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2938 121),(R Z7525 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4412 u60 60) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1313,(R Z5730 u103 103),Z1313,Z1313⟩,⟨(R u48 (R u42 Z2359 42) 48),(R Z6790 u80 80),(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,⟨(R u96 Z3305 96),(R Z7744 u94 94),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z4731,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1505,Z6014,Z1505,Z1505⟩,⟨Z2662,(R Z7079 u80 80),Z2662,Z2662⟩,Z3538⟩,⟨⟨(R u4 Z978 4),(R (R Z5289 u60 60) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z6309 u80 80) u94 94),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u117 Z2787 117),(R Z7387 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3758⟩⟩,⟨⟨⟨Z175,(R Z4212 u103 103),Z175,Z175⟩,⟨Z1176,(R (R (R Z5539 u60 60) u103 103) u124 124),Z1176,Z1176⟩,⟨(R u121 Z2121 121),(R Z6562 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2981 121),Z7576,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4542 u60 60) u103 103) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,(R Z5802 u43 43),Z1347,Z1347⟩,⟨(R u79 Z2443 79),(R (R Z6847 u64 64) u94 94),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3357,Z7791,Z3357,Z3357⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z5100,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u96 Z1580 96),(R Z6098 u64 64),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2714 u124 124),(R Z7133 u94 94),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3583⟩,⟨⟨(R u68 Z1015 68),Z5325,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),Z6358,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2836 117),(R Z7430 u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1087,(R Z5389 u43 43),Z1087,Z1087⟩,⟨Z1948,Z6425,Z1948,Z1948⟩,⟨Z2903,(R (R Z7467 u64 64) u80 80),Z2903,Z2903⟩⟩,⟨⟨(R Z254 u14 14),Z4291,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1222 96),(R Z5657 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2238 u108 108),(R Z6650 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3158,(R Z7646 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z580 68),Z4676,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1392,(R (R Z5860 u60 60) u124 124),Z1392,Z1392⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6940 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3425⟩,⟨⟨Z890,(R (R Z5180 u60 60) u124 124),Z890,Z890⟩,⟨(R u96 Z1641 96),Z6178,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u117 Z2740 117),Z7221,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3962 u60 60) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1125,Z5430,Z1125,Z1125⟩,⟨Z1979,Z6486,Z1979,Z1979⟩,⟨(R u57 Z2926 57),(R Z7502 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z334,Z4340,Z334,Z334⟩,⟨(R u121 Z1279 121),Z5701,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2342,Z6725,Z2342,Z2342⟩,⟨(R Z3235 u64 64),(R (R Z7696 u64 64) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4712 u60 60) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1450,Z5966,Z1450,Z1450⟩,⟨Z2613,Z7020,Z2613,Z2613⟩,Z3495⟩,⟨⟨Z940,Z5220,Z940,Z940⟩,⟨(R u42 Z1720 42),(R Z6253 u94 94),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u53 Z2759 53),(R Z7298 u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4182,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1153,(R (R Z5503 u60 60) u124 124),Z1153,Z1153⟩,⟨(R Z2053 u36 36),(R Z6534 u94 94),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2943 121),Z7533,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4419,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1328,(R (R (R Z5744 u60 60) u103 103) u124 124),Z1328,Z1328⟩,⟨Z2382,(R Z6805 u64 64),Z2382,Z2382⟩,⟨Z3323,(R Z7756 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z5059,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6030,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2667,Z7089,Z2667,Z2667⟩,Z3546⟩,⟨⟨(R u4 Z986 4),(R (R Z5304 u60 60) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1794,(R Z6318 u80 80),Z1794,Z1794⟩,⟨(R u53 Z2807 53),(R Z7400 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4224,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1180,(R Z5557 u43 43),Z1180,Z1180⟩,⟨(R u121 Z2128 121),Z6570,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3012 57),Z7586,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4598 u43 43),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1363,(R Z5809 u43 43),Z1363,Z1363⟩,⟨(R u48 Z2458 48),(R Z6862 u64 64),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3375,(R Z7802 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z757 79),Z5107,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u96 Z1584 96),Z6118,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2718 u124 124),(R Z7151 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3589⟩,⟨⟨(R u53 Z1030 53),Z5332,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1885 53),Z6370,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2859,(R Z7435 u80 80),Z2859,Z2859⟩,Z3808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30948 ok30948)
