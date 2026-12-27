import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s31157 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 12416524455) (lf 113261375242286) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 124805576458276) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 7674692296060883664922) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 1080977169327194190) (lf 1155085) (lf 1155085)) (node (lf 11216124826914660876304) (lf 9150566947541339553850) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178595529) (lf 6124994649384040972300) (lf 132505178595529) (lf 132505178595529)) (node (lf 7986667575) (lf 792724800862027814) (lf 7986667575) (lf 7986667575))) (node (node (lf 1482899) (lf 1080976068271767580) (lf 1482899) (lf 1482899)) (node (lf 94300641405253634983526424) (lf 139653278580836) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564384969) (lf 8117243010447808053262) (lf 14564384969) (lf 14564384969)) (lf 3293449)) (node (node (lf 52229017165847) (lf 1135020364117164062) (lf 52229017165847) (lf 52229017165847)) (node (lf 1515697) (lf 1130525561790906382) (lf 1515697) (lf 1515697)) (node (lf 1859747) (lf 8117288050842128351254) (lf 1859747) (lf 1859747)) (lf 3522875))) (node (node (node (lf 1335443) (lf 126452897726469) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 100067638165556) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 1022435874480783408) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161873) (lf 8191345245313766752282) (lf 7584161873) (lf 7584161873))) (node (node (lf 25840603766799) (lf 1035953267681312868) (lf 25840603766799) (lf 25840603766799)) (node (lf 3959857203) (lf 9150512914241415659596) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 6493974566855176880140) (lf 14698602707) (lf 14698602707)) (node (lf 8121032761) (lf 846773493948710960) (lf 8121032761) (lf 8121032761))) (node (node (lf 963870385950048390) (lf 1144034160575987740) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9150418326558640242840) (lf 9298276031209849946212) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122610379350227) (lf 6493974567954688507918) (lf 122610379350227) (lf 122610379350227)) (lf 3195163)) (node (node (lf 1297054836503805968) (lf 1080989262411497502) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13758931139) (lf 1130524462816133142) (lf 13758931139) (lf 13758931139)) (node (lf 1071983720075411622) (lf 8191183113528157863958) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457359))) (node (node (node (lf 139271) (lf 113258757996574) (lf 139271) (lf 139271)) (node (lf 97318390243469) (lf 9371972909123995729972) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104501263) (lf 124807187071036) (lf 52232104501263) (lf 52232104501263)) (node (lf 974899) (lf 8117396142730743578656) (lf 974899) (lf 974899))) (node (node (lf 2214731791) (lf 117653515780124) (lf 2214731791) (lf 2214731791)) (node (lf 11363716799950764785700) (lf 119860592590926) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 52232775720983) (lf 7674638245168773726220) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056379) (lf 8117540271112959230008) (lf 2056379) (lf 2056379))) (node (node (lf 14563942553) (lf 1144046255204073500) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504349) (lf 1022408384273760268) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718491165) (lf 8191183109130111352846) (lf 68725718491165) (lf 68725718491165)) (lf 3260711)) (node (node (lf 125905692565667) (lf 9297969755648862617644) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 1130517866014703642) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 8191345243114743496726) (lf 909387) (lf 909387)) (lf 3440987))) (node (node (node (lf 900812294652559494) (lf 1144009971924451374) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 97318524510351) (lf 136351656640566) (lf 97318524510351) (lf 97318524510351)) (node (lf 131406606491791) (lf 1022439175700070488) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389599349) (lf 8191291205416773091360) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879587985) (lf 1144009971319816220) (lf 11879587985) (lf 11879587985)) (node (lf 12416639155) (lf 9150611998930776129622) (lf 12416639155) (lf 12416639155)) (node (lf 122609976631495) (lf 8117504218126684389388) (lf 122609976631495) (lf 122609976631495)) (node (lf 1148555360443678942) (lf 8191327260602071187536) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 18143888236557) (lf 1135006070465789982) (lf 18143888236557) (lf 18143888236557)) (node (lf 16980091061) (lf 1022401787338113038) (lf 16980091061) (lf 16980091061)) (node (lf 69825364418591) (lf 6493947550754970746902) (lf 69825364418591) (lf 69825364418591)) (lf 3326257)) (node (node (lf 8486322021408760414342) (lf 138550008840236) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399367) (lf 1022431475360464928) (lf 14027399367) (lf 14027399367)) (node (lf 7584194661) (lf 6789149501329412243482) (lf 7584194661) (lf 7584194661)) (lf 3309929)))) (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 828759099802173604) (lf 119858445107246) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1679437) (lf 1022424878693253158) (lf 1679437) (lf 1679437)) (node (lf 16175194343) (lf 7969876230037792391194) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000833945388945089052676) (lf 1135024762902249558) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702673) (lf 131953878499386) (lf 11879702673) (lf 11879702673)) (node (lf 1080978823360118984) (lf 8191029985643268849676) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16712130743) (lf 8191201136722760400934) (lf 16712130743) (lf 16712130743))) (node (node (lf 30238650343447) (lf 13825064988) (lf 30238650343447) (lf 30238650343447)) (node (lf 136901614297269) (lf 139653412798566) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043033) (lf 6051225688587089690638) (lf 136903762043033) (lf 136903762043033)) (lf 3244301)) (node (node (lf 52228882915343) (lf 14630469662) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685090977) (lf 1022405086409916438) (lf 12685090977) (lf 12685090977)) (node (lf 107598678076773038304280612) (lf 6789149499130388987926) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195205))) (node (node (node (lf 106501) (lf 112159246352412) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 9297996781644673400884) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1022420481854636088) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 8117315077937450762272) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81605370651179753903570950) (lf 1135033558995271782) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12148170915) (lf 119860458373196) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 7969714092754625363980) (lf 14698569875) (lf 14698569875)) (node (lf 16712122584) (lf 891809490222497840) (lf 16712122584) (lf 16712122584))) (node (node (lf 5972893719) (lf 16643981340) (lf 5972893719) (lf 5972893719)) (node (lf 11585104750433446215706) (lf 9298276032309361573990) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 121510733373595) (lf 7674566188674247294990) (lf 121510733373595) (lf 121510733373595)) (lf 3490079)) (node (node (lf 11208532131) (lf 1080990361923141662) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878649893058) (lf 1022405086678351898) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 57731273498665) (lf 8117414151631694954518) (lf 57731273498665) (lf 57731273498665)) (lf 3260753))) (node (node (node (lf 598041) (lf 1105950) (lf 598041) (lf 598041)) (node (lf 792728653582860428) (lf 9372062981116543303732) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100949364644899552838074382) (lf 1022438074846249028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 111830139851395718072385586) (lf 8117414157129253093408) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473613) (lf 131948911771676) (lf 3288473613) (lf 3288473613)) (node (lf 12148170917) (lf 136353267253326) (lf 12148170917) (lf 12148170917)) (node (lf 103367511432038939215151126) (lf 6936804511016068513804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389501021) (lf 8117504244514963456060) (lf 8389501021) (lf 8389501021))) (node (node (lf 50029859676187) (lf 11543085086) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570860061) (lf 1022420478901846028) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766861) (lf 8191201123528620867598) (lf 139103053766861) (lf 139103053766861)) (lf 3457325)) (node (node (lf 1026915284316102818) (lf 102266124582956) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1646665) (lf 1130524463084568602) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 6493974574551758274586) (lf 614443) (lf 614443)) (lf 3342685))) (node (node (node (lf 1812062219) (lf 12214919222) (lf 1812062219) (lf 1812062219)) (node (lf 16040468655) (lf 9150611981338590085174) (lf 16040468655) (lf 16040468655)) (node (lf 8781650092566125297806) (lf 124809334554716) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389566517) (lf 8191345248612301635616) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 1144013269854748700) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 9298239994716249522262) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 8191345237617185357836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389599345) (lf 999913473465630800) (lf 8389599345) (lf 8389599345))) (node (node (lf 51129237069837) (lf 1080966172666970142) (lf 51129237069837) (lf 51129237069837)) (node (lf 1532087) (lf 1022407284896333838) (lf 1532087) (lf 1532087)) (node (lf 140202699612375) (lf 7305604289999667413014) (lf 140202699612375) (lf 140202699612375)) (lf 3424567)) (node (node (lf 2751782949) (lf 9298239971626505338924) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 1022439171941974048) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 6789194537325686030362) (lf 8389501029) (lf 8389501029)) (lf 3506539)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 3959808043) (lf 138550143057966) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 1022438072832983078) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718439) (lf 8191246166121964421146) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552835723) (lf 15436144742) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686289) (lf 9298239979323086733370) (lf 11879686289) (lf 11879686289)) (node (lf 1080978823360086160) (lf 6789095450437302304780) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16577781975) (lf 6936804530807277813808) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546404981246148614) (lf 1135020364117164060) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136901614297257) (lf 138555109113976) (lf 136901614297257) (lf 136901614297257)) (node (lf 1794139) (lf 6936669404126758780942) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 10551960966121102950414) (lf 1144034160575987742) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 4765294659) (lf 1022413882503069718) (lf 4765294659) (lf 4765294659)) (node (lf 125909249589412) (lf 6936768487716607623190) (lf 125909249589412) (lf 125909249589412)) (lf 3162439))) (node (node (node (lf 122887) (lf 1105948) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651620) (lf 113261777895476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 936861435992506508) (lf 1022438074040942648) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507124760752) (lf 7674638256163890004000) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 113811198697611) (lf 1144052852877934716) (lf 113811198697611) (lf 113811198697611)) (node (lf 12282388627) (lf 136353133035596) (lf 12282388627) (lf 12282388627)) (node (lf 1728709) (lf 7231862344203410636812) (lf 1728709) (lf 1728709)) (node (lf 16711876792) (lf 990888682024828976) (lf 16711876792) (lf 16711876792))) (node (node (lf 1253527) (lf 1080989262411497500) (lf 1253527) (lf 1253527)) (node (lf 12685107371) (lf 9372081032898448162936) (lf 12685107371) (lf 12685107371)) (node (lf 9224371956933029675162) (lf 720654012684435470) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244321)) (node (node (lf 12013887651) (lf 1144050653250650142) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1022413882771505178) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 8191237156723686408214) (lf 66527500738601) (lf 66527500738601)) (lf 3473751))) (node (node (node (lf 1384583) (lf 139647037456414) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 8486421108292781178934) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 1022435875957178438) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023603) (lf 7969876233336327274528) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 819749693805658140) (lf 5436219409) (lf 5436219409)) (node (lf 12685058213) (lf 119861129461846) (lf 12685058213) (lf 12685058213)) (node (lf 119311441748167) (lf 7674692288364302270476) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980590812) (lf 990895279094595644) (lf 16980590812) (lf 16980590812))) (node (node (lf 120409073868947) (lf 963865983540641822) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570745373) (lf 1022435872064864268) (lf 68723570745373) (lf 68723570745373)) (node (lf 52232909938767) (lf 8191291195521168441358) (lf 52232909938767) (lf 52232909938767)) (lf 3457327)) (node (node (lf 30239724216359) (lf 112161729380396) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028807) (lf 1022407286104293408) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 7674566195271317061658) (lf 1958091) (lf 1958091)) (lf 3375461))) (node (node (node (lf 11476770955) (lf 1116994971229945914) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 112162668904506) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434573) (lf 5903597691702104670220) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147495) (lf 6936768495413189017636) (lf 8121147495) (lf 8121147495))) (node (node (lf 1466515) (lf 12482723868) (lf 1466515) (lf 1466515)) (node (lf 12282290327) (lf 136354072559706) (lf 12282290327) (lf 12282290327)) (node (lf 9076798002144061472918) (lf 6124994650483552600078) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3416479)) (node (node (lf 51131384602653) (lf 981896874993221662) (lf 51131384602653) (lf 51131384602653)) (node (lf 2089143) (lf 1022420479036063758) (lf 2089143) (lf 2089143)) (node (lf 139652943790294) (lf 8191048005539336503318) (lf 139652943790294) (lf 139652943790294)) (lf 3227961)) (node (node (lf 3288670245) (lf 9372080991117006307372) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 1022413883442593828) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 8117360110635189665818) (lf 8389500973) (lf 8389500973)) (lf 3359091)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 9150666020136072118318) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 1130506872374657072) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718383) (lf 8191291202118238208026) (lf 17114718383) (lf 17114718383))) (node (node (lf 918828891648401546) (lf 16644104312) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16174686353) (lf 9372080998813587701818) (lf 16174686353) (lf 16174686353)) (node (lf 1761491) (lf 8117261023746805940236) (lf 1761491) (lf 1761491)) (node (lf 2039929) (lf 7674692308155511570480) (lf 2039929) (lf 2039929))) (node (node (lf 819738705199775878) (lf 1026940568519524380) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16711622837) (lf 9150621013826612281444) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961242) (lf 7969687072256372719630) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227927)) (node (node (lf 10625473221738958618640) (lf 16643981342) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8338874188302428700867) (lf 1022425977131155478) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 792716004769005590) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293511))) (node (node (node (lf 1171591) (lf 126452897726492) (lf 1171591) (lf 1171591)) (node (lf 97318390292621) (lf 131953475846196) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 1022435875286089788) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 792721502327144480) (lf 958547) (lf 958547))) (node (node (lf 927837190414786694) (lf 100059182252060) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1482805) (lf 9372026965513663807564) (lf 1482805) (lf 1482805)) (node (lf 1810629) (lf 7969741114352389636108) (lf 1810629) (lf 1810629)) (node (lf 1007675) (lf 8117414170323392626744) (lf 1007675) (lf 1007675))) (node (node (lf 1319065) (lf 1117019159478976540) (lf 1319065) (lf 1319065)) (node (lf 12550758555) (lf 1130488178260787212) (lf 12550758555) (lf 12550758555)) (node (lf 1810525) (lf 8117360104038119899150) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 88253503491431971867082756) (lf 6862999537914772619308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 1130506870898262042) (lf 118211393151171) (lf 118211393151171)) (node (lf 909421) (lf 8191291199919214952470) (lf 909421) (lf 909421)) (lf 3293529))) (node (node (node (lf 1646737) (lf 819750798753185838) (lf 1646737) (lf 1646737)) (node (lf 11142328842871013457934) (lf 119858981978166) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 122609439695047) (lf 1022435876628267088) (lf 122609439695047) (lf 122609439695047)) (node (lf 1859795) (lf 8117459193125526880288) (lf 1859795) (lf 1859795))) (node (node (lf 14026940559) (lf 1080958476085461020) (lf 14026940559) (lf 14026940559)) (node (lf 11437512781245968695334) (lf 136353804124246) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122610110881943) (lf 846753702739410956) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523735135) (lf 972885278631592004) (lf 8523735135) (lf 8523735135))) (node (node (lf 119859250946194) (lf 1080959575597105182) (lf 119859250946194) (lf 119859250946194)) (node (lf 103916399665325) (lf 1130525561656688652) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232909873183) (lf 8191345238716696985614) (lf 52232909873183) (lf 52232909873183)) (lf 3211569)) (node (node (lf 88859811120682653817520134) (lf 8855419034664868462636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 1022420480244023328) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 720660609754202138) (lf 2056395) (lf 2056395)) (lf 3424615))) (node (node (node (lf 13624270987) (lf 1135019265344110668) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 117660227125306) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716465226405969936) (lf 8117206980551277395980) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523800663) (lf 7969840206738331500580) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 927853678659469340) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 126459138850916) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549287205854838808) (lf 7231799294908138962958) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3178761)) (node (node (lf 18144022454295) (lf 13825064990) (lf 18144022454295) (lf 18144022454295)) (node (lf 139650460467374) (lf 1022435872199081998) (lf 139650460467374) (lf 139650460467374)) (node (lf 843875) (lf 6936696430122569564182) (lf 843875) (lf 843875)) (lf 3391803)) (node (node (lf 7046832169) (lf 102266258800686) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 1022425978070679588) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 7674674281662374150170) (lf 8523751535) (lf 8523751535)) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 11879653541) (lf 8855364992568851546158) (lf 11879653541) (lf 11879653541)) (node (lf 14698504387) (lf 1022413883576811558) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 7969840201240773361690) (lf 8523735119) (lf 8523735119))) (node (node (lf 42333143965709) (lf 1135020364855738446) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702701) (lf 9371927876426256826426) (lf 11879702701) (lf 11879702701)) (node (lf 132505178595473) (lf 6936651388628737638412) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114800375) (lf 828753597881057318) (lf 17114800375) (lf 17114800375))) (node (node (lf 1482905) (lf 1117004865827602460) (lf 1482905) (lf 1482905)) (node (lf 11511308765289750265880) (lf 131956831289446) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711885015) (lf 8191029986742780477454) (lf 16711885015) (lf 16711885015)) (lf 3326217)) (node (node (lf 52229017165839) (lf 14362001438) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515681) (lf 124804100063246) (lf 1515681) (lf 1515681)) (node (lf 1876069) (lf 8191075027137100775446) (lf 1876069) (lf 1876069)) (lf 3350935))) (node (node (node (lf 1597587) (lf 131950455947269) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 7600896326860307644468) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 1022438073504071728) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161841) (lf 990876587396923418) (lf 7584161841) (lf 7584161841))) (node (node (lf 43433863553039) (lf 1080989263955099748) (lf 43433863553039) (lf 43433863553039)) (node (lf 3959873587) (lf 9298086866831360507980) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 6789122472035066576908) (lf 14430134467) (lf 14430134467)) (node (lf 8120901689) (lf 7674728336952530599984) (lf 8120901689) (lf 8120901689))) (node (node (lf 1253401) (lf 15301640220) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9372063007504822370404) (lf 1531963) (lf 1531963)) (node (lf 122610379350219) (lf 6789122473134578204686) (lf 122610379350219) (lf 122610379350219)) (lf 3490077)) (node (node (lf 10805772432) (lf 1117018059967332382) (lf 10805772432) (lf 10805772432)) (node (lf 15369543875) (lf 999881587292880918) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 828744801788035094) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178833))) (node (node (node (lf 204817) (lf 119855827861534) (lf 204817) (lf 204817)) (node (lf 103915728511117) (lf 9371981916323250487348) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 1022425980218163268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811091) (lf 8191183119025716002848) (lf 811091) (lf 811091))) (node (node (lf 3288473615) (lf 119852807471132) (lf 3288473615) (lf 3288473615)) (node (lf 12416622771) (lf 9298140911126400680014) (lf 12416622771) (lf 12416622771)) (node (lf 48934106488855) (lf 7969786150348663422988) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 8191345261806441168952) (lf 2072701) (lf 2072701))) (node (node (lf 14564139161) (lf 1144052852273938460) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860085) (lf 1022413881831981068) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567320846287601692) (lf 7674692289463813898254) (lf 1567320846287601692) (lf 1567320846287601692)) (lf 3309863)) (node (node (lf 99517413531813) (lf 9371756731943835041836) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 1022435873004388378) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 990874388373667862) (lf 909355) (lf 909355)) (lf 3473755))) (node (node (node (lf 1138699) (lf 12080701492) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 138550679928886) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 124809066119256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121131109) (lf 936836690403262496) (lf 8121131109) (lf 8121131109))) (node (node (lf 14027071633) (lf 981883680853491740) (lf 14027071633) (lf 14027071633)) (node (lf 12416639143) (lf 8855473100950141190230) (lf 12416639143) (lf 12416639143)) (node (lf 135804653068487) (lf 8191291194421656813580) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523849849) (lf 972891875701358672) (lf 8523849849) (lf 8523849849))) (node (node (lf 33537319477275) (lf 12214255646) (lf 33537319477275) (lf 33537319477275)) (node (lf 16980091053) (lf 1130488178395004942) (lf 16980091053) (lf 16980091053)) (node (lf 69825364353055) (lf 6789095455934860443670) (lf 69825364353055) (lf 69825364353055)) (lf 3424565)) (node (node (lf 8486322024707362447494) (lf 139649520484396) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14564270279) (lf 1022435873407041568) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 6936723453919357091866) (lf 8389533805) (lf 8389533805)) (lf 3359083)))) (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 9298140893534214635566) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 1022425978204897318) (lf 51132458688581) (lf 51132458688581)) (node (lf 17114734831) (lf 8117450182627737239578) (lf 17114734831) (lf 17114734831))) (node (node (lf 81000834017446539126980612) (lf 14630838362) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686383) (lf 136351925076026) (lf 16174686383) (lf 16174686383)) (node (lf 941365585509941392) (lf 5903651734897633214476) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114783975) (lf 8117504232420335550502) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832447049751) (lf 1026933971449659420) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639145) (lf 136355548954736) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 6125012664882062114830) (lf 16711885001) (lf 16711885001)) (lf 3326221)) (node (node (lf 52228882882575) (lf 1080983764853276702) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685025441) (lf 1130491477466808342) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076771388835266596) (lf 6936723451720333836310) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227973))) (node (node (node (lf 303109) (lf 117656804573212) (lf 303109) (lf 303109)) (node (lf 33538393350157) (lf 9371783757939645825076) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301325) (lf 1022424879901212728) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175186128) (lf 747685506053357600) (lf 16175186128) (lf 16175186128))) (node (node (lf 81605370723237347941498886) (lf 1144040758250029158) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 125358016593996) (lf 12148170899) (lf 12148170899)) (node (lf 14832836819) (lf 8117288045344570212364) (lf 14832836819) (lf 14832836819)) (node (lf 16712122552) (lf 8117504237917893689392) (lf 16712122552) (lf 16712122552))) (node (node (lf 3825475609) (lf 16912449564) (lf 3825475609) (lf 3825475609)) (node (lf 94905178115550791936065562) (lf 9372063008604333998182) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 7969714093854136991758) (lf 122610245066907) (lf 122610245066907)) (lf 3522847)) (node (node (lf 12013838499) (lf 1117019159478976542) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1130491477735243802) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 8191201127926667378710) (lf 66528037642343) (lf 66528037642343)) (lf 3342673))) (node (node (node (lf 79791760605869320014184452) (lf 131950455947294) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 846773498580123788) (lf 9372080995515052818484) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 122609573945547) (lf 1022439174357893188) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056439) (lf 8191201133424225517600) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 136347495153692) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447589) (lf 138552290541646) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215052822) (lf 7674674273965792755724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389500989) (lf 8191291220809935880252) (lf 8389500989) (lf 8389500989))) (node (node (lf 50031738724379) (lf 1080958476085461022) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661785629) (lf 1022424876948422668) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980353229) (lf 8191237152325639897102) (lf 16980353229) (lf 16980353229)) (lf 3522861)) (node (node (lf 1026919682362613922) (lf 9150422824656682041388) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 4899528773) (lf 1022439171539320858) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 6789122479731647971354) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277151))) (node (node (node (lf 5033287691) (lf 1135007170716205110) (lf 5033287691) (lf 5033287691)) (node (lf 131403519221903) (lf 9150620988537844842550) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125265038) (lf 124809468772446) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852564533) (lf 990879885931806752) (lf 7852564533) (lf 7852564533))) (node (node (lf 1812127763) (lf 12214255644) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 125358956118106) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 990868890815528972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 211114689265776) (lf 8191345279398627213400) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 51131384569883) (lf 1116994970222805022) (lf 51131384569883) (lf 51131384569883)) (node (lf 1532079) (lf 1022408384407977998) (lf 1532079) (lf 1532079)) (node (lf 140202699612367) (lf 7674539171474529533974) (lf 140202699612367) (lf 140202699612367)) (lf 3473719)) (node (node (lf 3288670247) (lf 9372026947921477763116) (lf 3288670247) (lf 3288670247)) (node (lf 972891882211819716) (lf 1130525562998865952) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315693645) (lf 6936768489915630878746) (lf 7315693645) (lf 7315693645)) (lf 3539307)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 139649654702126) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 124805710676006) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 891797395594592282) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552868493) (lf 16107233392) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 9372026955618059157562) (lf 16174686381) (lf 16174686381)) (node (lf 1080978823225868432) (lf 6936669403027247153164) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16577781943) (lf 828759095439196208) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279848181766) (lf 14362001436) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136901614297241) (lf 139654620758136) (lf 136901614297241) (lf 136901614297241)) (node (lf 52233044189211) (lf 7231817309306648477710) (lf 52233044189211) (lf 52233044189211)) (lf 3260687)) (node (node (lf 10551960965571011592206) (lf 15301640222) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13356277955) (lf 1022418280549646358) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 7674638250666331865110) (lf 1892455) (lf 1892455)) (lf 3211591))) (node (node (node (lf 188423) (lf 125351036682247) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651596) (lf 9298086853637220974644) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990906280989769868) (lf 124806918635576) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16174940336) (lf 7969786161343779700768) (lf 16174940336) (lf 16174940336))) (node (node (lf 783705509597364358) (lf 94560953024540) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550824099) (lf 138552156323916) (lf 12550824099) (lf 12550824099)) (node (lf 14832836805) (lf 7969732107153134878732) (lf 14832836805) (lf 14832836805)) (node (lf 1024123) (lf 999895881279586352) (lf 1024123) (lf 1024123))) (node (node (lf 10805780631) (lf 1117018059967332380) (lf 10805780631) (lf 10805780631)) (node (lf 12685107355) (lf 1022395190134030348) (lf 12685107355) (lf 12685107355)) (node (lf 9224371956933029609626) (lf 6789149494732342476814) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277089)) (node (node (lf 8338730055520019054755) (lf 6641611587432091074604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1022418280818081818) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 8117459187627968741398) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178841))) (node (node (node (lf 1646727) (lf 11543830572) (lf 1646727) (lf 1646727)) (node (lf 26941189316623) (lf 113261912113206) (lf 26941189316623) (lf 26941189316623)) (node (lf 131406606508239) (lf 1022438074980466758) (lf 131406606508239) (lf 131406606508239)) (node (lf 2056419) (lf 8117450185926272122912) (lf 2056419) (lf 2056419))) (node (node (lf 9731956877) (lf 981879282806915100) (lf 9731956877) (lf 9731956877)) (node (lf 846777897163571364) (lf 125358687682646) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311441748119) (lf 7969840193544191967244) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980590780) (lf 7969930296323065118788) (lf 16980590780) (lf 16980590780))) (node (node (lf 120409073868939) (lf 981880382318559262) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685107381) (lf 1022438071088152588) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451415) (lf 936826794798612494) (lf 69825364451415) (lf 69825364451415)) (lf 3506479)) (node (node (lf 56628540203047) (lf 8855355984270085161004) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416069) (lf 1022408385615937568) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 7969714100451206758426) (lf 1958059) (lf 1958059)) (lf 3424613))) (node (node (node (lf 13624254603) (lf 1135009369739460666) (lf 13624254603) (lf 13624254603)) (node (lf 16040452239) (lf 8855355991966666555450) (lf 16040452239) (lf 16040452239)) (node (lf 12396576851988690042896) (lf 6124958620587021942796) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147479) (lf 7969786163542802956324) (lf 8121147479) (lf 8121147479))) (node (node (lf 1728659) (lf 1080966172666970140) (lf 1728659) (lf 1728659)) (node (lf 16577388695) (lf 138553095848026) (lf 16577388695) (lf 16577388695)) (node (lf 9076798001593970114710) (lf 6493929531958414721038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3514795)) (node (node (lf 51131384569869) (lf 13690830878) (lf 51131384569869) (lf 51131384569869)) (node (lf 2089135) (lf 1022424877082640398) (lf 2089135) (lf 2089135)) (node (lf 139652943790286) (lf 6125039690877872898070) (lf 139652943790286) (lf 139652943790286)) (lf 3277113)) (node (node (lf 3825541157) (lf 98967723868206) (lf 3825541157) (lf 3825541157)) (node (lf 6107553867) (lf 1022418281489170468) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 8191147086930162090010) (lf 7315497005) (lf 7315497005)) (lf 3424627)))) (node (node (node (node (lf 1204363) (lf 3342721) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 9298239972726016966702) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947084) (lf 1022424879364341808) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040714415) (lf 936833391868379162) (lf 16040714415) (lf 16040714415))) (node (node (lf 112161729912970) (lf 16912449543) (lf 112161729912970) (lf 112161729912970)) (node (lf 8855234388183685070992) (lf 8043708269816829296716) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1794259) (lf 8191048000041778364428) (lf 1794259) (lf 1794259)) (node (lf 8121131097) (lf 7969840213335401267248) (lf 8121131097) (lf 8121131097))) (node (node (lf 963853893275631750) (lf 1080983764853276700) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 136901614280873) (lf 9298194966416557129828) (lf 136901614280873) (lf 136901614280873)) (node (lf 104576584825608357357895706) (lf 8117261024846317568014) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277079)) (node (node (lf 1297054836638056472) (lf 16912449566) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1613893) (lf 1022431474689376278) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 6936804516513626652694) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342663))) (node (node (node (lf 1237127) (lf 131948911755271) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 136351522422836) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232238784583) (lf 990895278759051324) (lf 52232238784583) (lf 52232238784583)) (node (lf 958515) (lf 6936804522011184791584) (lf 958515) (lf 958515))) (node (node (lf 927837190347636870) (lf 102258473943068) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538930286629) (lf 9298276018015710412876) (lf 33538930286629) (lf 33538930286629)) (node (lf 120960776290500) (lf 8117315066942334484492) (lf 120960776290500) (lf 120960776290500)) (node (lf 2072827) (lf 846777891995222072) (lf 2072827) (lf 2072827))) (node (node (lf 1515673) (lf 1144040757645852700) (lf 1515673) (lf 1515673)) (node (lf 9224218816401005428890) (lf 1022405085738827788) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718605901) (lf 8191147080333092323342) (lf 68725718605901) (lf 68725718605901)) (lf 3162407)) (node (node (lf 88255274414891845003001860) (lf 7600869300864496861228) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486173379) (lf 1022424877887946778) (lf 127007486173379) (lf 127007486173379)) (node (lf 893003) (lf 936831192845123606) (lf 893003) (lf 893003)) (lf 3342681))) (node (node (node (lf 1384601) (lf 11678048302) (lf 1384601) (lf 1384601)) (node (lf 11142328842871013425166) (lf 125356540198966) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 122609439694991) (lf 1022438075651555408) (lf 122609439694991) (lf 122609439694991)) (node (lf 1859763) (lf 8191246169420499304480) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 1144008871808172060) (lf 10805715085) (lf 10805715085)) (node (lf 11437512781245968695318) (lf 138552827412566) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 135804250415303) (lf 8117450174931155845132) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544902529118) (lf 8191345268403510935620) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 119859250946186) (lf 837768490630152222) (lf 119859250946186) (lf 119859250946186)) (node (lf 139100906021045) (lf 124803965845516) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451359) (lf 999877189581914126) (lf 69825364451359) (lf 69825364451359)) (lf 3244337)) (node (node (lf 127005875364007) (lf 125355869110316) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047094345) (lf 1130506871300915232) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 6789140494130157486106) (lf 2056363) (lf 2056363)) (lf 3457383))) (node (node (node (lf 11476885643) (lf 963883579015348302) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688745) (lf 8855401027962940342330) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858317001) (lf 8190993956846249820172) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523800631) (lf 8117414159328276348964) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 13690830876) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 131956697071716) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549304248486510616) (lf 7305586271203111387150) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3211529)) (node (node (lf 18144022454287) (lf 1026933971449659422) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548473) (lf 1022438071222370318) (lf 1548473) (lf 1548473)) (node (lf 1876195) (lf 7231844335302459260950) (lf 1876195) (lf 1876195)) (lf 3440955)) (node (node (lf 7046897705) (lf 8855274920576303972398) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 1022431475628900388) (lf 13758980235) (lf 13758980235)) (node (lf 7584210991) (lf 7969822186842263846938) (lf 7584210991) (lf 7584210991)) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 117659421818926) (lf 12416524453) (lf 12416524453)) (node (lf 14698504331) (lf 1022418281623388198) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 8117414153830718210074) (lf 8523735087) (lf 8523735087))) (node (node (lf 42334217805837) (lf 14362402902) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030849709) (lf 125356808634426) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579145) (lf 7969669056758351577100) (lf 132505178579145) (lf 132505178579145)) (node (lf 16712130791) (lf 7969840207837843128358) (lf 16712130791) (lf 16712130791))) (node (node (lf 12080840850) (lf 963883575726948380) (lf 12080840850) (lf 12080840850)) (node (lf 11511308765289616048152) (lf 136354877866086) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564384921) (lf 675618016410648590) (lf 14564384921) (lf 14564384921)) (lf 3178765)) (node (node (lf 17044242358287) (lf 1080981565829988382) (lf 17044242358287) (lf 17044242358287)) (node (lf 1450145) (lf 1022401787874983958) (lf 1450145) (lf 1450145)) (node (lf 57731139018789) (lf 720658410730946582) (lf 57731139018789) (lf 57731139018789)) (lf 3547567))) (node (node (node (lf 1597603) (lf 138547525812229) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 1022439173015715888) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454063665) (lf 8117306070738196004896) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43433863667727) (lf 1144039658738401380) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282405043) (lf 117661435084876) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 6936696424625011425292) (lf 14430134419) (lf 14430134419)) (node (lf 66527500640313) (lf 8117450194722365145136) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214797335) (lf 15435874332) (lf 2214797335) (lf 2214797335)) (node (lf 11585104750433446281258) (lf 9372081021903331885156) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 122610379350171) (lf 6936696425724523053070) (lf 122610379350171) (lf 122610379350171)) (lf 3408159)) (node (node (lf 1335331) (lf 1135032458745249822) (lf 1335331) (lf 1335331)) (node (lf 13758963909) (lf 1022439171270885398) (lf 13758963909) (lf 13758963909)) (node (lf 62129454243941) (lf 7674692293861860409366) (lf 62129454243941) (lf 62129454243941)) (lf 3211601))) (node (node (node (lf 335889) (lf 245765) (lf 335889) (lf 335889)) (node (lf 103915460010125) (lf 9298239976024551850036) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465358) (lf 1022431477776384068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811059) (lf 7674692299359418548256) (lf 811059) (lf 811059))) (node (node (lf 5435957263) (lf 245788) (lf 5435957263) (lf 5435957263)) (node (lf 103915996995749) (lf 126457662455886) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232641372183) (lf 8117360102938608271372) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566557) (lf 7969876248729490063420) (lf 8389566557) (lf 8389566557))) (node (node (lf 1269787) (lf 810742494416699422) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 1022418279878557708) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832853197) (lf 7969840194643703595022) (lf 14832853197) (lf 14832853197)) (lf 3375405)) (node (node (lf 125906229502117) (lf 100067101294636) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489772093574) (lf 1130522264061280282) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811083) (lf 999881587628425238) (lf 811083) (lf 811083)) (lf 3490139))) (node (node (node (lf 1006739467) (lf 1080962875676033076) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 139650191573046) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191291231262545068174) (lf 1022439175968505948) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121131061) (lf 8117540257918819696672) (lf 8121131061) (lf 8121131061))) (node (node (lf 14027202705) (lf 12080021532) (lf 14027202705) (lf 14027202705)) (node (lf 12416639127) (lf 9150621006130030886998) (lf 12416639127) (lf 12416639127)) (node (lf 122609976533143) (lf 936825695286984716) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523849841) (lf 8191345275000580702288) (lf 8523849841) (lf 8523849841))) (node (node (lf 51129505521691) (lf 1026920777309929502) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100905971885) (lf 1022405085873045518) (lf 139100905971885) (lf 139100905971885)) (node (lf 12913148743045081579550) (lf 6936669408524805292054) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3473717)) (node (node (lf 8486322024707295297670) (lf 9371972904725949218860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399365) (lf 1022438072430329888) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 8117315074638915878938) (lf 7584194637) (lf 7584194637)) (lf 3391851)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 3154485291) (lf 131953073193006) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 1022431475763118118) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 882790196339834906) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000834017453136398098436) (lf 1135026961925505114) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879686313) (lf 138550948364346) (lf 11879686313) (lf 11879686313)) (node (lf 8855378520966094717072) (lf 6125012663782550487052) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114783959) (lf 8191291208715307974694) (lf 17114783959) (lf 17114783959))) (node (node (lf 84022336846697872777953286) (lf 1035941170838618140) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639129) (lf 138554572243056) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 6493947546356924235790) (lf 16711884953) (lf 16711884953)) (lf 3162383)) (node (node (lf 10551960966121102983190) (lf 1117012562409111582) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 12416589985) (lf 1022407285433204758) (lf 12416589985) (lf 12416589985)) (node (lf 15369781444) (lf 8117315072439892623382) (lf 15369781444) (lf 15369781444)) (lf 3293509))) (node (node (node (lf 565253) (lf 229381) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 112162266251316) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 1022431476971077688) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175186096) (lf 6789194540624220913696) (lf 16175186096) (lf 16175186096))) (node (node (lf 81605370723245044590043142) (lf 1135043454599921784) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12550856883) (lf 126457528238156) (lf 12550856883) (lf 12550856883)) (node (lf 1777875) (lf 8191075021639542636556) (lf 1777875) (lf 1777875)) (node (lf 136905708208312) (lf 8191291214212866113584) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5972959257) (lf 17046683676) (lf 5972959257) (lf 5972959257)) (node (lf 11585104749883086422042) (lf 9372081023002843512934) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245001371) (lf 8117288046444081840142) (lf 122610245001371) (lf 122610245001371)) (lf 3178785)) (node (node (lf 11476983971) (lf 1135039055815114782) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 1022407285701640218) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500754985) (lf 7674728322658879438870) (lf 66527500754985) (lf 66527500754985)) (lf 3408215))) (node (node (node (lf 1187975) (lf 136348502523934) (lf 1187975) (lf 1187975)) (node (lf 846771849111306380) (lf 102266795671606) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912858300559) (lf 124807723941956) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023651) (lf 846764697855688736) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 138546786844700) (lf 3288604689) (lf 3288604689)) (node (lf 12685090997) (lf 139651802185806) (lf 12685090997) (lf 12685090997)) (node (lf 103367511432038389123694614) (lf 7969822179145682452492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389369917) (lf 8117540273311982485564) (lf 8389369917) (lf 8389369917))) (node (node (lf 50031738740763) (lf 1135001672419213342) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570810925) (lf 1022425976460066828) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553297944780) (lf 8191246159524894654478) (lf 138553297944780) (lf 138553297944780)) (lf 3408175)) (node (node (lf 1026919682631049378) (lf 9297996777246626889772) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5436416071) (lf 1130525562596212762) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 6936696432321592819738) (lf 1958115) (lf 1958115)) (lf 3318163))) (node (node (node (lf 9597722763) (lf 1144014369970962486) (lf 9597722763) (lf 9597722763)) (node (lf 11745452175) (lf 9298239977124063477814) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 5534662810227242549260) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 999887085186564128) (lf 2023543) (lf 2023543))) (node (node (lf 1237139) (lf 1035927976698888220) (lf 1237139) (lf 1237139)) (node (lf 12282388647) (lf 126458467762266) (lf 12282388647) (lf 12282388647)) (node (lf 9076798002144061571222) (lf 5682272792713718054926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 990910672257384536) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477261) (lf 1135009369000722462) (lf 33537319477261) (lf 33537319477261)) (node (lf 2089147) (lf 1022413881966198798) (lf 2089147) (lf 2089147)) (node (lf 140202699579599) (lf 7969687076654419230742) (lf 140202699579599) (lf 140202699579599)) (lf 3506487)) (node (node (lf 3825541159) (lf 9298276000423524368428) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 124805308022816) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 7674638252865355120666) (lf 7315693613) (lf 7315693613)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 9371972905825460846638) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140365) (lf 1022418282294476848) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 7969930273233320935450) (lf 16040911023) (lf 16040911023))) (node (node (lf 94567664820362) (lf 16643981317) (lf 94567664820362) (lf 94567664820362)) (node (lf 132503030833297) (lf 9298276008120105762874) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 7674539165976971395084) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 7231970450385677025328) (lf 16577650871) (lf 16577650871))) (node (node (lf 118207768879251) (lf 1080981565829988380) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622761) (lf 139654889193596) (lf 12416622761) (lf 12416622761)) (node (lf 51133398212635) (lf 7305604285601620901902) (lf 51133398212635) (lf 51133398212635)) (lf 3162391)) (node (node (lf 1318945) (lf 15435874334) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1022420479572934678) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 8117360108436166410262) (lf 57731273252903) (lf 57731273252903)) (lf 3227975))) (node (node (node (lf 319495) (lf 125353386082332) (lf 319495) (lf 319495)) (node (lf 90673421238057828838834188) (lf 117659824472116) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990904631520952460) (lf 1022424880169648188) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974965) (lf 8117360113933724549152) (lf 974965) (lf 974965))) (node (node (lf 927820697673220230) (lf 95660598870044) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550824083) (lf 139651667968076) (lf 12550824083) (lf 12550824083)) (node (lf 1810649) (lf 8117306059743079727116) (lf 1810649) (lf 1810649)) (node (lf 1040507) (lf 7305757431078695960632) (lf 1040507) (lf 1040507))) (node (node (lf 12416393367) (lf 1144039658134208540) (lf 12416393367) (lf 12416393367)) (node (lf 12550824107) (lf 1022399588180606988) (lf 12550824107) (lf 12550824107)) (node (lf 9224362949183415074970) (lf 6936768483318561112078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195173)) (node (node (lf 1351717) (lf 95669054717996) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 846761398985261082) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487591464) (lf 8191246163922941165590) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3227993))) (node (node (node (lf 1253521) (lf 1035922481355735084) (lf 1253521) (lf 1253521)) (node (lf 61026184060943) (lf 117659958689846) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609573945487) (lf 1022439174492110918) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056403) (lf 8191237162221244547104) (lf 2056403) (lf 2056403))) (node (node (lf 10805715087) (lf 11543085084) (lf 10805715087) (lf 10805715087)) (node (lf 1499191) (lf 126458199326806) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 8117414146134136815628) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104999932092) (lf 8191291225207982391364) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 102264984453258) (lf 11677319198) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685107373) (lf 1130524462145044492) (lf 12685107373) (lf 12685107373)) (node (lf 52232909938719) (lf 8117540248023215046670) (lf 52232909938719) (lf 52232909938719)) (lf 3522863)) (node (node (lf 88858040197222780681601030) (lf 117659287601196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 1022413883174158368) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 8117288053041151606810) (lf 1859787) (lf 1859787)) (lf 3457381))) (node (node (node (lf 10403045515) (lf 1144016568994218042) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 8043708259921224646714) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901283135817486237712) (lf 6493893502061884063756) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147447) (lf 792723701350400036) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 1116994970222805020) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 139652607492186) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 6789077437138304417806) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 85837127663781805736280076) (lf 1080976068271767582) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114292407) (lf 1022425976594284558) (lf 17114292407) (lf 17114292407)) (node (lf 139652943757518) (lf 6493974572352735019030) (lf 139652943757518) (lf 139652943757518)) (lf 3309881)) (node (node (lf 7046766629) (lf 9371756733043346669614) (lf 7046766629) (lf 7046766629)) (node (lf 13893214411) (lf 1022420480512458788) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 792718203792261146) (lf 1957999) (lf 1957999)) (lf 3506547)))) (node (node (node (node (lf 1335435) (lf 113258757996549) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 9372026949020989390894) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 1022425978875985968) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1974385) (lf 8117540254620284813338) (lf 1974385) (lf 1974385))) (node (node (lf 112161729937549) (lf 16912539772) (lf 112161729937549) (lf 112161729937549)) (node (lf 1466419) (lf 113263388508236) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 693631315408535564) (lf 1728707) (lf 1728707)) (node (lf 66528305946681) (lf 8117414165925346115632) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7896026202252887867526) (lf 1117012562409111580) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622825) (lf 9371981942711529554020) (lf 16711622825) (lf 16711622825)) (node (lf 104576584816600607743361050) (lf 8191048001141289992206) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293463)) (node (node (lf 1297054836638056464) (lf 17046683678) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 11953832472922519257092) (lf 1022435872735952918) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1108016365720846534) (lf 7969822184643240591382) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457357))) (node (node (node (lf 1368199) (lf 136347495137287) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 138550545711156) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523106831) (lf 1022438074309378108) (lf 44535523106831) (lf 44535523106831)) (node (lf 974947) (lf 7674674284960909033504) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 112155286552604) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 117661569302606) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 6936768482219049484300) (lf 1761367) (lf 1761367)) (node (lf 2089211) (lf 8117504242315940200504) (lf 2089211) (lf 2089211))) (node (node (lf 1777817) (lf 1117024657037197340) (lf 1777817) (lf 1777817)) (node (lf 1548349) (lf 1130491476795719692) (lf 1548349) (lf 1548349)) (node (lf 51133398229021) (lf 792711606722494478) (lf 51133398229021) (lf 51133398229021)) (lf 3211559)) (node (node (lf 88255274414894044227608580) (lf 7896017206044386557996) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023109831) (lf 1022425977399590938) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 8117540252421261557782) (lf 892971) (lf 892971)) (lf 3359067))) (node (node (node (lf 1646745) (lf 1080959577141149742) (lf 1646745) (lf 1646745)) (node (lf 11142328842320922066958) (lf 126456051843126) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 131406606491847) (lf 124808529248336) (lf 131406606491847) (lf 131406606491847)) (node (lf 1728691) (lf 7969930276531855818784) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 11677319196) (lf 11879456909) (lf 11879456909)) (node (lf 11437512781245968597014) (lf 139652339056726) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 119311441649815) (lf 8191237151226128269324) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783967) (lf 8191327255104513048646) (lf 17114783967) (lf 17114783967))) (node (node (lf 981886983751221386) (lf 12080021534) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100906021037) (lf 1022399588314824718) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418639) (lf 5903651740395191353366) (lf 69825364418639) (lf 69825364418639)) (lf 3260721)) (node (node (lf 6715398561535624495238) (lf 131952938975276) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047159881) (lf 1022424878290599968) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 7969732114849716273178) (lf 1663147) (lf 1663147)) (lf 3506535))) (node (node (node (lf 13624369291) (lf 981897977524863054) (lf 13624369291) (lf 13624369291)) (node (lf 11215841098488869093392) (lf 119859250413626) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178595533) (lf 5682272791614206427148) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986798679) (lf 6789194543922755797030) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 1026932871938015260) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 136354743648356) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601495359512) (lf 7674521152677973508110) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3227913)) (node (node (lf 52229017165851) (lf 1080977167783411742) (lf 52229017165851) (lf 52229017165851)) (node (lf 1548465) (lf 999877189246369806) (lf 1548465) (lf 1548465)) (node (lf 1892579) (lf 7674566193072293806102) (lf 1892579) (lf 1892579)) (lf 3473723)) (node (node (lf 11342766245) (lf 9371783754641110941742) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 1022435873675477028) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 8117396139432208695322) (lf 8523735143) (lf 8523735143)) (lf 3219847))))) (node (node (node (node (node (lf 548871) (lf 3473789) (lf 548871) (lf 548871)) (node (lf 12416589993) (lf 8855401021365870575662) (lf 12416589993) (lf 12416589993)) (node (lf 8043708269824413548682) (lf 1022420480646676518) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 8191201130125690634266) (lf 7449731119) (lf 7449731119))) (node (node (lf 80999653353768227677749252) (lf 1080981567373705302) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702697) (lf 126456320278586) (lf 11879702697) (lf 11879702697)) (node (lf 132505178579089) (lf 8117243009348296425484) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130775) (lf 8117414160427787976742) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 981897974504865820) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 138553901154406) (lf 12416639157) (lf 12416639157)) (node (lf 136903762043081) (lf 5903651735997144842254) (lf 136903762043081) (lf 136903762043081)) (lf 3195149)) (node (node (lf 52228882915351) (lf 1117010363385823262) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685090993) (lf 1130488178931875862) (lf 12685090993) (lf 12685090993)) (node (lf 107598678076773038304280644) (lf 8117306065240637866006) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178821))) (node (node (node (lf 873787397950750854) (lf 2013495301) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 33538393350181) (lf 8855274923874838855732) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301381) (lf 124806381764656) (lf 121510062301381) (lf 121510062301381)) (node (lf 7583965233) (lf 6789149504627947126816) (lf 7583965233) (lf 7583965233))) (node (node (lf 81604190059559036492267526) (lf 1080990363466727526) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550840499) (lf 8855401037858544992332) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 7674566187574735667212) (lf 14698569923) (lf 14698569923)) (node (lf 136905775325369) (lf 882802290967740464) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3825410071) (lf 16107044892) (lf 3825410071) (lf 3825410071)) (node (lf 11585104750433446281242) (lf 9372026979807314968678) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 121510733439131) (lf 7231844330904412749838) (lf 121510733439131) (lf 121510733439131)) (lf 3473695)) (node (node (lf 2617548835) (lf 1144039658134208542) (lf 2617548835) (lf 2617548835)) (node (lf 15369609413) (lf 124804636934166) (lf 15369609413) (lf 15369609413)) (node (lf 66527500755045) (lf 7969840199041750106134) (lf 66527500755045) (lf 66527500755045)) (lf 3244369))) (node (node (node (lf 598033) (lf 245767) (lf 598033) (lf 598033)) (node (lf 846773498580123812) (lf 9372026952319524274228) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 100949364644900102929432590) (lf 1022435875822960708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 679987) (lf 7969840204539308245024) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 126450682544156) (lf 2214731789) (lf 2214731789)) (node (lf 12685058227) (lf 131955220676686) (lf 12685058227) (lf 12685058227)) (node (lf 103367511432038939215151174) (lf 792710507210866700) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566525) (lf 8117459208518689669180) (lf 8389566525) (lf 8389566525))) (node (node (lf 32437673631771) (lf 837764092583575582) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860077) (lf 846753702403866636) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353243) (lf 8117414147233648443406) (lf 16980353243) (lf 16980353243)) (lf 3440941)) (node (node (lf 810742502202319010) (lf 9371765739143089799212) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8486466157489704943750) (lf 1022438072027676698) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 6125039693076896153626) (lf 811051) (lf 811051)) (lf 3539291))) (node (node (node (lf 1812045835) (lf 1135006071204577332) (lf 1812045835) (lf 1812045835)) (node (lf 11879702671) (lf 8486529194683838267446) (lf 11879702671) (lf 11879702671)) (node (lf 8781587041621250719886) (lf 1130525567025397852) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566565) (lf 8191327234213792120864) (lf 8389566565) (lf 8389566565))) (node (node (lf 7674638256168252850316) (lf 1080962874132037660) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577405111) (lf 9150666042126304673878) (lf 16577405111) (lf 16577405111)) (node (lf 135804653068439) (lf 8117540246923703418892) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523817073) (lf 990906274210873424) (lf 8523817073) (lf 8523817073))) (node (node (lf 33537051025421) (lf 12482723870) (lf 33537051025421) (lf 33537051025421)) (node (lf 1135011022429913260) (lf 1130491476929937422) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 122610245099727) (lf 7231817313704694988822) (lf 122610245099727) (lf 122610245099727)) (lf 3408183)) (node (node (lf 1384489) (lf 9371981911925203976236) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 1130524463487221792) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 8191102050933888303130) (lf 7584194605) (lf 7584194605)) (lf 3457387)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 3959791659) (lf 136351119769646) (lf 3959791659) (lf 3959791659)) (node (lf 51132458688525) (lf 1022435873809694758) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194287) (lf 8117459189826991996954) (lf 16175194287) (lf 16175194287))) (node (node (lf 112709673787531) (lf 15301927012) (lf 112709673787531) (lf 112709673787531)) (node (lf 132503030833321) (lf 139650460008506) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080978823360118928) (lf 6493947545257412608012) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17114783927) (lf 8191345251910836518950) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517438318590189256710) (lf 1080977167783411740) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622839) (lf 139654083887216) (lf 16711622839) (lf 16711622839)) (node (lf 1117012018962432152) (lf 6789095451536813932558) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3211535)) (node (node (lf 10551960966121102983182) (lf 1135026961187029022) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 103366442483872) (lf 1022408384944848918) (lf 103366442483872) (lf 103366442483872)) (node (lf 15369781412) (lf 8191102048734865047574) (lf 15369781412) (lf 15369781412)) (lf 3342661))) (node (node (node (lf 1105927) (lf 229383) (lf 1105927) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 7896134304032744914996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 990906280989769924) (lf 1022435875017654328) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507124760752) (lf 6936768493214165762080) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 113811198713999) (lf 1144050653854679160) (lf 113811198713999) (lf 113811198713999)) (node (lf 12282388643) (lf 131955086458956) (lf 12282388643) (lf 12282388643)) (node (lf 1810643) (lf 720652913172807692) (lf 1810643) (lf 1810643)) (node (lf 136905708208312) (lf 8191345257408394657840) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5973155865) (lf 1035953265466703900) (lf 5973155865) (lf 5973155865)) (node (lf 12685107379) (lf 9372081028500401651824) (lf 12685107379) (lf 12685107379)) (node (lf 9224371956933029675210) (lf 8191075022739054264334) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211553)) (node (node (lf 12013854883) (lf 1144046255204073502) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 1022408385213284378) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642341) (lf 8117450180428713984022) (lf 66528037642341) (lf 66528037642341)) (lf 3424599))) (node (node (node (lf 1253511) (lf 138547525812254) (lf 1253511) (lf 1253511)) (node (lf 846773498580074636) (lf 112162400469046) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609573945543) (lf 1022431477910601798) (lf 122609573945543) (lf 122609573945543)) (node (lf 2023635) (lf 7674728328156437577760) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 139646432690204) (lf 5436088337) (lf 5436088337)) (node (lf 12416622757) (lf 9298239990318203011150) (lf 12416622757) (lf 12416622757)) (node (lf 122610110882003) (lf 8117396131735627300876) (lf 122610110882003) (lf 122610110882003)) (node (lf 114852565098911132447113276) (lf 8191345264005464424508) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85232590957989897410068490) (lf 927837185984806942) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723570810909) (lf 1022431474018287628) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826911) (lf 8117504219226196017166) (lf 1826911) (lf 1826911)) (lf 3440943)) (node (node (lf 1368103) (lf 9371783753541599313964) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 124804905369626) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 7231844337501482516506) (lf 2056431) (lf 2056431)) (lf 3514795))) (node (node (node (lf 10403029131) (lf 12483354682) (lf 10403029131) (lf 10403029131)) (node (lf 11745419407) (lf 9372026953419035902006) (lf 11745419407) (lf 11745419407)) (node (lf 1712209) (lf 5682236762817187397644) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 6789194542823244169252) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269907) (lf 1135007169977434140) (lf 1269907) (lf 1269907)) (node (lf 12282388631) (lf 131956025983066) (lf 12282388631) (lf 12282388631)) (node (lf 9076770979996205891734) (lf 5903633721598635327502) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326211)) (node (node (lf 51129505521677) (lf 1144016568389681182) (lf 51129505521677) (lf 51129505521677)) (node (lf 1499311) (lf 1022418280012775438) (lf 1499311) (lf 1499311)) (node (lf 122610177982670) (lf 8117261029244364079126) (lf 122610177982670) (lf 122610177982670)) (lf 3522871)) (node (node (lf 7046766631) (lf 9372062976718496792620) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 1022408385884373028) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 7969786158045244817434) (lf 8389501005) (lf 8389501005)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 9371981913024715604014) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 1022420481317765168) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718415) (lf 8117504225823265783834) (lf 17114718415) (lf 17114718415))) (node (node (lf 112159850864778) (lf 16643981319) (lf 112159850864778) (lf 112159850864778)) (node (lf 16174686377) (lf 9372062984415078187066) (lf 16174686377) (lf 16174686377)) (node (lf 6107619411) (lf 7969687071156861091852) (lf 6107619411) (lf 6107619411)) (node (lf 9372063017957162926262) (lf 7305757426680649449520) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118209782145171) (lf 14630469660) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622745) (lf 8855473108646722584676) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357961290) (lf 7674539167076483022862) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211543)) (node (node (lf 18144022470681) (lf 16107044894) (lf 18144022470681) (lf 18144022470681)) (node (lf 14161600707) (lf 1022424877619511318) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 8191147084731138834454) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743))) (node (node (node (lf 581639) (lf 126450682527751) (lf 581639) (lf 581639)) (node (lf 90673421238059478307602444) (lf 119858847760436) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990906280989720716) (lf 1022431477239513148) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 958563) (lf 8191147090228696973344) (lf 958563) (lf 958563))) (node (node (lf 7600842263877932630150) (lf 98959536406556) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 6863008549520194945170) (lf 9298239989218691383372) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777861) (lf 6936723446222775697420) (lf 1777861) (lf 1777861)) (node (lf 1007707) (lf 7969840217733447778360) (lf 1007707) (lf 1007707))) (node (node (lf 14563877015) (lf 1080990361923141660) (lf 14563877015) (lf 14563877015)) (node (lf 12550824091) (lf 1022401787203895308) (lf 12550824091) (lf 12550824091)) (node (lf 9224371956382669815962) (lf 7674638246268285353998) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227941)) (node (node (lf 55528894341157) (lf 9371729710346070769708) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393167559) (lf 1022420479841370138) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205353373736) (lf 8117504223624242528278) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3277145))) (node (node (node (lf 1384593) (lf 1135001673158066220) (lf 1384593) (lf 1384593)) (node (lf 11142328842871013457958) (lf 8486466144289054965814) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 131405666967695) (lf 124807858159686) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056371) (lf 7969885240535582031904) (lf 2056371) (lf 2056371))) (node (node (lf 11879456911) (lf 1035922479140667420) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 131955757547606) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653084887) (lf 8191201122429109239820) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089087) (lf 936856481612562500) (lf 2089087) (lf 2089087))) (node (node (lf 119857170497674) (lf 1035923578652311582) (lf 119857170497674) (lf 119857170497674)) (node (lf 16980091067) (lf 1022439170599796748) (lf 16980091067) (lf 16980091067)) (node (lf 69825364451407) (lf 8191327224318187470862) (lf 69825364451407) (lf 69825364451407)) (lf 3178801)) (node (node (lf 88859811084653856798556166) (lf 119858310889516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 1022418281220735008) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 8191075029336124031002) (lf 1859755) (lf 1859755)) (lf 3539301))) (node (node (node (lf 11476787339) (lf 13691314252) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 113262180548666) (lf 1450033) (lf 1450033)) (node (lf 12396716465226540187664) (lf 6936615359831718608908) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523800679) (lf 828752498369429540) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 1144016568389681180) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 9298239996915272777818) (lf 1515577) (lf 1515577)) (node (lf 1549304248486510664) (lf 6936651389728249266190) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3383707)) (node (node (lf 10478164998020038606860) (lf 1135019264605519902) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114292399) (lf 1022431474152505358) (lf 17114292399) (lf 17114292399)) (node (lf 827491) (lf 6789122477532624715798) (lf 827491) (lf 827491)) (lf 3359035)) (node (node (lf 3825606697) (lf 100067235512366) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 1022424878559035428) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 6936804518712649908250) (lf 7584211047) (lf 7584211047)) (lf 3252619)))) (node (node (node (node (lf 1597579) (lf 125353386082309) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 9372080992216517935150) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301387) (lf 1022431476434206768) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584210993) (lf 8191327230915257237530) (lf 7584210993) (lf 7584210993))) (node (node (lf 1171471) (lf 17046757502) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 8855365009061525962828) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 6125039685380314759180) (lf 1728659) (lf 1728659)) (node (lf 8121032793) (lf 8191201142220318539824) (lf 8121032793) (lf 8121032793))) (node (node (lf 963870386017198214) (lf 1135026961187029020) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16711622809) (lf 9372026978707803340900) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825607806998102042) (lf 6125039686479826386958) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326231)) (node (node (lf 1297054836638023696) (lf 1035953265466703902) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 11953940559313576148996) (lf 1022438071759241238) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720846502) (lf 8117396137233185439766) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440975))) (node (node (node (lf 1630343) (lf 139647037456412) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 139650057355316) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784527) (lf 1130524465366270012) (lf 52232238784527) (lf 52232238784527)) (node (lf 974931) (lf 7969822190140798730272) (lf 974931) (lf 974931))) (node (node (lf 1140973581) (lf 113254932398108) (lf 1140973581) (lf 1140973581)) (node (lf 11363716799950966136882) (lf 9150548944137946316878) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 52232775721031) (lf 7231916387398939181068) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056411) (lf 8191291218610912624696) (lf 2056411) (lf 2056411))) (node (node (lf 12416458905) (lf 1135039055815114780) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504365) (lf 1022407284762116108) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605853) (lf 6936804512115580141582) (lf 68725718605853) (lf 68725718605853)) (lf 3227943)) (node (node (lf 99517413499043) (lf 98967589650476) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 1022431474957811738) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 8191327228716233981974) (lf 909411) (lf 909411)) (lf 3391835))) (node (node (node (lf 1646761) (lf 1135002772669693998) (lf 1646761) (lf 1646761)) (node (lf 11879702699) (lf 131953610063926) (lf 11879702699) (lf 11879702699)) (node (lf 122609439662223) (lf 1022438076188426328) (lf 122609439662223) (lf 122609439662223)) (node (lf 1126035161941164210) (lf 8117504229121800667168) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14026940557) (lf 1080959575597105180) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 8486529212276024311894) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804250415255) (lf 8117459182130410602508) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114718431) (lf 8191345269503022563398) (lf 17114718431) (lf 17114718431))) (node (node (lf 981886983751221386) (lf 1080962874132037662) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685058221) (lf 1130485979371716622) (lf 12685058221) (lf 12685058221)) (node (lf 52232641437727) (lf 6125012669280108625942) (lf 52232641437727) (lf 52232641437727)) (lf 3309873)) (node (node (lf 8486285992611741450374) (lf 136350985551916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 1022425977802244128) (lf 13490512069) (lf 13490512069)) (node (lf 1126030763894587562) (lf 8117306067439661121562) (lf 1126030763894587562) (lf 1126030763894587562)) (lf 3539303))) (node (node (node (lf 7453250302387237781643) (lf 13825531982) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 8855419042361449857082) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912858316945) (lf 5903633720499123699724) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986798647) (lf 6936768496512700645414) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253523) (lf 1035940071326973980) (lf 1253523) (lf 1253523)) (node (lf 11511025036863824265240) (lf 138553766936676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1549304248486395928) (lf 7969669057857863204878) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3260681)) (node (node (lf 18144022421519) (lf 1117005965339246622) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548449) (lf 1022439170734014478) (lf 1548449) (lf 1548449)) (node (lf 1859779) (lf 7969714098252183502870) (lf 1859779) (lf 1859779)) (lf 3506491)) (node (node (lf 11879653543) (lf 8855355985369596788782) (lf 11879653543) (lf 11879653543)) (node (lf 14698537163) (lf 1022438072698765348) (lf 14698537163) (lf 14698537163)) (node (lf 7449927759) (lf 8191183115727181119514) (lf 7449927759) (lf 7449927759)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p31157 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc44030505b8d120c4435550599a4e35ec0c28dcea0af37546c081851a59415600a801702ad414e306847d0c61414628586a8a09f18342418630a09b1834240862aa09315e4300867f2091412e17b82bca093074c2cc47778526093a37bc6f70eed41162be90448ed31dec3fc876905b5411e13b862c8e931fbc3a44eff84223bfa822c685206d410e13b8256a0831824316503f892e154c28c47a18fde1e82268c4d10cbd1f5615b865e864b1ae410883248ecb0af43ea87ef0ec91d1e3e987f90e8d40f62e986309f131d443be4f2b9e56192212dc6010cfe074c7c4825aa07706dc5fa503983d2304a80cd019009502360259019011940de304859ea06b0e0431650338d6a1b6a818c60f051618b2817c30f0d121aaa816c50309d140ae3f787d48e1b00c43fd870d015111de23b819f0f521fb439946fd8fee1bf4025502988ee3fb67f6804aa04f098c0ef5025862601825afd02517022d8c272817916bd40960bf817b170e13945e64b8b97d62eac5b384e5030a2e2a811c7b30e2b1fec38a5021887a130c43d50098332402438c501f8686272280ec9c320370d0c4e75019a00a1bea80bc7310341405680a8acd0aa22b7280ac5530aae2af2809caf515821574568472f826e0462383c72f0e0d4046409900f8ff21da23f9c7f90fe619223dac7f70f694036396900b8ff61c32804c7f70e61165e33b85fd09de13b42a783ab0db63e342cb50078fb61df2802c7fd0e0d400e0a080e100c140062e7862d0c963ffe1c086aa9ffb0fa43544ffb81c601827fcc195071d3fde09e86ac9feb3c0c3b34ff389fe1bfe02586ff0f6d3fb67f686fc9fe30f6409684ff08f23fbe3da8fed8fee1e9a7f5c3870c591cde38887f70e6d229645280609fd303640304fe7828601827f2c37d0c613f8e35f86c102b1056e28184ec82b3056c00d81589fc30a6414b80609fbf083c1a383289faf0ca47eb851e837307c40dc4fdd843208540134fdb856a0acc1fd4fd98d6e0a8c0a68f0f0a323f5e3c087850f8d3f063408fc09ef71afc7bd47af8ff21eba777c49b1ddd3f560a182071fa703940304f338d72052c29e8f329fa31e143c047db8fde1f6a7e7c3bd0b393f3679387fe9f970a8c7e4c6b906493f1e7c585de9f0315e47c04fc581ae02d27e1c5d50cb214d27e0c10b05bd3efe1598fbd89763eee1d080269f7311f42334fb787ea10ba77ac3f90936151429a4ef38d823bcc19d8ef505660ad47cb4fb58dfe012a779c6c10bba087c1108ef28ee31fdc3b84fb38f721dd63e687749f63125c26446f78dee1d127d7c60f0c611f9e3f385ca9f5b182c3704fab87fe3e827c9c3af1a992006360865d05660ad47c985368de31bc44004fa9874e10ba7cfcf9f0f5d1ef640787bc9e471b040a984051e463e9e360822102a60cea7d2c05900ba068a0edc3bd03b53e8e3068f5689e303d4090449d893a127c01344eb89e2193c2754fa18c1a177a7cfc7f910253e7620083fd004d166e2bc859a9f371a3437047e38afa16040ef47c58dee1f8c2e546f38de61f127ccc8030f7d3e5e2028f929f2b01f40a88f938806009a1fdc3fb07ee009a247c48f0f7d3e4601181569f1f16942cc4f8d8fb2204a7c5c57f0b02009a3cec7ef0f391b4e36083570da5163e2bd858e8eab15ec7ab46f58dea1d527c4c5991f0f1d3c3ecc7f90fb13e1610882569f07083413c82568fcb1f942e54f81875e166a7bfc293048d3df610882a306593dee2a386d09ef3189c3108eb29eef1ef440787fe9eeb1ad436d8f7304b51d463f787509ee71d443f788149ee30c0c02587730dff1fb437f4f6f87260f027b6c1fd0352072a7b5c03d03fe098c0ee4f6984860252397c7fd0e5d3d9e07980f10cbd3d9608c869502353d8e307809500e608742ef4f61854a0ac408241db8d26076a7afc6510cba13a2267c4cf09ae197a7aec13b00c13d6e0d481c8872b00fc1ca83f5077d3d661ef83e1085d3d5e36082170bbd3d563098f5387ea177a7a8c03d040201827a7c0ef02093d360aa815706723d2e29685de9e9303bc7a3c13b02093d161fc85de89c3138c270865e9e870f8422784909cc7188c3138e629e8303f424d81569e7f15f435e868b0cbd3cf607782cf02091cd63fe87349e7707f401e81a903c13ce6131803d03fe078a3c8c7fb0f211de619681930ef2200c3924f378d663cd428d83270f7a18ec37b87ff0d9d3cd635987770efe1bdc37987ff0f8a146428d86390b761b3a799c32b0c8e1472798c6bb0da53cbe18e831f00c13cb635a867b0db53cae3f987f90ef53ca635a8f131e0a1b6a77dc4a10d7e3bec29b840307813c9e40787769e4b1afc24d852e891f1bc44084489891201642474f238cba14da778cef10a6d3c062f98f009dfb15dc33585ed1df93c8635d83630da53c7e2bd858c9e3b1c643fb87109e371a5432f4f19836a09dc1184f1789363c5635f83f90a691b5635d86d49e271ad40a38345041e0ca2788c3e70d513c3e0a6832c9e1b042c0c64f0b8d7e12842b383ff0a5d3c2635f84a10ace0ffc29b4f07838a15ec1d385909e0b2044781c8030ef13c0604282349dff0a841924efd836e162a77dc3ff094214da3f2c8030fc93be6151832a9def1adc0a68328901b203c4064ef58a6a197419d4ef38a6a3bc625384a9004d076e2be861503b6168a777c5470a5d) (ReplayFast.packedGroup 6 0x43be1f983f1153d43b6151834921c93f2e10783471f9543ae052860704b119260a682a30c911c0e38187fe948b291452f8539135a262c7fcc36d12d20dcc4ac8ff91191438617b90629ff31acc0a5834921c13f6617b8ff88c933f6428c85c70c9143a62ee824a9f63042c3408fb0888b0fcc0528607088929165228aeea1cf0a8c1934a918d6e2a42872cf35064d438e09b811e948b14e41b686b714be0dcc4938149148a2a465868a0d21c22a22522cb0d06922a22513c0db086124fe4738a4506822a42473c34f0692289a46fc6b711ce24fc46f88f3029a0d0c870cf351ef9437e1fa856ea1bb08040f150db80ae016c0d14fc782a6054419c8fc6a1b30e8425d50d780aa124a86ac147064d434e19981589b7f36fc0bf8d56a1a307142c84ef189363bd42a281531de13fb6153865e88eb3fb423a50cf80ee02ea866c2210939432e0388094a19306fc12350c78a7a146a862c68b0c221b827cfcf9f09911e163c287a6a187007415b50c1893612ea85fc3ab0b4542f61c983bea177184434583e30b3942e624c84ba8fd342bc3f450b7869e1b3a3c7c39d0f1e012a85acb5f08cd42ce24d83a50a8a12ea858c6870a0e1aa2857c6f3102e40ca856c5470da919263798648a15701d405950a98a161ab2252c0ed02310e5e3438397026a046425290a780460f02852c37b1e61428e2dd86cea1431d7c37d47818f021efa84fc2a1064d427603a80baa13715ec84ccf670209425e37d875f04fd3dde7bb86ce8fe307ec0f687f0874f126c2a283a70975425608890938e2a1bba848c0750169186630c908f8d061b82263c67d10261ebc26384f50d6142362a28f24a11718647cd5089874e3c7a843c0d9017141f630b8f9aa0df1354287503f8a961b427b8c1f71ee1409e1f985169fe30a4414680609fbf03d408c4fd782920fc428d4fbf8df61d7c14044a589d613a425281189f1f17a43674f8381c2068a7bac21106593cce3418f0f8c2e1b823cfc79f0f5e131a77fc0d701713bee10687d288cb17442324ef987260f0a2cbc6b50b2d3bc615a8fbe811b00a40464b8b8d723f5a3bcc6b90ef12d7e01c907c862715ec189481b96be2e2a407c3f11e651ff63028f748ff71afc778458d8af6163212dc57904b51fe60678ff08fef00fc77d47f58d723c3a3f8c57920dd1b6e35a86da8fdf1afc82e47ed8d723bfa3f5c03d204d1fa635a903e8fcf1ae47ef41b9805606e23e7c5fb1f050ca635c83288b0f15dc2c341bb805606ea1cec02d07390e7e016839e811700a404540878052021a044c029011104460198110821f00cc08741138066044a086c0330219029e01880a6815700c405540a9806202a2056c0310159075e01a81d683b300d40ec41d5806a07520dec02b03791ea635c8ef8876700dc1d943b5806e0ed21d8c037076116662bc85988e07203c38147418fda1d023aec7ed0eb91c4e3f687128f2f1fb43d447958fda1e5a3c5c7f70f151cfe3fb873e8e331fdc38c47858fee1e523b7c7850edd1d2e3c2874a8e571e1439547298f9e1ca2391c7cf0e451f4e3f787e68ec71fe43b147c98ff21f4a3c1c7830f911e3e3c1878e8f771e0c3dd47ab8f061eaa3f0c78310351e6e3c1879a8f9b1f343f0475f8f9a1d7a3a1c7cd0e851ce63e687388ddb1ff437647898ffa1e22390c7fd0e411cee3fd873a8c931fd432447038fe219222e5c7eb0b951c063f485ca80971c0c02546fb8e02012a37cc6fb00951bbe37c804a80271bbc00946ed8dda004a3c0c7810f0a206481948038bee15e47c747bf8ab6053419386470d6a0ca42e486410b8640cc40888030f7e147a196c6b906590c9e35c832686571ae419546cf8d661b3a28dc6b70a35147e35b851e8a2f1adc28b45198d6e146228ec6b70a3916262bb85888b1715dc2c55069807241a2397c03b0e5d3f1601c8fc4a06f15f481b505f88fa417a7d6c6bd1f593e6e35e8f9a9ecb00ec7b24f6981ba3da27b7c03f1edd13c601d84f09eb707f47ad4f3d82763cf20eec03d03b9077e01e81de83c300f40f041e5807a07921e1c03f07850f1e01f83c6878300fc1e043bf807e0efa1e2c03f07891b8635e86e083c700f40f145338d7e14ca298c6bf0a6114de35f85368a5f1afc29745358d7e14d2777c6bf1ddd15262a486d4836716040d943998afe0e6205bc039016d02ee01c80ba8b4715f42d1411b8076046a08ec03b0239048601d8120823f00ec08f40b9807202e2059c039016502d601c80b4823300ec08c45a18afa16822cfc57d0b3d16762be859c86771b0419d45918af61642368c6bb0da141b601c906c9deb1afc77a4fc38d7e3f0a3f1c03d0fc542161b68158a1031a0c3554a07940e074c84050839f120972840c9a902162b8a503ca070216256283fc1d3160541f6059807720f701e42ef50798a4a056283bc5d70442087c32f90758946129401350738bae175403f8f8aa0e339fc74882d71b2141be2fe8598a0db03642269068a0d71934354506980f202d2833c039007a09d27b9c6050ac602947968f7304b941962f681b704613f3e579855b13353c46343860d0afa3f3a1cbc397007e13aa36dc6010cee1b6a189c5810bae072c1244295852a413a188c31306211636788858ca0c71a1c28186aca0c3140c27543978d0e13ac27683970781417e30683f508d1417624d865e8623)) (q (ReplayFast.packedGroup 6 0x1bfc27c430386063ecc27e47858f0a11ca8dcc1af056d46de78f8f6ca36b0ffc23451b38e62067a8d8c20103c146be0d481c6a35b037404a51ab827204128d4cef5054e3bc48d3c13d1e9d289e0718a26a34b121c8d1c0db0865468606a90aaa33f18a42ef48018cba20028cec5dd043e08843fd519b87f214ba8ccc5032215465e2be8691232b126432f51939fc218ca8c8c1330235200629b84051001463e1de869109d1405e37e901692031a244804f558afa3d52480c6c1120107160e2918d86be0b4a8c5c0c904fa021c8028758a313182c7cd51878f8a1d128c2cf470d59132631d86350c72403c3d782db09920bdc27a86aca3071af43479181854a197a8bfc20f1f9145f6349865ea2f706a40ee50cd8cba45ac866833aa2f3093c12581bf0432009a8bbc3ff1e4945d682481d30fbe1dbc16f507581c6068a08ac169030a450a07cc0210036045483a40f781f203dc32f517380da034c04a8097227e02cc8b8c3f50c3643ba7b2c13102323d947b0865ea2df05541b580b2a2db17442184425884a177a8b5c2b3043e0cea3d3c0cf0f4e11cc21c913ea2d31cec0ea825101651c7e01480cb0ddd11ae3cd871e88cb1194235516780b6143a8b2c0e50925458e02a850ea2c310ac249515f81be12428aec10d22b7003c0ea508d87f242328acc5d10865455e0a0850e95cb1694572470d80d21c328aac3d10df9454e21085dea2a307cc0158033024e3ed28a7c50f0d0a197a8a6c0fb0cbd452e0d581ca8f970b2408247138e261f2a8a4c06f012d451e03d8156a28b1b9456e514380ca02a404490050e1d450603280aaa27f01b406980b4a27b196c32682f4a27701c489cc0df012d44de10181caa26b08140e451338a7614fc47d51318e32043a008cfb500961c6c3cd811100220ec2897c3d9019e40a2896c069015144ae1ec8c5ca2533144607859518c5449e172811e8b6f1bec3e685b6a0eb41d427651258ca2197427651238422096277cc3df1df13dce12081c89407074c7b9415f82be151c50151218d820ab478d50e5856a0cea501ca0316192ae634487ee94070db4501911b02be149429c8ad7124e19e455c835306aa28e44ee88e70ffe203487c90e4957319e41b58a0d21f2205440887490de243d429c8545155e17bc85b8a39054e0c6419d82d30416085c0da89dd06a23c02501c15f06da14e42b38a0306a60d545868a3913ba239c3ff880d157241fe1b48a5e9407446c0af852506d2297c2b3836b1406204437886c10a722c344498ac7124e28342a28aaf0bde42dc51c82a7067616fc105869120fe3dca88fc0db01394476099811ea2370db4587511181aa02e287ec06f02ad057e0af8aeea1f3181481942bf8ec60afa1adc35b1e613f5e0fa8fb495732c3c8838ac686bb0d747984a738d1243e2522c0f50235274e10690ea9283042c16d4901855a197a479c1b5073616420afca4502be2ae429c854b11e63c847eb89412222146c31f85c107e229cc48089d3068a1e027ebc7c71fa22c3c798833d0f7e2a2255cd0fd0a72152c55c8149124d2ae628d83f1155d250655c8fd7128143f6379881706d2297c5878f2d0c0a43961b58a0ca11706dc3358588959f1724196415f948a057a553c3430fd929ee34490e482bf14440af8571161a43dc87a4a45a1fa0b542888539148a0db488d8acf0ada29ec0a6854b154d29ee29c8a7b092e422a567c6c311e62b3a88dc2d50a2229143e38fd1222e0a8c0a6832722330cf4798511786da2a22567c539154e146c2a583f3159d445633887f2a2270d84798510d84221fd287ec37114bd43e618486aca1ef0c3c83150ef8426177a876c1b70579439618786aca16313842334aa7954e146c2b690eea0ef0a8c87e415f82be2c327fcc1d31f812b8e7ce85de95231bd42e5415f82be2bba324c349029643920afc99702be297c29c88f3124e43b454445bfa0ee0cea0afc15f1432297c0af86d7148a14e487b86490b7e19a451c45bf8d6628e44938ad7053e052424b85bf0a31192652f836b06a60a9c18c82d3096a040c886811f1e762b5c5068b030216192250cc6e31615057e52f815f135e14e47fc4a078d22197a0afc15f161d239e33485f121f119260e98d8e82bf297c0af836d0c91237e2f78aae8c930dcc29c88f311be239c5484397a0c6140c858839682bf2914503815e895701b4013415f86e60db48628a5f02be2b8c25586b30a7244443e38fd1151205347be86490cc22862888c539211723cc28c44ab892e2b5a0afd0c50d7a422c7cd868d20fa17341b6815f093213b432f80f721fd057e52f84ab0a0a140432f82a90556079408c84f30782007c05d815f11e634746f38d7102fe0b5c6eb83831bfd281e35e8a450d060dcc8828319218a1b842e6836d14be418c255850d0cbe047c15481e511e605646b88a071bcd443e151834921a944363429100a2171a1c88050b78cd242da884c3491e6a1efa501cf2d220e181450151078c063cb2882c6832201440e2f786cea2030c643564ae38cfe1a0457150ff82620462522ca45161943f63e386f31fa2205c3fa85c31e5943ee0e2858e948b291487b85708b7f19ec3e086f30fe6205c2df8f2ca1f30d3436750f7a1e243d658586e3161d43ce49f892691e705340a488f2a1e3140c34386a89df7181c77d4aa78a3614641f88497154d) (ReplayFast.packedGroup 6 0x4aac38b87890c2a3a5c1c880d307aa10241ce461581b2006c01183e108a2034c1e0920b084218548778094a557209c74c80d925523a6c0768d91022a38bc09280ef1bd605e40748023021e08dc25e84c11d2e3a7c1f09240a54f03b46c881151c5e04940778deb02f2031c0b092a703314aa600b813d07d20182953d1b31d2a00b40768d91022a38bc092803305d61cc439986fd24720f2474d813d24dd46ce4138e9907ca03fc937442d82ca10b474e4827a36600b474a81151c5e03b46c880ef1bd605e425c8e9d02ca209a8d9c4d5022a38bc06780ed1b2204940778deb02f200cc17591b2a4b70f8c030478780d2496a08ac01702721e1c74c8fa524de41f465e811509ab0f6c750411581de37ac0768d9101aa34d40c28067005202f401982eb09aa3a5c21e925b022a1c4474e86fd025212d474d44d581de37ac0768d91030a00a401982eb01d2008c26a8e9b02521bbc8058715252b44b40878439097a0efa26ac0ed1b2203bc6f580f301e2008c60b8c1909aa3a7c21f8115096a3a7208ac415022947c68f88b02a51b1a9c7b3528b8272068a3c3c13901da364400b929501c64a3474d80611d2a04a41e483e11d423a5c261839125161e1c953528b81da364407480210f221c541da811105aa4a2a953c021073e160c2c28e710202072a952c69f09fd4a8e95183e11d32032c0628cbd1a6a117c89f528b8b26165494552a3877e113c9208e99018a34d2950c61d0911486e06f921aa53f115406c80b4a53b10fc05444d587c6050426a914ca537050494cc0db03454a561f49294a52f114405a514da29e0f0a07ec0fd22994a560a080e324dd4a4e088846b07690bae1758e9103f63a8278ecf1d021945f60a0907c9cff00840ee81df056245f2175cea103ea39c401081e70202071c0e582eb03de39fc0ee82130496422400d81e125264a5402a8096a52b0c8434286a8a527008475081f51ce2079c08084b7251d4a4626184f885d74a441758e7f03de3a82948c2b1182e306424f865ea51f3c7c0e5442d885a025a946c01707ca3fea945c1e11cfd4a260338088a50f2674942c99b0dc62662804c12502f240240875283893614d2940c06524ff02fc054527d81ee046a177c2ef05e6197a93dc3e3077d034e03680d3012d49e6214809685cf03b408d42e185ce0b8432f5277a29203bc037908d02ad49d6289818902d2230a939c49b0a6121464288060a4e30fa42875155806e4552937c01700c149b60d582b6a4d700540305269882e0222933c6870d0a0f0a932c03707221e3a931c2cd1e8d49861668f48a4bf01c403985de9f6713fc7d98304a4bb10fc0c180a88a871b342a151af83fa46ba92dc43d015149660c2912c87670e442ca83b281170194209808aa4af04dc522525581a60252929c49909e541f606d8060889b113422b85de8f270f2c1c883b1073a1e243c9426b8ada41f2130c26104d6177a11bc4c3021d08be11785bd046d494609b84d90235493e01a924d8df60bfe3ba82fea49700d41e885950df649263a181d89faf00ac094803307ba3f5a923c12501d605e4804810ca48b116c834524381ea1cba05bc01f016d490622f83bea47f15c42ba83ff0a6906ee0f481a70375000e3ca8fb500060ec291ec0cd236548ee21a848aa47300b41ea8fb4a46f01a40535225a44a05b40b18b36a46b091c12680dd012d48ce2eb857b0b022b9c04b805701ba072c123523189862e9a917c0751f1547468e88922a45b31040b18bcea457484c8df4ae78bae2b9a914c03b007a44f290cc0c116ed2b9e1268ae7049540e690c90391801489e069806d016548965db81611691488e614816d168948862eb91c10495487e0198fbea43b031c033808695cf15ec2c0913695cb017c0e54ae18af615f45738ae515c1486e2158096a43307d40f78beea42f00b40158bf6a42b031c0678b4e91ff47dc49448fd91fe169c47e5213802a013404b521192622f3a907c2cf23f1483601a803116d5482e03680b6a413482461381eb182548260fc81ef180547661f191d8a40f1f4c3be832aa40b01b45b2520384a62e0a5e5cc6502ca2f2a498c57b0afa24c2900c12508ea2e72811c7230efd24e6087902309f124c649c8931125f16ac2d7892ea3ff1edc27f51fd9e9e013c8e04475826211d28fdd00b014d11d60768104887710ec23a51f98af6160462a51f78af615f449285a7124547d661886a518bd47ce8f88af90b5e2c0a8f8c5a70b562bea8f7c451078147b62c28bdca3d7049408751e9819a3efa8f3c03700662e628f2c09723c7006c08251e18c9a19642be857f09de13b422783c0926f24dc34f86a1185d24de61986a318c524c62bd857d126e169c49851df8b9214728eec455227d476e3e686faa3b315f42bf84d50785109e21383e5075124f616b8b88927315ec2be8933926624f42d28938a3af20447818326a3ab31a45f68165238a2f3c0278f4ea3a7474c5f28b5302c2469c5e351d3a3a62cec0b291a7166d474e0b78169234e2ea28e8c9250b4a249a8e2cc6902ca47128b0c0df22c146ce37e91b2a143428413e51cf98ba189c61351cd81be122a7fec64d1ff9472e2ae8978a393158c55e4c55840a072a5d2cc5518c2130c5d251c7850a18b28e2cbcf18d205bc8e1cb5b238303bc8dfc06f1f1546f63e38fd1064d46ee07284908dff))) (q (q (ReplayFast.packedGroup 6 0x35ee2f987d29a4f349c0c58d7a9a5735fc0c58d2aa65734946bc818b1c954ca66968d81031639a2968d2d11b56060c67b52d1830205fc6a44e43a5a2390c6bb818b1a454b469688da1030633d2993cdcb1c86061c6bb5325995a31c40c58c7ea33b085c1538359067538f60c18cf290034674400833a965316bc5944df98c9e14da211c4230bbd332e6fc8ccb02c238f2991cdfd1c820584667532187e2147298fd25f012d4c7691a806f04994c6e06e809ca633174421753178d0a167a98acd471c9205fc6d45311a62238ba7c8c01f1f214c4e6e4816719414c4665e81611bd54c3e06f8e90a61b169459650b58ba6175c2ee90b49d5334f42208ea8a61716ac58e530980fa01bc21953079ebe1cbc27953058bce08ca5dac7db0b352d1e5a392ff17694c0e1f885cb0fa63f443e1880ea6031bcc28d52ff80de026a97ec2930c614bee10882a325f3074c97bc2d904ae4bd63a8876aa193085486452f38262047a8e3c60f238d4bc632e82ab1f2e14da977c405004d129e25384030a5d4bb61fc8f56a5d73c0c1964a9187e62a4487552e9842e091a973d2e322d5481e35c9206a5cb169c8244fa387fe3e8a750c6050ac602947509032a26f093489b824aa5c700740108156a5c31ad430282110fa61df43e1832d0c8e14728c3c279041a461c11950bf803a085491a44478f421d442fd80a521d6097431381cf217e111a96fc2a1068243528bfc2a1067e45fa2c4c66b0efa1dec81587630b121a8415e4fb3825e3eca181c12f0605453e2be914e800300cc00045bf8d8216fa7e3c6c11f8d165e2bc8596896301642584003879e000a17fc1f305fd49961e59264a49707bc925512f825a44ba1cec3dd07393c760c28f1ca01303ac8044e7f8fc639fa395c5610e553c362b08f0c9ecb03b47b251758cfe45d2324c53f0c911e062ad8780a5bb0a8c8bf52d38c224b4a7fdc03b1ff54636183918c8f0f03143c3525d818a49721d9c3d707654b6e2bd9180811703140454e9988063a62900c12d2401450e05f9142a5b304e483a415f8a9e057a83bc55b20ed28663728a1889ef04dc27b52d788aa421a96ac14124e10b9e09882e6a43b058490e5141817e45027b9c2031ee5449e09a91268fe319dc3f851078ac6441a3f5c1ff0fd53df635c8f7ca3f7030c13f91fb0ead49560369254a2f707f48bd50bd87be42f27b7c3df1edd4b4e345859ca5a305fc0c08d40a5630aac95844458ab21112967c6831f594b362ab851aa15f42bc28d41c5854a0c1c0e252cb885618c27f3c2071fcd13ee10181c689ef137c08e404989ee012427d52c981be0272963c3e1089e0f12258c64f24ce12ec26d9162802312c432f4003806e130c000c0110006000438d8110a0f700cc09486fc84e30874138907aa58b3bd42b9509181b21154848478b8c36119a1cec1fb025e1bf2003c02d0f161bf4003839ca587037474852c181ae42aa383c70703414afe06f842b22914af60a09074a5772bd43718af2a57305040d1523782f648da95bc5d3048d4ad634384f2a56701f403d85dea4f3037c93c52b18552009a957c455255b03642454f538c1a3d4a955c151004d3fee0998ffaa54f0a8c16f8ff51f913fb63608feca5470aa41558f9c84c3098494ac0d716bd4636152918c8e0742dc14f8702a51b193c35652698afe15f432c864d09d248e61f083c09e3b49640758f1ca417402c38a80a9001204328b1c05922c546ce2fd8258a29b14cc29a84a10ae941c63738b0c8e573c3439588191e593b861a388f09d433a840c74edd81aa4242750c729102d3a6600f8023094e055429a4e9786820c9a74ac0db1d2301bc04a4c198dca249a413cd571dc210f476e42eb8c12167211bc13505ca0462079c0f301da3642079c0f300b6017c60b8c19046e12f4175812702523a4474d928d0a1d0bae07982eb21b60e3a175c237097a03cc02f805b05d63a6c2878057002e3cba175c2eb104d39c60328e9485d708dc2608e9f09863a5c01180f300be12f41df844f1d320f649208d3508724a8c019810705d603a40c2912d0e221c6437e810d005639c410281fd20e13a5605f8088846f08dc71790db01e508de11b882781de37aa11bc125006603a40bc91eb0e361c543968237024a066a30ac1a703a913568a98096885b00b41e98fb4846f03cc02b82eb003605840b28cbd1d3a10b404b8e95085600b474c80cf09aa3ed208ac39107960e72079c2eb01de03b46f58d91022a38bc09288271d32185469a80c100d208dc74d92a901be32f40b080f31d2e037c65e80291d42455425b84b50e123a549348e9c81e7045471780ef1bd6209c74c82371d364aa406f8cbd02c204f490586151a6a03b46c880f301e203a40118c17183246cc25e914ca36703048044237a416045471786151a6a03040768d91024a03bc6f5817900660bac0748023046e3a5c8d98e9d09723a5401683d524721bbc38d900b252946ce060812502f203a401181650332402439684bd20160efc21c912c846f045471786151a6a03044138e9901da364409280ef1bd605e401982eb01d208dc1e7871b1f6a48e40148e95197a037c8d9520b822a38bc30a8d350182209c74c80ed1b2204940778deb02f200cc17580e907c20fa41f28e971d363a5411b92390e3518564138e99182e306406c91b31d2a4aa474d92a7197a) (ReplayFast.packedGroup 6 0x3bd484681450a9e44e481988111e06445289cc6050c0628448328aca87df1b5c15f90710dc624ac1f7899b028e44567be903114213ca614985dd0ba21014125913925f90fbe15f86e309361b5c83881770cea1dec3bf900f0e461ca488a8acb0c1a0fbc2e2c2930c590fbe559892b13c202144cd814713360d141ff86d705460c8c16a83ef1e5217f4583819d15b6171478643ef85460c8c16a854f0a5e14e40ba819503020fba88acfd110320afc3719107133541de83b851a8b8b042c0ca83ef85b60bdc9e442bd8526093c95b82bc857f05dc79842bd848e44ec97e4177857a0cf436b86e30b8a41c41af89e112564b743bf86f307de2b2c0bb8af3057e2ed45594177857a1b8c1f7833d0b8a0d7c4f092dd1fa2206436b90710cea05dc2a790330c0a17f45088b07051641020bbcacb07fe126c4f092dd0efe1c8c495908d0a5e14dc5598539028a02140bb43ef867a1b8c15e85c506be278496e8fd110321df4107892b0dae41c433a86b90c064f8481992bb0a9e423455993d507de09dc2bc9041160d35ee7e888190efe1bcc24b85532066170428f49d989da1a447b746d9820205522e2c6e30dce0af458686e3057a0cf433a85c513c20a4c36c88d98c1a18b236cc2a312562b2c8eb899a8b8b0af4191822506cd16264ec814b11b10afe29e814b07e24454321851c857b0cf41b18361057a18dc33286d10a8e1b6215ec3630dce0cf47bd85c50c860af457789dd124e4b7481f877f155e1bcc29e9114857b0cf41b183611ef6171432186d905fa0a8c81f86d1057a275c46a814b064e0afc3bd42bd8a720bf432182a325ba1dec3bf85890ec61bcc15e81b51af6481c88a858f1245481e2c78aaaa22b052c10786b907e217cc88a4d7ba5ba1df448b8aeb15524f0c2fa860d1af62b0236cc2a311ca26fc51b903f0296083c96e8a2d0efe14f41f885f30de61b649035115a6061b6636c851a8b8b1b9c33a82a30b8a2bbc493903f02964f8c55745c5854619d481f86d10a7217144eb88d513a2052c9f245c58cea0cf415186b925ba1dec3bf87f3222a1bcc2e2837d20822bb49af8924a7cb0fc499c851ca643052c99053e3a6724c8629e9320a683052c9a04589836e17b42c44bb58c1a2ed29f0c6030aae40ca2aec6030aba40ca9eac20f27aa4eb29efd3d7071d4f766648e3b02c237da9edc21304e94f662e8862ca7af015c02a8320a7ab1bdc99753d38dee08ca9e8cf6b071d4f3e30485a0a79b1f6c82453cb8c1e0de29e4c38f05160de24e9c27913a54f1e10b824aa78b1a44276538ba7164dca982c211068a021413c8fc90dee4c129e1d3ad041e02142f9877d0f3a1d249978f0104ee06d4318859108de0e6c20e53c184224ef2503c57d140d4efe0a58988a6871b0419d865b1ea5477e15186b7029a4e7c9a191de9bf315ac1ff8df926e94ef67e68fc8a7770d1c7e58fcd9f9a1b3a9dcc89f0dc622729dbc76305794ed61038f5ca767015414d53a587720e62838d3a520e22c529d8c1d310b504fe09f81a2a75f0afc4024a078942281a9d6c34525b94eae0e9877b201e0b628c7c02102a906762508567231e3c220cdc19b008606725dac47d0c55048607b81208f632ed43d85243a4862a329d4c5ab274f3df480390489407083450153a58d321ba487a52438dc62a3a8efd1df065935ee35c820f07df0fbc6bd518f8d220ef48c7924309e54e8e7c3825ca743074c3384f2b8b92171479587f4a73f0a8c0a69338a0cb0a2c82947478526414a2f0c5e104f2422c3a39064a3af180c0a3856323ae40ca7d7c28b1f5d408e0a38f13204605da890c4a122414e769598154a737205c87c53998f2e11ca9cbcf270fa14cfe0a686b9221a4ce43bd933f0a3d4e5630383ef0f894d4e1f99352a727174c12552ef894e4bbc29753918aa6260a57cc5af15f14e3e2bd8f5b05a54e365598acb08e22c329c4d38914590ac67b68274855f0abc158436586ca3cc29c5c5d126fd4e2651c847114614e1e04d92ff00e614d29c2d2c9263618c29c1c56923114e06346865e858b0b1432f537f894215a429b45bf8d2216fa9bec56115a14dee0e9859aa6f3402c056536788fa4d9c9b851cb83fa077a8e4d1c90ac2472a8e4d1c91305409e3029378891f123c8135377a6ee4dec2b1855b15814dee57a855915994de63018a00a6ef26744c4855712f143be30790eea6eb15ac78753738ad23e6a9b8c47d26694dbe23e936d87ea10c29b5c54f0a2d4da606a8b5e835306a412451158af2445278ccf190b1d4d9e92a8466a6cb497c04d5363a5e24d862ea865ea5e30aa4978535f829614729aed2b10cbd4d6e1ff8532924305340a38920a6b30bdc3575357a03239c24a0c681128127964f285a513cd1676342859ca6ab06146ac53538c0e1f4a9a8c03d007e168a3a0c1d50e821c6a9a7c1d30f9d09660be817b0a2e172412c534d8352077a338c5f70b5619c42cc500da01a06623eac023004a1f529a5c7d920914d26250865e85630ac401353478b920ca29a2c0cf20114d0e3bd93418a3a4cfe2e287f29323052c4c8533d8c221a2c2cf533b9f1243aa99cc6b90f821f1c3f98fd10b8e0cb25c5c14d171536167368d310316361248fc147029a247a99bc01f0046055299ac3f508654cce3489036a66334e40bf8d94a65f02142f98232a65b38dc6e481871ae9)) (q (ReplayFast.packedGroup 6 0x22647c586c10a933d4c2a48b0a9e53006431a8af102a605441998755036a0da41b5917b06da2c4c35a8ae5168e283c530833911323e2c4cc89df0d822b642788561021636ac641857525863d4c6c8827916152d1e4ef8a0f041a2984494814515624bfc5a385f31e0232dc7c0874503a633249ca8b0505ae2b24641819d09e12b9600c89df12520d441a58b11222628ea3aac337066618d4578892902a2054c00c89df0d821d5455892ff010a0da41b58a6115ca0d2c51d8f2905a52b9653089991f02332487f8c8315ca042c16b90db15b232dc8cb81e29f0308dc1c18ae49e5318d45788151046e00644ef89291562021497f833302a60dac1c18ae506a242b45884ae593323294641810b030205fc56c8cd718ee159c05d4755867218d4578889902a2054c7c589990032277c360836d06d20dac5898a61141e2b945858f451ea618243aa8ac895cb18d4578833306da2c4c2a4c6e50a922c423aaca0316091c0e69f817f1b3518d6a1994350c6918fe81f8ab08c6b24a40a286350da62c4231ac01913be17c41a8853f0bd61ffc36786390c6a14641b586f32736283a2f5c7bd101a146c28c85c10c7e40ca1aec5ff1f01063e1f992cc803300641ae8b1080330da44cc892900322bc40a4853f14c2063c51d85eb16160a4c1b68b130cf6156c8208b050bfa40cc4088f990de2146c2dd90b680330064a1b45eb8dca50ca00cc01915fa15ec2f58b130c161d5497683551e5117ae00c8afd0af63e8c564892914c226640c78a3b220e2044378858321122ac22c1c5410bde42da00cc355133200645888703215a2bc200cc70315e20da4530836d1626006455885eb031e28ec44c858302a2054c7c589290a8242dc37294388b071c0c578836d162600640c78583042e45ac19d865b0dca2c2c1498fa3282a4ba41258ae523991c0e1b48a6106da2c4c33d8019156217ac0c78a3b0ab60dac50790f910223e643788703162214ec7edd0b712511c0e36a8929029250a200cc18f147619ac10b89291e622c441a7836d16260da4530829f0cf6006419d836b028a283c372899916160a4c82992e9159206d48838ea1102606543b1904b071d00661b68b1306d2298433d8929031e28ec7988b11069e17a4359866b0b0615dc10b88990cb619741598fdb056a44dc7ab80910bea009c00c83a115e20e6429f83ab0d9e1c0c40384970f422b641dc8ac907e6155c2219353143150e658587ff1f4620348838ac8831f063c1b28b11286f2864a1954358ab626620c7c5c51252182c5898609160a19dc3068ac90c1e283c8ce81451332158c05290f9102a1f6c1b48a6103a6063c824543386da2c4aa18cf21162150be29f8928a85b0d647ca480384220d24953418f8c0a43e440a87db0b360f4440b87290ea2225c44a87fd031e09740fc8197041a47a44ef8803285743ec57e54298a72146c1f8854b15614d2635f9348a84f083c7e4833d068e50967988b10a847158c8194a6d86e229b2a10c21706b2091a3e1c6b90f854d4e23794148a3f125c0a6851e8f8715640a683f326a61df43e1910d0c8e147a7cacf9523394b2e1a388da8657051c19540718ba601c47b492caa83f0d4c1bc541d8ea23e12a0dc60d08c550661b588dc88ef04b40678476a82f03bc0aa4e879d3a351c1298e868fcb08343f25415852618ca9a9c21126a5504e2aa8ad8a6734ce428f4fcd86923f323d8c7b1099950462d289aaa8170db41b983711516283ca058a60a81f4dd4578540d82161de2a05c14d1ef950262b59404a80f183c7a2540587fe14da7cac3391f8e4c740df8f94a807035405947e98aa61fa2590c5ab0b4a2c82160c7630581163630586830b19500630b8462a7ff118c9fec3e307854fee1ff856b0a5d4fe603a8154a7ef114c2ef53f58526092a2c6c62d0d5216343158fd59faa1aaa9f9c5030add4fc68ac84b322d9056e24c815aa2bb0074010815c88931e84224473f8e321cfc8ae53ef80ca029a11fc23f235d4fb608f81190d0e03da9f5c24325854fa609c8f4ea7cf0fd423e842ea7cb026c97f822106754ede00d805502091d961a58764a71f239c1a681b7276e201278ccf19208146a632d938e9e8b1afc7a24019803246a207cc04f01f1157633c855c940f1afc503508b8bda422a381c6690e05493e015924e8ecb17b484581b70ec94f8e2d38b1e9f9b3f3487353a186820d144e15007a276401c9d053ab85464eac89d53e184ee41029eac3e909154cee108933b154d1f0601082228b8f1f043e387f31fa2171c19553c984224cec89d53bb8be24eea9e1c60b25f94e8e101838ea6bf497c14991aca5cb0a8c0bc832ca5771bdc78052b780aa122a86ac2a321a9481e0e993a325c91bd637a825c9ebf1af4346865f09e63d7c09b80f7023144ee1518324959f3c0c7cc8acea27318342334ae38c1a2b8a49cc1291271445625d83a522753a5e0a58e96959f2b3c28f48f38ba210d2331c66305460bf40db917f067e4edc3bd448f91e63c021f7c14713150afe9f08557091d05de15f86e302ee1b5c33a82a320e24ee449583ef15e6052c88a9139275a439c1968f7d13c20d041058a11052628f412582471f5e070c04984852277040c03051399fa220649f08bb51595445615f86e312560fbc579814b15660fc429e8fcf20ee266a1f7c2bf0dc61b5c838867507de) (ReplayFast.packedGroup 6 0x2bc40c8872305aa441c33d8f2d09962b242b085390a8a2b64558819d010a2c140ba81d30302200a192c019151624a44cc81470fce3f44405877b201e1df43a4818f15e2126c2f8820f06920c9455885410b064cbc3678a3b0c76199c57e857b230629841b98a0f04f22c2c9c18f1915b23fe45824325831e2bc42a2870100322a2c49481470c7e0c923d4c10b254d0d7633e835c8edb1afc2ea840526b91d5635f93610a6d1d4e35f84a10ad21a349b1937e8c7f00645458211031e2bc40c887291efa1df47e887511032132c589863f15920294303825d03a62c14862854f0ad2064c0858ad88997063c5788605220e132c79647278cee40ca31fd3fb0c9e503a0e8c67f2755063e0c78b11125218fc1f881d116260064545814b0a7a1db231cc5590a35111e10890eb1f123bda0e8c1d113be063ca1841d183a2063c58880191516083c8898a3b05420cfc31c84470ea62b24393877b1f911d4e00c8a8b031e2c440c886f3133205342ac94290da11c9e00c8a8b0d7209ac56c84970fe61a041924639831e2c441f8863e888f063c58881910de615e43218b050da2431429c936a83a306443798019151618e40e88727156107460c7903f1621063ea17899900322a2c0c7875314760d0c150814d03a21ffc793832683a30064545814d031e1d4c51d83430cd2064437986cf0b7617bc2f1851b15622c2c2ac8754831f277c494818f064a14fc00c8a8b02960744585818f068e083c3d4877d1e6a1d443ed854f218a0dcc5828257141d07460c780191516182c1b88a61054624a4324854f1f36504c4cc418fa85e111c5858b1300322a2c1a381910de607440c78ac90f7e17041f88ab120a609dc1458a0f0fce1df479a87510a9e448c04f905e8f7f17c41a3820f0a3a18e432393bc8edb064437994350a351d563a38ac88ea724a429f80191516052c1a4835f0d8614444cc81591c0a15347838afd0bd2199c36787ff1e4e1efca058b128e4f4c84494441d84220ca220cc41d0b7610622dfd1c7143116d624b933e899715845648f0b15b1111e3728b12832316fc58884cb14322c4c0c8832586e229820c8c01915161d545078211099616fc5888a1916260c9419e85b516161f743b687530efe095c582868b0c2243142a7899928162bc4a07856915922b64052844721d61a04085872704ee0b6c7ec819084af17ec82481d30c46095a3aac4cb0b7e2c4450c8548864b16fc58884cb14322c4c192870186e6283a192c5b50efe00641928a8a8b7f444c494877f00322a2c51d92df133116d600c8a8b054629842da8371162516d600c8a8b054228ec2658a1922262c422d0c53b0d9d15261b98b12899715244ef84cb0efe0064545837312522c4c78989988a93471c265c77f00322a2c50784cb14c23df44cc81471251132e40b877f00322a2c1b88b130c0a132c578854903a23dd22a4c641286a40ca265c01915160dc458986050422205c3bf88090d72132c4ef917f284e28ec31d86450c82444c8198b110a9e17c41a387e70e021b3c0a283ed0a7214ca265c01915160a4c26582a114760c1c1af838f027241d4a0a44cb8526006454583711626205c3bf8f75028a132c58286db0a9e126c9ec853689970a4c82041d180322a2c0a58928814344ec0e98f8904ad0066a19801913be1524572836b141e08341b48a610c0a028458281d303a20a9c19d85d30eaa20543a887cf04ae411c58541d18a922b941b48a6114760a7c1b58a0f01422c140e9916b03ca19ec302801913be08340e8900f05be1d544cc88150ea209740c284cb1bc507461b58a0f0c0a0742265cf31069a2c420e8c8130ea902862a48ae506d20dac8b580a114760a9c19d85d303a21684118d17b03ba080416941d193321524572836914c2028451d82a7113216fc56c810b0ac24bcc1b58a0f0c0a1d5440987af201e19ec36b83ab0996133432384971f820b6c57881d110023bcc7d98575089e0f541ec84b91b5902862a48ae506d6283c302875510221bc440a87511026266400c89df04622bf42f6857706d2298433d86b511320a7c33587f3014216d43488ad9092e2bc477990ad0a723f6c58845b586d6283c00c89df206e167c585861313a62b22050c23115fa19ac00c89df0bda1524572836b141e18143aa8815205606dc2c5908b07ae0da4530829f1026403c3a889990b2619ec8b58897112a073c0ee8b470f9e0b7c16c81e7014216d409391da846308c451d8ae50a920a9c19d82210ba622641b4916b06d6163c78f917b0b420e4c784c101004d08c61b58a0f0c0a1d5440a8f0927c21d2400c89df15ca0dac507820d1e62163c58881b50be20d341184f0995ca50dca124b4786d6283c302801913be08340e7825d0ea220543aa4ae586d62d1c3ff880d15ca50ca5a3c35314760d5c58889290a9200644ef858311ce2ac429f8ef515e12b9650786050eab15241b4899914c2441c7968ac90ac2156c56c8f0915e118d692f8f688a930ccc19c863515e224a444c815102a63e2c00c89df0d820db41b4836b1626298433d8ae50eaa02145588549141e26640a28ac9213a158c0528ea11a9205bc2928d468eab0dac507836914c20db458983370c6a2bc44cc801913be3ca43aa8ac91406281c5824755803218d4578815302a20ccc3aa81b506d20dac8bd836d16261ad45728b470672)))) (q (q (q (ReplayFast.packedGroup 6 0x291c5498247068627ac5fa45e186f63cc474b81430bae15ec2c0861d1626178418e83190396445c50a836b114a091c80d8623182d229652085810af6072c79885e105060a244f2901b17ea18840db8c3707d2229288bcb13063229042c0857b063a072c1bd8f310bc20e042eb824713ca445c1a68c16965f1784597511784f2279250ac57b0afa285c50e85a514293a5e1bd864d0d523a5c87fcf311591416e82d8c4ea097412c5ef50f588723dba863cb130af615f400c93e3164d42fe10385d5086603747ae507fa0fe0f741ed8c58a0ff44ac631507187a20f3c63144278af615fc213505b98ba1654606504b97a616545f650478afa16048d848ab8afa15fc1e18567078121b643688ab03a621822f0c57b0afa178258fcd7b17d927ae58f89eb148d0e2e1c58a9906a223da1c5c347068a250a181c38b06063f6479850358e9608d280ed08b272e45fa7f5c0dd24d6025249ac93511d13dfe2e6862a962315ec2c08b10964b2fec59f841317ed270e5a5841518890c0e181838b138617347f549c386062c941c585d70cb615ec620903523f230044e191fd06763dfc76fd01b1dbe292a80dd01b20393dfe2eb8f7ea0370d341a38a2a93872c9418191f9180231042eb8b5b049a08b44f889c306d2406a81ac3070605409659d8bd504522f427fec1c90596092a7f4c25317a53f6e5c28b6102fe2ea2789cbad176208a459b430386060e14789430386060e2c7ecc37d1e0d3f266118bff04522d4a7dcc1f303ee2fc2181cfb9164a0e2c32d82d306d20e3c149830313e2270c4e7834318810c0e1c5838f1b5a0da47dc922905aa3f241738131097a3f841e4850106060d3419f8a9886072fd46148c3903e61a8c1814fc99f72196c1698b25149628ac1a38c409f730e2c2bd85811e26080c14981c88c730fcc31c4f818c9a1aaa794c64d0d593c6e1af838e9def1f8c89e4b258c9a3bdc3558b24966310a41d44b2b8afa15fc26e83c2964b0e2c2e6862d0af62c945918ef716620e2a592cef7071615f47898b2516562cc678d8936964b3bdc7898b250b4e0e2c32d857b0afa160414b829303922cc41b4837d152e0b4c1a3903b14913c6e6d68137245217347f083e90c553c4e1c58f078b9a18b277bc38b1d2f173481a4b3193de169c4f34b25871619342e6857b0afa2c944588b2d0b4e2cc4315862d20b61aac7fe80e5204936b62be85810fd644f26bdd1ed17a10e2e5878dad071517869868b2487173a5c6bd8b0f0af616041c582b918663bdc79081cd18020aec1b7857b162a3c845808a130bc2278a777c4b50da10e2e783837d07163c84783836113862c3c613827906de27d21c5cf071af62c3c525835f13e23bbc6bd89431d2e48a41c5902f17da2cc48e284b5126d3c1e7988ef7a05e2b22777c36f184e09e450f4e97860e28fc1bd8e96926b236c0db89349d2f15ec1878b0f16260c1c8fc8c011af63a5c7988edf964a06dc4f84e978bae0e041234a418af615f45204dada05e2c4a6bdd02f168d290652085a514852d1e3618ac8962715f458949e58af615f44f24b13962616bc2d28b2a962715ec2be930b16452c4610181c893d706dc4f54b0b97fe16146244b058c9a1abc57ec93700312bc607a922e95cb480c60945e1841a1782524ca491482169c5214ad98ba618b2564d07100312ac61f48fe895174ebc36742af855e3c6a530c15902aa126c00e92ee94773b946ac843d1dbd283e0858d8e93bf12848cd49d38d1a128444b432587fe0c924ccc60d007e00e41fa8fb8925318443459350912b0f8c1f484628fcb17c43f24809a22e2024587854f112a0ffc7778b0c912b265c2b18ac68383070485f48099512445c44a8808912f00ec01f84f2912b2c3c2a7889520fe128416a90f50a061f3c27648958d0e2862404d117161e2b5c2b089969007194498347f38a4a15c23eed0f91e0a3dd23e7c0ed21fd1efe01f925a8ef30fd41d093a48e4707dc8f447019f824bd412e463f8546503231dc0a50ef116fe1508e968aa74d1c79b454987e2431a050c60101410cb62f883510d9d0c9630b846c838b154c24b8d7b159e0cb4408818f8b8640ca00cc0191622063c7bd8af0833b0f841e14191803244645884175893614da00cc32514c206441928a6106e2006454589991252051c1a4841d1fa2202c0e28ab110321df43a8821102ea277c5898a190c0a1d1c564855d014a508c0ce8ad8838b0c94530817513be24a400c8a8b069217bc2a085830d9e28ec33381c515f90c960ba89df00322a2c4948999028e0d2486a8fd110160c94507863f0a72152455885ef0b061b3c51d8667285515264cc8019151624a40a38325141e18fc0c7854515e10c962a481750b7e277a0bac99900322a2c49481470692083c2f887e70efa3f443a4880b10320c945898a1902ea283c145863b14c2441c56490531562150478086cf036a199c2c78afc8c7705d40c8c36f141d05d61928b1300322a2c4948999028e1f9c7e888190c0a05d4530819115b2132e33c8561206506465898605143200645458929028e1f9c7e8881910161df43a8818f15e2126c2f8820f0d2a064429c8f0b15920294a11819d84ba19dc0e7933316090646494801915160d240c78af10d7e1b3c85b866714764b6c57e4175864a2c4c3028019151624a44cc81470fce3f4440c8349031e) (ReplayFast.packedGroup 6 0xcb2389c0390ec1161e25e84bf13de310a2b2cc4b0afa15fc2b29269157a0f1c2208c428acb027c62585cd0baa10e423683e113de47847fd8bdd030624d4196c7130ac9012625a87711896193432c832d09da01248898474809312d432c864d18961dc419684e924d211445b9889709da03b47c58063076e10e409884bd188e1534215847f1696018405f80490e2202a40c190db17b901263da80490d3e3132196cc470a7219344f78c43097e244c4f88adb0a9a10ac19689d50b0e483c61586a313fb1ab400c45878af62b4c2f486670afa2b542eb824d067a1b3c403902b0b0e169c2c5d06b00310cb62bd8ad30bd2199c2be8ad50c9a0d441968c35100e40ac2c58587036e169c51a8019059a1aba4f8c9131e42152c96487b3169527be2be857f03391ece4ea808515491dc6625864d0b9a175432c857d0afe1dc45ee81390f663e940d180d516e611a40c4818b07822eec5cb80ef096a13a48c847b38ee22f7432686590f662eec25a89ef13e213b44c149f1988a312c2e685d500762bc45b98469087e25e23d9cc451896051425a8c4713fa27c43d9900b0e2a28745cb803b01da285c7c5806d00c62dcc062929c943b03ac4c8810e942f04e401d80ed20e6285606a81a293fb175c094812f172e30ac23a920f059a2fdc61a89fd169609340b3822d11a927f606d813e8ee31dc409689f48ee3312c6228771177605f4067819f0e621ed44f889f5896a311a4f8cc4507b213e44f7cc4b097a26444f5c2e7172d1dc606784b5188e04b41ec89ef033e1cc43b887b513e20ae44f58c2b127a483c5fb92170dfa07d462649f188ea2e5c4c884f893df06040c18b9716e600ec57849eb825a27ac0fd8c4c93d70c143528c4c93cf2f741bf8c34939f099c96049b183fe09943f1408781be03645a58b7313620194043493d806a24f48238c08936315ec2c08225045244d45fb49a785c6411a4c8c4bd0afa15fc26084c5188e4ff46214943806a07bc37c493d806a00cc60482e9172d24ee133806d017a02ca49ac0650afa15fc92e927f188a10e422092391885248606080cd16d923a621e912e915f169c00c47e18fc20c760bc817b16b90c0e0768b9085f30c0c532831d06fa0be2436c57d0b0207fc0f0486192762f5a41fc2d103991f865c4818516c91d862c0857f00ea03bc013438b92422644467431d87160c743268f070d562b22375c20f27790e2e17c836110c20c7417c837f17ae15ec7908581039a28fc1be8357107e0e2c34c86eb218e30ca375c31d17e630540f880cd0d86187413f87610fc21baa430c2f906ae28fc17e838b9e420c0c1bc831d0c9a15ec3559031152e2c8c4f790c720390be641f886d07160c0c45782f9063a30a4181864d0cb615ec2be82d7180e3cec1698c410d56292217cc31d18520c0c2be858105720be44308c0703c207941378f3900b62dc460b8c41094a2e544748f4f176d23a62bd8069030a47ec2d289a690c30c74614830312690e2e1c5883f1e6221841b588e1149628ac1a488e891c323841a78341153123864a1834311ed218650f89f5069e23821c5c83f063a196c1698861127a26c41c58349068a3cc44f8438b94260dac4e78f31071526c64d888f706d623824e3cb8f174e16545cc49b1927a4b2c7988942927b0c0c2be831d0cb60b4c79d85cd0bae16042bf8f21127a092c910833b136209d40368f08936f2ebc5c282d7176526c650f89fd0692238249ec28314252186181857d1e7617342eb857b0b02014401c886103920a0c13a493b927a2f4a436c57d1e622cb441f8a17063a0c0c4368c29136226dc8d4893a936f15f44f3857b163a16040e6903b148526c62be831d18520c0c2eb8283048e3cec49dcc07126b0b5c457c7cf172921b62be836b136e2a1a41fc57d0b020c0c12881e5063a175c32d89c7136221b46018935180e0e3c19d883f1276092c06d92b9063a301432d85d7067619343568c0f0d4622bc8e0493b863a30143268e95168208ac0b98c11096a1ab460786a313dd20fe32d85d70676301c601893b107e092a49dce9511b608ac5a04935863a30140fb83030af61604199835306aa0dfc5d781cd17a62fbc09589350b0215ec0e68bef00562f4c0b2816118222d043e784b5097249545c78c0f181248340bc83d5247921b64d889c70af615f42c081d3163a21b4199835306aa0dfc521893b039a279c0db8bf117a22eb4129816116d2495459f486d8afa0c0c128886d063a175c32d8f31071e0cec59691a1127627ac60b825316e127ae2be83512442279a4d8c9c704a20c7418185d70cb615f44d8886d03a60df41c2833b127627ac5eb91c1244527ae2be893b0cb6175c19d830305ae1f3c8e08b95171205b459a49b18afa160418181e5063a175c32d8c0513d60df41c2833b17a64b045b58a15136205fc3e78b8e942b0c747c049eb8d42304a4f2d1c1009a3a4241fc65b0bae0cec41f91c0938f0c0c1288378936f0d2449d431d87020dec79885cd0c5a0c742f0c31915910c7618e8c2706f63104181904718263cc42eb857b0afa47e46008247044e3b7c4f389c706d6074c4db431d86f60c0c82385cd0bae15ec2be85e1063a0e0431690c7164e29bc18c81d323f22fbc12389ea914b19fc30092fa863b0e042f0837b1e6217342eb857b0b0218b48638b2f143a0c7418c836b0396)) (q (ReplayFast.packedGroup 6 0x2f8c59d8be517be00a403280bf02e62f649308bd7015604c45c48bed0d5e130c3528ae0815749845eb812f079e00c42be85811e9e29141688b8917a2130c0f986fd00021c4416a82d701562f4c12881e48a8f193432c84ef1e1604c40d1815916762f940b9833317b112ae9458be8887f012425c84ab17ca4b642a785d50cb212e4297809f0b9a15f42348f6f087e12dc32c854f0c9a15f47b784e90a8d12ae2a785d50cb214e42978565009212ac25b857d0b163dbc2b3844125b22f7a2c5c3e50af615fc1d4854f096e00c404f864d0b9a175432c857d08da11fc01f8ef9097a13b4098806103ce068c5f18b3b005202fc0b98bd924c22f5c09786ff07ba2fb22b3c54f0baa196429c852f24d2151e55e8ac10aaa25e2255c54f0baa196429c852f0092027c2e6857d08d210cc7b7843f153a14f4560443f887e110462743eb87c62caa1c4c6a906031a7c00c414f8c9a196401d803f09dd021e01c84aa8093151c0a78bdd0272012404383eb0a4a2eec1c485cd0baa068c7d282e701c603544558b97188a119c5b983011885151e0a78bdd0272012404383eb0a4a2eec1c4856703463e9406d80e301aa22ac50b8c4516e6310c5cb8301887a061445f414f8092053c34c8547188e04b42c58b97026203b423a82b90e4212f4272811918860b5418483cf185613f417887b918121dd40f683008e4327ac2c5c97b071223122a3c4b507d70fac5ee80870cb2175429a871316e603bc1c48049118a05fc5cb925109750fae04386590baa14d43898b7318920e2402485cd027212ec0d191d925b2036c5138c4308ce31144e1843d11f10e2604385d50cb20e241f58c490a6a1dc40b8816f186a2d2c4f2835f23f90fae0a78087009219342928bbb07d612d42a38bdd02c630d493186ac8a8f12d4326910123550fae02480870a4a2eec1c4801b24362d2c0b0877087130fac5ee81392532012404385470a4a2eec1f58bdd029e2d2c0b38c35096a0e247944547988a021c02485cd0baa19646248535085e12ec0778713245647645b984671386310c21e8a9c87d7021c2ea865907d6312429a842f02de03bc9158b4a87d727d40a784f520d506467eb91fe829f00643908c43010e053c01c87611f8612d404387211886053c01c87611f862eec2c58bdd03220be402483eb08aa44fc5a581610a8e279a1f5cc470e42310c0a780390b9a287c62683eb0c5e1a9406b93b518551c8604380490b9a22ac1f08c4d0c5628720a7c58b17ba2dcc060819105f2021c28880490b9a175432c83ab127a10e42b3846705ce2e5c0bf8125029e2eec3f984bb0e1f04f4938414f81d601a492c8f1d0e1e05dc390814e927b064402485750756162c5ee80870c9a175432c893d172e13bc0bf88c5109212d4624853502de47045a5493d897a162c5ee80c1010e012432c84d9188e12ec09683cf09f214943da8bbb0e6205ec0cf458b8b9a04e400c81a301c2038c626862f1439064604380490ad2162c5ee813903460e0c1bf9163186a24dc0c8458b8092021c2b482e7172e25ec2b5893d0b16260a4bdc17902fe2eec3898b72927b15f44ca458b8afa15fc1e38c430b1615ec1d7897b0b4e31322c5c9ab130e0ebc4bf408793fa40fc4c88087096a162a043c9fd009224f496c8bdd1322021c2ea8c49065a10d400c91d90a06310c523853f02ca22748e08bba948f24f4024857d124a20c448991c1075e2eec484845505ce1f844624a4382e22906366892a93fb021c521864d13223cc436884b506f627f249ec9910c9a290400c86ad127a0cb4852854c927b19345208991188a311c00c86ad07062f74907921717ee24f420480cf025a0f642be85810ff213fc31387b718363ed43f581e9181129067778a40948715342c38c489483021c2ea84b5189210bc2c34991810e313434f91f7188e3bbc25a89911891287e6268a1d8af615f48f949f181da3e2a4f3c6e3125526462bd857d0a7e2c1c2d38afe91fb15ec2be88fc91c705bc47d4587a26624ac29e8ab2810f161c5798087189212d44c888e305f1264648b8087189201241b69079131229f40a38bba91c7193437186a90031161e4718f311e420d842c3491988564b22471cf21010e31244eb88e3169602142a58aa891c73c840438c490b9a152c964931b270a311460d862715dd021e043888b122e14e42ea8af30a822aa421a91c1177605940b589e68b0f234c2bd89190b02238c0e681b717ed021e29c86d08093175432c8c4b0092312429780871776144c2c38b4b02d2245a2c3cc4b009231240438bbb0a26175432c852f0c9a15f42c0857f0b0e00e403680d3004e10bc0768b9713222b4427983e123dd24d659584ba8b0f021c5dd8c4b16e606240248c490a26175432c852f1311021e2ea8659009214bc0438b4b0acb41548e040878e26020404385d5009210d45b98c49189617346228469138610fc54e40878e262dcc05f80491892312c2b280e301ca2f7460d818302de24d4387900b200a1cb40438199025630aa2b2c56507d217540248081086a1c4c5b980bf00ca312462585cd091610e42368b2b172e062c054900b0e5a161c3b8d2d917b9161e0b7812503311596024832d8cb212ea024cc4b0ee212d462385870c9a196432d80490a221d5495f8b4b0e262dcc2b2805f00ae016c0d18bdd0a8a060c24589350872) (ReplayFast.packedGroup 6 0x2ac455864d0d5e27f4024856520fe15ec2c08475020a285c50e8191143e07341228a23978e05c45db4a1d943a484250bc01b0aca17342eb857b0b0218bc50b8f691ee646b41d29234943f02ac45580490aca41fc2bd8581032205940b181cd048a30f250ec9310e41285e00d80170b9a18bc8d680dd051e0182390c0ab009215f45d38721201212f477c49fd8092159483f86590af616042bf805d00b6013c02a81230752445407f840908ea3d1c8fe81cb004e01b40c889eb179e27d63c38b8293d71934357907f015624c430e89bb0f0e2ddc5bc8b6f0d4a1fe24ddcbc3177e08dc3fc4191815606548ea89bb138605945e18bad03222e124e1cc5f17fe06445cf49bb846e05948fa49ab87b211cc7f784f893230f3c80b47e38fe62d6c5a88b3f025a1f8a171c0ab018215f402483e523c23be449e893923ce15943f982e316b62d4459a8b4d167e130c3f1c1f50dfd0b8e02485650fe602ac060857b0afe0f941d484090afa16040328e710e121c1437e900b03ce40e43f1803d03c2094403080a701ca05fc7dc82e3172503d65998b51166a2d3438984c3166e05e407a49878afa01241f291e11df224f48f3857b0afe0ea420485650156160490787f3122200e406c8713004e3d7403181e7040e1ccc4bdc0cd018e2d0a399c9390e6524f68388c5107ba315a49cc12d024a2e72399cfb50df21ccc802819901122cd40bc8b3692231fcc8f38b8316f22da45998b5d16ea0f7409681f5018e243e26186fe921718945b6843d183923e601b8035181522ae096812b185d1fce0158029167d1e1e01880ab009215f40bd8783033209443968733201644b421c8f6f0fc63ed40158bfb0f0e2fe23f1c1e70fc640e23c1c17b201a48da3b0c0cf24311c865e78c5d174e4d14386cc632462315a11bcbc3179e1a945d940f581d624e2055c0ab009203d411b43898d42006211bc4b7071103d6024823701e91c2e00c8383126d151e31091ce8a8741ac634830118bd13961c186aa873b11447b74237873a12cc3b0413f8dca298a07ac0f501aa41ac09f8afc81f3287400c40f5970641ac1808b788157012405580f501f201242ea857b0afe08dc09c84b90a8e15f421c8f6f075613947bf893089cb1934828443f83d608ac129918a8757317421e8c56873b15ec2bf83e7087e0ea211bc7f3009103e62be84391ede15ec2bf8bdf087a08da07ac0ab009203e41ce8bdf01ea15ec2bf83df075210242be8f6f007e027c2e685d517c211a48ec8be307b20eac8e084e517510eae2ea84b9086503d62bd857f17be0f7c1d484090afa3dbc01f84270aca113c5f28b3b17d239c48a1818903161c2c5d48b890f0603d453083330a862f621cec0490fe6012404f85cd0baa15ec2be839d08ce1c3462b439d8baa15ec2bf83df075212e48d1872081f302ac04f80490b9a17542bd857d075603e41ce87f308ce3174386c90d0e1a242a3f9c4270ec10e762bd857f046f2f841f2856507522cec204802900ca02fc044870917da08dc25b8be2846f0f44018839d17ae483c5e881f520f62e2407682368f470d1c36740f9815603e23baca2314660d1c4dd470d8b4a18ac487458b91f2027429d8f21122112ae3668bd881f317541d585cd013e11bc23389088157027c02485cd0baa196405580f9175212ac2b28be1018a12e45f2853502d62f6425b8be307b2162c20484e508ce2f7c21e84730f46402c3c3814702921f8453a835308e91396062809f0b9a17542be8f6f1df210e4234847309ca1e8c3f0870c8b1715945f0809f0b9a17542bd857f075201641ef809d08ce2f7c790858a89572ea459d816909722f9207cc0ab0092159c25c809f0afa03e47b7877500a60f941f3907301da196432684ef0baa10cc29a8f7f0da241443f984ab02d2161c59a8b4d16a2130c56844ab8cb219342778c530956317a3f9c6590baa14d45de8bbf178e162e21e858a8eeb17542bd857f075210cc3b0c0e30e43068c32c857b0afe017402d804f00aa050439083a881f3027c2e685d50af615fc07c846707ca038c1d4877502821d823bac5d50b9a027c07c907508cd03e62ea864d0af615f42bf803f07be3be483983a9086611fc22781a3028203e23b8cac10a7e2b2a3b0c65900b6013c390d115074a04e493781048b17162c551853f1535162e29e85411585159e09c92988acb15ec2bf83e5166112fe5d28565097e13045cc456598a213145ce44fd807603d48df443f8baa12cc0a084fc87132fb45f1864d071102ae04f80490c9a17342ea857b0afe12dc07784b9087e02ac2b28be317ca2f842b38f8b23824c2459d83a902e610541ef8bd917da119c5ef9261087a2f5c35786a51541159e5f08be3013e17342ea803b007e053c5c4846720422f7a2b2c4b90baa15ec2bf81391f4a151e1d484fda53210ca255cc69173e1a7c2618ae0815712e425b857b0afa15fc1f283a9085202ac7b780310c9a196496c84fd17c62cec5f28bdf097a13bc01480bf02e60f3c23a8bd905a249845e88bd703e604bc02587bb095513f62bd858125b22f8c59d8be517be02fc0b983cf17b249845eb812f0a8e016c0988103039613f22a3d2d924c22f5c09783cf1e9e291416884fd97122f4426191510f6e12ae27e86a517d902ae2bd857f07ca0ea421484b9096e10e423f847d0956113c2a3928b0c9a))) (q (q (ReplayFast.packedGroup 6 0xf941d48409009615f427e84ff0b4a022477c806323c2045c7c545ad8cb215ec2c081e72072482490781cb1b5a00ec07291148b4b00a40448e7100162e0c5b5924b16e9162e32c857b0b02162a2b2c2d501560664096857b0afe012407f83e50752102432c804b0b0200e406c84fd09fe031c2b2858b83ce40e488a81ca89fb19342c542e985aa02ac0cc812d0af615fc02480ff07ca0ea4204804b0c9a15f4066831d05d200e406c839d127a13f447c856509fe162e18886ae8acb1c4c01486fd0dde1c2404480630016019c8b48bae89fb15f402480ff05d20e7449e83e50e260c7405580cd033204b42bd857f0752102402584fd09fe150c01b8833106e20f42d38c568a8700a42bd808d0dfa089411487091eb64a245d642e9809203fc1f2831d015603340cc812d0af615fc1d4840900960ba41d584fd09fe04741d244ff91fe2d6a27ec64d134e1aba1d5c57b0afe0f941d4857d006e00c4419883716ea2e0c2d28f6f08fa20ea08ec3dd023a2e0a1d2c0290af61bf40468709044a08a47388f5b16d10c760fc81f103ee30049078c32823b15ec2bf804907ca0ea420480ab0afa24f41ee8f6f089e10e408e8c6a85d302ac0668277033204b42bd857f009203fc1f283a90812012c904920d034200a41748c1316d60f749ab42e98156012c07f857b0afe01241f283a903320684014920d04ee4824066812d08120ba45c183dd202d0ba6014857d1ce2094c38487050dfa402c49e90f5228106862eb85cd04ee09d45998b4104a623720ccc04901fe0f942bd857f075210240258b510156031c18e9005033200a463181a1127a44a460782e912850c760448e7100ce2de43898bc285d32d442eb857d240222ac166920f049a30e45fe822d11ad068607f804b16a2066449e8c6318a200dc05580c7005215ec2bf804907ca0ea42048659007a0ba45bc80d90e2626c45e18c2100ce07e404487330e1211d40d0911485d3031c014857d0b0239c43848705201606840ef81e104a24fbc0bf82f1173906860f38201115645520ccc57b0afe01241f283a9081202ac2be8f6f073a113c21c8b7918c204760c1914281ff012c05585d5086603fc08e8c5f16a2064620a88e2823b02ac07f80cf009215ec2bf804b0baa10cc1d483df07920174096811d09f21edc3da8731032206640d0816f02ca05c45a68b37169200dc7a782d10fc506865a98c53005205840b68037178e30f47da926103f630c20ccc0cf0341064605580cf009215ec2bf85d508660ea402991c50341047605580ff009215ec2bf804b0baa10cc1d483df0792017c02e84bd023a0b9c386411d8baa10cc326811d03f607d40c881990d5e30c40b7841511fa240a0ccc57d0b02483c81c8bf903c2130c1748b8c83232cfc9078b44823b175421984bd023a15ec2c0819900521fcc90781cb168a0ae43528fb2823b00dc8f38c53169a064423a80ed023a05bc539883c833304b40678fb50f6e4a920c8cc53169a05bc20a88fc81ff01242bd857f0096175421983a907be0f240558c59169e3174627812d0052031c01b819101fe1bfa0c8c1fb03ea30b49078bfa81ff12f426182e71735012e05580490aca012c06780cd0ec2316c60f806d1ed230dc0b8856518ba00e40368f8b01a6159432680ff074a285c85f86af1261012e0248565015617342ea81910e2613f48e0803f029e484c23384090332012c5c1870d075621ea025c03f09fa24e483f831d09fe012c3d587bb08f2316462792911735012e017857b0a86169c2d6881f0095150e017857b0afa228441085b1009513fe2bd857d0b5e16ac450431d807e13f449c907f063a1eac3dd84ff18b22de4628843d08e50c762ea85cd007e119c01e802f09fa24e483f857d063a18bc904804b103a208c410890b20b50c7627e89390af616047b993eb2072270c025817100562fd20ccc14f007e00f42bd857d107220d4415912920b61c342d385a50ff106464fe80490aca41fc0558191241e162c9008475020a285c2a18a1d0d32066411bc787179d0666024856520fe02ac11b81990f6a13fc5ce8bfd006600ac0fa86fc83331cc40cc8179063a2e6c06984090f4d150e055920120fe065402491d50a861e1e2be8bc3175a2e1401581f500661bfc25e84c31df22ef22c5c19101560b342c58783944605940b18c3c8b17064490786590baa14d4024856520fe02ac2e687830c5e081c06e89eb0f0e04b449c8c5918be00ec3908f5d222a01b41ef8b7908ce314421e858b120d1e1e2e680490aca18bc06e8207241e02ac3c389f1207226ec01c80d3074a3d724ddcb6913762daa4f8c2070afa16044d881e105aa0ba49238b5c93d72f3c5e18bad025a00ac0fa89bb175e26c45b08031202d26ee01589ba8f07064490780490aca41fc055857d0b021e0c5e78bc3175a24c4096802b03ea29cc18d81e1175e26ee01a90168f0706449078237063224c2390c03b13e108de024856520fe02ac2c0857f18c61c84096803b01da1e1c013806d17050646024856520fe02ac326857b0afa16042bf86af1156064411b89bb143a24c401d80ed179e009c0368b830f061e1c1288f73184e472c57249bb815622ac024856520fe173432d857b0b0218743178f7305a63da4121806d263610244dd89eb13e908de05582370a8705942a142378c9a1abc11b80188323) (ReplayFast.packedGroup 6 0x15f43f540138092018c5ef839117da0104022802d17a6412c0d380130dda1e6c39e83b30146075a043c00f00c601241cd857b0afa160407791bf008600f401f8b6501862f547b98b1f20962282041c00f017a020c7488f2101de018c2be91bf007a00fc82588a88107003c0318049073615ec2c08083010e010c5b280c317aa3dcc58f80f51e424b2421586d081eb2ea43f0857b134903162278116810f003c041801b0cb6486c0318be5017a02547908ba90c9a15ec0808087018a09149078f6d17b20bd4430816b11dd0316031804907362c7a043c57b15fd020e031800f017a011e5f080c501a22d9407a8bd4808716042bf8086801f04c400780c900c602ac5ea400f8336020c0d089ef00c601241cd857b0afa071400782d510da0e345c48be317da412c5ef84c315be483c6bd400f838a04c405f8063001e26c41c68b64801f07140cd8083034227bc0318043008e011402481d9071a2f8c5e9904b17be0e4426183b525261e64007924883b30714031838d171107160cd8083034227bc03180bd1b5a21b40e2928b0c9a1abc5eb857d17c62fb482586a514d507166d6886d070a21820d0c64d0cb20684277419b838a04c2041c1310192032c031819b17c2307c1c6864d0262032c0cd80c9183e02fc5bb89b1181a2e6c2bd8c2d1b5a0b5c62e80830d561a844578a68810704c406580c9183e02fc5bb89b1181a2e6c024839b0baa10c42be8c2d1b5a0b5c528808311d9066e05e92b907d204c406480bf00c602f45b28bd50072066c4d88bd320963f9c5f68b890c9a15f45eb8dad0d560b5c3508a6a838b0324065806317c20e1460f41bb80920e6c19641a187c24782098c063167602ae09c80bd0345018e02380bd0092031c06080630156485459989b116b62d040cd8b4d072216540988b350e262cdc075817903420ed423591ea8343066c5a680490736175426284c316ae2d4422a83e9096a48ea098c0c701560304599803915e202ac063806301822ccc4d88b41242a2d6c0cd8b4d0b2a00e4024864d0cb215ec2be8b370262099c17392d709d22d5c558817d0406267c2c28b3e815702ac031893b0ec102ae2c080630afa1fac06080ab03762de40d08b750092018c5c185810af63dcc5b485850c9a15f45b58595038a1aa458c41c58d3e2e0a0ddc0c1015606845ba804900c62e0c2c0857b1ee62da42c280bd0afa0fa40dd8b5d038a2dac2ca88a11fce36b45b782d714cd06ee1f48049018202ac0d08b750722018c5c185810af63dcc5b48585008e02f401d81371fce01845b781ff16d616540dd878d073d06ee0d38047008a1d0c39c87cd03b206ec17e85b2838b00f44368fe71b5906860248063018202ac5c185810af63dcc5b48585017a00fc4f783e1022e113c0d080bd0182018c0558049170616042bd8f7316d216144f783e1022e113c0e2842b097a010c023804516562de427c813101da04143dc92c905721ce411281bc838b00fc024839b0cb224d40d0cb7f0c9a19642bd8b5d09da06047f38dad16de21b45b582d712c9066e2288116833319ec15181c4822f15f42bf9238815701b403180bd015504361c883b081ff1d040864063819a033c490897b183e01b4031921b1845018e066897b124200e408e80cf183e018c08b806d1f1603a48ee80ff184904760b291c11761045e0c0913f08aa309207fc19b0e5a1c548f584bd098a27bc60e4063807201b41818f8a8097079c0fc81fb03ea018c60a4049809212dc02540f580da02ae13380b280cf15ec2c092091ee640e2031c5d70af616045f88ffd23f1012e02484b900c602ac0258029018e05bc0b0816d18be2f1c61e812d0e2649845bd8c31006231a41ee86a503f63fca025c063009602ac5a9816502e22cdc5a4926100cd0236351801880cf2d145a8864d16b61abc352801880c7045c2bd857f009203fc1f283a9009615f42c0806700ae039406c811d03c2018c0d04067822e02ac0cc812d0af615fc02480ff07ca0ea4204804b0c9a15f42c0823712f6019c0f0904703ce1abc27f83ab011a478477c893d23ce150c38983a4811b045c033857d0b02078402d84a480cf08dc0cc804901fe0f9402580ab0c9a15f40318b5b1686068427f83dd0072027c1ce86af01ea3d7418d847480c74824055804b12f6045c0cc812d0af615fc02480ff07ca0ea4204857d0b0200a43e791e11df224f447c86f9011a401411280891ce2018c03382e31f16040407781cd1e250b8e2bd858100a200e40e48910846f045c0cc804b0af615f443682e3007600fc0a78839106a20ac4e3870d098616a411b8b4c85c7045c436804901fe0f942bd857f0752012c326858b046e13fc9da86ae846f045c43680ab033204b42bd857f009203fc1f283a90812012c2be8029018e1f3c8f08ef9127a23e437c808d200a08940448e711622019c4888713046d045e02480ff07ca15ec2bf83a9009602ac2be858105d20b8c08e84fd09fe031c08b87eb075723fc613411d8af615f4072848723a2309a08bc04901fe0f942bd857f075216b417180ab033204b4025857d09fa13fc0148565073a0eac08b811d20311596055804b01fe15ec2bf804907ca0ea40cc82e309fa13fc01485ad025a24f447c85650dfa1c2408b42e381fe00ec00b804f2452261c90782e2822f0b540558199025a15ec2bf804901fe)) (q (ReplayFast.packedGroup 6 0x242e00d82b6920f0a7c5264903896a461247ecf2111a9063e0a583412602063a0d5c1ab03990576861815c91f319ec85748ef91de4df44c448ef8ab64e42476c8fb08e224223fac2a3041e1fd2471c22d11af16144ed415b8d0e056a264ca89099229c2457c8af0c4e188c70d48af9bda18846fa48ab8452334a450c6231d590c0e1a28302913300b4015802919610b6633d82d891173cc41bd8eef0d6121f680a901290f73cc43068fe490db008c01282b690c335c40bf8d1c8607083c2f983028b6f16141eb85b690870dec358484186f6418a41ec26d20da177a41dc349139120e60e9860104220a8c84187f4906f02ec05c801d00ae077241ac4030ed920ce32f84bb07360122415c60126f508060ee82010d55166e95384c50b35208e02e90d69043081c102824e8e7f029c16982a903b9135692f84d48e2304a41e792908b6b14e42c38aa9081216d42a087d288f3189c068847881ff0cec8b5865b056a2b8a053c2a505a501160fc8044801707ac39f8711014e002400580fe903f080c169481d8d0a1aaa401c3e108a24ab20c7c14b031d0c9e3429050831f205c3bf83270c8e063a393d0530a9919062fe8726831f02ac1948641031d123e0fe934c8133497c04c4419810a1e743a4848f08311fe677c8466838f041401081c68fe712741cc47eb8d061ab23f4c0df09191f9603781548bff15840858f9f0bfd1f8e06e829a8faf0ebc2af8d4c8f3f3cbc83145ff8ac23cb22a8c56b1e65110e33e83af0bfe15441f984970f3e110a3e9c58715e51f46094890e8f3718143cd41d98fa2076475584131d49076620b81d88fa333146608411197d1f362098c868f9317f439547c58ca21ab21aec1d306b91eee1158fbe8f730e1496c86328ccf199c7c747b58d7a4e021aec35d1f1a15723d5c3e91fa51e9e24c8f6488ef0f6423b45fb8c02481a2f3c5fb0bcd16c60a085b089fb031c27e42e3841e0b8a0ebc6b303ad102e150840a8f471acc3f2465d8cba200a3cdc6790fd11d96334938e8cd719ac3b240898c1a02223ccc5db21691bb603d86ec8a8f11bc2a3478d8be21e8a3bcc5551f61185606c9296821b0f2c0864543854e150a058c401016107a60f486148947128c3bc43258ad60c923a0c4990e811e1e2b489d28ec304ec09e86b08e970a4c1aa92e88d6f1adc54845e78bce461a384c1f1249d11ae9598f4c847f0d14811408987ea4d9a001c129000500360169264800f0b4411f40058826001c3848089000a0034235451b84824b0a034c039007e01a4232851b0ae20ffc233860d0e96224a20ec14708391d2e034889f0a3600fc01c84650ae23dec39ec6e511391cc67b080408e0b38746aa81851b791b6e0bd8d008a371cc40348f0b113e00e401f84650a9e222c43b876111261834233851b0a761c1228dc74b11220fc4424878710b61b6c4088f990e7a146a3c3c5dd0516419a3b0c6e50e091d2e34893508e6301a444f899909321d04398473d829220c2034c069113d1ce62098e528df300fc01d84a10e7901a6034887f0df215d425087410e7200623a0c03f0076140c39ec68709dd1ce637187048e63006437388928df321242b1804f009a1be439881a30df91cc62b180390e6235448468877082a484c63d4733807e00ec25092b48e6300fc01d817f0e0f36d421e8db88dfb00fc01c8e611a5e10f472d40698ae6227c0348849113e21fc37e87058da2227237ec03f007a00e401d86e30dca226444990451f5e4184448885b110a02947c946f9807e00e451d46ed843e4aaa375c46108b6177a357c4d921c51a9677f8461252916ce15285b28b9741b405c80b5092201dc30785de8b6b161c94189168b671a548ca45b19f4a143a2d6c179021d16a601480cb0df516961e9802d019e04ac37c458b80de14940ab457789321a1c81645658d820a9c8cb4557962a150449642c1867e0a840db866b058220122a1c35905a513fe06180c918f1024610c8091049113f60b08707243902c610e80b100fd13262388a7689573f9c35544a5841e4f4c89d446b805a104c1e9878e881f31f40bf8c6e881719a4205440d86862a9c050877d0c464f32205c34327810ece2ee8430875715542da43a5892e477a1cfc6e900310e7699f84c90ef50e3624b851c865b0dc419040a18422028218dc66b21d90c0e35b930285d3182c31642e3868a06dc95d917e846f0a8c98241d9882a3a8a0ebc34d0bde15dc0db81d91dfa08dc47388070e92075c3e942378816105c81a85ca83b30d342f787d10fae1f243e2874b100a08d420788e683af103411a41c58c1216720cdc3190d5504c635186a11dd9045e01990948147028c21a40f5831206146c140b79a5e061c67740aba37a1462051c3f50921021e2f886ea81071a54152934880d301a42ad856310f901a642085571085011e06c83e108a202dc1e040458c4a0f6c84b404380ae016c8f18094808312b432f40138472432a007c063001e02ac5c4400f8156003c03180bd008e018c0438ba901d6020c00780bd0026006c04a804300c601241cd8b1f0081010e00d921b17ca0914255404180c6003c32c85d50036486c29a8be50af6010429f8aea808315ec491401380c62ea400780bd00920e6c2bd858100862d943f080c300d22f547b98bd1163e0104009803f13de0f840d08fe71b5a21844b240418b02) (q (ReplayFast.packedGroup 6 0x2c8e72f8b2d02d22c6254ccb230c462a6253ac61d14ea230c2a386bd0dba2ec22c3c7d30b0d30963118dba983b014c027850e91870fa4411850e91832b7c59748bf91961ba44664471917e11c446188c10886231a609c39f125529d625a8c13027a1a0c35e8a75070f0e1c7c04c138c3a304c244844b0da21a0c30e84891bf21af409e8a750b6a308c3118c68982f0b343554c138d061af460b8df91825305e09e86830d7a15bc7e18a74982b305c60a4c13827a29d42ea86d10b6a308c3138c5a96e741645b9817b02f233e25dfc0dd242612aa56fc9bb183a2efc6098ade9843090c98d4c178c4e305a60fc3e9092517962f288ae983b189c4dd4c1b9a6e188c6a94c178c423ac260aceab0c463b9a609c17b02f2189c67e4bbf8c4e22f24ddc9bb177e05ec0bc8cf2977f34840c28d74917b35f469481851ba117960bc8dba86230c44355440b917a179445a88bb119a102c45b46db977e041c36d90568a8f473c2a38623183d2c467318b10981f126ca024c0d9c4205e46e04c0b820a426400d809517ed2e0e4f5846717060102604c6170d7a2d7c1fe4c07980e2fbe604817117dd302665081731c69301e74e8e2f02de32f2602c49b27f52f0e6628e9d02ce37c2551caa317863412601c4a71f212f4e6db8ebd1d16353c5dbc12717a525de4bb8bb719aa05847024bad82d605cc645497782c605c45d6497192ee14fc4b84c01a0d214da5fec17102de33425fdcaf9171d11c645f847111792fe62ea842e97ef175421a4bf387f63eec3f94bf19cbe3b240b68ce097df05b466245878b0e245a5f0c7d31c2e3b240b38ce097bb14942a647d38fa6150429f8aa897af25cc238897897a70b5c00548958c2e225458f4ad380662b4a5e1c1811ab52efe0838d6e96db19fc0e9859a96d32db40c081791be5028e0518436839b07345b48e6f03ea3a4a08dc13702352eee02f916697074a8c5c14bb782de05946494bb180820b1c5c14bad82da32625d4ccab02ce37525d2c8e512560d0c4784b9da44a2e6e5f28bd902d62ea24f5d1d913d52e662eb824c94eb29d484c4b978bae091a5cac2390bbd2e4e2eb824a8f9704f47b387cb00812e4600a8154971f2e3c5c88cd902e233aa5c8c16d02de3b425c7ccaf1c9a05cc735411b8d7a046c871868f01ed2e362178096925f187449749338d7a03f49ce492f925e24ca5c5c3e307892e2611d85de970704f484c4b7f816e16ac6578e6b1a6239b493a8dd896bb3e742334b279bda2c9c69b4b29928e0d0c4a647f38fe6009a590cea91d652c6e5908b2916352c76947914b16b9268e58e89a2968704940958da295a700dc5694b1f878650020e6cb6903992c760668b1c93472c7406880c9194d0bb60d782ed056d028e1f480a287fb11941f183fc933f2c7c81289da8b5f01241278b43182e309c4718bf08b5716bc4d185ab133d2de61f1906e96ef25cc5bb89888b5f16bca084b778a76266a5bac1f703d6389a3eac57f0fa92d060198b4096e7344c0bf8d6696e3060c67643fd8c2e11a423283fd07852d1601680cf16892db66b0817d1b2d2dae6d0817d1ac52da60fc81f103ee2d3473b41cd969a2d2a0d5c1ab039a2d762c0865e969b46dc5334b4b83e607ec73a4b4587a6405a5a0c035006233c259bc0311a012cd67188ded02f2364a599c39f14212cc61358a96965f0e7c4cd4af995f20062596cca70c4232ba595c6211b312c9e0c28d929647331c3108cc0963b2c7406380cf19812c7665080cb1c612bc65788d21017e328258ccdd90c423742589c17f030234ea57cc5ab15f12c4671886211c712bfe6908d75031638da578c0c7018231d2491c92320652b964eb8949138a278c4e489d107e241da051c0a309252b8616b924c8133026492f804d25610f7e01f83df00c12b7e68b8ad582fe35aa569c03119f5235e11488d69563030c0648c708fa300cc3e84aa3830605fc6e24aa182fe322254dc0df09252a663138ce4952f1874564478f805a1e3a549c6bd0d7e15c2548c5d5086129d6163804094df32a40b38dd294d732b46eb81671c9529a6164865e94cf299c53481f903d63a0a534ca671cfa07bc7494a6783da07ec0fb8e8094af3e742b94a5184ca07fc0ee4a498cf217fa32ec2b50cb9291e34884ee948b0fc45c54a3b9a4a37340c28d788017094c00540f5816e03d40bc817d1a0509b613690ce816f28ec07a80b69477341c6ae818b1bad28ce5628a77140207445294a27a5064fca002c3d3000911260e9855f075e1122511c6510335287e1fd8430943b15f43499180833305340cc4519892e155428c4a178af6177a380c88b0031112605286071f821c043b585c9089127f601c8ab093eb099c77f49f18b9e176423349eb8baa173423347a78f4e0b9a4e9ca5f138f0bf400c40f582f603d24e1c05b276526ee6868dc902fe35824d8c65f121f243c2ef44cba5be3c14265490b803a242a4d2c9c5021627524c3c95d12ce252480e8992820f041c82b817902fe346a4bdc94b12d20b8c4af496f932a2b142ac8aec92cb23ac462810b1225250e0a5896892770e2c4b7493980ba041249ac0210209248e33d86770cf2295a483c2a1120d248648888c5277e259a488c91111e2052453e4911828e053448b48ef91de267456e855515e91da6151867b0ed2439a309c3f50c26119a487c1b10446) (ReplayFast.packedGroup 6 0x6040c18d00966b05f40c18d1a920324049f64b2d94221b945094b2b81c61242590c88b14c12c6e2ea85cd08d107365a681cc962736d46e285951b1d2bfe32b865b17611cf639e889e91433de44508ee895471b944ce4a61925a1b94495498f8ae215d41ff9282882b10547728ce908263b6a4c0cf2124a925fe2bf857d0baa17349ff48f3929a230c47991728c4b189470b4415882a33742088ce2882b105420b8ed49187230c4bf816502de326a4bfcdd702d232b24a9c95312fe375c0b88e2092ff058c0b58e6892a7392c70381651d9d25365e58be891e72fac63381651799230e6748e2102c239a245fc8bf02c605c45e448bf987e05945dc47f9a2f6079415482d28fd32fc45fe8c2c8c4b37c43128e228c270cdc1bc44438c26110a39ccf9725051cde39c8caa8a6747145f6448d9dea1222238c3451299110e1fa91590ff210da207c4170e6d0ff61fe8c0d02fa06046b743fd9baa36040c38e688237322c63f81871959028e06c90aa8017002c08d837301463ccc86292270e1e0ff2051c4b50016046c79980a30236002c799861d1185102e0b7840e82370b9c20584b5096e002c8628533023627d478f86d11545102e1c2811a84f703bc87e411b888614cc005840b04f644fc173898f0235110e00584b50a6609ec8b1813d0c3a025c8a4809d003649cc082836513020fa43f4440ba53609ee25a84b70a66002c8628b8b09ea0b9c1b9840b081240fc8469089086e11bc96a908706da2ac40ac8b7f117e263c4bf88f3088616ac590837b04f630a45a18e13001a3832205c4b50da2002c25a84b70a66187423892d5091a0b9c8628f1f12a649cc5bf88bf131e102c2d58c291c4511c6005837305ce14cc23891630172263c597447180160dcc88884b509ea0b9c862847112a703bc1b6895197222982238ca99182a49cc457816908e123ce5c78623180d12361f4848c8bcb0d1c05045338a661a0c7ff45338016423c35e86830b9a14cc5d8929b165514ce25a800b0bca14ca463c319071d179684785cd0d06174409e89508a67002c84785d10a66231c36882e70c3a12dc47984890bc925467a784ad1e4a2cd24a7c1750a99230e787864d218a230c1b98afe8887110c4a7492f951a0d0451e48bf925e188445f444392a6255c221895095ff458c6044aa3873e2cbc58d8620931f2bc4311862195463612238c471115e18844c78c1a8e6f3a9c3138ed6891b036424641bd8e6e06f2578cb1315fd2ac65588af096272c4c71e8d968c4318843138f791b32062c69e47cb96d24cb2005c6bd0c3a002c09e80ef096a1f2c5968105096e12b45b084b701de12d460e870f23824c642354b6180de1a0c2858b6122be15ac0ab4b6197f23fb43f24b2d8f9612d405186bd00161a0c3e584b5096e12b45fb865f066e2cb42b58158965b12d43e584b7086e187428591bb0d061af45fb8bb125b22cae09e8b2d071d1f2e0058b2b0f96458c8a447cb8c3a2cac46184b5027a143c85d85b10f9615ec2a386d118260df45fd47cb8dba2cac2d8813d0a1e42ec25b84b50d7a2ec43e586d50b222fec6094b359fda0562595c6830d560c648d3800a92c330946c9495b8566009a4a2c9c3071d231e34184e4916f294c05289f6916b0fe486f440d92c225141a3895a823b0fd43c5411ba07e2cba051c70f096e10da005c11b1dea15bc30b86bd0dba002c60e813d0e1e12dc25a8b7917062fe48b9843680171b7408d8ef50ade187445a845525b211fc051819b0d7a0b9c25a850d0a163bd481f81052132008400b857d16560c441b9836d1e5e08043f0840d001604723f0c7e11fb5002e0078955116e24845d98baf136e2e145b0812b001522de7f48b64823b2f5408e8c22814712d425b80a2916b12d425b8fb6881b22dc45d88b9119a22d420688c6956303345584b27951a052c5794215842a092258cceab166a030c6a74ad586320b4a45ec8bd163205ec56a4b199a2e05e467e498f931e2c9a53acd351bd606146c845e5982a17945bb4a23873e298a4c7c623030a36ea4b8c2ed056e06c413a48ed86e60a6a08dc4b502351db66d28d43030a3802205c9710a8225c429e898e8237187408d88c314ea1b5435e916308164a0c7e185b10ba24c7c58c8c128817046c53a86d5182629d436a811b0b62161c5dd91630c3a230c5d480d3012e007c00e807306e60dc42b781dd0c2e119c99e93fc823729d436a86bd0c3a1a0c285850d06e6288c205856b09364a0c7e1848911da101408d88c501761db436d88bd148636940bc8e0088171a0c2c38bbf1ffe0dcc53a838f0632449c1b68c1517a6102a5dfc3850b0e0dc40d1911d01c603544628b9d0c4e385c6db81851a9d2e7669c8d95030a37c2511c50d0a161a0c53a86bd17862efc5ce9099144601025dfc61d15362efc6154bc38a1a1a0c53a86d50d7a2f0c24d92831f861db60d18403009a1db484c4bc394ea161c0d1838501c6036c5f08627178530b665381731c8930ae58888af02ca30525e9d2af0db52ea64bb8ba91c912cd65e98eaa965b426416180409657037425545e5962222bc0bc85e51647189c59545e596222cd431185e49303161c60a497f93021ba44bf4b199646188458c8c29193a05bc7114b19965a2c640b48e6a94eb0df453a4c2982c205946754b23964630a470b816f192930a60b0816519c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b2a0e0c1c121810ac60b68c18833f01ac07789508183472456e899d0abe2b32035c6d5131e01ac58d836909e20ac4035830d0aea117c58d83690872495484880c11d9a39246d48ec919aa3b1c1ec80cf09861c4448989d50f6e02149cc40c18aea117c92a86d906d64b045f780c1128a266a060c0c106a227544d28c4902da321a060c9e115b6298c115810b190d02b6056836b125e0d444eb89d513c61e6c4da40ad925a244c48b836b0f362372035c2b1061a20ec64e857508720ac41868a17133a266c462898312921ad41a88ecd1c9230ec6d48d47025a0304261819f1d8e1cb4227900b1d924a0405680a908ee01ac2f34a17861a0ac42ba883b06d23f8c98a833906d61b644df8a1706a226946c0816d190e4bfc9618cdc942f278456d8a631422042c6c0816d190e4bfc9618f53266209e458649bf947a0d3c1a889be8db315c40a88fe31256312c36c494586a2252241dc57508720b9c4a287c11d9a39246a39315025a03040cf83790e5a09449bc47c18f82285c1a8883a942f27841a28a8c928b0b542ba84390ae214ac7f18945197203bc6308fe3189524be5798adb162a1e6c5084697974a1a5c49749459d9a39240968e491b52351c98a80c118be067a34bcba506920d3c51245f994261b8c5084443994a05a46e6430d931e1a5c18682b1149613c42b885750a5a14ac64181450bf20dac36c8ac913a20ce436089451fda436485993f724ce110c9608a16928b3d3c7a48944990718347e349d1990627442a08351154a293c4b9810b19ca35e2641c9e115b6266c5598a63010a042c63f81711905292e1b4830c87bf29c455a8177149d0c3618685710aea0de430d8a4a861b0ac41ef830c98c346043448ac88f8324ac77088d487bf15c42ba860d1fc614b41b787c0856315c429582b10d2e43040818cd9051a0a447f8911507ca040c8608cd9051a0a441ef8293050615d43cc931d059e318266cc0ef0d7e4e4c23542b18ae20ac410b8575186633641c08c608bf32b6c495899b162a2c3453185f902161cac0b88ce582de320a66ccf49071d0ac634b82b105260a0c1bc830d94f62b22158c52d0d7e4e4c1868b1b0561306649586d9983224b2186cf4f00ba015418646978ae214ac34b8cd90db215d496192ff0d7e43643768cdd9ea6285a66cc6970a56337410b8575186601bc66c8a1699c7155c55a4cdd8d2e1b6603786d899b303741468cc7a22a025a63cc8e5069a235251ec9e112560d2c51e46978d2e330474846978a5a32fc2ba8c79042e0da435f806f1982025c5c68ef11eaa3d2400886b10d2d330602a8f4e997f03bc3f24cbd947a28fc3728a38997332f465c834d203d32f651e8a25068e26fa65cc9e1067e2a32658c0e5196132ce0948cb2995f037c65792c8996704bc6bb48ab825604946ce422d845a39e44558e9a99634c7c5ca8cafa196454a653c159193b0da42784c858902120c7ae4c7988a63d5c9874c758c9e12ea638c49b1dea4e1a39cc1010e7111ee23f847b1e5d292e35f8c3494570fe41ff84888f8311ac95987c091c3238451583491495319e06f914898c31ac45644c5fa4161cb2628cccd190a0b5c65c422d98a2330c1168e7298b33adc74282d71b4d3146115822719650c361c7830d06f1313e0938d7e942f231c56442b18506084c1278a1705611f063e085de989b12042418f2f0d610c36186830b00c126e61a889b8989715d4306846a9893360472c84c31cc927464e8854111a9311e3718018988b121c24280609887017495b45b783ea16da61fc98f0a6130d6077939c838324e40e083a898671afc7d54bb397662a32617c0d927a930b692a809b259201cc2344c2b97ce05845aa4c298a9a12cc9b74c25896a230a60dd1530c61303692186e317672ecc58a4c09956a14f457a4a85956a02144f14a5b961e2a240bb8a5e8cc7198c0bb8a4f138a28841718a5a8cd728944e48a85149a241c17e866a980f23ac0bb88f097fb18343184bfb94c60bf451e4b4f8092105c2088b4e8b9703642e54bf18c1618c2162cdc126aa388210ac2b7058a08525f4cd631a1e05fc6e54663951e28fc4f18a650cc62c025f0c99b0dc626725eac60d08d92f4e5e98e35019232aa5e9c0cd018e33125e1c3e9255d2efe1f48632977701241eb83cb18ad074617e81d0976705dc5314baf807200fc2324b919ab205ec7104b85828e24aa5c1c5d10c61107e20f8630970345b43184839814a20e25bfcf0521f12dc6151808696cf00748c74b639216101a533c37d14cd2d0e56686e51595218612f82690bbd1e469948b431b8205fc6ac42c5858a49b21dac791076903d607a8d1502fe35a207ac17b02f233ea05bc0f5016e21840c08b7096c32cc45f58bab03122d9a598cb23179a060c5b14b2382f605f45c04a67896a2cc20fdc1f503f6299c7b68e6e92c32c8c4b045ad81d616b2487c657121d2cc65b0854716c21b4430e83e90a062cc45b4c0490736457c5fb848896c3140c3688a970d1a2d845d84b65917623125b0c6d10d7a2a5a467c4a11e2922ee496855b122d22e646588cf117605dc45c4005819600125a6d2d126551fe686e87f881eb051407a465d855a197258dc075282d16b609285ac93d727ac58d4b4b83ee2d2a3a9c7870ea51ade1f48fd481a3181c35b404581a20112545c669151504fe09f8a649687) (ReplayFast.packedGroup 6 0x24c3168425194a12dc09e8bb1020a15f45fc92a903c60822652c56708ea0564460915303421f841c648c19182320e64186db132d109625a8afd08492e5e2b3898b0d7a0e3c7a386dd093e2e5a1c6cb2f0719262e2b38ca513162ea41b34ca593160d8c2b988d91591262e4c58f211751262e2b9898b13a231568298ac88e8f1d1c564498b871e15cc7a3801b13162b225cbc13b21362e5a4c5c29520a6025a1c6c38d003125a65738f66871b26141c689ac842b0d9c2578f6704290e364af8969071a262a523c499020a429c27743bd877a291a4d7d36f09724dc24a2c4d71289267e912899e8b5716ac00c8a5f135e05dc4b4445d88ba186c277869506f12e5e7a3802101e2197c62a8b969947126492987bf09d9328656c8248993b40fc1b345f98bf2006264ac69f1d75323e10b90ca8e7b1cf44494c83961a14fc577493594b600620f1c1e303ca016c49a4c7b9c661a8c7164c798c6618b4306848a98c31a1c94684ee98bf278462389e2989701543d14c498c66017c2454c3b8dc62fea616d3b900312fbe4f186e313c12f564e081f717a61fdc140812722621d6a331c663003106a60d48bb7a08207925d6c16119cd2ea681f89d0802703740094a3d893228f25d2ce3f02de33325d1cba302da058c63e4ba398fe059c6ae401380264c7a0d4c1ad0351135606f84d4972711d40ad4b7f818637f25bcceb91bfa059c66747f79b02321c0b08d6e8943128427584ed0d221fda5a5cb791696328a5becc43034242625bcc16302da32425a5c1671b952ca66f7816119852c6e27584ed0d220f0258bc5d509f9287611e85de92ef025c00f83c0818735bc68d8df101863792221cba912ee2eb422144d189b613424e6cd2d1c52360472080c31c69142606c8a1c87bb14241ee8ee307ae3b4a4dcc9b91cba0f5472749b987b20f4c728450987b21422332c665139a26e2588c12d19652a467238a911c052be6012802112720f0250ec4511439085610a865e8a130f4c1ed8ed887bb0f541ee8ed68a0f14242838060806300cc0188cf695770f641e98ec4956f006451f8a2102ee2892550d22517b12a460b08cd29497334470081611c8929060b1816d192928f623a84b509d928a61ec86fe943b0f84248401381ba004c2124a17827242622f6c595162d08d60db85ed046926e61a489b88ccb27343328a28939b0d2c1a0834f1399275601c803f17a9274604d93b7013927064e089d102de059464749d19be2058466249c19b9238d40b48ca0901f4c8c407816f02ca3242407cdcb02d2328a3ded31302c605b464747458c1a495482f8c2c8a3b2adc3738aba87e3083c99787450f7a3c9c407430387e20c0c1a2851c937f052c1f8853d25c2147631b851c8ccb0d041a289c08b8f0a8c8738ff505bd0e361508661029614fc1a484970ce619944df90a307191476321863d0c8a171c28e49bf8ffe1ef440286b3092e14fc9a049b586821fb2349c39f1511199615086650b8f1ae42e3440d8c9a1032175c6090d2618bc1f082ea93231afc24d8a1c8847027404a8caf084a108c039842e8cd72e0c94146638cc619aa4b6c13d16f125961b788dc92a7397c70b816119c125168e98bb0925f183c14286308fdb2dfc3f648df8dca2a2241dc999242520ce27e8b948403254c4a68bb0835f06bc100482d915e2c440b08a988f773dec56447a3a11a452404b807302e91cb615186488187030c5db47118ba218aa35ac5cf0bb211a22ffc6510d55179e14987c083f72d2c0fd8e7703e23a4a2f0c01915f247c22a1c541155d145e577853d155d14567e1928309fb1afc2e883f9263d129e6e681871af110fe69281891b990196032843e8243460409041fb83f207ea21ac04907362a42127cb9314d2093a206c65b0cb220ca1f6c05d00aa12421a6c04907362fda158c1f70f750976836862904c102b6056840c84b342f41ca843483831a248c041bf84ce0de20cfce9f1a92094c74441918bc6237a066c17b02f233da056cb29067e0d344b6406b83761b5405688ef00d602b48bb80c0815b067c03580ad1de60dac1b48953125a244c417882d11d6245c46e8679092e18148198815102620443a887af1f3206447108e691dd6145c09685c9118a042c0bd8259099a097406681eb132106464a9891312563bcc48b836b11ba18141b488eb0cf240cc40884970d824bcc46280b7021617fc8b98d711b0632245d18515025a1e8c27e40ad833e01ac0a281911d9e39a40df908d015906fe7348ecf028a0ac40df80ad815a3b3c10b827b038106fe0778ecf02a6129c173802706d237040df92ff19d205b44b241bf837e1d2c2f08542856339a476786d9042e3d3c02a9149038333a49fa82b08323067c0358191211a4b9c07781c100de01d465383ed118a12764cd853f13110fb65a68a4102e605c465641c1893a3ef20c8c19f00d6161c671815302a2129c24d8f250d6a009c1f685d107fe0da4278836b0176409c2f38191106a50b433689d1206623ec462890911ba235440a85f3014a2df477d41918b0e3c941ff8f4f188606440e086d9947a26fc63c41c18b0e129c0a881c08bcf3c942e892ff22923e546604477842e4fd2186ccad154231ea0cfc06b033e0c34477935b01810c360cf806b061a381c9398920861b067c0358953118a290417383fc83233b3c7258cd70322)) (q (ReplayFast.packedGroup 6 0x24018856b049a047c0e3913f0a46085435f86df071e11d47bd8163048a28720e3c009023e1484291824d042a00c42b5838f0dbe0dcc36e848d038e0e3c35f836305d612d425c81fa85d702ec9db80b883f711d4122822508ea268c5c490990cbe3d9c44c859102460bb40fd8b41105a0f741048fbf13750ade4e9895e823f08540048fc3049a00c42b585690d7e0e3c1b886df0dba0adc89f82eb250622d427e936500aa0d8c08f832d15be0822196c997155e2c342a086da85d71afc5158a1d195d0ade7e186bf101e2ec400c86a309c638745d68e64849b0ba4018423b8856473211cc019127e297c62c8c950032297c3518c58842b002429280310d7e1b7c8d380ef081a4e720efc8b712c5071e7bd836681231eec004403180121afc0488031234e3d3c296852501de10340aa807b0da2071c7d08ac8838f1b446218633159100c600480311f4a04e49458f7b20ea01345648139232500c60048f7b15920e3c1b391c7071e0d9c048803100121afc1bc81c71f864a0c1ff8b830aea310c34a9098838f0e3c0e3805f00ae31e20e6cb111156313c71f41c799420c4c25a84750d7e08ec61985750d2a2df431941b199a205847004091801206c49f491a71e9e03bc1d3903f012106c677a800881230e3c02d815506ce00740e5809083572f5c4cb403180123dec5648cbf02c6159c1c7823d0356471c0d4837908ea00c477b82eb0c1230cc8e68630806332fc23a86bf06f200c477b8faa835732fc77a41a980ae016c8f241639dea2742018c575093211d435f83790d2a00c427784b5027a3f0c398403186f211d457c81ab1ec2017402a8976801300241c08030820f0e344b540e994ce002a021c0e1251500c6004837d070a00c40ac8043088603a487f86bd06e61b744e1909915423cc433240e986fa43fc35e83710dba03a2079ca9114de05b40b18c9681d32b9c2578f670cbe49b415b81b10499010e004803101ba03a45d4804311da2b22074c00906fa0e1401882830472489c87f86bd06e21b7c790847501d210942a640e982b2082400c892119061ba45fd8be8806300241be8030812726bc2a6403180120a649458293015e00c47988159088612d43328a91003224843518df6806311d40ac809524aa2ea400e801b06ce199427d81050062048c09e809312422ee2049c61d24be01240078bf5081a3dfc2138c41242e24dc2db400980120dec004838301d2002409d809302b2110c25c90ff0d7a0dc436e832121320814410857b133d03a631680af8c1618342b9400981d20154004810501e60d9c05786bb0dba3d9c36884b515f902be0748055001203cc1b3903f03520414078849f0042015c0e384750ae615c4777858f06fe0ef402b815903560dbc0578215020d06ae1bc81df0d2a0bd2079c1a901d2015408280210012015c0e38093071e03540d590ff06e20dcc0ee8f3102b219942a687d301e639ec7438cd51c0a2ccc4fd82290b1106ae071903f086a06ac56441a981d2015408280f1093e11d402c800903520d9c82786d10ade15cc25a868d1e7e291a0d4c0e9071e038c7bf81a903571af436e8a168353413c2b940e980124a2c1c7836701d21b420d0c1590032248435184e31c3903a6049928b071e00241b380e906e61b740d4903f0dbe0dc435d84b5097212bc3ea81a103c606ac4118afd213106ae78f81ab113207343ea847502b2268c41683dd065a006449b909916be197c4d88123168222f44858407087240a20d0cf3f1216068407891b9080e11642d1432d9e3e20b44d0897b12e906a617480e8834315f44878f3e81d34a2c004838f06ce1b44049800925160e3c0748c9d0ae211d424c857306ce3bbc1de86bb02b212e478f81a9105a208c22a81a121321a5410ac2151376188c33142158b56261a0d4c5710ae60ef4083cb03126a1a5458785e10b2d03a62b88475093215cc004928b071e0d9c777845d0c59030e3518b2918f500260d4805501263c8406187d30a9a00240ac8475020a03a410a810706fe1af436e8968820f056440789c106e21fdc1048107065a03643138952842b0154112861d17e20a5483a80d90ade203c36d84bd17a906a60498f2101861f4c2a6800902b211d49458371101e27041b981a904121b6c19680b90c4e11544a941a98dbe1712061c0090126030c02b80550626041423f849f01e21ed42b740c388ea002435e80931e420564945838f06e21b7c1b986dd018606a41a6880f16be2ec410487190db506a625a8afd0429030e23a86bd044a056430e8bf120a606a4843856f097a119c407894501861c6604684e389c6325c0b78dd289c705940b48ca881871fdc36d8bd501d6030a233c475096a068410a40098ae215cc049846706c6002414a8ac888ff11fc99a80a989724db2004c0930ae615c4233836308ea12f421c822502b24a2c271854d0fa6203c4e08bd30fee2b2454b81f7024e183414086310eb61d5c22a871920161b6c087800901d602a468d44e38e8e15ca233c38f272643a409c81a320ea041406a846709c625a42ed824a93173d641e0438d82962632196c9d3147109163f08209965e265a049c98b0ace024c5d4804306ce0e3c09d832c81273c845cb837b172e262c36f83730dba489c049862d0a9a11d40ac85670fa61b6c1c688c104d61222049c373244e0dc411e82450d7a) (ReplayFast.packedGroup 6 0x421c1b7823f80322ecc5f7924317c20f7c33093bb010a08fc532403185da006494392430d46051c68c8d6d02fe00c20d6cac9035a19ac8368455229906b633587a7259206b440787190db64a1a041c00906a60b1c0ac8fe30a56197c36e800908b20d84564800906a603bc0ac80831fc60de4307846a88b300241b08ac90aea00241a980ef02aa00547f18b6700e22b8a1dec3bd001110d60418378883f1af4305826c877b0d84564432d865a15321abc6bf064109b620f85de8433174c7f0862b07ca3c7a0f1d2c7207906b6267870e80e3174c2ed800906a603fc0d69255195e4d941638cbf03c612bc32f86dd00e1078e2ee85db085e08640f186dd0021078e2ee85d30bb6112c858857080e300241b08071159106b61ab80090bb61e9c1b882c7059a174c1a983610dba0df41b989331762197c257880f0e3206b410486db04da15ac0d041ad8bb606b41de807703c50ef63fb880f0db6258c4e68b7f05ae0e9e0b08cba86eb288c52f41ad835a2eda1abc00906c20df456c8ac885db0e3494340f596e60f541e580f51cad09fe09583a6849b1dcc3ae827e8433177494141638ba6176c61a40ff86be0022021c6bf1e95002602180ff0cb6175c004816306760bb498785cd258615ec317824d1e62151c564837504310bb607f800906da3c8456485cd0b890936024839b25fe4c3c5fc416380120d5c004836d01fe058c021925500120ccc1bf84750fc24a1a0b1c355001103fe0b18f3101fd058e07f8357001103fe004836d05da093400480ff00862b2436083bd1232058c05780130c5d0ef62b3821705260cec15a8f47071d0bb61de8ac900121b041768043049a116496242ed80120d541b48043013602749eb911f049a0024360917300aa006c08c82ed250d03fe004836d01fe119c12680430012112c21a80dd191e4d0c5644435849a03fc62a844a81ff00241b68043049a119c00492131de61b048b984350ae62b2410b80fe88cf00241b6846688ff182c65786350c61119e0048355049a010c3609173086a112c22c8ac888bb194457f44598c1a18d4829444b8ae6233c2ba4435a23e027404d805500364a1c1b493d702320bb6176838c884f182c60d430b8d824c3c633821722a509369f48009061600240218369066609343a582931e7a0e3a126d2c327be3a42021c0430cb6093400485d7067617341b5836d06ae0dfc1be847515924a1c31887e108aa0baa212c7bd2621010e021830b0011010e02183bd86da00220f1c0bb0d4a413c059404383c6093400483bd008604e40829075056a40f419d4407888612d41eec0f3011a0f721dec1e3049a00241de83dd07023d1c56c90e487bb2d2c9ee43bd849a078c22184b5011a03ca1d3c127025e35fa198c5711f5615d2197c60d0bbe112c31842ed80322fec3718a6505fa28fa0f1c00906ae0d541b4836b065e0cc41bd837f06fa0bb425a84750642148412680090d824a1c1de857505d60e3432f869103c63bd41d343bd8642148c00486c11f410e9e00c8bfb0d461b8c5328a8518a10e365f4838d1a4606146bb438d82f605e467a43218e4e15ca176c24d00121b044078475250e0bb42b993710fa61bac36d42eda50e093423a80090d82417432792831e2a0ffc20280bb05da1b6a157c07d0a5a055a126c00906663cc400482af00920e6c126836d0a4a15cc564936f06410d8e8e9840c855f0024157824d069a0db487f434d8a4a0c84360836d06720cb67a9857286431b4c5ee431381c63d0a185c36d0da62b22126d3e904990bb600c8c3b19c5093600482af049a1b541b68ac8849b0abc36a800908ee469c7a486d904990b86314846a855f0ccc00442198a72057c4af89a1129626b452f82b7053e1d9208fc9730a82266a048c01d002a006c10c8ae280632fa40468dd2801300247bd82af0122002408f81630062010c22184b505c21994564856b1dea03cc22185390912292c9c6808d271213240c882a115150b860048f7b00620a6494582af0012047c0b18091042a0e0433280f3011a4f72157c11f01223d248d393e9197e41e43688665049b00645c786a10d3e3ada08fc475001200c4141829305224a2c08f824d1ef6489c35f820915921f8436f8832849b0024048803105224a2c08f821505260a0c0798f7b2516024423a803100120824564856b01720e0434b80190d4608e63818e3a842b12d428a8442823f00c4148928b20f2469c00486bf052632fc2968f4f00ba1034077815500f6047c00c843301221fa43688f4916ce11d4564856b06e24e349e886e90471047e9fb849081230df4018c0090062024408f8f4700363d2477a8163246604ec0d4832109361afc17041fb828e37340e3cd6502fe344208fc37b0061024601883830122047c0188f4900123dec09d84750ad61afc1b986dd05d608243f09098823f0024048856b00620dc49eb8f4902763bd46248320812302440188383023e00c400486bf038e126c77a8f7b06ce199455082e103f5071e08f803100121afc7a3849b1dea008c00b801b03f60c2c0e38313207a0abc619857483f704ec9eb832100be31e20e3c30b062632141578574823f3d24018c009038e1484018856b023e3e941268b2b0ad2455c35f837f06e20dcc36e911d215a436c8d58a171cfe151c11c41c7801200c408f82150dba3f0c35f8a16823f))) (q (q (ReplayFast.packedGroup 6 0x15f42bf906b0a064ff46298049073619342e6857b0c5a31a43558623134e08046088b0b0bd9091625a906a823b1734318906b023a249c0748b20847f01241cd857b0afa2abc5818afb164a416c2c2841316b508562a38926840b0c6465c40ff973201242bd80fe840301241cd864d0cb2194c2bd820505962c720d9c0490af62d245fa88d7188105ae029804d0915047608e864d09c90476835811d02d619340cd411d836641ac25a81ad23821d0483581b3096a06b432d811d0402146c56a42018366231a0d6c78317350476835811d096a037c0d9864d0b9a194c8fe8215035a0802116c04907362c2c2c2816f167d06ce83581b320d608b48d389e506b232fa116d06b0a0612d432685cd0ca63f0c11682018402423c477422da0d6140c3268c17035b41ac09e811d096a3f0c06f864d08ea04142b8856f002e006c00584550d6e025c3f09053132d0476835850320d601241cd85d5023a06b4218822d096a3c9436a8587187a2f940b68b52845b41ac0d681b382d6193460b41ada0d6068432d8659023a19343aa906b12fe173484784b510fa25320d0c049073603bc25a81a0823b41ac32686ab023a0c640b5411d8c9a1aac18c811c83432fe4915416b896a474a08ed06b00920e6c2ea91fd096a289c5fc80d313d503fe5e88bd91676238c5f6408f811e2f8a04dc6270501023e5a8816d187102261a283f080df014c02684928087010c037860b0d7a4d7c174806e80e703d407f406f80de010c018800900e61b04153919d067645cc9f285d30bba3bd465785710ae6138489c4073808600240398089011e1aec35f8a930ae615342158293052e49544f883b702063faa047c08900de010c14980dd2636432c7a992c4811301cc04486bb06ad0226004816b0b6600c4798804322e601cc03783790c1e06840d68f63009a026c2b9854d011e04742518088813716cc1bc8f6300ae45cc3078f310a723bd404d801d043a09d40f08a07053a1f0400c924317663034330808713c506b687782130a460cb20d0c0df08564c7a0b5c04300de15c42ba8ef50c1a4c7c06f863281ff26ec1c68b7303ee09fc016909680e701bc0218031010601cc06e829318e2432c057842280e701bc0188073010722fc5f38bab02d62f6a039c031001201bc4c78101008616cc1bc898f00e601a407f8c71010503fe86490ef1f2e295a039c60f01be32bc98f9171089501be00481a10d820a9c0218073099e09ec29580ef0b1601bc85c927900d203fc96180dd051e331a07fc043034203bc2c5806f001201cc36082a7099e42e493c80690aca138413d912100620dac3fc80ff1e7a4ba497f83a117e61bb40d9407381de0abc2c586c122e6002415380310aea183441d830b00e601aa0d0ccbf0085022695884e08087010c018838103420dc420386bd0dba3d9c1b686df07020a2c14c829300623cc4855808905c2056499b8b67171e1fa42b4856b1ed6167c1e380190f821a8469f8eb5087a28ca0d0c043070200c4203838105160a64018800901de42ac0448fe3055e0b845c781a1059201cc00c86a10d3e2e9476041a1814e184c16940ff80620e3a053c307014d010e07f80310086110c25a80f30972002479884af0a720e3c5c0903d05860b3c18382bd0a9a006419d86bf0d361f0432f86dd176630349218bef16e2299207fc0310086002407f82a715b20cea07fc0310086110c00481031e620e3c18a8ad901fe311420f8c2c81ff0024018804308860e3c1678777060e0b0c79884af0a72153435f865f0dba08fa061c019111e169c4484073899e25b489c857480873f8c044803100123cc41c782c31e7a0c1c039877700860db40188b8f00322fbc34f822c80873f8c0ac81630a56197c36e93cb008502261a6907880630dfc061803101120dec1b886af15f9022604483bc81870df4018857d0112030c004835306c216042a38ac906e20dcc52f837b03ca03fc2b48159124226da07fc019126e307425a80f90a65030e01880c301120dec00c893707d212d45b440c388aa0224004835306c200c4564856b02b20912044cfd900630dfc018408380d215cc057808324be13841dc92b0810715cc057808926c901c622d860d08aa0984318403181fe020c0188071018600241b0837d0d7e1af41908ac8818700241b086bd1592153c549844b250e11f499a808924aa206a038c03100120b1c038835306c2030c00484af0cbe1b74564832d0662501c21a40c381fe030c92a81a106fa00c4041800906c21e9c56486df195e3c5c46040c3834200c40418009059a0d4c1b0880f15921b743d3820917621c6436d8f17018506861be80310106002416382cd00e20d4c07f8f5300e6068423f844a8343203c7a9844b0dbe3d140d04031810600241b080ff0062173c35e86bf0a9a1f4c5f38bc902c22b249c28b5480630df4041800905a20b1c166807106a60d8407f80310dba1e9c5d8865f095e126c3e980c30db6082419791950add030e8b980c280e704f45df84cf0a1d00c601885710ae6153427084cf0186495404d92c9159201cc89c40c38342203a018c7a7035a14e425a84b915921874018917305da00644d18899250e490c0a380c31bd237ec6658c911bb6358c58883d903e208a490f40c3913209fc06186a303ee325c70a8d6d1c1237746e983d3006608a48f442ed88aa) (ReplayFast.packedGroup 6 0x348cf4259801a465207bc00d01ed09260069172848f00348c1423f801a2d7a116c00d0fdd08560068f668403003426741fd801a177a0f7c00d0cbd072e00684990d82418c0ad81351201070e5988baa837b0294108863e8297052c18141bb86920d444e54025803e009420187fa8093191c02441ad86a206b20d9c3331a9106b61a4894683532a541a289ec83430a9417a4171828e0524540415d924619043028956829f1ba448e41439b9e37442098c8a8283052449d40f9828e3f32073c0e71a56060c0c08cfe81cf36fc73340c580ea45ba061c4a702fa06046b2409d86a6231a036c8cb119a1ba44644067a6e20962031c35508ed012e340859a809319f43d84037879e1f42007c0fb02b900360078143009a4ae4006400f801e17340a1803707d200340a08fe10c5900de7bf800f806e1b440068143028241d401b800d001e050c07380490736175432c8bf90b0e14bc2d885670ad22d3c0a782f8806b301c00c400f806e31a40a1800d0b9a003c315862d07d20a5c801400f81ce03e2006c57d006a00f401f800d20962242006c03501ce00342be857b0185003601a803b001e00fc01e803700920e6c5d38c57024a012c2048bf700ce0032025c03501ce194c01b840d183a12f402580c50a9e013400a8049012e2d6c0b884171051012e01f8bbb0076003c01e802f006e01240168b9f1822314c634812503de0e442ca83b50ddd00d601a8bed00920e6c01b804b17ee2fe4204814301ce17542be857f01f206cc9f3870f2382262c25e81ad17be1e4c5ef803701ce193432c8031129a13cc22092050e4100d6025803700920e6c073809d17ee470401a814317f21c3c1f4813d01be01840f384bd00c601241cd803717ee1024073864d0baa19642be857f01f206cc9f381bb0f0605940d0898b177a13cc3c9800d0e4203b4220812b00da498c5b741a1806e06ec5e5409d806e01241cd804b17ee050c01a8bf92382039c38780371f8612f403191c5179e245c8048513174e1364635404b806a012c024809d034206a459d8417042906a601a804b013a06840d4417181ce05c40b78b4900622d5a0d4c03701ce01242ea86590ca615ec10a81b3082e14f41b1817116920b44018822d0a5e2baa04ec04b006a050c04e8b4f0429027601b80e70b9a47047e185871e421b5404e931b22c618bc53385171261012e01a804b17da00dc8e2804903422d6c20b88fa834300dc8e092c91f863c842c3404b806a2fb401b8049238a317420888fa806b050c01b80e7009200b41cd8be500c604f463483d7006a10245fc8bf707d21c3c06f91c1097a01845e381e700962e7c0198125212616b2025c4bd006e012426c83eb0e423194629806d0f2611045bd4035806e050c09e8c6917ca06841f4804b035200d2025c3e91fc2459201ac03716a60684024814318d20f5c5f28063005a15ec2c08c23009608049078c31025606f402b81fd183e304430e80351f7e0ac4112883f187906f62bd85810afe072c0e4810105a245e20d4c063006e01241cd80df18ce473406992c900c22f1c21c8b7b044a079c0d481c302f644b415c8b0b037a2ffa100c03700920e6c58582008343050c01b8be5006e316c63480e70092173407c81b30c5e08542098b53034230843c1421581ce00642bd857d1556169c55641bb806e039c0188782829f039c1304143806e06ea062c0e7007e00ec3268659112e307425f8884811f149482a4037806e12d4073803f007615ec2be814f110a030c3864037842a12d4062803701ce2bf4798808f01ca4ed41f08142842b0df406241438c9a196427485cd0dc20be4073801905ce12fc3718ada818b050c06280ff86fe3cc2062c143018a12d401b80e70c9a1734370862d05f2444c23a8a3d13de12fc00c86e715ad031625a80e70b9a18bc07c8bed042a310406280ff02da470a10ac4b5047d050e01b8142811f1734315808e8367039c47f41438b9a18b432686e10501023e07385cd0c9a1b845644037896a2c141c0808f006e3cc2062c5cd0c5e039c0248931184e3174631831d025a20bc5a2403781ce1734018862d126200dc1bf8bec806f039c2e6862d1262309c18e8143096a0314631893d18ae04b401b8248828717343168214811f023c25a80e70e1503fe07380f92459023e14784b50bae15ec13f838f241e091c0a1891901fe16bc04781b28287175c12385cd0c5a15ec2a38afb161a27741a88142851f039c018827e8503039c564427f81ce1734609862d124d098650c851c849301240168063202d09161c082d2811f039c047816d06022d6a11fc37b1609021e1a38086840b013c02681a281cf3e041c180e68403175c2bd82491f92276a0a1c04917ea1614620411d809e005c08240e78c9a1aac1c0811d071e0c64835814301ce01241cd824517f22fdc06f811d0c9a175c32991f9048e302a073c11d20d619342e685d70af63cc431686ab241e091c12280e707d22a6c07f85af0366290c024857b18d22ffc4718b5281cf09142eb811d0c9a1aac90782470b9a18b4835813d1e62196c2be857f0a8e140c28593fd01ce0cec0248205155e30f42088c3681cf151c2eb920f048e1734316871313ca039c7a8823e823b0e1c100906b023a0fa4122864d0b9a1b4431686ab16d249847e1826124c6005c23d42618baa16d2100c2451846)) (q (ReplayFast.packedGroup 6 0xe040bd814f04b63bfc1b8838b0dbe0e9600c87cf1c861a84310438b86e60e141be838102f6053c12d837103fe034403c836d26e60bb615188dd04220bb489d838b0526249a1c5c6c30f810bb613b877d0ef61d4480790eb120a3fe499e890c84b7185c2b583c2829f01e4176825b068e0d241c58349029e246a1c5c29311a5096e176838b06da248412d438b873e2bba176c07901a20dcc176838b074a0a8c00c839f0cea198456b83ab14190e9613b826b073e2b1c2238a0c87170bb4068807906e61b3436386cb071609ac00c839f158e19d450687c30c86477a1c5c07901a21b34363837506920bb43618c1312290dd634083a485db1b0c1b685e700f2053412dc60b07020df41b98371070a1af400c82ed210a37346fb8d1107161a8c0bf8e071c061abc6b2423386860d1c4d940d181a20dd4268807906e60dc413b825b0526296400c896313ee27140a6866104220d1c2f887e7088e1df47e88a530e92202c119878d010214e429d9371149d096e06884d10d86096a16fc0f70e5d03461ba84d100f205ec1c0837306e2034452f827714b2258c4fb82df06860d1c51089c5220a0a44146850700150b7e2238a5304d60b7a270c38120c50dd6268807907020dcc1b884e306ea4b3c7998a5f09e6418c005437589c61344361817b07020df41b98371070a11b41ba90c51dfe29744b189f70032295452988b70abe350435184e088db185c1e1cdf907fe1254234846d01ca0f841e14375a7060dd2271c4d10d8601e41b983710ad215ac2718a5f00160dd4279c277220a258c4fb8a5326762882271c6dd02f60e0426c829306e615ac77f856909a201e41c0837d06e20e1413b896313ee00644e28a53116e181c1a391231a4a34fc3a686a31e0635143f390e30199138621c80a5075e3bfc6ab8b8b1a9913461be8f3106e2298a12dc37106e901e61b8836d149a0e041b6807904b62a24251d06305bf1a0c16f438986da2a3216fc00b0d59096e0bd80790702034634184d880f30db41c284a309c215e4251829309c60e041be837306da0e1413b807912ce010c12d826b270627e44e48a7714fa08342f880d084b719fc47a89f91392134453c407986da259c25191890b260a64271837d06e60dc41b6838500f227e42c98f3925e6074c1c0838505be096c12ec44d0031096e13b809f0712096a03cc6bd21c613cc12e807889e72d3436684b50f21128e271836d0d2507fe0ff84a289a308340e98601021613443a7900f0fb20b74350859889c70db41be8f311519138654390c5008623c216fc381070a389c16f89cf1b1205e46f042df9c4e34cc0bf8d8882f70db4437838106fa0dcc1b8838509c221a4494908105be0d0c1a3834911ba006416f827709c60a4c0bd44e38422215445281d30c0213443a786a1269505ee0268051053605ec374886482f7084401e90fb0dd2229c42588a303a6169c2fd8e2b02f64e9a16fc4e305be3cc442f44e39e6222a216fc211054619fc0e9860109a21d3c3a6900f1e060b7c7ba84e31e62213a271c03d00724b940c28d1e89c324a41b9827709c2216c050889089c30dc443444d99fee42a47f044d59f0a3e245534215842a240a086c3cd08261e1408644d1a0860e3a197c499065d133e85b85eb0ffd12fe0059104894f40dc8d7858e86570a84107832a88f7433c23d80ba888b1a1c12c41d1894e10e422281d1218a3dec2b744a7918a24240e8868b26ea23f41b8870111d6111448981d106e6237425f84a70cea0a8c862854f122e125c3bc869b267d129e3d68f030fea245a222c36d11e209ac4628909094e249c267814d06e62374108837111d63df4222877c899f07443089373122d07460e889248993074c3388f87269d12fe1b688f0894f07444928f3106fa410221ac2110cfa074c3d441d1a2260dc41b6888b1e620dcc19e88f111d6006447281d111b906ee7bd837106da1a3413584990c161af481f8f21222607bc3ea8b63086906a60dd81a8894745ec39f40898a7a02221c5c183087d05061c588f702822a0a24ac9cf071d01e605c80b3003e01e444a448da4f6168a244c48f05e911fe24a83bc888b02943a887a1088a189c8d9447b80f207f2237c631083311bc20c44778292250a044c14b0c3e0222235c0c31c0d119e34f8620878737e413590c506e60db4855802507860c92012d337004911661498f1a889b039c3518e428387070c5918bea84e7421c139836288830ccc1c740719c3e1a8c6ff400d801a01c2048c00d012110f600684d484db0034136441f801a107a213c00d084d10d600689b0884700349b44163801a058a021c00d0085105e00684d0802700340094411801a285a206c00d0e610bbe00682ee84bb003412e4407801a29a20e0c00d03810486006812087e300349fb43eb801a32c21ebc00d17290f1e0068fa0877b00348c043b9801a4e721dbc00d10c10ed60068bb08743003493e4387801a4d9204cc00d01310d8e006883c86af00343d3434d801a16ca198c00d0b950cbe00687b480830034020432d801a4c7a190c00d15710c7600693ec861700347af4303801a2b8a17cc00d25650bb6006929485c300348b842cb801a3d12164c00d1f450af600692ec84e300341384011801a0042158c00d1ea50abe0068fec851f003492f4281801a113213fc00d213103f600680fc84c3) (ReplayFast.packedGroup 6 0x26540258989118a222c24e898301a223644bc40d1892e19dc15f404ba1e2260c02582c912f20a4c1b4904112c626548e3835d12a9012e4b388c51116266c1a490f1130619e435f86d7052641044ca91c712aa012c344830f01a225e4060855d075e26d4263847f12b90346424829501a1012e4aa8211132a17f44c189632276074c3be8fd10fb62064025815c836f01147909284808b1b5c4cb8045250e076c08fc6d312cd01164458997008a076c1b58966808b266c4628045068e25543028949008a076c4b386d70396260c33c81b70ffe20341b4811f206506de46283510cce239c4c9895d1e3e0c6425b86b0823f258c0e5894912aa0834462835105da03048468c0f0e8a25cc042811f22f6163c4c981d712ba06d61a982a715a9047e822899503a60ccc65b40458a9e252446282b7008a264c2c7902f206206d44b189550cf60834302903307162052022c8c512920adc44581db12ce1b0436b839d100e2014815879d0e921d8c022895d06a60a9c18c836b05a611144aa81b5074a08347808972808b222c4cd85f1118a0adc4238845036e422c878902f074a258c4b9811f053e0214780831b045e172410682fb008a106a0edc9490dae23141a281db06220d2c1a18993073a1ffc79393ad12c6400416043a5976a15d2160c2c121ee25742b8849b03810e764cd86d7118a199c08f849d1dea40045da85750d0e140c83180fd22163d1a1a1c8c512920d14107858f068606d44b192dd0efa0e2e3a48f01211225ca1a5c3111292076c4cd85f1118a0d14107834312c64b743be8fd10e921f6c4058819068e199c4c98f19206243c44ca8955130605742fe8b6c868f047c846849c868740bc188d28503b740fc44586bb1ef625244b985f3118a021400c817712c60d1419186d702b224844c4853d029626fc2fa86030bfa25541c38979132a324c0ed803111de326a176c54f039623ba16dc02707463c7a15bc34b06a22574889899a851f0f6438f4277809a014c2498068822f07b416b811684b70f6409786fa84771c44a0d414fa436053c11cc01b127108ce260811284130b1c0f741ad88aa0cc20bdc4f709a607ba0a7d21b12324584048823a81a31a2482683108143042c05040ad8e0e340a050c29f22e9020636d8333262901e61fa860d20a60a3c1eb91ac80db36e475f82d71d19004e00980d100f20df41b9836d010201b405090c504ee3cc405640a180260e041be82931e6202840a787eb041102861be8f310526004c1c09063041101b604090c50026034403c838106e60dc41b686bd014205ec346906304b20aac889806d05220a3408180878232328a036c27705da021c036417b8142020400980d100f205ec1c0837d06e606b41488f3104121a0c85484ab220906b68628277035a222c882800b12b226a44a585e5135906b68628019132e25544a484c91329028604090c50026034403c837d06e60db413b82931e620bb41c58087835a11c2040c01302f60e041c286dd0102136416d40818dba1b7c040801300f20344151817b07020df41b9837106da09dc043823304b625644c2897d0422181c340823901420adc45292f71352073c99e40a192be25f430386bd11161ab44d6856f0686135424d80a1039e1f5424689a88473096c4ac827703fe15bc11c90ad2152441411689ad1fe20aac154894b068e02844d485a324f6007c25a81550e71096e00586ad047315bc85682088467004c1c0906304b5021e1be86dd07023fdc009823881030df40408f31070205ec0098233041102061b9838102f601e4068801304660df41498f3104ee0a8c00c899b12aa252433083470be2021c2528539010230149b88b76871722cc1a388cc815b02b4176c9550142265216dc0431189096e1be82399e620822119c26b0d0613643f5814f8016265a009c0d100f205ec1c0837300261a0c44590631fee42a426c87eb1fe213d4005814f1e664dd42a7823313ba2b5c7e5877b0f5e1de45774233854627a45748a1b15ee1fd4340810b092e0e720a7c88b04ee2c345068ac713ba0d1c9e4401386fa3cc40a7837300f203441198013142209dc135823904220a8c886877d0ea243ac56542398546282c561821121d608e43a640138466053c0098af30026053c03c80d106e62b6c0a682a30d02042c2aa8497159e1d9c3d682db0ef2006424b85550d3a4cfc50842399e06247c7ba40138472185c119838106fa0db41c2825b0d7a1b54009815907ba074212dc4b50da908e611c837121c60dcc77f823306da0e140ac856f016d08e6119856f00320dc41b98eff07020e143e7844c84670dcc1be807901a2053c119854f0ad215ac8568a1115962b6c10880a5170a18fa119c23307020dc41c283a484670dcc4e78df91dfd053e1cf83710f9e096c0a780d100f205ec1c0837d06e60dc41b683850466431479c846d1dfe2d341a486c305da4e0c879423384b6053c068807907020df41b9837106da0e1413b85690ad63bfc1198239068628e211cc23913a60eaa119c54f04ee0a4c1c58145046608e44e383ab94624f244f942338d860d0c1a382330eea06f44de438b8d860e3465c83ab02160e2c9e48a04875735940668d78871728bc17e8abe84b7053c068807902f60e041be837306e20e1413b825b1dfe0e2c1a487cf169a010c56393c914190e2e1b9838506fa)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc5d74081807600e410280b720aa1ccc00b801502aa00bc01e8929045e0ddc453888710ba0c24440403d805e12d413b402f809e01340d18015002e00f40ab8081023a14e47928831005e04742a083f910ed04760db8081023a00f4026803900761e4429489d5023e1e8c4188017002a0554026803f007200ec029830d0a8a122c43f80ad0dfa05fc0b681b2823f158c43f4081850a00bc41880430102150443b89990e8215d2040c0811062010c01e86bf050a005c00a887702aa26642ba83370d0e010437c4081807a149408e8285005e18744188017002a00e401d840902aa05ac02282c910a60d44040411d850a227a01ec285113e047443480390076047408f80b70a9e00bc418804d007e00f400a8043038a224432088111e061bc4887886f03f6025c43b81a10b06214c4318351010a0dac1a9820d196d07ee08e811f007600e405b828513324b120d0c2850426018c1bc411d86d206dc0d0811d007200ec05b803110610686142802f023a06840fd88710dc621d20fdc831007200ec1a481fa83430a14017804f009a0144029839f10a104760d0811c850b0dc4418804f009a06dc0d18929002e00541b9836d02aa0346437814701a2083644893b110d1034601e8039007603446af817f1a1507e605b81b682130db40aa40d1807a00e401d8284812b182c0fe402f81a21b4c068809506d221ac01c836b10be0db4458867b00c620ec4418225104a1874027804d007a00bc01d884f014a158c88388150fb60e2c4548365105641243fe8cf1075a07e408491e90346347a04ac0d106da30b442b8831009a005404a803901a20dac42f804f007e00f401d81c506da0da445488b110d60d944278a031106266443c808518e632040bf81a3193d0346106888b01a20d1442b40d1873a0834445885f007e0714454860101a222c433b884f1162217c439883106f2068443383410fda132c3c0854f11121ccc446420d841a0e9442b80d118590e961068345873a217c08e8831009a0054112809510e60d141088017007205544278147083a1df43a48751074a21e44cc8883014a43ac6888c6f04520b4468443a59062013400a8225012a00f401c8085265e31bc1298c8c841b005c00a815504190a563798149052908361068831009e013401c803b0346010c05b439d802e0dcc027839d1162444c082439d873a222c44e439d809e20c402681a30072005c00a815506de00ec021839d016e08321cfc6e310990e76435887302ee22b2142cd731a3e06146e3421384260a14307906683431a240d0438b807e00f49e74387809a014c249903f0e790dd6449839f1139045e093811686cb217c45481d310d50c26052803f00721f5a0d0c03d00760682088c7150e76456c08841a18612068207dc0fb12b605521aecd270306060467c434b8caa0ed40534347a64e2dac0c081791bfd0c4618890d086874ac40f7431b8c160b2a176c2a30cf61f72055c14d092e0a8c1ba86c7015506ee72a8d4b02fe36c207bc4eb0932276485c40af82b623ba043c37f1bad017e02c805d00be021a006c03500e61aec4458009069a06dc00682ed0a9614e4369854f1ef6244400c8a5b07be1b9c5328a8f15ea15243e38fd10fea2b944458365001101ce44580fe801b3dec006857306e606ea006c00d089e21ea006c56d05da1b4c7bd84990d7603dc0f7844504021a5427380af0c3a152c35d8f311e4200c41c3800d11722b4c1bf837d06f60de45588251097201ca07bc6bb001a3dec05782ed1e6215b432891130da6126407b84b509dd03de32880f706fa0bbc4b8837886230e8c7ee42fb80d22d72176c6d5111600c401a42e981aa4a2a0b5c16b00d10b7e2d88070806b1b4c79088d5006a244c7bd8917092e40fc47d81d116ca231447882df2226239216fc20f067e291201ac1d1006a3dec5b240358da623c44458f2111aa1aec0e8892d006a0d34472833f003219bc3f68964858336ac0bc8e4a857f1aec18142b786ae02da12bcdd71c0e05b464d835704ad0a562ad854881ff444c07f4257849202da0edc35708d503fe1b680ff03b508de16f84df21c5076e0048373036e40fc79083711ef624840ac80190d760d5c5d480b705d6004c13587cb046e076c6b88c9b184a2694115807106f611aa0edc1811746359463e837b02de076c25a83fc846f357464589a50f6602140858a4e83b706045b586a31ad906de0db81db06e2047a117c5030015047e0db811f03b7267437286e70e02266a08fc22f1336047c117899b03b606dc462888b001200c481f8365215a25cc4a48089131108be462836d12ce0d240db839f06e6255434186bd12c6076c2a788c506460a8c108913b0c921df44c487510fb615a42b58257001626548828611064e126c3ea83bf0b39076e0db88c5041a266c1178967069208dc4aa8211052a258c89d877d0ea21f6c372899d04ae076a14ac20d133606dc3728371133908de106899b036e0dcc551422f845e0db44ce422f841a266c37281b6841b06dc4458019041a1b9c4ce414b8a7a052a106c1b7118a3c841b68371207e25244b3896306e625cc11b895483b743144ca41b7808a26740098045133a0ba44cb415d80264102068c60b0b89012e0819074808b265c02281b700961b5c068815d0ae6075e281910b172505764248295209a1e7a068c2932082) (ReplayFast.packedGroup 6 0x31c5e483571ade0e6c07f80b500aa31d413f40ff8872117c70784c30219008e03380eb253e385c0118c991baa031c2218bc9076a135c25b8e0b07a6104c07f8e0f022a1e243d2847908e637c421c8fc481ff0f8c92040eb80ce2f2407f406785d2110c1bd82e90886043c01880eb00ce1ab2087c2e9185603fe1ab811681d70ba43278c2b01fe110c08b80cf8c9e00c436e86870aea15c422d853480cf0ba44078c2b088612b41da84b701fe0b640758127064e033c033836307220f2c0f384bd09ae0ff408787170e361e243ca81150762102421c8c2e83cf0ba422184b7064e30ac1da806706c60f2c1c8813d13fa079c25680ff05b200cc387868306162f0c461853111dd0c2e204878f06fa2f4a033c3e909b614240338802819f12b41748c2b08860ed407f845d027a033c1b184db07c6453c1e2845f022f0ff40db40cf85d212b46158443076a03fc16c880f019e12f426288c30dba48fa067c953088612dc19383d3086e00b409380eb006630ac1da80cf19561cdc0658aa5022e299c26b832d11860c2c21d40cf87a600b409380eb0066110c06785ad022e1c6c196830b08590d8e72c816119bd0a0622b836301f60a021cbc47707de29fa185c1f303ee0c2c00389c0851f0f6438d87151f6a0a3c0678caa865b0e9c71443279ca6058466d430b9c4a058465a42d9990e05846c0424f8c520cb421083ea8397038c7d2848a838b036c93b412d825a033c4d54199862a4e8c169415d89be096208cc61d104503fe17787ce80bf4414341841080a30db41b8819902b206dc48881cb21e2126401780ff02ba094434686bd002601442b6800904b20aa402f90db222207742b3824f0f8237ac6f182531a21017e00482c3071d0146135868d02ba09447d68013033205640e590f10932006401780ff036e1af40e286970f82096418582ab00be431408183c10232007c05d80b721b601449c98f9a838b05640db89111c0e43140db81c512de15645778a59200e29f20e5c1990d1a1af4869826b06fe072c1638258839700bc878803102ba09440db86bd05d60ada0e2cac7158a294c8038a76833309ac2b484990d1a1af41b68371004a4e2c86280fd0616017c1e0415d86e60574506860b1f3606640db802f0ad215b45048a01029214fc31c87c71fa20dc41b689f7221e27e20ccc199005d05760ae837306da27e20aec02f02ba06660e280ff03310716445819986e628420aec1b7005e051c2f1834902ba153c2b4856d06e6282450083f30a7e3cda0aed0c50dd200641358371072d00d6108863a805f00bc1cf8926805f00bc01a88dc805f00bc1b9892c806b00d4492802f02ba24b201ac19911e200bc496837111d6182c4628035038a244c1359373121220e448b41c58c1610d42e287c0833300bc1b6892c805f231436b8035125a279c00c802f122643c400c402f925a158425e80351832072c47883ab11d60a8c0cc82d9122e2374145839d0d0a0c9c0e2881d045a18cc18c802f10da120c1df439d873a24948e3864111aa20447818fca875700d460c829da0020c3c3448a7b1fee10320e5c92d075a0a742a785610396244a14ec36911d619ec800869906d6237430283ab21f20b6440a88130c8e0a7414f87db0f5e111411688e512261a1418c83530216292426689250ff24bcc6c483cf0fe23eca1d6c92d06d223ac5b283ad11ca0a7ca0c82d98cf60eac87c8813201e3f0416c90e112250eb61b48b6511d6400418c81b506d6418c8bd835711ba244c2b88a0f0757073c0e9904512490e7e1cf83a5806a29821cfc39f0d0608bc35686bd220a0c7e18f827e873f00d460940498892042c2af83af00910e7601a892a871712a4013438787e615640a687c30c8618dc31e864526710dde23a80f686eb155428f41d583aa1d0c2d44365893e0ad40f7434595de0d0e2ad81b6862305242a4430987ea07f2181c07b1de90b6e878856e85930d0484f42bf91e60ada14dc695077903ee2e980d9047d005600a80fa850b00541884277802a0d0a10cc01505b5084e00a82be804b0054012420d802a1e7a102c015043107ee00a850683670054626406b802a01aa0d1c0151889068600a87f282ff00545f9416b802a1eaa0abc01522f1047e00a917c823b005441a40d1802a1632047c0152229020600a830280df00544004069802a4bba030c01525e1014e00a92b080a3005483e404f802a4332026c0151fc100fe00a8ef2807b00541fd403b802a1fea013c015004d00e600a8060805f00547974017802a12e40808a1e802b06dc00b836d0029005e00a804d005e014400b836b05363c8439e4017802a013c02681a3007a00bc01c803b002e01a40af8adf011e00f200bc02f070d00560178053002a222c39e4015925220c400b801502aa013c02681a3007d014e0298831005e03fc1ba4053807a20c4004802f22261cf2006c00d0ae100fe1b8837301a100f601e8baf005e013c02680390076068c03780b7211a415201ec03f007600f42758053110a157c43f4053809a014c0178491007e00ec01e84eb110a020443f40ad9c32189c6f94081807a00fc00b8015007200ec41380ad0986042c6a680a5030a38440aa836906d6216201ec03d211a013c0268017002a00e401d8157034602da01ec081009e00e401d8053040a02dc82a850f0f0e00f2040c02f0102)) (q (ReplayFast.packedGroup 6 0x8140e4824481031b040408221004d031618c80c481bb153403540c5800a1ac204ed287169a2bc4186822b18bd00161f482a70d8204f4062809d096a037401c81a301c6037c241870f096e0404100815d082e0cbc1a6919701ca0cec798836b0ff200149ec8f24800b4ddc2c38ce91d9e39a40b6800481cb1774110821f0341037615392d90331031605f816a813b4b6404e40bf840e207a05cc61d07d902ce68d818b1add02c669a86271a85028e10b86c10146467419d86510821028e0e293c680cb370474782d71d8500167478eaf19d23b3c03281eb1ab2028c6e08ce91db639a477281250009026e855909d0146016458f409583562ddc58c408f816e4a1a045c37d0039013635e8094803b023c00e8293052e04f4026816b07ce1c44045842f2635022e0478297070a007409e816b009a1c441f382990f7e12b436a810f086e022c02180130a5e08ec2c3887d1d9e39a40b68ce8811f0e140878043003a0e14009808f1e4a0ffc04d83770161026e00e808f1e4a4304081804d07ca1c42047c37d003a0e14009828b05260a6436a806b0932023c23a86d9036e13b45a6864b0171023e1c0810f003a0e14009806b09320a4c36a8019052e0a64047931b0fa62e3c098869f1d81022e2828501009900760db8385021e010c145801d25823f8c25a83570702097201ed2e31fc603bc25c9147007a0984218401d870a043c021801d016e2d841ab407783860ada00ec385021e010c1458299244e02cc77f801d0036100403b860d0426253c1658092807f010c017402b8256026c01f8339066e054c6d4808b1b0200bc0628c872586037428d9149162e361c0cb802b07021b446cf82d3057632f2015c51b1b0e00ac9618ba107ae037468081b10c3a0f1c07286091b6e2e346e184b71ede07d46de88e91b65026e04d80bf007e022c7a48440817f00fc04580bf2841065e15e86df211904ae01f8da917420924643802f018b05b40458d80813700fc6ca8da9013608ac6438e95044e361c05fcf3d0881026e01f8d950116360404d812b018a065c0db409b9b2a00fc0458d81036202fc17b809b018b360468081b703060da41b5836d11a2237446d825304aa19ec16e90111e5902fe01f808b088200fa04dcda902da3cf46438d87261e00ac0f88db70c4e47a41ec83d30371022e2b38c87070a36540778383018a0dfc6d48d9f1a0202fc96c8db703ee08ac04d8759200a1d7c0148d010362022c12d81b99b5e12dc6de40c581aa03120d8c033166d01e603c9370834f0b1c22241a5832a1b6c0b2840a82e3083c07586f7046902e605c860d047d045e18c810f022e1ee41c7411784a20d4c817811306f10276087809c822b0a8c108860103a641249d391750fbe061437a41138c1618b4087c381052e0a6405a86b080bf1af402f410d948206c2083c3f507e103fe7f183b881f71b5c60640e581ca093a075c33f0655033e2ed80fa818f1b041b240998cae026205ac50b0a1a00e2058c37d00d5019e09f8a5e80bb298c6238a6480b705ac358405596121b94583402382e2041a008c14100222c9a003cbc90d821afc4904001800e00040698249244e260489f86c10d7a1afc0a08b2720ca00463728396800f00045e482488007278c37289e080030ba40338bc906ae35bc64c8dd50886001c15c82d1059a377c6fe8003000209bc41b82d5210e008c70b400180ce110c00382cd1bfa0b446ef82b91baa2f241ab8d6f1932000470b8011004707cc0638125006600a492683db1c45004603380011c2e000c2218007059a37f41688ddf03e60ae464c8dd5018e2f241ab8d6f024a00cc01482d504de004400e81a50166035c4e08229004606e470e8735096e1694705401180ce385c6ea8c99005229444e08e230c4a08a41ed87228003000c0338443000e0b346fe82d11bbe07cc5e4835701b2114400082d504de02cc00e81e525a6507a000cd6f08aa38842288e0f098a10e464c8dd5018e049400083d11c45000e0338443000e0b346fe82d11bbe0ae464c8dd517920d5c6b781250066379416b80031c3a0ed400880551c2e11542288e2107fa383c262811305fe1c7202ac05507a612dc705405583e6031c014924c8023069c6b782d703e6375406381250066015470b8011079a0f4c7078e0b09b642f202acbc907d20cc2001cd6f1bca0b5c0f98c991baa031c09280330052000c02a8e17210e09440f4873b0dde0f240584055834e07cc1ec801183aa1c241288eff1be1000e64c8dd5018e35bc0928033005210e40018e0f08a2117c70b8e2107fa0a3c119400780ce32646ea80c708862f241ab8d6f0052004400f801b1e8e04146fe805d027a3874003805b1bca0b5c02a8bc906ae35bc09280330162385c5148037097a0efc70740b197920cc202dc0670886004400d8f471bfa001c082813d1c3a016c6ea8bc906ae35bc058826f05d502c600e8c99018e00a421c80b10046077470b82d508a2000c70740558872008c0018e1708a2383a003c1ed03e607dc6f28ddf000e37c2008c067193237540638bc906ae35bc01480111e8e04146fe8055027a02d40598e1d019e07b40fb8de504ca37c2067c0231c2e185401b8e0e8047049401983d9006e1bfc70784c108be3882008c44300ce2f2407880eb0046382c06780108047019c075929f1c2e37540118e1d1932) (ReplayFast.packedGroup 6 0x28ec06681c6816706dc57d8a0d158e2bbc0828a8880571b34015409d858a027405941d983b2375469681891cd1076659a8b9082ff0a94344830f05ce0bd20a0c141231904162f48386806707b401940dba11a2a92029c2ab0552014c1c9817e80af14ec4ff8a71070e2a7a024c1d30c020122027c345009e09ac587404f836e2bbc2ac8ac680434ae402c81390042143a003c1c5000d008627284b52572036c07184b7086e12b407080570272192c32886a70d061a1434480450c66013c9f48105004207844c780670a6208a2027d2b90d1219443258045096a12dc07080e30c661a24342868301b610dc0ca804f131e051403381b704562a9456b81d9182a2a64311840e845718cc21b810b12c22c0c557822b0f9206aa115cdb70f9a36ba027c0e101c61a0c06d843701aa013c60184b108ca18cc21b80c1114210545574229838a23bc032404fa4e6013c0e288ef12423882113cac7160628342248ad684431a8c669421f979a095a109c60b002618c20b5c13d02d507560ea8ac683770d740dd421181860b04703420f8d7e0e2c13b40558c0219fc97c400d801a0152001c00d00050046006801080cf00340334207801a32f2102c00d129d06a600681a8812700340494201801a17e202ec00d00b907e600688e083eb00345d941f3801a30a20f8c00d0f8107ae006938c83d3003487941e7801a1b620efc00d248507560068b4281f7003407d41d1801a2cb209fc00d027d071600685868373003434b41b1801a1f4a0d5c00d0aad068e006877083430034536419d801a3f3a0ccc00d1619065e006889a831f003458a417b801a2a320bcc00d15b505de0068ab282e300345654165801a2ba20aec00d06cd054e00689e0823700342a6403f8236054c0be803e82a732240bc8c9a82970ad401341418b8a174c1af82cf08b204d609c85671f06092a011c00d02822c9c3718022825704ac5d58169167904ae0b2812a826335740b48c7e825705bc59c40079fc6001a04ac0010db5013e02786c106ae07e2027c00d009e193c29882a7070a0dac1a9836906da0e0c3e7916b067608c447785d30bba40f42b38469086602542c382c4809f0abc1a9804e806700cc0938ae082070b9409a831c812f0a04139409181220ac482780968077040c0fe80ff043a086c01d410f826e043a092c24d0609041e9ba856b0d1601ca058c107086500f601786d7007a298c0898a5f097a12fc510811314be1a0c9ba84bd069e02c4341800b097e1af4009812506f61ab2092c31f071d02c60898a5f06e60e147d2911116560dfc0ef80b0822b1a5412c410fa1c61a241d041038042006c07e803a81db17dc1518ff9022a074c076876a806b00d400c40ed8c465072075c0350e022a5a06fc0df0ffd039629f81491eee146206fcf2725bd03761c280a2817f09043f140358dce00f43748a9707121b9c01e8a9706e2288c60981b70dd2051c01a90c506e62c1c9d48b32806b1b9c01e8c13152e01440db81470d720c8c3748adb06e2288c085867300164bcc01a856b15e6056405f869b1ad900d6373803d152e01441b88c130a9e06dc51182a3028e1ba456d810b15960dcc01a8b328157155434086b301561b1405f40d981aa3b7460040c586e627e205fc2a3092e3cac1ba8497273d02760c381891a01026e18c8089801a2b22043c4d305350116076817b25e50036369800d0112021c01e888b0e0219bc0228a891ef63c8481f8a7d139229c401780850012056449083430a92326c37992c9102e3ebc87c89f8808b021c01e87010cde00bc0228f7b1242026c5778a3701161b4479082c906820a8481f853913ae1df48eb8aa9041e2b041718bfd08322baa04dc03d008a00341b786d1007a0d0c380866f0a72152c04d8811206643e42e0818f13e5026e7cc8f0306220b24516400d801a1b4c01e86d70e0240fc1ef400d836e00bc3699113007a1b5c445800d01362adc96f8f7b0efe0a5452c409b801a1b4c526400d8da6444c01e86d70e021aec0bb8a2505fa00bc7bd8921001a29f40ac83431bfe0e0c1bd825681133dec35d834d060e0d84017803d0dae1c0444581b711de24840ac800d05be095a043c7010dce00f601e802e807f060463e403d807e00f420486d3151e3dec0db8c0915ea021c587911301163c8451f93a113c62a140b880eb041e052c580877d0bea11ba043c03f1ef62bd43698a8f007a3c8404489e2801b3dec0ac800c80e70dcc135861707fe37e4012809b236a06741924063810e381a01ec03d007f01cc0e8403da07e2ad201cc0050c660076045802e800b4b641b58039210e0a9c01e8fa7007e0da49798f3106da0314002857500d6486c031802f003a030404e40398906120405f8103007102fe15380d8807b3cc41b6803f000a00f423e92d901b9023e18b8315007100f61b59087007e0db42b8836925e63cc406282a7007a0cec047838515b100f61b59087007e0db47988005054e036401e83170706068c06e403d807e0db42b8836925e63cc4002827b25b201ac220803d017d036686d8198817f15340db85870f2100fe1b682a7000a031408180bf01be038c06c835b06760da47ef803f250e188418080e681bf040c15380df20ea066206fc103054e02fc19d83691fbe001401c83e507c2120427585730a4a42e205fc103054e085c10f8ad9017e))) (q (q (ReplayFast.packedGroup 6 0x6dc044809b8bc6026c5128a790cd20392044c51102b206dc017814902260024031402b805e06dc0fc80890ab61b94371853f029200645128231149a00ac26741f9847e03ac11f81f9011508fe547823f147d07e60db802f03f214fc288809b0a9e2e4c477423f836e00bc0fc853f02921444164809b1fa24ddc405858303222ad211dc1cf029903862f785a0801f0384007408b8c3a022a11ac4a7001d05060a0800e813f027c00740918122003a002c005001d08ce18d800e81030204007404d809a003a01cc039001d01e603c800e84630a7400741138226003a008c61d0021045e08b800e840f187410342298b8a003a113d031001d084e497800e8407187418941e383c6003a0ffcbf1001d024e049800e83f7084c00741f384da003a0f5c41f001d032e065800e8087010c00741e9935e003a0f3d03d001d078630e850883ab2e0c00741d383e6003a0d9c1b3001d06f630e81ea836b4f9c00741af8f72003a0cdd3c3001d06668e3800e81a3034400741939f5e003a0c8cbb5001d05fe9b8800e82e74bf4007416ba34a003a0afd189001d0546788800e829b4114007414ba0a6003a0a1d001001d04f67d6800e820b183c00741038c1a003a07cc60b001d035e243800e817711f400740b3890a003a055c631001d016e316800e80af18cc007404f8566052a00ecd971be6061469d400f80b60db400781b7003a016c1b88a5f033202ac544400f95ae016c35e81b7003a14440cc826b06e6015c027869306e2140c831910b088a0e0c1bd8103001e242c05d81e90199013e0cc804f0d96016c1b9826b036e007456383871419015e02d837304d606dc00e851103321b2402b90890165013e0db801d0a22013c0cc809b829a026a065c6bd084d02fe32881ae816b193c1a5409f8026410204dcf35065216f42a9405b961e06dc00e8199005e016c044c1490a7e156c884405b819600bc0db8a5f003a156c36b81990a7e052439685eb0ffe00ac85b8a390452026c1b58ad70f360782015c55b0b7216ec47c401d836e016c04480b515de007477a8ad7211a153c0a28545180a2b1c1b68a8906e606f4506401d805600bc08280d70332007400c8661011206dc07c8a8880b7007405f402ba236016c00ecaef093606dc00e80b501120b541b6802b187e057c0ba8c0f00de0dac20280bb25e602da015c02b27d2004c00e8aef02a200ac7a38441003900ae05a8ad7003a2bbc24d836d06d6078400e82af0d0a0dac5778323101202240db810b16060b540da917b016a0b9c1a9819903a6363c6c5815f0055007654481b7003a2bbc1b98551016a2bbc341808905460b541168227035e18442cf401d81162c3c04482a315de02d40cc867b15ae06dc0858561005e0d24887814723ae1da42e3877f1fa21f7400e81d503c20bdc0e787291032065430d81930c82004c04f8b03071e4f6c13a868502ba06fc1dd85a281372d1c04d9062816b43c402880be811302d452f8371011104162a181988113297c87b8088816b02d457740d7833217a40c8908915f502d652f8ad7005e0dc435f849b016a28e40db8b0f0ac219e405f8321055a2a244da836f141902fe02d8b0e816b0704123808880d7004c1c740678026231a02dca190331011632586ac803b3c3439587250b864baa009c01d00260224035837d0702011402d836920c6035a02dc38106fa004c035804503c206dc044806706f207fc3e781b5017e1ac4044819b0d0e1a140a180b5096a042c0e9802f1b1a362c0b98c80808b016c009836f00ce099c131826906d60a1c14481b7011201ac1be83810d62066c2ff931703f604f43258045016a050c082810b096a03bc0b5857501822c4a0b5c2fb0f161194296915c80b7004c04482870702016c1f6882304be09a4035816b2202192c18440d786f2029c0bc817e816b0034581408b84522a3a035c06b0026022a035c47500d6138405a81b706fa0e14066821101ae099c77f92d708be49142308a930f3207f2035c4e1016a06dc009837d070a273c0f38b4d0ae214948d3806a83cf1384278925714f507860e88a0c82f3207424740b583ce06e41be8381016a085c3e2833b02db1d847a740b583ce0a4414680b4827b04f43df4167854e0b4a05fc203017d050e56b8129a28a05e2065c369045101be1bf806e806f032c1084029821209244d180f3096a0d5c0db803f0f9600a425784b91dea45b49b6843108f641a41fb805916360e54094892106f60dcc1a388ef03ee387c6b880371c2104a625c916d26da0dac23d410986fe03ce065835705d208440db40cb85d20cf412480cb0462110a065c2e9067a032c03a80ef02aa12547a4810903c1032e04b82e904660cf41248167046a05b45358dd1019612e425a89b9028603cc09484c109f226ac3db84390f2e27d423c8424846b0d5c11a416785d20d5c1248167046b00fc0db423385d20cf41ab8249174608c603a80ef02aa273c9e381e70212078424a410980ea03bc084416197d62f340b08b58821f46640878a728457418c549422991be05ea045c02f0116022210ec023179906862b180190dc605c20b2c00b022606840858164843729c45528a4f0216171a0f6c37f0675038607180e083c300e404d40e181c22ff20e3d33d22f6163a0dfc21b043a083a039c56b00e504161c281b705061f3c0df81f1019b) (ReplayFast.packedGroup 6 0x12423a81b7008a025422180b7034a04c41bd802f006206dc00590f1131e05943f5404588ea01240dc802f036e12d404d8045019a02dc0ae837d00620dec1128ab113761a641c681cd011207dc56f84b9089e2dcc56980f5005a42847b8825105aa128c1bc40458136012425a8475037206dc02f854f0186005408d809309720dec1fa8431012e011401a409b8092026c02f82eb0a9e00541b99376813701240178475037206dc06680b702ba0df4018837b0112026c56f40898226022204dd2a109464b12044c23103320de202fc01b009200bc02f864b0caa1af435f81610ae600c4549845f0a0611d4277405f809200bc02f80151186004c08d80970051017e00d802b86fa00bc024805f0055018e118821306f100ae4168056803701240dc802f036e006c6e681470055017e0d68239253d006e01781b7009206e423a8211019a00ac0358013028e3d1c5dc8deb0036092494f810d0c4e015a02cc049037200bc0db8443010611d412480cc809306e41bf8049036e01640c4818b08ea359202cc1b906fe012402c81b71a22061c23a8cf6809301240ca81b900c6016402481b9036e0dfc6a4818508ea36aa02cc049005e022402c809b0d7a1afc10e405980be016402483850136173c2ec86bd0d7e02ac10280bb26ed026e0248109005d022606a92b907061ac202fc0d5257201240178383037200d494680450112026c703815d00be0e14056409b8706035495c8035251a012404d911101b218649bb409b8706035495c8035251a0124a028f331f4a083447740898112501479980108113444406c86190021017e83a80b90232115c170842280b30ba402f8059009200bc0db838508ea4a2c04e80e3036200d4039c1d502d5017e024927280b304e41bf81b9070a0e0c03881b720ea418c53d911d00be01640c9807280e30e0c8318020809300bc1c1800900920dfc03884a300e700bc0dc8071070a06dc1bc808b028e37ac3138e01257a29ea038c23102260de2024c37f005e00247d290db070606e40db804900e2080c95e8ffb06e60dbc630808b027e04a40a3810b1ac901c6024802f06e60e140dc81b70116051c6f586271c01016e6cd8df7030a34fa02cca750c4e1db2028c00b032e3fca024d2d9032500f625180348057002c0bd40158d7e00ac35f81b7056e0df40ba85d124e6303c77a86bf20da41a423d805908ea12d4250837b06e60dbc13781d5018204fc00a81bd00d900ae01780f3037206dc03b843f02fa076a005c01500a200ac0058a7d00b61a0c9ba8a7714f206dc1b88373007a27e40248a870c2208b405f859e80b70054028800b14f200ac53e802f036e002401a813d218a1a3c54380c5149a01240398a7680170054028805b037200bc0db814700e2002c07c8089001204f4862868f00e60dcc009809b0452057204dc1b71c0e2d9c278909d03ca36ac6a4819f116e042c5024089802a044c005c01500a2002c01a86830d5101c60db802f028e0054028805b037200ac0ac8a3715a20a841b88a59221e1dec038900f02261a0c1179359128101c6004801905fa381c1bd8dfe802b016c0dc802b005e06dc038801514fa244457a909f0dca3f4440c8641013e2bb200ac02f00b601c40db8015151e022c6238231149a241c044876f013629c42c187ff101a19048838a8714ee05340a881cf1f8229e204dc015011602c2044c231149a06dc40588190b06441c538819114ed005601781b900b601c404d801501123f44405858301622ad2044c089036d02c635f802f211a151400490f101b5005601781b900b601c404d82a1036e051c35f8035002a1a1c344868515ba299458482c9021603b43bd877f1fa207448078729101625040c6858305ee065455a806b211a05741708574802b00d42f186bf0cd206dc11692df1fa2202c2c186cf156a14e41fc908d1dea3a6487880fd002a15d43f2807b0161026e0db81470cd21b94623909f1fa2202c40c85830c82026c33d8231013e297204dc641188e1b9435f81b7206616e4367853921e2026c84680db80f215d204dcaad046208ec10d4071836e289451f8147040e311c1188a2105da089c4f9405b8a9e00ac01781b700b614e42a08071013642347928aa507fe157c54e409b8a72153c01781b703622b44477855f0d7a068c03c8f33006901c6017805b0a8214e42a781b90056014406f8071013606c457a93770dca0642038ca3713be28b202dc54f037200bc0db805b00a2037c03880db147e158c51840dba6ee153c04dc1b7211a075c623809a80e301440dc802f036e01c406d8a3e81bf01442a78a8f00e32e4c623405b8a9e00ac0db805b14fa29e42b0855f151e29dc862807280b706e4015802f036e01c42b0805b147e030406dc66901b6178c06f86ce81b706dc0c8809b956a160c3ff8f270113107486a8a1306de299202dc1b70abe153c0dc802b005e431402d8a3700e628c202dc147059219a47e8880b0d9e178c07c801300b501c62a781b715a228d40388fd11016160c06d4071828e427a015c02f036e00ac02881b900e2153c2ac8555157a28d453c86691e6600d40c885bf154a3f4440580e080e302240ca81b9005601442888159005e14fc0db81490136002401a80191c42381c009811b03d605741bd823d184a01c204dc53f036e026c0894089837200ac028802f0a7e)) (q (ReplayFast.packedGroup 6 0xdb400482a703da04e483a80eb03cd00ae1c180710d6100a6006813f040e04a405081d0804b02dc5b384ad01de01a2011c15900050086992830d0302060c636401d836e0dcc009801d0dba4234346836d0d061a3c24d810700064274278801f00420dec0118c4324e20972011c1d50a5e12d412e4021803a1a0c1b6800b0dba000c00f868f0d1a13c41b98107213a004c07c806b062e02ac0db8025005e4234633927101ce06dc5a6800b0202055c23381a8803f004c96c81fe803b1af424d801f03de03e4010800b023a091c15482ab009a0074142802304ee088c1d183b700760e642b481e28047007c24d86bd01f20344010800b023a013484481ef00f65024030802f0086072c0fd4021893607bc06382b3066a086420281fc803f008c24d86bd05720abc08e801f00520084a048753250614dc77a802f036e04841048407096a1fac021837305d24a2c86d8567039600ac05e873f113207c402d876d011a2aec74280331b4d008600f8047093604f42b48525004212ea023c029027a00bc355804280531af424d82c303dd007e24d811d003e12e4941401f8d7a126c0f7802901f21b84023801f075200bc7d290510085011e24d86bd03de0aac1578154807b07dc092402980a60c0c119401d89361a2c07c86bd267a071c8448f1f03de0e8c00e90fb013209dc08e81bf05f209c403f401d8d16066411a4011826e08dc01e82f30741000e00183570d82002c008804b036e2d8435e8079003a44fc043401d80221b0403c8451003a24845e6401d80221af432a864b00f206dc45d88ef09d2001c05d8a67096a020a008c6bd0bb2173c360800300f224845e68bc111de4ddc25e84390d6a118c26e8bc500c62eac0968409000f046c00340038022000c005804b00220e140db805100220e1402b4011800601e40db80b700260074014803502b600bc03b88ef0022025c056402980da1af400e81b7016e01e40169255074a00d40578160803b004c0db8079003a02dc0148047010200b492a814b010f00bc9bb81608103011c036c00300f206dc0178921043e2e1c0c08baa808f06dc05b8097006f004c02b40298d7a025c0fd401d82360202001c6c100f206dc1b480030932004c1b5801d016e092401b84eb278a011c03683fd005e00a408d406d8a72071407b805102fd00de36081b7003a02dc1248369000601e4043803707fa12dc03640878d8206dc00e80b704920da4001836b00f2421c06784510cba0cec533819103a602060e283fc806f06dc05b8249002601e4017811b096600dc9f883b314ce07ca00ec079036e436c7d282e9003a4af408f84b5096e0274036c437038900761b4800306fe004c0db9125067604e483a805103cd000e36081b70006007405b8037005d00761b6800306d6004c8b5807911de1b040db90db07060774174801d2516038c03681e706761944153841080db04fc313806c80070d4c1be802d00f20db436081b706d60dfc05b82490102000c08d81e905d5020603c88ef036e0afc017407982ea01e41c28087010206dc02881d480f3021c1ff8081036e02dc4fa805100f1021e1ff906d010d02261b4800a810f0fe462181b720ea02dc040c6bf06ad01e683681d4800706dc0e882e70f9609e40014077822612fc01140638266285202fcf9125ce02049bb404986d20124031802d00d64f5c360805f0a9e004c9e3836d042e00d404887a326ed018e016805f0a9e037202fc013009200bc0db86c1005a002405193c7049201dc7a78c4b04f501667a493e90881014645088af030e2582024c03506b200e2016c35f005901161b782a50912029a01ec087046d00b61aa800a8057002c009835f027204d483a81e680470db4005401b93c6311c0a940058666001200ad08d1509002e00593e9001600547a4806a802b002c00a802f02da002200ac00b01de4fe47a78123234e3d2423a8015036e254472180e706fa12e45588af1037607dc01683d5036e039c2268050802b32fc005c01b007a002c0ae8243004601240158015036e248423a87cb15be189c5e08248807b008c024802b002a002c017803d008a092447981e10d7a23bc2bb8034808b06dc024802b08ea02da011c04900560054005802f036e004c011803d00b2057411e8045038a034c0ec4045807a06dc0658429036a44fc9bb81c3057d00f6215811a8047012401e806b009200ac00a800b005e06dc0ae821302e6066c9138379020602dc178823126ee008c1008df31a3a094c6f3403d86f6006a015c00b003605741218049005e06dc23a802b007a1af40fd824915bd00f60188243036e00f41248adf00c500f6018854f036e192c32a86bf152615cc28184ef08be206a015c475003600bc018800b02ba08f4015803d0c96195435f8a930ae6140c22784ee807b002c00d815d047a00ac21e814f0ba2114c8a6857280571af436f843c8017012401781b708ea011422180950256002c01580b7007a00c401fd0f10ae900f623a8049036e004c05b802f0dba00c4089827f01722b7a015c00b005e0124022844302ba089423a81b7012a04ac02f82eb005609441418015007e1f2c1bd826f06e605a40b780c9068e2dd46e388ef1aba09f416b84bd024e04443ab400b805e012423a81b7008a025409584430112017c015801506f6002c0d8819d00f200f40c74089805e) (q (ReplayFast.packedGroup 5 0x10c005800d02861a0c25a86ad03de0b0c10a400b8002000c004800b001a010c25a81b3007d002e0068036801300340d740018012159c00040098012007c006800b00050026006800902be002e87880428013003400e80030032010a002c11300850006006800102fe001409c8385251641d40394005800600342258043003a0b6a000c00d0006003c00081b1003a4a0c4c78405080600142218043034e1114027800a800b00040d89283001a04e41c2907503a9000600387cf036e0254000838506fe2e7427f800507062de40058011001201c43824011825e0ae400680090d46045c01e400d806a0044006836d0d0603a400b4011801a210400d8011003f263c001401b801a12d4421401980ee15c200bd10100150046008800d24c21ac2008d1a7001a0d4c1be850308ba12d400380e901de051419e81b71fc64fe40b18951008215d433683790c3609d40e7813f011600442e3400d80560034033800a801b00ac035836d0d82001c17b831902763d247a3827f036e0dac07886870d0a0744103813f00520cec006829f0c46082c02a4011827e042c09440078112005c09c836906e2159c83a801102b2000c2b9857109320a6c2ec8007015210ca008c08900220c1c35f899106ae0064344804480330da4004401780220c1c035401186fe00441b4800b060e006c0db83690016000c0ac8b67266e3f8c3448a730382043c107852700ea0092008c03106d20c3c344800b04560a94880801106de07bc17a81790169003e35f80068013003c00b8379001206dc02e8035001600640fa81df01f60d2488786611fa2202c00f802107be035c059808f251601aa010c1ab2205007e01a81928037003c004806a802f00d400a801f0085005600e8022801f0dc401a8013001e010c94580e300ad003e00c800b006a000c0ac908d0282006c0f8800f010a2a146238176801f000c0058035054a3f8c08a814102b2423497f8307001e01ac66485b10441003e001800b006a3f8c0a08159211a4bfc24d81b705de0dfc010810127f1002601680350062000c869801d0036017400c81f503be423407d866107be06ac9dd400586fe0e0c0048167000a4fa4001400986d60da48bd8005005601241bf801306da0024791806f280605149f4802f25163d04157866d0ace065401a801b0402003c00a819f06a2063c7508170802b006c0d08acd014a063c00a835118ed002609c856706d21f3c1b5917b000a00ac024837f0706004c1b6800321b63e44971805920ea03bc0e4802700fa00247d481c5006a017402f80648013005c08d4005805600d401780330056004c004800500ad00ce017802b0026) (ReplayFast.packedGroup 1 0x5e000c00680090002001400a4001801a000c003800101de0de408280fe8007003400083330072004c02c40018002000c257800d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31157 : (runProg 6 (evenMask 217) (s31157,get4 s31157 0) p31157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h48 h64 h74 h78 h79 h95 h96 h106 h112 h116 h118 h122
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s31157 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1004 68),(R (R Z5261 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1913 117),(R Z6394 u116 116),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2819 53),Z7356,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z228,Z4540,Z228,Z228⟩,⟨(R Z1208 u32 32),Z5563,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2062,Z6751,Z2062,Z2062⟩,⟨(R u57 Z3015 57),(R Z7576 u116 116),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R Z4845 u78 78),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1418,(R (R Z5842 u48 48) u112 112),Z1418,Z1418⟩,⟨(R u106 Z2270 106),Z6913,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3357⟩,⟨⟨Z712,(R Z5010 u79 79),Z712,Z712⟩,⟨(R u96 (R u95 Z1637 95) 96),Z6092,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7198,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3954,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R (R Z5320 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1954,Z6474,Z1954,Z1954⟩,⟨(R u64 Z2876 64),Z7392,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z289,Z4676,Z289,Z289⟩,⟨(R u57 Z1242 57),Z5660,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z6781,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3070 64),(R Z7650 u116 116),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4882 u78 78),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1444,Z5860,Z1444,Z1444⟩,⟨Z2322,Z6934,Z2322,Z2322⟩,Z3443⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z5043 u79 79),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u106 Z1743 106),Z6220,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2662 u116 116),Z7245,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4080 u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1114,Z5407,Z1114,Z1114⟩,⟨Z1995,(R Z6562 u116 116),Z1995,Z1995⟩,⟨(R u57 Z2922 57),Z7440,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4742 u78 78) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1313 u10 10),(R (R Z5725 u48 48) u112 112),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2196,Z6823,Z2196,Z2196⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7723,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4900 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1506,Z5978,Z1506,Z1506⟩,⟨Z2368,Z6989,Z2368,Z2368⟩,Z3503⟩,⟨⟨Z897,Z5086,Z897,Z897⟩,⟨Z1814,Z6272,Z1814,Z1814⟩,⟨(R u53 Z2728 53),Z7287,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z4252,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1158,(R (R Z5491 u48 48) u112 112),Z1158,Z1158⟩,⟨Z2023,Z6678,Z2023,Z2023⟩,⟨(R u57 Z2947 57),Z7476,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4783 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u95 Z1368 95),Z5804,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2226,Z6870,Z2226,Z2226⟩,⟨(R Z3258 u128 128),Z7834,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z654,(R Z4950 u79 79),Z654,Z654⟩,⟨(R u96 Z1539 96),Z6038,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2420,Z7176,Z2420,Z2420⟩,Z3551⟩,⟨⟨Z967,(R (R Z5176 u48 48) u112 112),Z967,Z967⟩,⟨(R u68 Z1851 68),Z6326,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2754 53),Z7321,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1018 u116 116),(R (R Z5285 u48 48) u112 112),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1924,Z6418,Z1924,Z1924⟩,⟨(R u117 Z2833 117),Z7372,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z250,Z4616,Z250,Z250⟩,⟨(R u96 Z1216 96),(R (R Z5568 u48 48) u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2077 u112 112),Z6761,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z3029 121),Z7594,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z499,(R (R (R Z4852 u48 48) u78 78) u112 112),Z499,Z499⟩,⟨Z1424,(R (R Z5846 u48 48) u112 112),Z1424,Z1424⟩,⟨Z2278,Z6918,Z2278,Z2278⟩,Z3375⟩,⟨⟨Z720,(R (R (R Z5029 u48 48) u79 79) u112 112),Z720,Z720⟩,⟨(R u96 Z1644 96),Z6174,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2582,Z7216,Z2582,Z2582⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4004 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,Z5338,Z1088,Z1088⟩,⟨Z1963,Z6494,Z1963,Z1963⟩,⟨Z2895,Z7419,Z2895,Z2895⟩⟩,⟨⟨Z303,Z4704,Z303,Z303⟩,⟨(R u121 Z1270 121),(R (R Z5680 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z6788,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3099 u116 116) u122 122) u128 128),(R Z7671 u116 116),(R (R (R Z3099 u116 116) u122 122) u128 128),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4886 u48 48) u78 78) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1471 u31 31),Z5866,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2330,Z6940,Z2330,Z2330⟩,Z3465⟩,⟨⟨(R u65 Z840 65),(R Z5047 u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u66 66),Z6234,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2670,Z7253,Z2670,Z2670⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4096 u48 48) u79 79) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1125 u118 118),Z5416,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2003,Z6614,Z2003,Z2003⟩,⟨(R u57 Z2929 57),Z7449,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4747 u78 78) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u74 Z1322 74),(R (R Z5735 u48 48) u112 112),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2212,Z6829,Z2212,Z2212⟩,⟨(R u64 Z3172 64),Z7755,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z603,(R (R (R Z4914 u48 48) u79 79) u112 112),Z603,Z603⟩,⟨Z1510,Z5990,Z1510,Z1510⟩,⟨Z2382,Z6998,Z2382,Z2382⟩,Z3531⟩,⟨⟨(R Z913 u66 66),(R (R Z5108 u48 48) u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1818,Z6280,Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z7295,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4344 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u95 Z1164 95),Z5496,(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨Z2027,(R Z6694 u116 116),Z2027,Z2027⟩,⟨(R u57 Z2953 57),Z7483,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z387,(R Z4798 u78 78),Z387,Z387⟩,⟨Z1375,Z5812,Z1375,Z1375⟩,⟨Z2236,Z6878,Z2236,Z2236⟩,⟨(R u64 Z3275 64),(R Z7840 u116 116),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z661,(R Z4975 u79 79),Z661,Z661⟩,⟨(R u96 (R u95 Z1580 95) 96),Z6046,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2439,Z7181,Z2439,Z2439⟩,Z3575⟩,⟨⟨(R u4 Z973 4),Z5188,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),Z6338,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),Z7332,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1038 53),(R (R Z5296 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1935,Z6434,Z1935,Z1935⟩,⟨(R u117 Z2843 117),Z7380,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z264,(R (R Z4656 u48 48) u112 112),Z264,Z264⟩,⟨(R u96 Z1222 96),Z5582,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2081 u112 112),Z6768,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z3039 121),Z7633,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z517,(R Z4857 u78 78),Z517,Z517⟩,⟨Z1429,(R (R Z5850 u48 48) u112 112),Z1429,Z1429⟩,⟨Z2295,Z6922,Z2295,Z2295⟩,Z3385⟩,⟨⟨(R Z730 u31 31),(R Z5035 u79 79),(R Z730 u31 31),(R Z730 u31 31)⟩,⟨(R u1 Z1663 1),Z6186,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7228,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4024 u48 48) u78 78) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,(R (R Z5366 u48 48) u112 112),Z1098,Z1098⟩,⟨(R Z1973 u118 118),Z6518,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2909 u118 118) u128 128),Z7428,(R (R Z2909 u118 118) u128 128),(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨Z323,Z4732,Z323,Z323⟩,⟨(R u121 Z1277 121),(R (R Z5690 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6798,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R (R (R Z3104 u116 116) u122 122) u128 128),(R Z7683 u116 116),(R (R (R Z3104 u116 116) u122 122) u128 128),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R Z4890 u78 78),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R u95 Z1475 95),Z5872,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨Z2344,(R Z6944 u116 116),Z2344,Z2344⟩,Z3471⟩,⟨⟨(R u65 Z854 65),(R Z5055 u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,Z6246,Z1787,Z1787⟩,⟨Z2681,Z7269,Z2681,Z2681⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4120 u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,Z5449,Z1129,Z1129⟩,⟨Z2010,Z6634,Z2010,Z2010⟩,⟨(R u121 Z2938 121),Z7463,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4753 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u74 Z1331 74),(R (R Z5789 u48 48) u112 112),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2217,Z6842,Z2217,Z2217⟩,⟨(R (R (R Z3205 u118 118) u122 122) u128 128),(R Z7764 u116 116),(R (R (R Z3205 u118 118) u122 122) u128 128),(R (R (R Z3205 u118 118) u122 122) u128 128)⟩⟩,⟨⟨Z644,(R Z4928 u79 79),Z644,Z644⟩,⟨Z1520,Z6010,Z1520,Z1520⟩,⟨Z2412,Z7024,Z2412,Z2412⟩,Z3540⟩,⟨⟨Z922,(R (R Z5131 u48 48) u112 112),Z922,Z922⟩,⟨(R u4 Z1828 4),Z6294,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),Z7301,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4412,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1174,(R (R Z5525 u48 48) u112 112),Z1174,Z1174⟩,⟨Z2033,Z6716,Z2033,Z2033⟩,⟨(R u57 Z3001 57),Z7502,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z4819 u48 48) u78 78) u112 112),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u95 Z1384 95),(R (R Z5820 u48 48) u112 112),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2240,Z6904,Z2240,Z2240⟩,Z3331⟩,⟨⟨Z668,(R Z4994 u79 79),Z668,Z668⟩,⟨(R u96 (R u95 Z1586 95) 96),Z6062,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨(R (R Z2450 u79 79) u112 112),Z7185,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3583⟩,⟨⟨(R u4 Z982 4),Z5192,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),Z6354,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),Z7339,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1059 117),Z5307,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1946,Z6456,Z1946,Z1946⟩,⟨(R u117 Z2847 117),Z7385,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z277 u66 66),(R (R Z4664 u48 48) u112 112),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R u96 Z1228 96),Z5586,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6775,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3052,Z7646,Z3052,Z3052⟩⟩,⟨⟨(R Z540 u79 79),(R Z4877 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 Z1433 96),Z5854,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2318,Z6927,Z2318,Z2318⟩,Z3425⟩,⟨⟨(R Z780 u48 48),(R (R (R Z5039 u48 48) u79 79) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1706,Z6206,Z1706,Z1706⟩,⟨Z2635,(R Z7236 u116 116),Z2635,Z2635⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,(R (R Z5399 u48 48) u112 112),Z1105,Z1105⟩,⟨Z1977,Z6550,Z1977,Z1977⟩,⟨(R u57 Z2917 57),(R Z7432 u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4736 u78 78) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1288,Z5704,Z1288,Z1288⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6813,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7693,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R Z4895 u78 78),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨(R u95 Z1487 95),Z5968,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2348,Z6978,Z2348,Z2348⟩,Z3495⟩,⟨⟨Z885,Z5074,Z885,Z885⟩,⟨Z1802,Z6256,Z1802,Z1802⟩,⟨(R u53 Z2721 53),Z7280,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4196,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1153 u31 31),(R (R Z5481 u48 48) u112 112),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2014,Z6654,Z2014,Z2014⟩,⟨(R u121 Z2942 121),Z7470,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4764 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1363 u31 31),(R (R Z5799 u48 48) u112 112),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2222,(R Z6846 u116 116),Z2222,Z2222⟩,⟨(R u64 Z3219 64),(R Z7810 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4933 u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1531,Z6020,Z1531,Z1531⟩,⟨Z2416,Z7031,Z2416,Z2416⟩,Z3546⟩,⟨⟨Z941,Z5168,Z941,Z941⟩,⟨(R u4 Z1836 4),Z6310,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),(R Z7305 u116 116),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4508,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1186,(R (R Z5552 u48 48) u112 112),Z1186,Z1186⟩,⟨(R Z2056 u48 48),Z6727,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3011 57),Z7526,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4838 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1396,(R (R Z5838 u48 48) u112 112),Z1396,Z1396⟩,⟨(R (R Z2264 u42 42) u48 48),Z6909,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3351⟩,⟨⟨Z706,(R (R (R Z5005 u48 48) u79 79) u112 112),Z706,Z706⟩,⟨(R u95 (R Z1605 u79 79) 95),Z6082,(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7192,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3591⟩,⟨⟨(R u4 Z989 4),(R (R Z5228 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),Z6374,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),Z7347,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),Z5264,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1914 117),Z6402,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2820 53),Z7357,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z243,Z4548,Z243,Z243⟩,⟨(R u96 Z1210 96),Z5565,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2066,Z6754,Z2066,Z2066⟩,⟨(R u121 Z3026 121),(R Z7586 u116 116),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R Z4846 u78 78),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R Z1419 u32 32),(R (R Z5843 u48 48) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2271 106),Z6914,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3359⟩,⟨⟨Z714,(R (R (R Z5022 u48 48) u79 79) u112 112),Z714,Z714⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z6094 u116 116),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2560,Z7199,Z2560,Z2560⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3958,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,Z5329,Z1070,Z1070⟩,⟨Z1957,Z6478,Z1957,Z1957⟩,⟨(R u64 Z2877 64),(R Z7393 u116 116),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z291,Z4680,Z291,Z291⟩,⟨(R u57 Z1248 57),Z5661,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),Z6782,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3071 64),Z7661,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z546,(R (R (R Z4883 u48 48) u78 78) u112 112),Z546,Z546⟩,⟨Z1447,Z5861,Z1447,Z1447⟩,⟨Z2323,Z6935,Z2323,Z2323⟩,Z3456⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z5044 u79 79),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u106 Z1746 106),Z6221,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2665,(R Z7246 u116 116),Z2665,Z2665⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4092 u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1116,Z5411,Z1116,Z1116⟩,⟨Z1998,Z6602,Z1998,Z1998⟩,⟨(R u57 Z2926 57),Z7441,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4743 u78 78) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u74 Z1317 74),Z5730,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2198,Z6824,Z2198,Z2198⟩,⟨Z3158,Z7727,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z592 68),(R Z4903 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1507,Z5982,Z1507,Z1507⟩,⟨(R (R Z2374 u42 42) u48 48),Z6995,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,Z3505⟩,⟨⟨Z901,Z5087,Z901,Z901⟩,⟨Z1815,Z6274,Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R Z7288 u116 116),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3738⟩⟩,⟨⟨⟨Z175,(R (R Z4288 u48 48) u112 112),Z175,Z175⟩,⟨(R u95 Z1160 95),(R (R Z5492 u48 48) u112 112),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2024,(R Z6682 u116 116),Z2024,Z2024⟩,⟨(R u57 Z2948 57),(R Z7477 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4791 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u95 Z1372 95),Z5807,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2232,Z6871,Z2232,Z2232⟩,⟨(R u64 Z3265 64),(R Z7835 u116 116),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z655,(R (R (R Z4959 u48 48) u79 79) u112 112),Z655,Z655⟩,⟨(R u96 Z1541 96),Z6040,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2421,Z7177,Z2421,Z2421⟩,Z3566⟩,⟨⟨Z968,(R (R Z5177 u48 48) u112 112),Z968,Z968⟩,⟨(R u68 Z1853 68),Z6330,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),Z7322,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z5290,Z1023,Z1023⟩,⟨Z1929,Z6422,Z1929,Z1929⟩,⟨(R u117 Z2834 117),Z7373,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z251,(R (R Z4624 u48 48) u112 112),Z251,Z251⟩,⟨(R u96 Z1217 96),(R (R Z5569 u48 48) u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2078 u112 112),Z6764,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z3036 121),Z7619,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z512,(R Z4853 u78 78),Z512,Z512⟩,⟨(R u96 Z1425 96),(R (R Z5847 u48 48) u112 112),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u106 Z2282 106),Z6919,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3380⟩,⟨⟨Z723,(R Z5032 u79 79),Z723,Z723⟩,⟨(R u96 Z1646 96),Z6176,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2585,Z7217,Z2585,Z2585⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4016 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,Z5339,Z1090,Z1090⟩,⟨Z1965,Z6502,Z1965,Z1965⟩,⟨(R (R (R Z2906 u116 116) u118 118) u128 128),(R Z7421 u116 116),(R (R (R Z2906 u116 116) u118 118) u128 128),(R (R (R Z2906 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z304,Z4708,Z304,Z304⟩,⟨(R u121 Z1271 121),(R (R Z5687 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2163 106),Z6789,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R (R Z3100 u116 116) u122 122) u128 128),Z7674,(R (R (R Z3100 u116 116) u122 122) u128 128),(R (R (R Z3100 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4887 u48 48) u78 78) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1472,Z5867,Z1472,Z1472⟩,⟨Z2334,Z6941,Z2334,Z2334⟩,Z3467⟩,⟨⟨(R u65 Z845 65),(R Z5048 u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z6236,Z1765,Z1765⟩,⟨Z2671,Z7254,Z2671,Z2671⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4108 u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1126 u118 118),Z5417,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2005,Z6618,Z2005,Z2005⟩,⟨(R u121 Z2935 121),Z7450,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4748 u78 78) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1325,(R (R Z5736 u48 48) u112 112),Z1325,Z1325⟩,⟨Z2214,Z6833,Z2214,Z2214⟩,⟨(R u64 Z3173 64),Z7756,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z609,(R Z4917 u79 79),Z609,Z609⟩,⟨Z1517,Z5998,Z1517,Z1517⟩,⟨(R u106 Z2391 106),Z7013,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3534⟩,⟨⟨(R Z914 u66 66),Z5112,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u4 Z1822 4),Z6282,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z7296,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z188 1),Z4364,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1165,Z5500,Z1165,Z1165⟩,⟨Z2028,(R Z6702 u116 116),Z2028,Z2028⟩,⟨(R u57 Z2955 57),(R Z7484 u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4806 u48 48) u78 78) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,(R (R Z5817 u48 48) u112 112),Z1376,Z1376⟩,⟨Z2237,(R Z6879 u116 116),Z2237,Z2237⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),Z7843,(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩,⟨⟨Z662,(R Z4976 u79 79),Z662,Z662⟩,⟨(R u96 (R u95 Z1581 95) 96),Z6050,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2441,Z7182,Z2441,Z2441⟩,Z3577⟩,⟨⟨(R u4 Z976 4),Z5189,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1865 u116 116),Z6340,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2759 53),Z7333,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1053 117),(R (R Z5297 u48 48) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1937,(R Z6442 u116 116),Z1937,Z1937⟩,⟨(R u117 Z2844 117),(R Z7381 u116 116),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z270,(R (R Z4660 u48 48) u112 112),Z270,Z270⟩,⟨(R u96 Z1223 96),Z5583,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2082 u112 112),Z6769,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z3040 121),(R Z7641 u116 116),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z518,(R (R (R Z4869 u48 48) u78 78) u112 112),Z518,Z518⟩,⟨Z1430,(R (R Z5851 u48 48) u112 112),Z1430,Z1430⟩,⟨Z2299,Z6924,Z2299,Z2299⟩,Z3386⟩,⟨⟨(R Z731 u31 31),(R (R (R Z5036 u48 48) u79 79) u112 112),(R Z731 u31 31),(R Z731 u31 31)⟩,⟨(R u65 Z1689 65),Z6190,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z7232,Z2613,Z2613⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4027 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1100,Z5371,Z1100,Z1100⟩,⟨(R Z1974 u118 118),(R Z6526 u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R Z2911 u116 116) u118 118) u128 128),Z7429,(R (R (R Z2911 u116 116) u118 118) u128 128),(R (R (R Z2911 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4733 u78 78) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1279 121),(R (R Z5691 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2173 106),Z6801,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7685 u116 116),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4891 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u95 Z1476 95),Z5954,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2345,Z6960,Z2345,Z2345⟩,Z3472⟩,⟨⟨Z859,Z5057,Z859,Z859⟩,⟨Z1788,Z6250,Z1788,Z1788⟩,⟨Z2690,Z7274,Z2690,Z2690⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4164 u48 48) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1135,(R (R Z5457 u48 48) u112 112),Z1135,Z1135⟩,⟨Z2011,Z6638,Z2011,Z2011⟩,⟨(R u121 Z2939 121),Z7464,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4760 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1336 u122 122),(R (R Z5796 u48 48) u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2219,Z6843,Z2219,Z2219⟩,⟨(R (R (R Z3206 u118 118) u122 122) u128 128),Z7803,(R (R (R Z3206 u118 118) u122 122) u128 128),(R (R (R Z3206 u118 118) u122 122) u128 128)⟩⟩,⟨⟨Z645,(R Z4929 u79 79),Z645,Z645⟩,⟨(R u96 Z1527 96),Z6014,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2413,(R Z7025 u116 116),Z2413,Z2413⟩,Z3542⟩,⟨⟨Z935,Z5134,Z935,Z935⟩,⟨(R u4 Z1831 4),Z6298,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),Z7302,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4416,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u95 Z1175 95),Z5528,(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R Z2052 u48 48),Z6718,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3002 57),Z7507,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4822 u78 78),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u95 Z1386 95),(R (R Z5821 u48 48) u112 112),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2241,Z6905,Z2241,Z2241⟩,Z3337⟩,⟨⟨Z672,(R (R (R Z4995 u48 48) u79 79) u112 112),Z672,Z672⟩,⟨(R u96 (R u95 Z1588 95) 96),Z6070,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R (R Z2451 u79 79) u112 112),Z7189,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3585⟩,⟨⟨(R u4 Z984 4),(R (R Z5201 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1885 53),Z6358,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),Z7340,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3892,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),Z5308,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1948,Z6462,Z1948,Z1948⟩,⟨(R u117 Z2848 117),(R Z7386 u116 116),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z4667 u48 48) u112 112),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1231,Z5655,Z1231,Z1231⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6776,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u64 Z3064 64),Z7647,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4879 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1435,Z5855,Z1435,Z1435⟩,⟨Z2319,Z6928,Z2319,Z2319⟩,Z3427⟩,⟨⟨(R (R Z781 u32 32) u48 48),(R (R (R Z5040 u48 48) u79 79) u112 112),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1712,Z6210,Z1712,Z1712⟩,⟨Z2639,Z7238,Z2639,Z2639⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4035 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1107,(R (R Z5400 u48 48) u112 112),Z1107,Z1107⟩,⟨Z1982,Z6553,Z1982,Z1982⟩,⟨(R u57 Z2918 57),Z7434,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4737 u78 78) u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1299,Z5705,Z1299,Z1299⟩,⟨(R (R u106 Z2183 106) u122 122),Z6814,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7695 u116 116),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R Z4897 u78 78),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1498,Z5970,Z1498,Z1498⟩,⟨Z2356,Z6979,Z2356,Z2356⟩,Z3498⟩,⟨⟨Z888,Z5077,Z888,Z888⟩,⟨Z1803,Z6262,Z1803,Z1803⟩,⟨(R u53 Z2724 53),(R Z7281 u116 116),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4228 u48 48) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1154 u31 31),(R (R Z5488 u48 48) u112 112),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2018,Z6658,Z2018,Z2018⟩,⟨(R u121 Z2943 121),Z7471,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4767 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1364 u31 31),(R (R Z5800 u48 48) u112 112),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2223,Z6859,Z2223,Z2223⟩,⟨(R Z3237 u31 31),Z7812,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4938 u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1533,(R Z6022 u116 116),Z1533,Z1533⟩,⟨Z2417,(R Z7034 u116 116),Z2417,Z2417⟩,Z3547⟩,⟨⟨Z961,(R (R Z5172 u48 48) u112 112),Z961,Z961⟩,⟨(R u4 Z1837 4),Z6312,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),Z7309,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4520,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1189,Z5555,Z1189,Z1189⟩,⟨Z2057,Z6728,Z2057,Z2057⟩,⟨(R u57 Z3012 57),Z7527,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4842 u48 48) u78 78) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1397,(R (R Z5839 u48 48) u112 112),Z1397,Z1397⟩,⟨(R (R Z2265 u42 42) u48 48),Z6910,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,Z3352⟩,⟨⟨Z707,(R Z5006 u79 79),Z707,Z707⟩,⟨(R u96 (R u95 Z1633 95) 96),Z6086,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7194,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3593⟩,⟨⟨(R u4 Z990 4),Z5231,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z6378,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2810 53),Z7348,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),(R (R Z5278 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1917 117),Z6406,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),Z7358,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z248,(R (R Z4596 u48 48) u112 112),Z248,Z248⟩,⟨Z1212,(R (R Z5566 u48 48) u112 112),Z1212,Z1212⟩,⟨Z2068,Z6759,Z2068,Z2068⟩,⟨(R u121 Z3027 121),Z7592,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R Z4850 u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R Z1420 u32 32),(R (R Z5844 u48 48) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2272 106),(R Z6915 u116 116),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3372⟩,⟨⟨Z716,(R Z5025 u79 79),Z716,Z716⟩,⟨(R u96 (R u95 Z1640 95) 96),Z6170,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2576,(R Z7200 u116 116),Z2576,Z2576⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3966,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R (R Z5333 u48 48) u112 112),Z1076,Z1076⟩,⟨Z1959,Z6482,Z1959,Z1959⟩,⟨Z2878,Z7407,Z2878,Z2878⟩⟩,⟨⟨Z301,Z4692,Z301,Z301⟩,⟨(R u121 Z1265 121),(R (R Z5673 u48 48) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),Z6783,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3072,Z7663,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4884 u48 48) u78 78) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1469 u31 31),Z5862,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2325,Z6936,Z2325,Z2325⟩,Z3462⟩,⟨⟨Z811,(R Z5045 u79 79),Z811,Z811⟩,⟨(R u106 Z1749 106),Z6222,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2667,Z7251,Z2667,Z2667⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4093 u48 48) u79 79) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1119,Z5413,Z1119,Z1119⟩,⟨Z2001,Z6606,Z2001,Z2001⟩,⟨(R u57 Z2927 57),Z7447,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R (R Z4744 u48 48) u78 78) u79 79) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1319,(R (R Z5733 u48 48) u112 112),Z1319,Z1319⟩,⟨Z2207,Z6825,Z2207,Z2207⟩,⟨(R u64 Z3170 64),Z7743,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z599,(R Z4905 u79 79),Z599,Z599⟩,⟨Z1508,Z5986,Z1508,Z1508⟩,⟨(R u106 Z2379 106),Z6996,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3527⟩,⟨⟨Z908,(R (R Z5095 u48 48) u112 112),Z908,Z908⟩,⟨Z1816,Z6276,Z1816,Z1816⟩,⟨(R u53 Z2731 53),(R Z7290 u116 116),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4300,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,(R (R Z5493 u48 48) u112 112),Z1161,Z1161⟩,⟨Z2025,Z6690,Z2025,Z2025⟩,⟨(R u57 Z2950 57),Z7479,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4792 u48 48) u78 78) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u95 Z1373 95),Z5808,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2233,(R Z6872 u116 116),Z2233,Z2233⟩,⟨(R u64 Z3266 64),Z7837,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z656,(R Z4960 u79 79),Z656,Z656⟩,⟨Z1544,Z6042,Z1544,Z1544⟩,⟨(R Z2423 u48 48),Z7178,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3568⟩,⟨⟨Z969,Z5182,Z969,Z969⟩,⟨(R u68 Z1857 68),Z6334,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),Z7328,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1027 53),(R (R Z5294 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1931,Z6426,Z1931,Z1931⟩,⟨(R u117 Z2835 117),(R Z7375 u116 116),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z254,Z4644,Z254,Z254⟩,⟨(R u96 Z1219 96),(R (R Z5570 u48 48) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2079,Z6766,Z2079,Z2079⟩,⟨(R u121 Z3037 121),Z7620,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z514,(R Z4854 u78 78),Z514,Z514⟩,⟨(R u96 Z1426 96),(R (R Z5848 u48 48) u112 112),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 Z2284 106),Z6920,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3382⟩,⟨⟨(R Z728 u31 31),(R Z5033 u79 79),(R Z728 u31 31),(R Z728 u31 31)⟩,⟨(R u96 Z1649 96),Z6178,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7223,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4021 u48 48) u78 78) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R (R Z5356 u48 48) u112 112),Z1093,Z1093⟩,⟨Z1968,Z6510,Z1968,Z1968⟩,⟨(R (R (R Z2907 u116 116) u118 118) u128 128),Z7423,(R (R (R Z2907 u116 116) u118 118) u128 128),(R (R (R Z2907 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z306,Z4724,Z306,Z306⟩,⟨(R u121 Z1274 121),(R (R Z5688 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6790,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R (R Z3101 u122 122) u128 128),Z7675,(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4888 u48 48) u78 78) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1473 u31 31),Z5868,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2336,Z6942,Z2336,Z2336⟩,Z3469⟩,⟨⟨(R u65 Z849 65),(R Z5052 u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,Z6238,Z1771,Z1771⟩,⟨Z2675,Z7266,Z2675,Z2675⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4112 u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1127 u118 118),(R (R Z5424 u48 48) u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2007,(R Z6622 u116 116),Z2007,Z2007⟩,⟨(R u121 Z2936 121),(R Z7451 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4749 u78 78) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u74 Z1326 74),(R (R Z5737 u48 48) u112 112),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2215,Z6834,Z2215,Z2215⟩,⟨(R u64 Z3174 64),Z7759,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z615,(R Z4919 u79 79),Z615,Z615⟩,⟨Z1518,Z6002,Z1518,Z1518⟩,⟨(R (R Z2398 u78 78) u112 112),Z7019,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3538⟩,⟨⟨(R Z915 u66 66),Z5113,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u4 Z1825 4),Z6284,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),Z7297,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4368,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u95 Z1169 95),Z5504,(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2029,Z6714,Z2029,Z2029⟩,⟨Z2999,(R Z7486 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4808 u78 78),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u95 Z1378 95),(R (R Z5818 u48 48) u112 112),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2238,Z6901,Z2238,Z2238⟩,⟨Z3319,(R Z7844 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z666,(R Z4977 u79 79),Z666,Z666⟩,⟨(R u96 (R u95 Z1583 95) 96),Z6054,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2444,Z7183,Z2444,Z2444⟩,Z3578⟩,⟨⟨(R u4 Z978 4),Z5190,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,(R Z6342 u116 116),Z1871,Z1871⟩,⟨(R u53 Z2760 53),Z7337,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),Z5302,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1939,Z6450,Z1939,Z1939⟩,⟨(R u117 Z2845 117),Z7383,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R (R Z4661 u48 48) u112 112),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1224,Z5584,Z1224,Z1224⟩,⟨Z2083,Z6773,Z2083,Z2083⟩,⟨(R u121 Z3041 121),Z7644,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z523,(R Z4872 u78 78),Z523,Z523⟩,⟨(R u96 Z1431 96),(R (R Z5852 u48 48) u112 112),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2304,Z6925,Z2304,Z2304⟩,Z3422⟩,⟨⟨Z758,(R (R (R Z5037 u48 48) u79 79) u112 112),Z758,Z758⟩,⟨(R u65 Z1698 65),Z6194,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z7234,Z2623,Z2623⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4028 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1101,(R (R Z5383 u48 48) u112 112),Z1101,Z1101⟩,⟨(R Z1975 u118 118),Z6538,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2914 57),Z7430,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4734 u78 78) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1280 121),(R (R Z5692 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6802,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7690,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4893 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u95 Z1484 95),Z5962,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2346,Z6972,Z2346,Z2346⟩,Z3489⟩,⟨⟨Z864,(R (R Z5066 u48 48) u112 112),Z864,Z864⟩,⟨Z1789,Z6253,Z1789,Z1789⟩,⟨Z2691,Z7275,Z2691,Z2691⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4172,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1139,(R (R Z5474 u48 48) u112 112),Z1139,Z1139⟩,⟨Z2012,Z6642,Z2012,Z2012⟩,⟨(R u121 Z2940 121),Z7465,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4761 u48 48) u78 78) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1341,(R (R Z5797 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2220,Z6844,Z2220,Z2220⟩,⟨(R (R Z3209 u118 118) u122 122),Z7805,(R (R Z3209 u118 118) u122 122),(R (R Z3209 u118 118) u122 122)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4930 u48 48) u79 79) u112 112),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1528 96),Z6016,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2414,Z7027,Z2414,Z2414⟩,Z3543⟩,⟨⟨Z938,(R (R Z5158 u48 48) u112 112),Z938,Z938⟩,⟨(R u4 Z1833 4),Z6302,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),Z7303,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4420,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,Z5534,Z1178,Z1178⟩,⟨Z2053,Z6719,Z2053,Z2053⟩,⟨(R u57 Z3003 57),(R Z7510 u116 116),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4823 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R (R Z5822 u48 48) u112 112),Z1391,Z1391⟩,⟨Z2242,Z6906,Z2242,Z2242⟩,Z3339⟩,⟨⟨Z676,(R Z4998 u79 79),Z676,Z676⟩,⟨(R u95 Z1592 95),Z6074,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨(R (R Z2452 u79 79) u112 112),Z7190,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3586⟩,⟨⟨(R u4 Z986 4),Z5207,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1900 117),Z6362,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2806,(R Z7341 u116 116),Z2806,Z2806⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3930,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),Z5309,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1950,Z6466,Z1950,Z1950⟩,⟨Z2859,Z7388,Z2859,Z2859⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R (R Z4668 u48 48) u112 112),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1235,(R (R Z5656 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6777 u116 116),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3068,Z7648,Z3068,Z3068⟩⟩,⟨⟨Z543,(R Z4880 u78 78),Z543,Z543⟩,⟨(R u96 Z1438 96),Z5856,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2320,Z6929,Z2320,Z2320⟩,Z3428⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R (R (R Z5041 u48 48) u79 79) u112 112),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R Z1734 u42 42),Z6214,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2660 u116 116),Z7243,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4039 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1110,(R (R Z5401 u48 48) u112 112),Z1110,Z1110⟩,⟨Z1984,Z6554,Z1984,Z1984⟩,⟨(R u57 Z2920 57),Z7438,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z334,(R (R Z4739 u78 78) u79 79),Z334,Z334⟩,⟨Z1310,(R (R Z5718 u48 48) u112 112),Z1310,Z1310⟩,⟨Z2189,Z6819,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7719,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R Z4898 u78 78),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1500,Z5972,Z1500,Z1500⟩,⟨Z2357,(R Z6980 u116 116),Z2357,Z2357⟩,Z3500⟩,⟨⟨Z890,Z5079,Z890,Z890⟩,⟨Z1808,Z6266,Z1808,Z1808⟩,⟨(R u53 Z2725 53),Z7283,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4240,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1155 u31 31),(R (R Z5489 u48 48) u112 112),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2020,(R Z6666 u116 116),Z2020,Z2020⟩,⟨(R u121 Z2944 121),Z7474,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4777 u48 48) u78 78) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1366 u31 31),(R (R Z5801 u48 48) u112 112),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2224,Z6860,Z2224,Z2224⟩,⟨(R u95 Z3256 95),Z7824,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4945 u48 48) u79 79) u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1535,Z6034,Z1535,Z1535⟩,⟨Z2418,Z7173,Z2418,Z2418⟩,Z3548⟩,⟨⟨Z964,(R (R Z5174 u48 48) u112 112),Z964,Z964⟩,⟨(R u4 Z1838 4),Z6318,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),Z7315,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4524,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1203 u32 32),(R (R Z5559 u48 48) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2059,Z6748,Z2059,Z2059⟩,⟨(R u57 Z3013 57),Z7567,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4843 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1398,(R (R Z5840 u48 48) u112 112),Z1398,Z1398⟩,⟨(R Z2266 u42 42),Z6911,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3353⟩,⟨⟨Z709,(R Z5008 u79 79),Z709,Z709⟩,⟨(R u96 (R u95 Z1634 95) 96),Z6089,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7196,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3594⟩,⟨⟨(R u68 Z999 68),Z5234,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z6382,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),Z7349,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3877,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1013 68),Z5281,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1919,Z6410,Z1919,Z1919⟩,⟨(R u53 Z2822 53),Z7359,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z249,Z4608,Z249,Z249⟩,⟨(R u96 Z1213 96),(R (R Z5567 u48 48) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2072,Z6760,Z2072,Z2072⟩,⟨(R u121 Z3028 121),Z7593,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z493,(R Z4851 u78 78),Z493,Z493⟩,⟨(R u96 Z1421 96),(R (R Z5845 u48 48) u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2276,Z6917,Z2276,Z2276⟩,Z3373⟩,⟨⟨Z718,(R Z5026 u79 79),Z718,Z718⟩,⟨(R u96 Z1643 96),Z6172,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2581,Z7211,Z2581,Z2581⟩,Z3632⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z3973 u78 78) u79 79),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1087,Z5336,Z1087,Z1087⟩,⟨Z1961,(R Z6486 u116 116),Z1961,Z1961⟩,⟨(R u64 Z2879 64),Z7412,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z302,Z4696,Z302,Z302⟩,⟨(R u121 Z1268 121),Z5676,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),Z6787,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3088,(R Z7665 u116 116),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4885 u48 48) u78 78) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1470 u31 31),Z5865,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2328,Z6938,Z2328,Z2328⟩,Z3464⟩,⟨⟨(R u1 Z814 1),(R Z5046 u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1755 106),(R Z6226 u116 116),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2668,Z7252,Z2668,Z2668⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4095 u48 48) u79 79) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1124 u118 118),Z5414,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2002,Z6610,Z2002,Z2002⟩,⟨(R u57 Z2928 57),Z7448,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4746 u78 78) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u74 Z1320 74),(R (R Z5734 u48 48) u112 112),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2210,(R Z6827 u116 116),Z2210,Z2210⟩,⟨(R u64 Z3171 64),Z7750,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z602,(R Z4907 u79 79),Z602,Z602⟩,⟨Z1509,Z5989,Z1509,Z1509⟩,⟨(R u106 Z2380 106),Z6997,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3530⟩,⟨⟨(R Z911 u66 66),Z5101,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1817,Z6278,Z1817,Z1817⟩,⟨(R u53 Z2732 53),Z7294,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4308,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u95 Z1163 95),Z5494,(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2026,Z6692,Z2026,Z2026⟩,⟨(R u57 Z2951 57),Z7480,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z384,(R Z4795 u78 78),Z384,Z384⟩,⟨(R u95 Z1374 95),Z5811,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2234,Z6874,Z2234,Z2234⟩,⟨(R u64 Z3269 64),(R Z7838 u116 116),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z660,(R (R (R Z4972 u48 48) u79 79) u112 112),Z660,Z660⟩,⟨(R Z1551 u78 78),Z6044,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2438,Z7180,Z2438,Z2438⟩,Z3574⟩,⟨⟨Z970,Z5186,Z970,Z970⟩,⟨(R u68 Z1859 68),Z6336,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),Z7329,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1032 53),(R (R Z5295 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1933,Z6430,Z1933,Z1933⟩,⟨(R u117 Z2836 117),Z7379,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z258,(R (R Z4652 u48 48) u112 112),Z258,Z258⟩,⟨Z1221,(R (R Z5571 u48 48) u112 112),Z1221,Z1221⟩,⟨(R Z2080 u112 112),Z6767,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z3038 121),Z7627,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z515,(R Z4855 u78 78),Z515,Z515⟩,⟨(R u96 Z1427 96),(R (R Z5849 u48 48) u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2293 u112 112),Z6921,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3384⟩,⟨⟨(R Z729 u31 31),(R Z5034 u79 79),(R Z729 u31 31),(R Z729 u31 31)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6182,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7224,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3641⟩⟩,⟨⟨⟨Z88,(R (R (R Z4023 u48 48) u78 78) u112 112),Z88,Z88⟩,⟨Z1097,Z5364,Z1097,Z1097⟩,⟨(R Z1971 u118 118),Z6514,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2908 u116 116) u118 118),Z7424,(R (R Z2908 u116 116) u118 118),(R (R Z2908 u116 116) u118 118)⟩⟩,⟨⟨Z317,Z4728,Z317,Z317⟩,⟨(R u121 Z1276 121),(R (R Z5689 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z6791 u116 116),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R (R Z3102 u116 116) u122 122),Z7682,(R (R Z3102 u116 116) u122 122),(R (R Z3102 u116 116) u122 122)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4889 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u95 Z1474 95),Z5871,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨Z2342,Z6943,Z2342,Z2342⟩,Z3470⟩,⟨⟨(R u65 Z851 65),(R Z5053 u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z6242,Z1782,Z1782⟩,⟨Z2677,Z7268,Z2677,Z2677⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4116 u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1128 u118 118),(R (R Z5447 u48 48) u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2008,Z6630,Z2008,Z2008⟩,⟨(R u121 Z2937 121),Z7462,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4750 u78 78) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u74 Z1328 74),Z5748,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2216,Z6835,Z2216,Z2216⟩,⟨Z3183,Z7763,Z3183,Z3183⟩⟩,⟨⟨Z625,(R Z4926 u79 79),Z625,Z625⟩,⟨Z1519,Z6006,Z1519,Z1519⟩,⟨Z2401,Z7023,Z2401,Z2401⟩,Z3539⟩,⟨⟨Z917,Z5114,Z917,Z917⟩,⟨(R u4 Z1827 4),(R Z6286 u116 116),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),Z7299,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4396 u48 48) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u95 Z1172 95),Z5505,(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2030,Z6715,Z2030,Z2030⟩,⟨(R u57 Z3000 57),Z7501,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4811 u78 78),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u95 Z1379 95),(R (R Z5819 u48 48) u112 112),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2239,Z6902,Z2239,Z2239⟩,Z3327⟩,⟨⟨Z667,(R Z4978 u79 79),Z667,Z667⟩,⟨(R u96 (R u95 Z1584 95) 96),Z6058,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨(R (R Z2449 u79 79) u112 112),Z7184,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3579⟩,⟨⟨(R u4 Z980 4),Z5191,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),Z6350,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),Z7338,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),Z5306,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1942,Z6454,Z1942,Z1942⟩,⟨(R u117 Z2846 117),Z7384,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R (R Z4663 u48 48) u112 112),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R u96 Z1226 96),Z5585,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2095 57),Z6774,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3050,Z7645,Z3050,Z3050⟩⟩,⟨⟨Z535,(R (R (R Z4876 u48 48) u78 78) u112 112),Z535,Z535⟩,⟨(R u96 Z1432 96),Z5853,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2316,Z6926,Z2316,Z2316⟩,Z3424⟩,⟨⟨Z759,(R (R (R Z5038 u48 48) u79 79) u112 112),Z759,Z759⟩,⟨(R u65 Z1700 65),Z6202,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z7235,Z2634,Z2634⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4031 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1102,(R (R Z5390 u48 48) u112 112),Z1102,Z1102⟩,⟨(R Z1976 u118 118),Z6546,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2916 57),Z7431,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z330,(R (R Z4735 u78 78) u79 79),Z330,Z330⟩,⟨Z1282,Z5703,Z1282,Z1282⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6808,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7692,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4894 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u95 Z1485 95),Z5966,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2347,Z6976,Z2347,Z2347⟩,Z3491⟩,⟨⟨Z882,Z5072,Z882,Z882⟩,⟨Z1796,Z6254,Z1796,Z1796⟩,⟨Z2692,Z7279,Z2692,Z2692⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4184,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1151 u31 31),Z5476,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2013,(R Z6646 u116 116),Z2013,Z2013⟩,⟨(R u121 Z2941 121),Z7469,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4763 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,(R (R Z5798 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2221,Z6845,Z2221,Z2221⟩,⟨Z3211,(R Z7806 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4932 u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1530 96),Z6018,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2415,Z7028,Z2415,Z2415⟩,Z3545⟩,⟨⟨Z940,(R (R Z5165 u48 48) u112 112),Z940,Z940⟩,⟨(R u4 Z1834 4),Z6306,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),Z7304,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4488 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,(R (R Z5535 u48 48) u112 112),Z1182,Z1182⟩,⟨(R Z2055 u48 48),Z6721,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3010 57),(R Z7520 u116 116),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4825 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,Z5833,Z1394,Z1394⟩,⟨(R (R Z2263 u42 42) u48 48),Z6907,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,Z3341⟩,⟨⟨(R Z677 u10 10),(R Z5000 u79 79),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u95 Z1594 95),Z6078,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7191,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3589⟩,⟨⟨(R u4 Z987 4),(R (R Z5215 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),Z6370,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),Z7343,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3950,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),Z5312,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1952,Z6470,Z1952,Z1952⟩,⟨(R u64 Z2868 64),Z7389,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z281,(R (R Z4672 u48 48) u112 112),Z281,Z281⟩,⟨(R u57 Z1239 57),Z5659,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6780,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u64 Z3069 64),Z7649,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4881 u78 78),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 Z1439 96),Z5859,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2321,Z6933,Z2321,Z2321⟩,Z3430⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z5042 u79 79),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R Z1736 u42 42),Z6218,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2661 u116 116),Z7244,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4048 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,(R (R Z5402 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1986,Z6556,Z1986,Z1986⟩,⟨(R u57 Z2921 57),Z7439,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4740 u78 78) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1311 u10 10),Z5722,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2194,Z6821,Z2194,Z2194⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7720,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4899 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1505,Z5974,Z1505,Z1505⟩,⟨Z2358,Z6982,Z2358,Z2358⟩,Z3501⟩,⟨⟨Z895,(R (R Z5081 u48 48) u112 112),Z895,Z895⟩,⟨Z1813,Z6270,Z1813,Z1813⟩,⟨(R u53 Z2726 53),Z7284,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4248,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u95 Z1157 95),(R (R Z5490 u48 48) u112 112),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨Z2021,Z6674,Z2021,Z2021⟩,⟨(R (R u121 Z2945 121) u122 122),Z7475,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4780 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1367 u31 31),Z5802,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2225,Z6865,Z2225,Z2225⟩,⟨(R u95 Z3257 95),Z7827,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4948 u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1537 96),Z6036,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2419,Z7175,Z2419,Z2419⟩,Z3550⟩,⟨⟨Z966,(R (R Z5175 u48 48) u112 112),Z966,Z966⟩,⟨(R u68 Z1848 68),Z6322,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u117 Z2752 117) u118 118),Z7316,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,Z3792⟩⟩,⟨⟨⟨Z225,(R (R Z4528 u48 48) u112 112),Z225,Z225⟩,⟨(R Z1207 u32 32),Z5562,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2060,Z6749,Z2060,Z2060⟩,⟨(R u57 Z3014 57),Z7568,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R Z4844 u78 78),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R Z1415 u32 32),(R (R Z5841 u48 48) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6912,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3355⟩,⟨⟨Z710,(R Z5009 u79 79),Z710,Z710⟩,⟨(R u96 (R u95 Z1635 95) 96),Z6090,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7197,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3595⟩,⟨⟨(R u68 Z1002 68),Z5254,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1911 117),Z6386,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2818 53),Z7350,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31157 ok31157)
