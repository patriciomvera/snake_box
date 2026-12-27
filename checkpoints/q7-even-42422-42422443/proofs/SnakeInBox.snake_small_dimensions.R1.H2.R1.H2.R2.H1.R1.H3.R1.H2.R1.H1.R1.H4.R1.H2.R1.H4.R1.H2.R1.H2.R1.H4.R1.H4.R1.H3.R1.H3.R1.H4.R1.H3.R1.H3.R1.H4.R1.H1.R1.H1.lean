import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s30368 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 119859250413626) (lf 3825541159) (lf 3825541159)) (node (lf 6107521035) (lf 1044959921408114758) (lf 6107521035) (lf 6107521035)) (node (lf 1958115) (lf 8117450202418946539582) (lf 1958115) (lf 1958115))) (node (node (lf 1812045835) (lf 3252619) (lf 1812045835) (lf 1812045835)) (node (lf 16174686381) (lf 8486529212276024311894) (lf 16174686381) (lf 16174686381)) (node (lf 14295916739) (lf 6124994650483552600078) (lf 14295916739) (lf 14295916739)) (lf 974899)) (node (node (lf 14161207443) (lf 1035944471588290644) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1022424877082640398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350171) (lf 5682272796012252938260) (lf 122610379350171) (lf 122610379350171)) (lf 113643491687329514818043960)) (node (node (lf 2214813719) (lf 125355869110316) (lf 2214813719) (lf 2214813719)) (node (lf 1507504) (lf 1022408385884373028) (lf 1507504) (lf 1507504)) (node (lf 134705543946405) (lf 891797393312579610) (lf 134705543946405) (lf 134705543946405)) (lf 3326247))) (node (node (node (lf 1204363) (lf 3293529) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 119860458373196) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947084) (lf 639588116927201292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315497005)) (node (node (lf 81000834017446539126980612) (lf 3277185) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 139652607492186) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 693632411967373326) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056403)) (node (node (lf 7822230218758660702340) (lf 14630838362) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622839) (lf 1022421578950361108) (lf 16711622839) (lf 16711622839)) (node (lf 14832853205) (lf 6789095455934860443670) (lf 14832853205) (lf 14832853205)) (lf 140204310257855)) (node (node (lf 6375530511) (lf 9371864822732938641460) (lf 6375530511) (lf 6375530511)) (node (lf 97926681115941660810297348) (lf 855775195309785126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 936845484885409824) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473717))) (node (node (node (lf 122887) (lf 3506533) (lf 122887) (lf 122887)) (node (lf 33538393350157) (lf 1144031961552699470) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523139655) (lf 675616915825278988) (lf 44535523139655) (lf 44535523139655)) (lf 1040495)) (node (node (lf 9664848006) (lf 12080685108) (lf 9664848006) (lf 9664848006)) (node (lf 101716973740197) (lf 139654083887216) (lf 101716973740197) (lf 101716973740197)) (node (lf 47834326425623) (lf 990869989521358862) (lf 47834326425623) (lf 47834326425623)) (lf 16443547829)) (node (node (lf 5972893719) (lf 16107044869) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 124804636803094) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523604047) (lf 891795194289324054) (lf 8523604047) (lf 8523604047)) (lf 3211529)) (node (node (lf 88255274378863047984037892) (lf 9150620987438333214772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 1044959919931719728) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 107758045659168) (lf 136904835916005) (lf 136904835916005)) (lf 3473723))) (node (node (node (lf 1253511) (lf 3457387) (lf 1253511) (lf 1253511)) (node (lf 1062946280693858444) (lf 8855464092651374805076) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716465226405969936) (lf 7231952416195958210572) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 132507191877809)) (node (node (lf 11879456909) (lf 1035940073541779532) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407757334) (lf 1022424876948422668) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553853078) (lf 855761998687207438) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712130775)) (node (node (lf 6107389979) (lf 7896026213243641315372) (lf 6107389979) (lf 6107389979)) (node (lf 8523341883) (lf 124805710135328) (lf 8523341883) (lf 8523341883)) (node (lf 811043) (lf 7231979443291280621590) (lf 811043) (lf 811043)) (lf 3211543)) (node (node (lf 3691323431) (lf 117659958689846) (lf 3691323431) (lf 3691323431)) (node (lf 7047028805) (lf 122052435230780) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579047833768) (lf 8560145024297365651492) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293511)))) (node (node (node (node (lf 548875) (lf 3473749) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 136351925076026) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 124809334456408) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 990896377800884286) (lf 1859787) (lf 1859787))) (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 1080961228892078224) (lf 126458199326806) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134419) (lf 7010438366023221690382) (lf 14430134419) (lf 14430134419)) (lf 679987)) (node (node (lf 1220629) (lf 14228185172) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 124804099932174) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 882786895388737556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1121531563521933496)) (node (node (lf 2214780943) (lf 131952938975276) (lf 2214780943) (lf 2214780943)) (node (lf 14161584323) (lf 1022418281489170468) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 6789149501329412243482) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359023))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 8855473095452583051340) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 7674485122781442850828) (lf 114912724082829) (lf 114912724082829)) (lf 15906676941)) (node (node (lf 13758472331) (lf 139647037456389) (lf 13758472331) (lf 13758472331)) (node (lf 12550824099) (lf 131956697071716) (lf 12550824099) (lf 12550824099)) (node (lf 134705007206549) (lf 7674539167076483022862) (lf 134705007206549) (lf 134705007206549)) (lf 9224480056518695862450)) (node (node (lf 84023517546404981246148614) (lf 1117018060974129252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 1022438071625023508) (lf 12416622745) (lf 12416622745)) (node (lf 1810637) (lf 7305604289999667413014) (lf 1810637) (lf 1810637)) (lf 1148555360443547838)) (node (node (lf 158331889188880) (lf 9150539922645040398388) (lf 158331889188880) (lf 158331889188880)) (node (lf 125907840311491) (lf 1022425978204897318) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 101160975794208) (lf 1908841) (lf 1908841)) (lf 3424567))) (node (node (node (lf 1171591) (lf 3424615) (lf 1171591) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 15301640270) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232104501263) (lf 828739301008474124) (lf 52232104501263) (lf 52232104501263)) (lf 17114718439)) (node (node (lf 2214731791) (lf 963870384875814966) (lf 2214731791) (lf 2214731791)) (node (lf 134702591025301) (lf 1022395190134030348) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 738668408241160206) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8523817079)) (node (node (lf 3825475609) (lf 16643981317) (lf 3825475609) (lf 3825475609)) (node (lf 1126004372998013082) (lf 1044959918186889238) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 140202699612375) (lf 999881586956828694) (lf 140202699612375) (lf 140202699612375)) (lf 3326217)) (node (node (lf 99517413499043) (lf 131953475846196) (lf 99517413499043) (lf 99517413499043)) (node (lf 963880284776317062) (lf 1022431476971077688) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835915977) (lf 108857557303328) (lf 136904835915977) (lf 136904835915977)) (lf 3309885))) (node (node (node (lf 1253509) (lf 3375473) (lf 1253509) (lf 1253509)) (node (lf 11142328850567661961254) (lf 8855473099850629562452) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 132505178579089) (lf 8560172032700990390284) (lf 132505178579089) (lf 132505178579089)) (lf 132506789224625)) (node (node (lf 1204243) (lf 13691314252) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 1044959917515800588) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691760790363645214744) (lf 999877188910546958) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17114783927)) (node (node (lf 14698111115) (lf 112161729380396) (lf 14698111115) (lf 14698111115)) (node (lf 1040447) (lf 15234203680) (lf 1040447) (lf 1040447)) (node (lf 1859747) (lf 7305793441184017317910) (lf 1859747) (lf 1859747)) (lf 3178785)) (node (node (lf 88859811120682653817520134) (lf 9150620988537844842550) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 936853182742134846) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 7010591501604692099110) (lf 909411) (lf 909411)) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 8412670172889455689804) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140421) (lf 1044959922884509788) (lf 51132727140421) (lf 51132727140421)) (node (lf 1663147) (lf 1044943972181147718) (lf 1663147) (lf 1663147))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 3959873587) (lf 136353804124246) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 675618015336906766) (lf 1744981) (lf 1744981)) (lf 2007267)) (node (node (lf 10182981059645284720644) (lf 14362001413) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11511308765289750265880) (lf 1022399588717477908) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810525) (lf 6125057704176870785044) (lf 1810525) (lf 1810525)) (lf 1040507)) (node (node (lf 6375612431) (lf 139649520484396) (lf 6375612431) (lf 6375612431)) (node (lf 8338874188302428700867) (lf 1022424878559035428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 891797394520850458) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506479))) (node (node (node (lf 172037) (lf 3293533) (lf 172037) (lf 172037)) (node (lf 11611234443) (lf 131955086458956) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 6493920523659648335884) (lf 130306155323533) (lf 130306155323533)) (lf 7584211047)) (node (node (lf 13758734477) (lf 11543085063) (lf 13758734477) (lf 13758734477)) (node (lf 33538930286629) (lf 139653278580836) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269653364884) (lf 792711602964267022) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121131061)) (node (node (lf 819738705199775878) (lf 15301927012) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16711622809) (lf 1022407285433204758) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 8191048005539336503318) (lf 69825364451415) (lf 69825364451415)) (lf 25770836080)) (node (node (lf 11476967587) (lf 9150566944242804670516) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 1022438072832983078) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755017) (lf 104457765879840) (lf 66527500755017) (lf 66527500755017)) (lf 3211577))) (node (node (node (lf 204817) (lf 3178857) (lf 204817) (lf 204817)) (node (lf 97318390243469) (lf 16107044942) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929432590) (lf 76971719786508) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129722499121)) (node (node (lf 3288473613) (lf 12214919222) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476296319124) (lf 124803965255692) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804653068487) (lf 747675609374965774) (lf 135804653068487) (lf 135804653068487)) (lf 8523800679)) (node (node (lf 12416393367) (lf 1144050653720461432) (lf 12416393367) (lf 12416393367)) (node (lf 173726931304492) (lf 84669039607834) (lf 173726931304492) (lf 173726931304492)) (node (lf 1818844) (lf 7010510428015306260502) (lf 1818844) (lf 1818844)) (lf 3293453)) (node (node (lf 125905692598437) (lf 139650057355316) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575395639430) (lf 107758783856700) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899593) (lf 122052099637280) (lf 136904835899593) (lf 136904835899593)) (lf 3195205))) (node (node (node (lf 1384593) (lf 3482023) (lf 1384593) (lf 1384593)) (node (lf 11142328850567259275278) (lf 9150666041026793046100) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 1728595) (lf 8560280119092047478796) (lf 1728595) (lf 1728595)) (lf 1085498367919390896)) (node (node (lf 5570207763) (lf 638981) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 78071969611790) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 8191210130727875624974) (lf 1794139) (lf 1794139)) (lf 9372063017957162926262)) (node (node (lf 10403094669) (lf 116559775957036) (lf 10403094669) (lf 10403094669)) (node (lf 140200551866551) (lf 124807857881120) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076773038304280644) (lf 1044917583902081046) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326241)) (node (node (lf 819747502366670982) (lf 139650191573046) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15638012101) (lf 1022425980218163268) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 855775194571587622) (lf 811051) (lf 811051)) (lf 3440975)))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 1138823) (lf 1138823)) (node (lf 11879653541) (lf 9371900864724097204300) (lf 11879653541) (lf 11879653541)) (node (lf 51132458639373) (lf 6051171644292049518604) (lf 51132458639373) (lf 51132458639373)) (lf 7584194637)) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959840787) (lf 126458467762266) (lf 3959840787) (lf 3959840787)) (node (lf 48933972254741) (lf 693632410088325134) (lf 48933972254741) (lf 48933972254741)) (lf 2023651)) (node (node (lf 12147957909) (lf 1035947770123173978) (lf 12147957909) (lf 12147957909)) (node (lf 101717107974297) (lf 1022413882368851988) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853205) (lf 8191237155624174780436) (lf 14832853205) (lf 14832853205)) (lf 2056411)) (node (node (lf 6375563287) (lf 102266661453876) (lf 6375563287) (lf 6375563287)) (node (lf 55531042054213) (lf 1044959919126413348) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777063) (lf 882796790993436704) (lf 131407277777063) (lf 131407277777063)) (lf 3309873))) (node (node (node (lf 1220741) (lf 3375461) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 1080980466318344270) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 6124994649384040972300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523735143)) (node (node (lf 647183) (lf 963869285229969460) (lf 647183) (lf 647183)) (node (lf 93091568025198314593337380) (lf 9372063008604333998182) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 882783596853854222) (lf 1761367) (lf 1761367)) (lf 16712114405)) (node (node (lf 963870385950048390) (lf 15436128358) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550665770) (lf 1022424877619511318) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523604059) (lf 828744798566613014) (lf 8523604059) (lf 8523604059)) (lf 3514795)) (node (node (lf 1351717) (lf 9150611980239078457396) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1022424879364341808) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738633) (lf 882809985133166624) (lf 66527500738633) (lf 66527500738633)) (lf 3326265))) (node (node (node (lf 598057) (lf 3342697) (lf 598057) (lf 598057)) (node (lf 1062946280693907620) (lf 17046683726) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843418129) (lf 738667310608580620) (lf 62127843418129) (lf 62127843418129)) (lf 7583965233)) (node (node (lf 5436219409) (lf 12483338298) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 1022418279878557708) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 8117360104038119899150) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 7986798647)) (node (node (lf 3959644179) (lf 17046683655) (lf 3959644179) (lf 3959644179)) (node (lf 4228341815) (lf 1022431474957811738) (lf 4228341815) (lf 4228341815)) (node (lf 1859683) (lf 8191183113528157863958) (lf 1859683) (lf 1859683)) (lf 3277077)) (node (node (lf 8412526037914533249156) (lf 12214452278) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 124808529051708) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063176) (lf 7305658340891777351716) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342661))) (node (node (node (lf 1646761) (lf 3424627) (lf 1646761) (lf 1646761)) (node (lf 11216124826914660876304) (lf 139652204838996) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839151171) (lf 7674512145478718750734) (lf 5839151171) (lf 5839151171)) (lf 958563)) (node (node (lf 12013707411) (lf 139646433083399) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 1022413881966198798) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357895706) (lf 8560172033800502018062) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8121032793)) (node (node (lf 10335977612) (lf 117659287601196) (lf 10335977612) (lf 10335977612)) (node (lf 12752191664) (lf 124809334456352) (lf 12752191664) (lf 12752191664)) (node (lf 107598678076771388835266596) (lf 828746997589868570) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162407)) (node (node (lf 1035927981061849222) (lf 12482887738) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302231115) (lf 1022431477910601798) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 999900278654959672) (lf 1941731) (lf 1941731)) (lf 3178833))))) (node (node (node (node (node (lf 155655) (lf 3375445) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 125356808634426) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 124808529117264) (lf 13758980291) (lf 13758980291)) (node (lf 2056431) (lf 7674737351848366751806) (lf 2056431) (lf 2056431))) (node (node (lf 2885787659) (lf 3408249) (lf 2885787659) (lf 2885787659)) (node (lf 132503030833297) (lf 9150611998930776129622) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 6493929531958414721038) (lf 14295916691) (lf 14295916691)) (lf 1007699)) (node (node (lf 12013756563) (lf 1117009264881107028) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 882783600545136654) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 675621310113693716) (lf 122610245066907) (lf 122610245066907)) (lf 136905708437736)) (node (node (lf 2214813711) (lf 9371972904725949218860) (lf 2214813711) (lf 2214813711)) (node (lf 4765294659) (lf 747687706351681572) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 936833390257373210) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375405))) (node (node (node (lf 1335435) (lf 3342681) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 8486529206778466173004) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 7010402336126691033100) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16175177957)) (node (node (lf 9887797121270128132100) (lf 3309953) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12550856883) (lf 9150621013826612281444) (lf 12550856883) (lf 12550856883)) (node (lf 121510330785989) (lf 7010456380421731205134) (lf 121510330785989) (lf 121510330785989)) (lf 1859795)) (node (node (lf 1237015) (lf 1035953267681312868) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 1022424877485293588) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832853197) (lf 693636810013884438) (lf 14832853197) (lf 14832853197)) (lf 140203773386943)) (node (node (lf 10551960982613844508686) (lf 12080234548) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 97926681115943860034904068) (lf 1022421580158320678) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8781695141208057757862) (lf 96762929217568) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522869))) (node (node (node (lf 188423) (lf 3539301) (lf 188423) (lf 188423)) (node (lf 59927477755949) (lf 1117012562409111630) (lf 59927477755949) (lf 59927477755949)) (node (lf 52232238784583) (lf 8117243009348296425484) (lf 52232238784583) (lf 52232238784583)) (lf 909391)) (node (node (lf 9597698182) (lf 12080701492) (lf 9597698182) (lf 9597698182)) (node (lf 101716973740181) (lf 139654620758136) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641372183) (lf 999877188910317582) (lf 52232641372183) (lf 52232641372183)) (lf 16443416757)) (node (node (lf 2214797333) (lf 16107217008) (lf 2214797333) (lf 2214797333)) (node (lf 105015911211163) (lf 990874388038123542) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070935) (lf 936831191234117654) (lf 14967070935) (lf 14967070935)) (lf 3227913)) (node (node (lf 88255274414891845003001860) (lf 126455917625396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 101161714024504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803303) (lf 990899676335603744) (lf 136905372803303) (lf 136905372803303)) (lf 3506491))) (node (node (node (lf 1384583) (lf 3506539) (lf 1384583) (lf 1384583)) (node (lf 3288653839) (lf 9150611997831264501844) (lf 3288653839) (lf 3288653839)) (node (lf 14027432137) (lf 828739303156154380) (lf 14027432137) (lf 14027432137)) (lf 132507057856721)) (node (node (lf 14026940557) (lf 1117004866834595916) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730988573316399126) (lf 1022425976460066828) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 936826793187835918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712130743)) (node (node (lf 12550627475) (lf 100067101294636) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 124806381305888) (lf 516151) (lf 516151)) (node (lf 1876195) (lf 7305766419586253045782) (lf 1876195) (lf 1876195)) (lf 3408159)) (node (node (lf 6912548903) (lf 119858981978166) (lf 6912548903) (lf 6912548903)) (node (lf 5973352521) (lf 127550328954940) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052578913616040) (lf 8191345250811324891172) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342663)))) (node (node (node (node (lf 286739) (lf 3490133) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 139650460008506) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 122052435230808) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 7674737355146901635140) (lf 1859755) (lf 1859755))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 9150666042126304673878) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 7231799294908138962958) (lf 14698569923) (lf 14698569923)) (lf 111830139851395718072385586)) (node (node (lf 10182836929063844724740) (lf 1026938371845161046) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136309) (lf 999877189246369806) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 936830091722489876) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 136905708339384)) (node (node (lf 4228128791) (lf 9372026947921477763116) (lf 4228128791) (lf 4228128791)) (node (lf 13624729795) (lf 90166597746724) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 828746999737548826) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408175))) (node (node (node (lf 1597603) (lf 3473755) (lf 1597603) (lf 1597603)) (node (lf 483371) (lf 9150621000632472748108) (lf 483371) (lf 483371)) (node (lf 121510062301381) (lf 639588118806249484) (lf 121510062301381) (lf 121510062301381)) (lf 15906676909)) (node (node (lf 112711552835723) (lf 1035922481355735084) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550824083) (lf 9372026978707803340900) (lf 12550824083) (lf 12550824083)) (node (lf 134704470204565) (lf 8117261024846317568014) (lf 134704470204565) (lf 134704470204565)) (lf 2007157)) (node (node (lf 118207768879251) (lf 15301640197) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622837) (lf 1044959918052671508) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 7674539171474529533974) (lf 14832804045) (lf 14832804045)) (lf 1148555359906676926)) (node (node (lf 1335331) (lf 116560312827956) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 891803993939427366) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243941) (lf 990893079265738784) (lf 62129454243941) (lf 62129454243941)) (lf 3473719))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 1144039658134208590) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465414) (lf 855760899175350284) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139654084813030)) (node (node (lf 3288473615) (lf 1035927978913873974) (lf 3288473615) (lf 3288473615)) (node (lf 134702322458773) (lf 1022398488668962828) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976631495) (lf 7674584203072756809742) (lf 122609976631495) (lf 122609976631495)) (lf 8121147495)) (node (node (lf 5972959257) (lf 16644087928) (lf 5972959257) (lf 5972959257)) (node (lf 1126002723126591642) (lf 124804904779802) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139652943790294) (lf 1044917583901622294) (lf 139652943790294) (lf 139652943790294)) (lf 3195149)) (node (node (lf 125905692565667) (lf 9372026952319524274228) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035937878814244998) (lf 124806918504504) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905372803301) (lf 1044943972181000224) (lf 136905372803301) (lf 136905372803301)) (lf 3350935))) (node (node (node (lf 1384581) (lf 3408241) (lf 1384581) (lf 1384581)) (node (lf 11142328842870677880846) (lf 9150621005030519259220) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 16174948553) (lf 891789697939456012) (lf 16174948553) (lf 16174948553)) (lf 1085498367919587536)) (node (node (lf 1543675923) (lf 117656804573262) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 675618016075104270) (lf 105015777091751) (lf 105015777091751)) (node (lf 103972048106303450790821912) (lf 7231979438893234110478) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 16577781975)) (node (node (lf 14698373275) (lf 9371864818334892130348) (lf 14698373275) (lf 14698373275)) (node (lf 12819325111) (lf 104460248924192) (lf 12819325111) (lf 12819325111)) (node (lf 1876069) (lf 882787996242837526) (lf 1876069) (lf 1876069)) (lf 3211553)) (node (node (lf 100616656707747) (lf 126456051843126) (lf 100616656707747) (lf 100616656707747)) (node (lf 14027399367) (lf 1022431477373730878) (lf 14027399367) (lf 14027399367)) (node (lf 909387) (lf 8560118003799113007142) (lf 909387) (lf 909387)) (lf 3490125)))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 8486457149184428113996) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 1044959923018727518) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023323630321834) (lf 1044949469739286608) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (node (lf 3691405347) (lf 9372062999808240975958) (lf 3691405347) (lf 3691405347)) (node (lf 46734814781461) (lf 8117243010447808053262) (lf 46734814781461) (lf 46734814781461)) (lf 2007251)) (node (node (lf 10268876947) (lf 14362386518) (lf 10268876947) (lf 10268876947)) (node (lf 11511308765289616048152) (lf 124804502126612) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 51133398294605) (lf 7231979442191768993812) (lf 51133398294605) (lf 51133398294605)) (lf 1007707)) (node (node (lf 6375858209) (lf 8855256909476329340980) (lf 6375858209) (lf 6375858209)) (node (lf 1613893) (lf 1022425978070679588) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 882795691481792544) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522863))) (node (node (node (lf 303109) (lf 3342685) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 136353133035596) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 7231790286609372577804) (lf 121509793800333) (lf 121509793800333)) (lf 8523751535)) (node (node (lf 7527046280383705464964) (lf 11543830572) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538930286613) (lf 131956831289446) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098995421161226388) (lf 828740400520101902) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 7852564565)) (node (node (lf 963853893275631750) (lf 1080990363466727526) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9150418326558640242840) (lf 1022408384944848918) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6376087639) (lf 738672804677025814) (lf 6376087639) (lf 6376087639)) (lf 3162371)) (node (node (lf 12013838499) (lf 119858847760436) (lf 12013838499) (lf 12013838499)) (node (lf 7822338331541218279556) (lf 1044959919260631078) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642341) (lf 5906071584) (lf 66528037642341) (lf 66528037642341)) (lf 3227961))) (node (node (node (lf 335889) (lf 3211625) (lf 335889) (lf 335889)) (node (lf 130304007577765) (lf 1144046255204073550) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644899552838074382) (lf 990868890009731084) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7584161873)) (node (node (lf 5435957261) (lf 1144014369970962486) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 1022407284762116108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 8117315068041846112270) (lf 122609976533143) (lf 122609976533143)) (lf 8523800663)) (node (node (lf 12416393365) (lf 1144050653854679160) (lf 12416393365) (lf 12416393365)) (node (lf 173726931255340) (lf 124804905009178) (lf 173726931255340) (lf 173726931255340)) (node (lf 14899970256) (lf 747680007421476886) (lf 14899970256) (lf 14899970256)) (lf 3326221)) (node (node (lf 125906229502117) (lf 102266795671606) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 124807723647036) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 1044957166320730144) (lf 136904835899561) (lf 136904835899561)) (lf 3227973))) (node (node (node (lf 1646737) (lf 3539313) (lf 1646737) (lf 1646737)) (node (lf 1450033) (lf 131955623329876) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 5534689832924518449166) (lf 5839167571) (lf 5839167571)) (lf 1085498367650955440)) (node (node (lf 3422773267) (lf 1089614) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669463) (lf 124804099473422) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 8560145012202737745934) (lf 52232909840411) (lf 52232909840411)) (lf 2039929)) (node (node (lf 14832328853) (lf 9371900847131911159852) (lf 14832328853) (lf 14832328853)) (node (lf 139650796044470) (lf 124808529051680) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076773038304280612) (lf 8560289131788860375062) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178789)) (node (node (lf 1035920284480454790) (lf 112162668904506) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638077641) (lf 1022431477776384068) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 8560118009296671146032) (lf 614443) (lf 614443)) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 8486466156383682871372) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947140) (lf 6124958620587021942796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7584194605)) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 131956025983066) (lf 12282405043) (lf 12282405043)) (node (lf 51132995510293) (lf 6125012664882062114830) (lf 51132995510293) (lf 51132995510293)) (lf 2023635)) (node (node (lf 14295441557) (lf 1080983766396960858) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297269) (lf 1022418280415428628) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853197) (lf 693636808134836246) (lf 14832853197) (lf 14832853197)) (lf 2056379)) (node (node (lf 4228079631) (lf 8855355988668131672116) (lf 4228079631) (lf 4228079631)) (node (lf 55531042086981) (lf 1022413883576811558) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 91265370996768) (lf 128108608413863) (lf 128108608413863)) (lf 3375413))) (node (node (node (lf 1351813) (lf 3391845) (lf 1351813) (lf 1351813)) (node (lf 33538393350187) (lf 14227767374) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854109071898132620) (lf 6789077436038792790028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449927759)) (node (node (lf 79174434898054) (lf 981883683739484212) (lf 79174434898054) (lf 79174434898054)) (node (lf 93091568025198314593337364) (lf 139653412798566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775721031) (lf 891790796242812942) (lf 52232775721031) (lf 52232775721031)) (lf 16712114389)) (node (node (lf 1253401) (lf 15436144742) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 1022425977131155478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418639) (lf 82467398877206) (lf 69825364418639) (lf 69825364418639)) (lf 3547567)) (node (node (lf 55528894308389) (lf 125356405981236) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172896167501956) (lf 1022425978875985968) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108807751456828358694338600) (lf 891817184522125344) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359035))) (node (node (node (lf 79791760605869320014184452) (lf 3359083) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 117661971955796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396576851988690042896) (lf 747674509863337996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 111225344864161882050265136)) (node (node (lf 9731956877) (lf 12482723847) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 76972458213388) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917328870719638) (lf 7010591488410552565774) (lf 999917328870719638) (lf 999917328870719638)) (lf 7986667575)) (node (node (lf 6107127827) (lf 17046757502) (lf 6107127827) (lf 6107127827)) (node (lf 69823216705591) (lf 124804905238554) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 855766396733718550) (lf 827491) (lf 827491)) (lf 3293461)) (node (node (lf 8412526040113556504708) (lf 1144014369366589494) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 6644498492) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063144) (lf 792723700276658212) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162439))) (node (node (node (lf 7379454317793767374980) (lf 3473779) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879686313) (lf 9150566962934502342742) (lf 11879686313) (lf 11879686313)) (node (lf 5839151123) (lf 5682272792713718054926) (lf 5839151123) (lf 5839151123)) (lf 958515)) (node (node (lf 14161191059) (lf 139647037456462) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 78071969841166) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584816600607743361050) (lf 8560181040999756775438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 8121032761)) (node (node (lf 14765211796) (lf 9371909854331165917228) (lf 14765211796) (lf 14765211796)) (node (lf 1556664) (lf 122052435230752) (lf 1556664) (lf 1556664)) (node (lf 130307766132933) (lf 84666422132762) (lf 130307766132933) (lf 130307766132933)) (lf 3211559)) (node (node (lf 1384489) (lf 8855392020763685584954) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 124807858028614) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 8560289150480558047288) (lf 2056429) (lf 2056429)) (lf 3211601))))) (node (node (node (node (node (lf 548871) (lf 3391829) (lf 548871) (lf 548871)) (node (lf 3288670245) (lf 126456320278586) (lf 3288670245) (lf 3288670245)) (node (lf 14698520779) (lf 1044959922079203408) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 8191246185913173721150) (lf 1958091) (lf 1958091))) (node (node (lf 1812062219) (lf 3424633) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 125358687682646) (lf 16174686377) (lf 16174686377)) (node (lf 14698602707) (lf 6789077437138304417806) (lf 14698602707) (lf 14698602707)) (lf 811091)) (node (node (lf 14161240211) (lf 14227767301) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1022425976594284558) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 675621313871790100) (lf 122610245001371) (lf 122610245001371)) (lf 1121531563521933496)) (node (node (lf 4228128795) (lf 126455380754476) (lf 4228128795) (lf 4228128795)) (node (lf 13356277955) (lf 792723701014855716) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 990876586591125530) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440941))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9150611993433217990732) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 7231763265011608305676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16175177933)) (node (node (lf 9887797121270329483268) (lf 3342721) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12282388643) (lf 126459138850916) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 7231817309306648477710) (lf 117112149942421) (lf 117112149942421)) (lf 1859763)) (node (node (lf 5838675991) (lf 1080989262411497479) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297241) (lf 1022425976996937748) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832804045) (lf 7010456384819777716246) (lf 14832804045) (lf 14832804045)) (lf 1148555360443678942)) (node (node (lf 10551960982613844475918) (lf 1144013269854961716) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 125907571876035) (lf 1130507971215212582) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076843046387410583718) (lf 990888681219162144) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359031))) (node (node (node (lf 319495) (lf 3359079) (lf 319495) (lf 319495)) (node (lf 33538124849165) (lf 14630469710) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 747674506507845644) (lf 44535523106831) (lf 44535523106831)) (lf 16175194343)) (node (node (lf 1187857) (lf 1144013270325116980) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 16845135932) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1044913185855111182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1117027413064843444)) (node (node (lf 3825410069) (lf 16107044871) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998078634) (lf 1022438071759241238) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17114587355) (lf 82469277925398) (lf 17114587355) (lf 17114587355)) (lf 3260681)) (node (node (lf 88255274414894044026257412) (lf 9371981916323250487348) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 124806918275128) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 1044942872669356064) (lf 132506789404873) (lf 132506789404873)) (lf 3522875))) (node (node (node (lf 1646727) (lf 3539307) (lf 1646727) (lf 1646727)) (node (lf 2886000655) (lf 125358553464916) (lf 2886000655) (lf 2886000655)) (node (lf 16174948557) (lf 8117396131735627300876) (lf 16174948557) (lf 16174948557)) (lf 132507057856689)) (node (node (lf 14027202705) (lf 13690830853) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091763) (lf 1022431474018287628) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882133) (lf 78071231643662) (lf 66526426882133) (lf 66526426882133)) (lf 17114783975)) (node (node (lf 14698111123) (lf 9371765739143089799212) (lf 14698111123) (lf 14698111123)) (node (lf 8523341879) (lf 124806918242336) (lf 8523341879) (lf 8523341879)) (node (lf 1892579) (lf 7674701301061115166742) (lf 1892579) (lf 1892579)) (lf 3490079)) (node (node (lf 56628540153895) (lf 125356540198966) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047094345) (lf 127558583386172) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 6789194543922755797030) (lf 893027) (lf 893027)) (lf 3375437)))) (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 7046832169) (lf 13690847308) (lf 7046832169) (lf 7046832169)) (node (lf 981896882577490058) (lf 124809468690520) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056395) (lf 8560181070686570725444) (lf 2056395) (lf 2056395))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 131955757547606) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 7305586271203111387150) (lf 14698569875) (lf 14698569875)) (lf 2023669)) (node (node (lf 10182981044251920580612) (lf 1035945571099918422) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511025036863824265240) (lf 1044959917650018318) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224362949183415074970) (lf 81369766297620) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 136905574121656)) (node (node (lf 6375612439) (lf 136350985551916) (lf 6375612439) (lf 6375612439)) (node (lf 14161600707) (lf 124805576097828) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 8560117997202043240474) (lf 1892455) (lf 1892455)) (lf 3440943))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 126457528238156) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323589) (lf 8117206980551277395980) (lf 130306155323589) (lf 130306155323589)) (lf 15906480301)) (node (node (lf 11611021453) (lf 11543085061) (lf 11611021453) (lf 11611021453)) (node (lf 6863008549520194945170) (lf 136354743648356) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269653364932) (lf 8191048001141289992206) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121131109)) (node (node (lf 118209782161559) (lf 15301910628) (lf 118209782161559) (lf 118209782161559)) (node (lf 136901614280857) (lf 1022401787874983958) (lf 136901614280857) (lf 136901614280857)) (node (lf 1826911) (lf 693636811892932630) (lf 1826911) (lf 1826911)) (lf 8523817073)) (node (node (lf 2617548835) (lf 9371900851529957670964) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 1022431475763118118) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 999900278654697504) (lf 66527500755045) (lf 66527500755045)) (lf 3506487))) (node (node (node (lf 1368199) (lf 3506535) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 15435874382) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364581849158054887438) (lf 882782497342226444) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1974385)) (node (node (lf 5435957263) (lf 12214255621) (lf 5435957263) (lf 5435957263)) (node (lf 828761849185206420) (lf 1022399588180606988) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122609976631447) (lf 6789149494732342476814) (lf 122609976631447) (lf 122609976631447)) (lf 8121147479)) (node (node (lf 5973155865) (lf 16643981319) (lf 5973155865) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 1022408385213284378) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967087313) (lf 738672808166719510) (lf 14967087313) (lf 14967087313)) (lf 3244301)) (node (node (lf 125906229436579) (lf 136351522422836) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 1044959920468590648) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388489) (lf 114355115524128) (lf 132506789388489) (lf 132506789388489)) (lf 3547567))) (node (node (node (lf 1646725) (lf 3441009) (lf 1646725) (lf 1646725)) (node (lf 11142328850567661961230) (lf 126458065109076) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 16174948497) (lf 8560181039900245147660) (lf 16174948497) (lf 16174948497)) (lf 1085498367919587504)) (node (node (lf 1812111379) (lf 119855827861582) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1022399588314824718) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900403601495359512) (lf 7305766415188206534670) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 16577781943)) (node (node (lf 120409073868939) (lf 963864884029276204) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325179) (lf 124807320944672) (lf 17114325179) (lf 17114325179)) (node (lf 59930430971941) (lf 8560172038198548529174) (lf 59930430971941) (lf 59930430971941)) (lf 3244321)) (node (node (lf 127005875314855) (lf 131953610063926) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012103) (lf 124807321157694) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 7305766428382346068006) (lf 909355) (lf 909355)) (lf 3359055)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 9150539935839179931724) (lf 12416524455) (lf 12416524455)) (node (lf 59929625501773) (lf 5534662810227242549260) (lf 59929625501773) (lf 59929625501773)) (node (lf 1941613) (lf 1044957166320730200) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3441023) (lf 11476885643) (lf 11476885643)) (node (lf 3691405331) (lf 139652339056726) (lf 3691405331) (lf 3691405331)) (node (lf 51133264076869) (lf 8191029986742780477454) (lf 51133264076869) (lf 51133264076869)) (lf 2007219)) (node (node (lf 12147925139) (lf 14362402902) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 1022407285298987028) (lf 12416639157) (lf 12416639157)) (node (lf 191321265094732) (lf 855765298966937620) (lf 191321265094732) (lf 191321265094732)) (lf 1007675)) (node (node (lf 1812127759) (lf 100067638165556) (lf 1812127759) (lf 1812127759)) (node (lf 55531042021443) (lf 1022431475628900388) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563297027211302) (lf 828753594659684384) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211569))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 9372062994310682837068) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 7674512144379207122956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584211023)) (node (node (lf 1171471) (lf 837768495663366196) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 9372026979807314968678) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 78069352366094) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852564533)) (node (node (lf 7896026202252887867526) (lf 1117019160485757030) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 1022413882503069718) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 747680004065984534) (lf 69825364451407) (lf 69825364451407)) (lf 3293443)) (node (node (lf 11476983971) (lf 8486529193584326639668) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 96763667513392) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 120952453562400) (lf 62129454227529) (lf 62129454227529)) (lf 3277113))) (node (node (node (lf 598033) (lf 3260777) (lf 598033) (lf 598033)) (node (lf 130304007577741) (lf 16643981390) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1044912086343483404) (lf 1712209) (lf 1712209)) (lf 7584161841)) (node (node (lf 3288604689) (lf 1080966174210916410) (lf 3288604689) (lf 3288604689)) (node (lf 1098977826827436180) (lf 1022408384273760268) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653068439) (lf 7010555459613533536270) (lf 135804653068439) (lf 135804653068439)) (lf 8523800631)) (node (node (lf 101165338640532) (lf 17046683653) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564735) (lf 1022421579353014298) (lf 1564735) (lf 1564735)) (node (lf 1818832) (lf 792716003695263766) (lf 1818832) (lf 1818832)) (lf 3178773)) (node (node (lf 6641602578041397330052) (lf 112162400469046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 108858295500860) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803273) (lf 747687702123823140) (lf 136905372803273) (lf 136905372803273)) (lf 3260741))) (node (node (node (lf 1384601) (lf 3359091) (lf 1384601) (lf 1384601)) (node (lf 7583703085) (lf 136353669906516) (lf 7583703085) (lf 7583703085)) (node (lf 6107603027) (lf 5682263785514463297550) (lf 6107603027) (lf 6107603027)) (lf 1085497268139327664)) (node (node (lf 10134659219) (lf 638983) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 1022407284896333838) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357961290) (lf 7305793436785970806798) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8121131065)) (node (node (lf 14832328845) (lf 8486466138791496826924) (lf 14832328845) (lf 14832328845)) (node (lf 12819308721) (lf 6644498464) (lf 12819308721) (lf 12819308721)) (node (lf 107598382910851810972958756) (lf 747682203089240090) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3195173)) (node (node (lf 8486322021408760414342) (lf 9371864826031473524794) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249747652) (lf 124807723810884) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 109412288176133264657432618) (lf 96762929315888) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490127)))) (node (node (node (node (lf 1335431) (lf 3227993) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 117661435084876) (lf 15637749925) (lf 15637749925)) (node (lf 100344237589254090412032012) (lf 6493893502061884063756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7315693645)) (node (node (lf 9887652990688889487364) (lf 3211649) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550840499) (lf 136354072559706) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400632900) (lf 6493947546356924235790) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023603)) (node (node (lf 117110136316053) (lf 14630469637) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639145) (lf 81370504724500) (lf 12416639145) (lf 12416639145)) (node (lf 1810651) (lf 6125012669280108625942) (lf 1810651) (lf 1810651)) (lf 2089087)) (node (node (lf 6375563279) (lf 9150503893848021368884) (lf 6375563279) (lf 6375563279)) (node (lf 97926090784102505085681668) (lf 1022418281623388198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805189808295) (lf 990883183660941344) (lf 135805189808295) (lf 135805189808295)) (lf 3391797))) (node (node (node (lf 1613957) (lf 3424613) (lf 1613957) (lf 1613957)) (node (lf 33538393350181) (lf 1117010363385823310) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 7010438364923710062604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 909415)) (node (node (lf 79174434898054) (lf 1035926879268028468) (lf 79174434898054) (lf 79174434898054)) (node (lf 93091568007182266614972436) (lf 136355548954736) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232775720983) (lf 936826793187606542) (lf 52232775720983) (lf 52232775720983)) (lf 16712114357)) (node (node (lf 1677910037) (lf 1144040758115811430) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550600218) (lf 1022431474689376278) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376054863) (lf 855766396733489174) (lf 6376054863) (lf 6376054863)) (lf 3383707)) (node (node (lf 55528894341157) (lf 9371972909123995729972) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1022431476434206768) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487591464) (lf 936853181466918944) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391803))) (node (node (node (lf 1106053) (lf 3391851) (lf 1106053) (lf 1106053)) (node (lf 1062946280693907596) (lf 119860995244116) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901283135817486237712) (lf 7674638245168773726220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507192074449)) (node (node (lf 11879456911) (lf 12483354682) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 124803965485068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 8191183109130111352846) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114800375)) (node (node (lf 3959644171) (lf 98967589650476) (lf 3959644171) (lf 3959644171)) (node (lf 516155) (lf 1044959918455324698) (lf 516155) (lf 516155)) (node (lf 843875) (lf 82469278154774) (lf 843875) (lf 843875)) (lf 3326229)) (node (node (lf 8412526040113757855876) (lf 9150539923744552026166) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416069) (lf 15234433084) (lf 5436416069) (lf 5436416069)) (node (lf 8855486620552901755048) (lf 8560081973902582349860) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211591))) (node (node (node (lf 1138699) (lf 3506547) (lf 1138699) (lf 1138699)) (node (lf 132503030833321) (lf 119861129461846) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150867) (lf 675618011578810382) (lf 14430150867) (lf 14430150867)) (lf 974947)) (node (node (lf 10403111059) (lf 963886877550231636) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 855762001170251790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 999877188910776334) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 8120901689)) (node (node (lf 14765211788) (lf 119858310889516) (lf 14765211788) (lf 14765211788)) (node (lf 1556656) (lf 124809468690464) (lf 1556656) (lf 1556656)) (node (lf 134705812644005) (lf 855768595756744730) (lf 134705812644005) (lf 134705812644005)) (lf 3227943)) (node (node (lf 2751782949) (lf 116560715481146) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 1022438074980466758) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 1044942872669356092) (lf 1941707) (lf 1941707)) (lf 3244369))))) (node (node (node (node (node (lf 155659) (lf 3424597) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 131953878499386) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 120952923586648) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 8191291221909447508030) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 9150621006130030886998) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 675618013457858574) (lf 14430134467) (lf 14430134467)) (lf 811059)) (node (node (lf 7748434236364146507923) (lf 14228168788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1022431474152505358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 693635708623208468) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 136905708437688)) (node (node (lf 6375612443) (lf 9371981911925203976236) (lf 6375612443) (lf 6375612443)) (node (lf 13624713411) (lf 1022413883442593828) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 999883785980084250) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457325))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 368683) (lf 125358016593996) (lf 368683) (lf 368683)) (node (lf 114912724082885) (lf 7305550241306580729868) (lf 114912724082885) (lf 114912724082885)) (lf 16175177901)) (node (node (lf 11610988683) (lf 1105925) (lf 11610988683) (lf 11610988683)) (node (lf 12282388627) (lf 9371981942711529554020) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206597) (lf 7305604285601620901902) (lf 134705007206597) (lf 134705007206597)) (lf 1728691)) (node (node (lf 5838921751) (lf 1080989263955099748) (lf 5838921751) (lf 5838921751)) (node (lf 12416622761) (lf 124804502585364) (lf 12416622761) (lf 12416622761)) (node (lf 1810645) (lf 7231817313704694988822) (lf 1810645) (lf 1810645)) (lf 1148555360443678910)) (node (node (lf 10551960982613441822734) (lf 8412670159695316156468) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 117111747289283) (lf 1022424878693253158) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 882806686598234144) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408183))) (node (node (node (lf 581639) (lf 3408231) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651620) (lf 1144034160575987790) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 43435743043599) (lf 792710503452639244) (lf 43435743043599) (lf 43435743043599)) (lf 17114734831)) (node (node (lf 1140973581) (lf 100064618463286) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025317) (lf 124807724097604) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 6125057700878335901710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023543)) (node (node (lf 5972893717) (lf 16107233392) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998078618) (lf 1022439171270885398) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17114587351) (lf 990874387567869974) (lf 17114587351) (lf 17114587351)) (lf 3293449)) (node (node (lf 95119098552483) (lf 9150666023434607001652) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023044291) (lf 1022424879901212728) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404841) (lf 936857579513495584) (lf 132506789404841) (lf 132506789404841)) (lf 3195197))) (node (node (node (lf 1187973) (lf 3285391) (lf 1187973) (lf 1187973)) (node (lf 4228177935) (lf 9371972926716181774420) (lf 4228177935) (lf 4228177935)) (node (lf 14027432081) (lf 76971720015884) (lf 14027432081) (lf 14027432081)) (lf 132507057660081)) (node (node (lf 936845489248256140) (lf 13691297868) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101717107957927) (lf 124803965714444) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 990869989521588238) (lf 48934106603545) (lf 48934106603545)) (lf 17114783959)) (node (node (lf 12550627467) (lf 102266124582956) (lf 12550627467) (lf 12550627467)) (node (lf 8523341879) (lf 6644269088) (lf 8523341879) (lf 8523341879)) (node (lf 1859779) (lf 855766398478565398) (lf 1859779) (lf 1859779)) (lf 3522847)) (node (node (lf 6912663591) (lf 9371972910223507357750) (lf 6912663591) (lf 6912663591)) (node (lf 7047159881) (lf 1022424880303865918) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 8560081975002093977638) (lf 893003) (lf 893003)) (lf 3440973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 1144026463994495052) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 127558583386200) (lf 1679437) (lf 1679437)) (node (lf 2056363) (lf 8191345268403510935620) (lf 2056363) (lf 2056363))) (node (node (lf 10403045515) (lf 3359103) (lf 10403045515) (lf 10403045515)) (node (lf 3959857203) (lf 9372026971011221946454) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 7674521152677973508110) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056437)) (node (node (lf 83418980840614172431630340) (lf 1080981567373705302) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94300641405253634983526424) (lf 1044913187130769422) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956382669815962) (lf 990873288056242196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056315)) (node (node (lf 4228128783) (lf 9372062976718496792620) (lf 4228128783) (lf 4228128783)) (node (lf 14161633475) (lf 137999715631140) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 855768595756974106) (lf 57731273252903) (lf 57731273252903)) (lf 3457327))) (node (node (node (lf 106501) (lf 3539291) (lf 106501) (lf 106501)) (node (lf 12550774955) (lf 9150666036628746534988) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 666609712812425228) (lf 114912724033677) (lf 114912724033677)) (lf 1957999)) (node (node (lf 13758505101) (lf 11543814188) (lf 13758505101) (lf 13758505101)) (node (lf 1482805) (lf 9372063007504822370404) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 747675606019473422) (lf 990909030104334484) (lf 990909030104334484)) (lf 8121131093)) (node (node (lf 118209782145171) (lf 15301640199) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622825) (lf 124804636344342) (lf 16711622825) (lf 16711622825)) (node (lf 52232909938767) (lf 8117261029244364079126) (lf 52232909938767) (lf 52232909938767)) (lf 211114689233008)) (node (node (lf 11208532131) (lf 117659824472116) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 124805710544934) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642343) (lf 1044936275599491104) (lf 66528037642343) (lf 66528037642343)) (lf 3522871))) (node (node (node (lf 1630343) (lf 3539303) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 1144040757645852750) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 936825693675978764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7584194609)) (node (node (lf 2214731789) (lf 12214902838) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296319140) (lf 1022401787203895308) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 118211661586583) (lf 7010510423617259749390) (lf 118211661586583) (lf 118211661586583)) (lf 8121147447)) (node (node (lf 10268893333) (lf 16644104312) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 1022413882771505178) (lf 33539064504365) (lf 33539064504365)) (node (lf 14899970256) (lf 6789149499130388987926) (lf 14899970256) (lf 14899970256)) (lf 3260685)) (node (node (lf 99517413531813) (lf 9372062981116543303732) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575462789254) (lf 104460248924220) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789388457) (lf 120952453791776) (lf 132506789388457) (lf 132506789388457)) (lf 3178821))) (node (node (node (lf 1253521) (lf 3457393) (lf 1253521) (lf 1253521)) (node (lf 11142328850567661928462) (lf 9371981933915436531796) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1080978823225868432) (lf 1044912086343942156) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 8892402629997261095088)) (node (node (lf 3422724115) (lf 126452897726542) (lf 3422724115) (lf 3422724115)) (node (lf 135802505339063) (lf 1022401787338113038) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900403601361141784) (lf 7674701296663068655630) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 16577650871)) (node (node (lf 981886983751221386) (lf 11543363628) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114325175) (lf 124807723647008) (lf 17114325175) (lf 17114325175)) (node (lf 57731139018789) (lf 999881586957287446) (lf 57731139018789) (lf 57731139018789)) (lf 3277089)) (node (node (lf 127005875298467) (lf 136351656640566) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399365) (lf 1044959920871243838) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 7674701309857208188966) (lf 811083) (lf 811083)) (lf 3408207)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 116561923440716) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140365) (lf 639588115048153100) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194661) (lf 8560289170271767347292) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624369291) (lf 3473791) (lf 13624369291) (lf 13624369291)) (node (lf 3959840803) (lf 125358956118106) (lf 3959840803) (lf 3959840803)) (node (lf 51133264076821) (lf 8559964868217642598414) (lf 51133264076821) (lf 51133264076821)) (lf 2056439)) (node (node (lf 14295408787) (lf 1144031962157006934) (lf 14295408787) (lf 14295408787)) (node (lf 101717107974313) (lf 1022408384810631188) (lf 101717107974313) (lf 101717107974313)) (node (lf 191321265045580) (lf 8117423157731438084116) (lf 191321265045580) (lf 191321265045580)) (lf 2089211)) (node (node (lf 4228079639) (lf 9371765743541136310324) (lf 4228079639) (lf 4228079639)) (node (lf 46734412161093) (lf 124805576327204) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777095) (lf 91263491948576) (lf 131407277777095) (lf 131407277777095)) (lf 3260721))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 837764100167843978) (lf 139651667968076) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8117504253868195217548) (lf 675616912067182604) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 925807)) (node (node (lf 139279) (lf 98964972617780) (lf 139279) (lf 139279)) (node (lf 33538661720085) (lf 136354877866086) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269653250196) (lf 855761998686978062) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 7852433461)) (node (node (lf 963870386017198214) (lf 15435874309) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 34638710399003) (lf 82470016352278) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087631) (lf 792716001010778134) (lf 6376087631) (lf 6376087631)) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 8855464075059188760628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 124806381404208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454227497) (lf 127550328635424) (lf 62129454227497) (lf 62129454227497)) (lf 3309881))) (node (node (node (lf 335897) (lf 3309929) (lf 335897) (lf 335897)) (node (lf 792728653582860428) (lf 1144050653250650190) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843434573) (lf 7231862344203410636812) (lf 62127843434573) (lf 62127843434573)) (lf 62129454063665)) (node (node (lf 5436088337) (lf 12482723845) (lf 5436088337) (lf 5436088337)) (node (lf 1098979476296204436) (lf 1022413881831981068) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804116066455) (lf 7674638246268285353998) (lf 135804116066455) (lf 135804116066455)) (lf 7986798679)) (node (node (lf 1269787) (lf 17046741118) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 1022424877887946778) (lf 4228341815) (lf 4228341815)) (node (lf 1802448) (lf 8117360108436166410262) (lf 1802448) (lf 1802448)) (lf 3195157)) (node (node (lf 8412490009117514285188) (lf 9371864823832450269238) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 114355853721660) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803241) (lf 7231871364596804927524) (lf 136905372803241) (lf 136905372803241)) (lf 3293509))) (node (node (node (lf 1646745) (lf 3391859) (lf 1646745) (lf 1646745)) (node (lf 7583703081) (lf 9372062998708729348180) (lf 7583703081) (lf 7583703081)) (node (lf 6107619411) (lf 666610812324053006) (lf 6107619411) (lf 6107619411)) (lf 974965)) (node (node (lf 10403094675) (lf 1105998) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 1022408384407977998) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 8191237152325639897102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 66528305946681)) (node (node (lf 14832279693) (lf 9150548925446248644652) (lf 14832279693) (lf 14832279693)) (node (lf 12752191664) (lf 15234433056) (lf 12752191664) (lf 12752191664)) (node (lf 107598678058756990325784612) (lf 792718200034033690) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3309861)) (node (node (lf 1035927981128999046) (lf 1080966172667134010) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1663051) (lf 1044959921273897028) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 882806687940509752) (lf 1958125) (lf 1958125)) (lf 3539279)))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 9371909871923351961676) (lf 12416589993) (lf 12416589993)) (node (lf 100344827885064449117683724) (lf 6789041407241773760524) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7315693613)) (node (node (lf 9887797105876965343236) (lf 3244417) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12148170915) (lf 9372063002007264231514) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726248130400632852) (lf 6789095451536813932558) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056419)) (node (node (lf 14295670933) (lf 14630821978) (lf 14295670933) (lf 14295670933)) (node (lf 12416639129) (lf 124804502355988) (lf 12416639129) (lf 12416639129)) (node (lf 121510733455565) (lf 6493947550754970746902) (lf 121510733455565) (lf 121510733455565)) (lf 115457101795695841518534718)) (node (node (lf 4228046863) (lf 112162266251316) (lf 4228046863) (lf 4228046863)) (node (lf 97926681079912863791333380) (lf 91266109374502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 1044926379994693664) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424565))) (node (node (node (lf 1105927) (lf 3457381) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 14362001486) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 7231799293808627335180) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523735119)) (node (node (lf 79174434898054) (lf 12080021509) (lf 79174434898054) (lf 79174434898054)) (node (lf 93091568025196665124454420) (lf 9372063014101892137072) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 78071231414286) (lf 48934106488855) (lf 48934106488855)) (lf 16443547861)) (node (node (lf 2214797335) (lf 1144040758250029158) (lf 2214797335) (lf 2214797335)) (node (lf 94905178115550791936065562) (lf 82470016581654) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523604055) (lf 882787994900365334) (lf 8523604055) (lf 8523604055)) (lf 3178761)) (node (node (lf 88253503491431971867082756) (lf 8855473082258443518004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 47834057990211) (lf 124806381633584) (lf 47834057990211) (lf 47834057990211)) (node (lf 132506789404901) (lf 891820483057057824) (lf 132506789404901) (lf 132506789404901)) (lf 3440955))) (node (node (node (lf 1187975) (lf 3441003) (lf 1187975) (lf 1187975)) (node (lf 1062944631225090188) (lf 8486529211176512684116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716465226540187664) (lf 792710506137124876) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 132507192074417)) (node (node (lf 14026940559) (lf 963882479503720524) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 1022421578413490188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 8560117990604973473806) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712130791)) (node (node (lf 6107127819) (lf 9371756731943835041836) (lf 6107127819) (lf 6107127819)) (node (lf 8523341883) (lf 124805575901216) (lf 8523341883) (lf 8523341883)) (node (lf 811075) (lf 990874387568099350) (lf 811075) (lf 811075)) (lf 3162391)) (node (node (lf 1368103) (lf 116560447045686) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 120952923586620) (lf 5973286981) (lf 5973286981)) (node (lf 9150634525732254580904) (lf 90165859549220) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260743))) (node (node (node (lf 1006739467) (lf 3539315) (lf 1006739467) (lf 1006739467)) (node (lf 11879686289) (lf 9371927891819419615318) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 6051207674188580175886) (lf 14698586323) (lf 14698586323)) (lf 974931)) (node (node (lf 12013723795) (lf 1026937272333533268) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1022421578547707918) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350227) (lf 8560289127390813863950) (lf 122610379350227) (lf 122610379350227)) (lf 66527500640313)) (node (node (lf 14765162636) (lf 9371927868729675431980) (lf 14765162636) (lf 14765162636)) (node (lf 12752191664) (lf 127558583386144) (lf 12752191664) (lf 12752191664)) (node (lf 128108474179749) (lf 882790193923620890) (lf 128108474179749) (lf 128108474179749)) (lf 3309863)) (node (node (lf 3288670247) (lf 117660227125306) (lf 3288670247) (lf 3288670247)) (node (lf 5302214667) (lf 1022439174492110918) (lf 5302214667) (lf 5302214667)) (node (lf 1941675) (lf 882809986475393086) (lf 1941675) (lf 1941675)) (lf 3260753))))))
set_option maxRecDepth 524288 in
private def p30368 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe401e85c30ab61c6438b870f0d421c6c34788e70c3a247c4ab88d9127222bc1fd82290c7217d44308871105612cc47989070a6a1e4a306c871107d10e634b8037007a3c6c2e18f150e321c5c387860d0c061c6c33884390ab6247c4ab88d91272239c3688639050218741fd88af04520d7c2fa886110e2225c38f853511e53cee31c85908e8722043a1805a9e173c2c02d4f3982a201ea3afc8890ebd3cde2a585549e6b223443b868a9e6703540d44f1d806a1264789810d103b206c3abc88b0ead1e5640e8881171d1d2e3a5879504f13c4e1ef84ee974b3c7c3a04b8f8eda06a234bc6970d1e1c1c78d8603174a19c42eb8f150ad63c74307832b06622e3c7898e4b003a076412c4f138c063c4a5c7c56b03ba3c1c38d88dd1166230c1a781bd171d3cc636886d913e13cbe147829113293cb616f88950f53221c3d44f2b8d6a21e644388790d151e76446879c9e53220440e4ba59e363c7434b868f0e0e0cc45d24f238da218e426f8f2309b93c9e751871e9e4714b41de871f1d4616425d2c5c30d2e1a3c3838f230e360c841ba8f031c9e237449d88d106be2e92792c84b0f813c8e38b895b06623c0a747c6d7098a3a3c2c84f218a2628da3fdc7fb1e3f222c3a54f059e3e14c47824f1f94fa14ec5224f1b8d2e1a3c3814f19869e22ca5d2c1e717493c5678e869f0d2e180c3478f151e32172c336866b0b061c142c2821f01ca00f403d801d043e0cac14081d49e333c743018f1b1e32087c2eb866c9e3b1a5c34785d50e053c6678a8f191e2a180c338892d12623c1a78dcf150d1e1a5c38285d507023c6649689311e053c5e056825c9e2b0cc434b868f0e0d3c4e23686709e2313bc3a2c05b0e8a207a785cf0b0e853c3e1f1814b09de3c36230881d1e1722043fe4f09850601ea783c46d00f53c1629a8a3e9e070a1c142807a9e030cf477b84fc896f0c1c17f80fd02a204ca257c4af0d2612da77fcee50a1a184c246848b04623bf6116802c9df70aac1548ea89df31c4c14881611c6613dc77bc7c50f9a20ba77ac7170dca19243934ee38db63b8a76aced50e4d3bce2648811910e2042778c63508ae17d442e844a9ddf20dc3fa4eed8f9a1f12775c7ab109721c44254ee986b20ce23f6c8910fd93a462ae8e909dcf037405e4ee58c121a8c2864ee3824e0b8a770c3c10b213b7e38d82a306d60d3276ec3f100f53ab6202847f0a3e143270dc71b1c320d2c70d82a905563ab276dc74500b5386638d8611046608d470c47b391021eca42ec85d111a1fba76cc8210f6f20d43db4ed788ee131a762c71b0c8e3b1276ac69d06893b4e140837c9da321842fa4ecf8c8e1c92755c71b0d4e0aa41558eab0a1d3aee75d88109d9b1a5435384b09d9318b47644ecb845e3b26058825c904b22444124ec78c823922762c36d0e553b0e323872a9d8302e46784ebf81fa04e275ec481090600b2270c36303ce354226dc4e10d36136a75dc88711293ae62ae85949d6f1b9c3924eb5842e08442c24eb38aca15a40f9485b863e0dea39ec73d10b617d2416c82d1c3a392239cc73910593ac6058825e9d5f22344134ead88163aae204802c9d53101c201802c9d4f115c2104e419c82209a752c5ab0b253a8e74d88949d43159c2b4802c8fd321c43f4479388ea144c27a47378ac618ac72e44498aba17d442e87370f16211c44982710b2a112438f473b8e761e4a744c2a31d113a7e2c98e9d8f1a3a6e44388489d3308ac1344e97844e09d41344e958c0e17dc12c4e938c0e180c1a24e239c4617d2748c3c10b293a3e425887110253a3638f8e7704d13a2e2fa882b10e22182744c6070c060dac1a24e8785020962742c22b05220d02741c47309893a0627a84211cff209444887e49cfb09cc1c04e7b8e221c7c73b826e8f1f21c43c74e798e2208ac1af82710e3e39de3c78871112d39d606180c1004201bc0994e7381ea0482738c04d03e139be188805b0f6a1d1643387449cdb0e141e54599809a16640f942d7807608440d781d8859b0b3434a82d69cd7013410981f081f7121428440f981f603e43544e69853a0d12733c1310dde04ca6e6c29b0601372634e86a709b1371e6e38dc907ae37326e3c3d907c6371a732c03902a601ea268c59b07da1342731c1af03ae075436082d09cc306bc0eb4dcb843a177a6e2ce5d0c261c640b74dbf9b7e372c1ea8dc49b7f0f6c1f08dbe9cbf0d0c0da82369cbb1c6c117861289a301342684e5b809a085403d4e5984160c3272bc4050c251e56445879489a307d401583cc8997134426586a89cab013c1f6807a9ca7159438b86e50d511dd644587749ca301340fa801500f5393e026821303ed1f6e44487da8f7b118c03d47638682069c3de888d0ec539361ae80b90345392e197833100f5392638886d506ce1c7a723c3f300f5391643c88870f7d390e3f585f50e72218a3ddc8910f75390639b88928bb7176c2874e298ab61ad430f8e289c7f0a7416a4e3d8ac6160a71dc6ef0d5138e60dc8273048d38de08f817a9c6b0cac1684e3382c20d02718c5630762162a717c8931c5b22343de4e2b851e0ce2714c1bd0af1389e0b0822b09ee1a241a04e258bea224c711c88d10b9388638981610679223e448888e9c3f0cac08f82d09c3b1ce444c4e1b8a1a1a9c1a54e198a1a176e245848d005917662ec80790bb5) (ReplayFast.packedGroup 6 0x21c4768486f90e221ba41ec88711091e7e443879e900f221c4034833910e20f23e5c7cb10651f663e587d890b31f2c42c48238f96208a400c7cb1001215e3e588a48fc71f2c3f14835906a215a3e4c8350f911e6641a87988eff20d43bf4777906a1dda43ac83511451f4644587d08f8f222c3e3473391121cca3bcc8890ef11a2e43f868a90cb21f4345486390f61a2a42fc8750d1517d643285f48e93218c2fa474790be17d202dc74900b51d063a3805a8e7f1d0402d47358e7e016a007c735001d3dee1cd861d0d66108c04d825f037215e23e2c7c50f9a3de644d871e9d4b18c42ae8ea4867714e41b0816106761a24388833d0be61a042f6871f1eef224c413c88d104e13f219cc71506710d0638a834086771c5419d433f8e2a0cfa38fc7110e3d13e638984f889fb1c4c27e44f58e2613d227bc71309ed13ee38984fa8ae7156c2b945778ab615da2bac55b0ae915e62ad85789ecf013c7b348b78e2e22da0f8c71703e13b9e0248ee690c315944304ecb8c5a3b2a45ac62511693b0e38b8ec29d9f1c5c7674eb78e2e3ada733c04b1ccd166610985989eeb08447384eb58ac63ad2739c0391ce539b60278e6c9d7f012c75f40fb8e3203ea734c71b1cd139861088e609cbf025472f44d1842e13420f9c04d03e507d602681f483f301340fc43cd809e0f321e8c04f07a10f2e02783ca8793013c1e443cf809e0f3a394c7170e511c9e38b87268e571c5c39547258e2e1c920fbc04d03ed075e01d81d68a171c6428545098e3214221a6c71b0699143e38c850e8a0f1c64283450d8e3214320dbc569036d0e462b383908187012406145a78aca169a099c04b026504d602581348273012c09c4137809604da060c049018102f602480bc816700dc059412180720482098c04b026116162b185848b13158c2c445a58aca16922d1c5650b4516862b285a08b3f15942cf41d5807607520eec03b03b9076601d81d883b700ec0ed43b5807a0ed21d9c03d07650ee601e83b8876f00f41db43bb807a0eea1a2c71b06890d1e38d834686931c6c1a4434b8e360d2a2c3c5630b0d162e2b1858a9d5b1c647564e05807638122c1c6230b053b9638c8ee49d670134759485d90ba17d27b9c3690a7e3d52399c733001d02ee78a8270812702ec04880930c253dc61e68567071a1aa27b7c60b046a08cc3548f6d890e12240164f6b8c163daa78ec1471e393dae30480991d413da62a2840c9c3b05fc0bd808901651fd6388863f089e1c7c70e87f49ecf0e2c1e54f658e261c545004f638c82150405c8e491cee09c27b0c5410a7e28fa7afc6b91ebb172c3814f5b8c3e06f41234f598e261c445504f57809e136a7aac63d0da21c7a70bc55b0aba2a92707c6d10da62a22703c3251c0d378e70b8de30ade383a7a9c325025a0c0a7a8c6b90e053d3e09684da9e9b1b8445e84dc9e971b847a4c6bb0e0d3d1e23e84b28e1b1aec259470b8e161a343864f4582a21c1a703c32300f53816031801d03b136ee6788e07088a38126c2cdbb196e11146de4d7f809601341834cb9997234fc0ca8d7e9a8f36146a3819519813d0e35d87029e7f157431e86d903ce164a79ec1451cdd375601c803d095d22f63498706917706f40f38dd49173159479e48b78dba07c23c3c8710f0d22d601b803d08ca10fa02ec8bd116a004c008805d002e01b42a28547117605bc1e688b9116e058405c83c1194d38ae1158e2a9e7b170c36f88609e4f09cc1344ee98c8a19b23f9c8710fe5375e01c8037002600440bf81790a0205ba156c2ad0d51344638a822b1dd12e0e140826090ef00e401d8f3c907f149c25a4493857220fc43887a0817f02fc2e1803900ba005401d806b03e63c9c79f80bf0b8624e431e85a9007a160c496855b007200ec35a8f43119e1b640f3828d1706375c6888593108a211c448888d107221dc2b9868b0c3a11c424988e7120e1aec29584b49e8700f42c1892d017e16a419083810d6a156c1398281115e187c1138573107a221c3c28247069e0dec1b588d89e8320f444387849e4f00e401d8f271e7f230479ec32b05993c9e01e8583125a06f44578281007600dc1304f1b8c0e19c278ac78f0f813a7e29384ae9c8b39143454e518c7a1b640f38e9f04dd1e264488788817f02fc6ecc6910d321c0a6b4c1fd17652e965d2805a998f016c5d280a488930c841b582fe888f119433541f18c8e1c9a05fc0bf119e112434683210e1502fe224868d00ba005403582d9017e24e40f88860817f0b6435d89070d1a00f42c1892d00d2004c02e801700da10e42c680bf12ae3b3c32385470cd604c447983cb1226119409383c111ce0e6c6b440bf8d7a230401e8583125a019c035806905b201b42c68e510022017400b803b198e19b414088af11e60f2c05f8446998f019c035806905b201b42c68e51006e004402e80170076181c47983cb017e111c457828104b5111e113861f037a111a430c6450b411126224895710931b74381444991e6112429d89130b2b1b8438144498c7e1c4401e8583125a156c38788cf0daa1c0c36f893906ca3c9c3718449119e079c2ca44498dbe1b8449c83c11225111e368863f0e220d940f38cc71bb2111c224470f86421b8c38245838ac6160a34bc849110e1fc22c1c6b90b96160a21cc697006e00ec78d8f150c1e10e4334825b08ca)) (q (ReplayFast.packedGroup 6 0x1fcc3c78713128a25045598a5106ba08ac2ae83fd017227ec7108871048609b2838c2a503e53fce18a829b1fe541be1ae822b112141b618d8706a0d70c847a54f9d85360c6c16749fb86ba08ac0b083fd0c8602e48038e4d08a640540d3827101ae0f5c0ff8279027e3e724fbcec102c227ec7aa89f6a0d306f415c506793da3ff61b882a30dd23ff2832c0b90782114a831c6bb06421c1a830c47509ed417e1cd8578a0bb074c16a505b86121c1a7f9c11f1fe540361fe864308a53b0627b84f908ea0ff451c4e7585220d6473a472b95361cac4f685110a4e4032395ca9b206e27b43958ac10a4e14a4539904314611cae1b687290e561a743038363069a3e647608a50a0b3079c77150578f5e1a2a82ac0b907f209c4829c73b0be941461b9837aa09f3dbc1a54e1f8d760a7470f504d8d8238f275ac6b91d6913d62f784f4a09716a479f4e938e521cac34e8e92a0931b74394502d86da40b439550478dbe169a822c6b91f99410e3c9873920832264763503f8dbe40ba81bd037153540f6370902ea06f40dc28889ed1582294481c88931d5e3d542938a72a07708bc1bd837d068a0cc479d86950b912afe36a86cf157d40e631f8e48a06f14444f6854715362a3452881270db611dc1fe84f510521ea440884c9077a0f0455986e51dea19242d3835506da077c503829105c540d636e902ea067049c818c4e5098d40be35e832b0e0d40b63038e68a057049c1e084c8a053053c0984e75905e1ce47768899112217b4724482d82c239d427b85ed1059409e0e98584a04b1b54414873910f222642f48e48a0473a8c79f50218dd6168280fc6d903ce3cfc775ceeb05b940762ae86d910f1406e38d86e10d7a0cac14e8f6f05a205cc1a55019853a0d1a200c6430801405e13990158172190c136501382723afc07f8346a0230a44771500f824e3b5a806ca0714e608ac23a8e749c6b1af471a500b8c220972804c1270db63b5a803c3fd0172190c227500588ee400e1158e74a00308540fb4fff8d1a1a547fece930e4d3fee361811f09613fe635f83e907693fde25884af1feb1afc1da4ff38d860b426b7c29d05a133f66b7818919f93ece2398fb29fe3074c7f7c62b0b153fb6114828f067d3fae11783449fd31014291850c9e170a74354445d9e1611727f3c0b108793f9604880c29fc708cc11a8ebc9eff10147bf4eb58dbe3ad27f0c5270aa13f7e1c483b29fbb1b9432487249fb718b4058843a9d771adc43c480d9d76131a404c39b0c3a1acc239849d1012200c306880d0ae213142d48fd9877a167a75ac5c11d693f5e29385569f9305ac1a54eb58b3e16942fb8eb51f913f5623f84ac9fa714747e8c16b1c353f3e202851b02d614327e6c6df1f9717043814fc99ce206bc2c24fc7877a169a7e2c38507913f0e0c084c69f831fa44044fbf8d5a11dc2728f229f7b085c2f145c98b921c0a7ddc11b02fd3ee623e84ac9f6f085c7384e6781fa399a7dac39d0fb2016a7d9c4e509893d462e88f50875b18a41d68e3c9f631c441b0828f0e3e3cd44494faf8e722192791c39b1e453eb607e8fab82a204c27d4c2230bb93e9e117834a9f4b088c2f04fa387fa11dc423884d1d5e3bbc40a84fd08a606542644fa18a4e12c27cfc4c5102220a27cec7990e813e6e1b4871e9f33023c0614f97876214ac2564ef18b5a385630e8ef09bf71bf437c8dfa9bf338546fc4f238a263c8c3c94f9591263abc3c94f938a4a155a7c8c5290aad147e23f851f076212b27c7c525076211f435f84ac9f1b023c7734f8b811e02f27c4c47f0a0d3e1e14783409f0b037c0604f838fe620aa70ac6fb1c293e061fd84f49eff146c2834f7d8c0a1c927b9c51d0a0d3d8e11085dc9eab11d47a9c3fd09e93cee13f827b00f53c8e24e880710513c3e07e81309e031d043cc82788913136c26c848902613bfe2a184850a0d3be611086b90bb93bc61cd85709dc308ac1a04ed58fe220442624eb181ba0302200c22710e102de20080b71d613b461c283cc9d631ccc39a479387f61e4a74bc7111e45331e0178cc69d1f1c6477f4e8d8e2a3c02742c3f91de13a063888e8c9cf71c4c74047638e2a1d8a713c35d1c4d024e02480929cf315747474e7586b23be225bcd7f096d398e3208e7a8bb71c642ed4e518076398a719c3631ec538ae2ae8e509707035c78748bd8dae3b82452c7171da9228e3208e7891231c54719488d8e223dca445c7111ea922263708f52910f1a6c45e48858e2a38aa440c55d1e7521fe3138b8288930a8c224487d8dc2137a43dc6371d2d219e0258e7490bf18b4758485586ae3a123c9c7130f250cf638a833c8ae3156c2b8410b8062042a2c8c55d0b21071601981c4838300cc0e041c38066070a0dfc033037d0e7e01a839e873b00d41ce43a1806a0e82050c02f0141028e01780a2813b00bc04e409f805e027a052c02f014904a60218128821f00c408741e9808a07a2088c03102210e8e01a83a2821b00c408643c3808e0f0a2c9c55d0b25201644688049077223441d48459122217a41bc89110892036448880c8f4b22443d247d590ce1f523a7c8670e9d1ffe43388548f2f219c3cb47df90ce1ffa3e9c8670fbd1f3644087d28efb22043be47af8f9a1eba3d1c7cd0f451d9e3e68766902b20dc40a480b906e202a3f5c8370fd51d9641b876490e3) (ReplayFast.packedGroup 6 0xfa47e24e4781ca391a8ccc03507be3b6a8cbc4bf169146562b9918f9076211a8c6c08f1d4128be3058a2e96370c6c5e44b078096013486442b185622e245e282b71635297e0648b06945f097c541825c8caf195c5b94a2b9626051c5bb4a158b5e297a4dbc565136e28541cd8a2f145316ac51549b78b6616b4514839b14d126d62b18565136a26e42d789b6980b46345fb83dd180935a68c78d691731427615b909ca327052c0a18b26a32300ec01b825ea1c3033c545c08101392a0e2b18569218d271e2b185651516438454149c1938e2702158d191163e0ac458a519185660ad45c6518f8412080c5c0518d87ca0f845f94ae5819e035c57250d78eae435a8c5c2c517914626022804115ed461e04380bca30b46145e081ff1765461610682031735460e3348fa8a30303b478e515f90e21f0419f4a6b84c62c3250ac5630aca29c4509ca630b5629aa508ca15142616b450849c78b56271a5e4c5630ad2457a56ccbc9178e104c56c517f8ade2dba780c0d51e0145f60238043167545ee34c86a30aca159c1e584dea2f345e437c86fb179545e65e686fd181d45de2f984faa2eb158c2b4821d03b145ce5b7849916ed45c61418670a2df20d43a0516d885645ae1f783b4a2d309f4111866ca2b700e48ad51678ac6159403280630bb9459660286591781458e2ea866aa2c31a6434883f30e05457e10d81d897ff1ad42b782b8968f2ffc60684bf168d457610981f2a2b703dc0448ea0a2b3158c2b2807700ea17728abc16902ca00b2813c6c1204d1d163a284e889d70c4476c84eaa2ab1d043db8e58a2a718ac71e5151870a0eda3eac7d5103d135e26784d70d51453e10a81f49ce7053c739514d835e0752154c2a904660d128a5c5a71f6e167a8a4c58b043a38f28a3c62d04bd44063569100a28b1b7489a514381ca0df270dc16b0a46386a8a0c6670cc2184a89fc4050a36142a755c6a71d55176e3088233046a176a89ec157227711dc27e51398262136a760c02703b121262b286eb08fa3b0233ac6bb109119ce33a85f70ce5111e3128446917b157445e4e198d4e13fc2818e19069944de329844aa26b0db43935133851a1b6c422513182a204da897c54520913aae287840b1d5544b624284d8a257140c70d4b8f8e862e3a894c62b04b941de38d9076a19b08b411890cc9c631afc71851278a8603ea892c5431efd448e1518344a24316fc322866aa23f191c75b511d8df2127288dc5471fb9218e4388862a233183441551178ae2106c88ac7eb1081444e2a2872483bb08740ee511187e20eea887c28d108919ee3f9844a8cef19ec33b86ab0f52416c16f510d878239e2885c29b0d5144261148338a20f150c26c510583a618ac12c5103907621aa880c5b30ae1220e41d8882a1ff16ac2b850fd876212d287dc16b090a3fa2813c62b204d43e679f81e7109e1ebc17150f78bae02fc03d443f820203fc3544437887e17f421b50f5855208cc1a550f3805e034c39a457b8af610b41da45978b2e0f2a868d0d10e7d43c62ff861108751976331865d0c250e8e78f87d101420e8c11c856b03b943be1628120a17f0fc431290bea1db188c2ef50eb8d82162a874c39d0fb21d4a873c68d0d3612c2872c5f70c0a10ea871cf1f014543862d58a86a1830f6c3a1443185364302214c6e90e510c1621484310c250bf6182869d05f9437e4258862a17f15ec1da40db81b642fa86ec57f076d040e08186a8a1b715f40ec50d98afe178a86bc10b000e027286ac2f305d21aa2869c0ed021943463ab810ca19f070c0f487790ee51d6e3bb875a849f18ac309824f0b094336150802ca197021c06d80bca1931a9434c8302a18f08640ec50c58d86047c16882d52187086c0eb50c18dc60bfa76ec03d1db942fe04380b2a17b07fc0f450bb8a523f6a85cc48509b942de35986b50d5a26a285ac47708e62972859ce45110942c636786cd13c142be06580c91b4142b606b80cd196111760fe845ca1572fec5d7858f181d42a624b810ca14f0bb409b50a5a14a273c35b8a76a14b1abc35889aca14708ac1364ed187d23b42850c22b112e1e3c136509f907a225284ec1ad037d094612881d6a1372cac15b8b9884df14741374e3383ce38ca84cc3bd099138ee38d82a31c75425e22284c8a12b2aac8228ab484df09bc54d509383fe3c02848c369211f190438f4cb7832a32da80ec28d20394236151836b068d42261b69088a11711cc8195089868e0d2434e86070e4d421e30e905ea10b1d3c3ac508387f6108a840c157069541b6371906c8ff7034c23087fb014141fe07e8132a0fb0a3416f507b844e405283cc12705bd41de15186a8a0db1af48364ec18d861aa2740c6411d0127de151836b06891cae0de86b50ae509be137872b0a22149c4fb472b89e21cac1b582a30a22149c1a381571d8141ce1b59036a0cf1a0438f4e2186d627ee18a837a84df13c4710854b04de281c4a2894113f62942137c4f10e561bbc560836906d61ce444c882b0f1e2b04528863f0e3e1b2455e84490642077c1bf8273017209ba81bc32106f5388683382d909e240da4fdc82f1dda41bc343835d045638843b3882b0fe61e3c38983fd13f640541218400a0cf419c4f686e906de3bd4393862f140e058483b882b105e1d9c7769072a0ef144427c83fd14a141d63658878a0e7))) (q (q (ReplayFast.packedGroup 6 0x35640c88c84a51714a4944c0b102fd4a1e23a853707fa13f2942c5370f254a0e2d78e2aa5032af455485ad156549fe2d98ab69a2b126c68a52218aba1b640f39220a4ef1acc1cd927724f711d493d527d8c1a1fa47bd527b87f613ea93cc845107149de88c8578870f0e1c1dc4db58b821b7c2d04d5f82fe038470e4ce799ce36d40c48d5ea4eb073401652738a3a449a938c6b90b823ad42c4c5850b120fa41c2862907650f1e02783c7005948fe10a81f2953f48fc2834a938b5e2a9a1c7c38f091d295e54f8a570a5e2a4a937c5e10b0945268a485e11c7949b6932807907e207542c2526b886e10ec01e8ea89d7318ec1e08fa31d7149a6012848ea4cf1c4c23a8f349d57176c755834ca4cb162c8a481d4a4c7212c75c526187da178a92fc28124bb189c338525b84560a4492cc1e705ba09a492bc78f0f5549560a8813281233e6406180910695494e8538137029e0b424eec6c90daa2772928c2730ce5493e28e924da48e455c284850b091a492e205802ca49307bc0db5247891610242835245880a02c4316843ca48700b4027920a871b00ac1c6920aa48307240db49018aca2404750523f8d46184a91ec29d1f4d1ef623387bca0a70ff48299014a477189c1178258a2bf1c548af5239844e3d6a91bc6dd0e4d3bae0f38eeb246b16b479f5233845e448a0d1c6410a8202e40d1871ea24b121489250c78c5a451c863825ca4631c44320822b06be21c43e0882b06821a2427d51958c2e16ac8ca922e9e0f11ac783522f8b563cfa7e3c7f30f1e18dc05c901504e219640ef8fc708a14426147834f2211485635a87c10f7e18343cf85730df60ae28d6c30906f128562d98a14a0ab190c82a44ab844212aa8d1c143235913ae0a684eaa1ef175487b504f8e36413a7cbc6bf1f2d3a5e2ae8e969ff311f47fc47d587be1f52895c20323450b0e0a982c2849f158c1274fa38a6e3e8a819c6db2065409638890249edf1c6c7b74f71809e3dc2742c6191d0939ee1fd8e7a9c4f1c5471350f987ce4852845c6d921f113fe27f912a9e471b6c845482d8a7220b26fdc6b31e4537e66fd8df89ca30844728520b8c92482a1cec3e70739484e0a29212a3ff0c548ff51a7828a469a84ec1fd213945a6313916884df14b413745c98dbe172273ac5391ce9418e3719062a42f087490b457b87e615ea2cbc3ed0b2d436e10e90da8593086c16451b9829e46e28d5c3f12355476e10b91daa203185c8804a2f8bf228ba877c15321dd10c618d8430917b18ec45e51218c464482128c21904a142be06690aea15b036485650a782a2429a81cc54120712206368888088931b8c22448558e2a21528a8c3e922a13fc63608ff08bf70fac7b344398bf610e27bac1af1ee939b61f48e6c9cc300ec730520b8dca452a66ec189031a3372150c2a124153bee7548efb02c60d2a77ece77202920760a3881c9d1f02c42b184051d1e10f4309816502d20ea477e50078a6e401a916c6dd1d9d48ae3748ecea45347342cf5227845e22961b688a4867f3bdc19f52258b961ae438752238dda169a910cf350f4e0b7290fc3e301b21cd21e7c3eb079d12ae78185e0894b129425586a8a43b010c0a08742a09b075482681d6838306b40e0521b8d72161290cc0df1f15485e2bf81d8a15303b40a390a8a42b083c0a68742a3c71254789439d829a478a002c0350f9a1d0c002839ca4270ad4088521180aa06a28ddcf1f23751e5e13c87970edd479e07191e69c8f0884723520f812e025430951e98d7e47a2906c0e5044219a4144520b853e00b2904c0e505113fe687384b1095e3fe426f441187ba125420887d58faa0e72903c6e703e13c2e38d8f0aa40b17cc2f687f31096112c32985909cbb3e9c72e920382ce058c750409381ba024a900c3f9083547fe14d82cea3fb1b8444384d894ff159c2b286a30d321364523c3eb079529065238a410a6e29fa523c53d0a66291a8fdc63704d947e62e1870aa3ef0a8c1b58feaa3e30a8c1b591f0a3e7159c2b183b6834747cc0d150ff8c2e43fa8fac4850a92141a8f9c7651131373618a8dcca3e30c841804e79878216b473c51ef82a20bb409851ed9db647ae40f84eca3d3188c2c251e7885e02ca081c1050205479603f91e49c6318a471851e5818e027a8f1c6ff09dd478607e8178a3bf02048e551dd88d20ed2130c0210179095e12b85ff04c11f563ea84e8a3b7166c0fa51d987d60f228ebc59b23ab0fb41e551d387e20eda8a9c1d522a607628e8c3ed0791473e0a884b9026d47361c283e90765472e0698413013d4726040809ea38f088c03d51c58a42470e23f850ca3831ba439351bf8b96188c33651bd887e04ca8ddc76b035146e607a813285df0bbc17286a8a36f11fc28450c1808e43028dac013003601ea8d9c011003201ea8d8c2c705821aa286bcf1f21ad46be1c383b485930b040ec42c382420b0c16486a8811b050c869408b8116023430951ad806206a43b5876d0eae1d0c001810ca35715fc1da50dd87e243728a6c2112299434601890d0a2e3189c8b847dd873a1f443ee51a987120ee2790cf2115413b6602880530dfa0c4476c8f12a34f03b415a810aa34b15f416b51a3808a0f6c2c787410efe07a28d0c02b004e0edc03b8120a33f03b40a38497103b043440e84e8a33b13340808132a337088c10d85849f8b) (ReplayFast.packedGroup 6 0x4e2453e50df8aba437c79f538986b60a4438e86cf05b2049c9aa937ba0a2205c184937aa70f1c7436782d920a20ca416c871d20a20c24490891f06b60dcc320837d04e63c0c92d8a99078b17143758645078a167a9c2c30907014e0e29484650aa54e0608c8154a0f709d483d537f8152101c21d5129845e44a209ac14f026933c605c854119e14df605c900ca0fb0c2c83e4f7d9efa4be29adc6af0ab64d6a785c6c11e154dee3d782dea6f3191437585bf0b3d4dde1488340a31f48d48c78ef0a23b1abc88e537583be4da637585bf10c1403e36784e50a66403a9abc0b926ad4b2e00d9368a2ef0a44389816126824b2c8bb446985023b243038468a6e7189c33653718a5a3c8a2f4c8950bd23cd29b7c63f20724d2444b53318c8a4cc29b6d34125bd4ca629985ee88d3189c140866d24be0fcc23483809d1f4ca4747448d82723afc24642b98f3e0ae29b5c5232619127e357849ea6d3018409053678aba18f4745534b86c615749a5536582d642229b1c21f1cc94d860378288a6bf188494a446986520c9c781807b08d219c2980c6230b7e4c029aec4e510110d260b5922906914d6e93c91008843026c210516984363a548b4533786b64cda980d3010b454d6605c90a2a6af0fe422b87f4a6ab14fc7915353887e04e2931d26310254d4636781e71e7e1bec16e4f2590aa3c9479f4e33844e38ca998c62326614d3e0ab8fe8a69b08ac997534b83ce41522f4c5e90e3d45de8bb8340a6931c54114928f87f24a3a778c6af1de14d1e29c85eea68b3a7413841f7842e07da9a1c1e725c117be1ac82910e2a11d40b0934109fa17cc2f78e4511214d061ac829102c24ada99fc35d11094cf673083029e833d047ad51ad84e646b299dc361221149462d4845524a13f0e29f8fc2a67314e47ca9090a66f187c99b505f8c3a417c70a81b90b523a543365337851e0d3c88481bd242944761cd911d1c294cd63dd8838a6670a6c18a82fea593058438a906f256e1efc96484fc9cef405473b9090a66316fc336532f8c860fe439e52ef87fa4bba996c60704b9492e3118e3ca48f491c9258506a657189c12e52d18aba4b42994c6071d914c9e2d6872aa64b0aa40f9532382d642328aac20b22a949162919244a64341d4414531f8c2e21c2937c17b02fe02240b7526d83aa49b4937531d8d22158c73082cea6373a2c96f52bb8dd20dbc0f851a9870e46a428751918c221024205919100593df630292ba8a17152488f45098a12142c34d8f7ca6330b7c3d788169e173db478552bb890a152428751f5a3ea181497c52298c221432827c03b00720b5214cc64505313dee375904e8ee71fa4306855b0c3a4aec7bd42998b7e48a471e429785320a5c3998773037d4c5e29a8f5489eb3abc27a4e5d8e2a38b472e53158dda2182720ce411ea54c4e2348e5aa623390483040a180fe031c050530f89ba136c24383caa61b02c40be530ba41e05ba984c16b20314be62a48eb69cbb4be479a41c9853a08bc72e885f03923bea983c3ef07754b1e0b0927a878f0f1c8a55275a55a10f2887c6cf221d0c6614d811906320b42900c6490b3d390e7219200a1d711d49634f6d807a00ec2c541cd8ac60732785d27521d50736785829d090e413c8758167039a3db26fdc4751bf512362468fe8893f11cc24f530588e640c285dc405217541d62ae90749c73188c3378e390b093dbe3778f6ea607013c7b684d7020d4c068e68e3ca5ff10ec952d2a508794bf630486a8a5f711cc96152f98be21a1c19c50b98dc242e284bc1270db6425c0d352f7853a0d2a97ac39b240141e636d9078a5e70f7c8f652f18dbe167a96cc39b25b11df63be81e8a5df190c43852ed809a013c2d352eb82ae13da974c5371ea948ce91989eca5cf079c43d52e582ae48f2971c1af03e54b8631885af0d96164a3fec51d02d6449a3e6c031006a12821cfc7fd0f9a0e7a96fc161250d4b0e2ae92c2a5bb1dfc00742ad805200ac15652db88ae480296cc4a12106042404d81789f3b1af47ce4dcf8932373a96bc61f0ae1445688a9082a5ab157431d8870a5a71214354512d8a8644b2968c63b0e79420e2899082a2030e6c88052cf80ee01d42f1433f867e49ea966c39309414b2e3df84fb259317bc43c52c7a56e49ea930c5a124c2169a962c4e515194b0e36b887884d309a474e8592a58320cc3a352af8a5202c495892aea4830a7c92052bf88ea18dc11587150c3249ec94a867d0d0e4ada95ec6490dca168224fc4e5093d4aee1128870a57303dc09052b78e2a20a441788791dda17c41a052b58c56072c12c527b8a2649ea959c6d70b563e8e1e08fa311793ebe23a8faf250d4ac608c928aa52b144c1fd9294a55f18b430390e5228e46440e787bc9ba7374c66281a11a9549061169240a55b17f4308825ea557432c0be5269a4d205ba954c03b006e095a950c16f01ee05fa89fc545227d43ae87592a10b094a9e1c492a0a0631b3481852a588c60eda951cff1204e4a861f883b2a53f186430b8a26a53b00a40b7529b820605ba82ec6c120b9395e3128e56a4ef144c93b5299a39a161a6d2c6eb10c1355e6d28cd90312355a94bc0e101654a56745927aa527139454a5291a02a4a1c757878aa51f1884438528d8392097a6d6cd45034232fa6acc0fd23dd337666e8dad1a7206846594cdd99ba)) (q (ReplayFast.packedGroup 6 0xa441ac938f1061059626282b915621234550851d06a6256c24886cf05220cd416c835902ca2a542a88473024e14b49bd903282cb147477f91270bfa102c20481651e150ae6262871505221b3c1a98a37091a2a8428e8b3f13a2301c560833505b20d6415c93751321301e9ad8473152a2d0e2a18550967f156c262848d154214741a98a3712b6255c35786cf05220cd416c8359167e41449da8309064e17bc7838a950a86154a59fc71515824d6c239938f152917be148871508e6049c5a145159dde1f0a246c48d180e11d435786cf223e145428991768a2b0d4c35786cf26522872246c47506a61abc367829106b217bc0b0852d21d6301c7ee8a3106a61abc36782910e2a4f1c5164353967e12341a9830b0d9e0a4428a852906b21544296854514fa4eb42399318967f13c424686af0d9e2cfc99493da90eb14a4058862d251605f407b930a90cb1b949004831952a11cc0938a5905be14f43d688152061100e232843b086e439420191d3088d1f2623286708a2b449488f8eb686a72194288840f0d5e13143678291091a2cfc9ef855108e614b42a285ef0a2a291441883591e4621d43e48813101e1cc43c78e5d20f60d4a59fc6af0d9e0a4438a9125223e151c75b8fdd08ea4db452893c71499123635784c50d9e0a4438a82d9180e2a84892848d270e4f7c296847309ca049c791880f167e3cd2603c4c50d5e1b3c9b68a5890cb219429493e309ca11cc25c86af0d9e0a4438a85510a5a15149f293ad2062203c6038f34a6334c648184b43a0ae0b7a432d3e30a5211cc25c86af098a1b3c148871505b24f94550848d024e2d0c4328815270e4f9e2969032a7cb11cc35786cf22ed4f8e9f193df8a521abc26286cf152a4f7c2a853e3a24a4f9488f86af0d9e4f8c75b53e5a24a1abc26286cf15424f8e23a9176a7c315147bf53df8a8a4f6a9eec34f13214f6e53e936d147d4f662a29386a79b01dc9e645899eea16229ebc64724bd4f5610c8380a7a7060c8514fc19f82108a9e8c29106b206041a04e8fa5521c642918e8ea79f16fc2c34e4387f2390a9e6c06f08dd4d160f3934524691e4632485a12402077c1de827108a23bbc3c84eb78dce151c3948eb71fba0d543178a9b1532291405c93430456079c9a253cb8e7609c29e4c6cf05221c5454d93c71531372638b86e71b921aa29e3c5af21bd4f1622a8554a2ef0d648bb4d118522344288fc547223d4db623a936ca61f155437384db07d64c3a9e1c3850769375e7168eaf1bad4f0630c8968a77f18fc94751b78a4246da71bc5271c6d4ef6022804305c54eee0d79216a773156c30e939ca75f48d453653a38c0a10f29cec7150c8208ac43842b98d5a0a4418581bd22120d3c15c87bea72f1c54114861b10e1375e27e85f311211316396835b05224e8c2628a9b273a41ba262c72d274613145398dd706b61b3c8928ead272e055c44993a59c5a21529d1cdd7273f14a499bc4650aad375e396835b0d9e375c51884c514e6149c99b8a9b07f614e42ab845514a24d1e05c87f4a66f0d6c38e8291066a0b645289039112a1ea47f08543151a049c16f930186124142262c6cf066a1abc9a384c49f2b3e5438f4e41a73214d47204dd78e3a0cd416c937505b20cd438e905106124e7c9d186f32602149c7f0854b1bae4eac9c48e1d02364cdc1428332a66f0cd499b53018d9e4ebc9d29300a76f1e4c506539f8e3a0cd416c937505b20cd438e86f320a20c2427884c50a3a4e8c367930108fe21540ab817d02f6143408f840b271202ca9b7c12712f14c061ad8291273e285c51d8971112a4dbc88487a90ab615744d582dd14ca29b40ef86c10c8a4c029d6c12714f94e963579346a7474e8c776889b06b61b3c9d293ad275e4e7c33c9346a7473bb444d835b0d9e0cd427884c527464e7a9cec72d0d9e3bb444d939ca76b0ca482853b38a7239d427c53b186523c1a9d7c335098a29729d6c35b0d9e1efc776889b275a29749cc8a3aa75b1b3c1488715066a1abc262847510f14eae293847d1ff54ea6776889b0f861ce423b85310e3e17ac27e53a789ba1bac73653a59dda226c9d1c6410e3e149c2968550a743115c51d539fa07228ea27dd2b709f54e769cc8a50a73740e452253998c7e14d438f53978e5a2a3452893958c7e14ec38f5393a4be19b42e38f06a72301a408c8d5e8bd34e241c044c5898a17a49c9939727221c7416c86f3050a0a0428e9051066601a40a9855708ca357a9c4c07100de0cca2f4c4c5272617a49ca4e778c0e452a2f4ce770e5a17a4140938912f139de139822906b61b3c28e85510a5a4e2473b8a3ea72f1cb42f453958e5a17a41c08329064e14742a88dd70aae3c1c9c489148bd30d6c14887110d9e1abc546853f08e64d5440788110bd14e4e9c784c484a7092c1298612a7231c7416c9336a71f150c9c3c51d0aa1220e70a88830e014cde1b9837c898b13145004e6b9cd60e02262d38709894b0e2328672898b0d6c14887110d9e1abc4d9830b266e29f423984e50e5a2a6c3208f050e3e22543d48811107a4b0c16e84c50e022a640ef83bd0b524e3632285a2a66f26cc3968a9b266e25f438e82d926eb0dcc769533786160d6c14886cf22124cdc3e087bf152e212c3d4935105ba4dd454c53878e5a4e1a0f0c1e1171d4e1e9c38a9aa7173f142d15387a70e) (ReplayFast.packedGroup 6 0x2a749a78a550172228c0d381df024624ba833c6bd0f862a4429f86d32122224c75786c314ea058488a47c38d7a1b0c53a9067153a14e40b0925121221a0483787c30e724452928c6bd0d8629d44498eaf222b4a1c52a5067a24a3f2635e8a330d7a049414b86c314ea09dc52a861d0c821c442ad80b907f24cbc2a087491c4620e4777878b1c2a113c92890148ee71b4c74044a188ea0e6c28984a08b7b189c74a86708847148c21a43398e2218fc1fc88710f82225c833833887ff0fec28984750c3a0e6c388855b272a1e4c6fd882b105218343f48871100e3854211841b0c72128410483e501a6051c2de42978d7a0a5c113898c85730e6c88a9032852f1af41158a09247a055c13b86270d8629d414b8a9d08ea17cc2f687111296253c092853909fa20ac0e48a330a261dca14bc6bd0456282434a82251f9109de13b883310da20e444793f905721af455e93ef153a4b949918a09024a0d843198617052e196c52a8457210e4fca14bd2e5062a39f213bd3f905721af43618abd27de2a7497293231412049453a83610c2e25344a487110ab60abc35585710ae638541ca8a33224a2a4452a86d308e6421c44b88950f1e21e4115901520f64e7413b83ff052d4fe615c86bd157a4fbc54e92e52646282409283610c66185c388855b0caa08ac52a90150e76226c2fa908707f24fca972c6bd05722af49f78a9d25ca2a448928a3313de29541b386d508ae4fde1fc8541268d4b9615c86bd13de1b5455e86c314ea1c44092855b0d5611cc52a853b06ce40e40938897112a22643c788790eca0a4450480b920f6069c972898ca4c7498c26453f58a3a154a988c6910d1e072498853f39466449454853ef8d7a1b0c53a82b9024a156c35e8695157a295430b93ef14120ff431a871106d24fcc9438157247a0d2c4c6822504ea414a9f9c71110561ce44388899044a40e44fb89eea7df0ff409286170ab64b7c9ce882a90cf219c67952b386de27ea15cc2b927de1af43498abd25664f8454e531b824e1d8a959c1250c2e1af43618a750ab61a343898a550c6a0ff4959836d141208ac98d52b38c6a1ca477a8547156e4acc5484fa38dae3e8a15cc6bd157a4fbc35e86c314ea28cc52a845714d20ae454e4a6994d24a129f8c0e508dd4fbe35e8ac2a5b311d496c42cb8a4602c485d924507de05fc16581191e76095a0e4c62d03914fb61f6821d0bc549867ba81cf24c14fae332861283934abc0e4437984260de2988d2af10e94bae34a869302d60d2c308850e9e0314a4058862d08053936323911285731a4c34685450572444a534cf83200d29861b6836f14d124be18a83028ca31cb455441258d821af455686c314ca1aac3468a611562292497589e51ffa280c092824386de1ca2092c22b06ba190c05c892b125e14b42a38545150a2a5c23986cd0e260ff40b092df25223a344158829105e4adc3c787f310221d9c3438271200e114c9828e4d25de07fc1eb81250486194478052eb8d821b0c53286bd155a29845588165140642861b68ffe94d327940b28a0294c31b045348a970a72298435e8aad0d921b0c53286950d1a424444b88930fe63abc8508a0306d6279452492870172055c8068fa7069643d41de89810c0e452c7198aa4a1431b0435e8aad0d9229a454b85392122224c75786c314ca4b7c5244a6994c20d5436086bd155a1b24498892d0d8629945348fd3140605944f28315149219041c080b90e3e09cc8504a719d5e4baa534c5411491298653086c10d7a2ab43618a650d9227ec4f2816514064c2480c8a9702ae19041b4853926221c7a530c6c1126224b43618a650a22298454b8513144e0dec19383290f7a155a530c6c10d7a2ab43618a652612280c0b289fb13c928565308a710b5a29a2509ca1514254fa65398a750b6629929f3c5af0b562ab29f2ca0113fa280c6fd89f2a61f151c98753e387020c841b953df911e42429edc64727931b7488953c786420dbc1bd53b18502172c339516f8dba3d7a2ded16f0b794e563c9911920654dee23290baa6eb0a049954f178c4e3c5a94dd20f25354db6047816ea6b7046c25751c787e6471a993c3210dc61c1a2c2c6bf0b093d7635f86e11eb94c763649338a633084c0da8e70a6171fcc2295249826e04c4370843ea403055c97b50cd823e1b0c6b74ff188ee14bc7a944b58726042425a4ba5974a43823e4c6250f913ade08f8ff11d6e41741d590cca2d30fec43850eb84fa45a2872c61f264d42e6352931c9caf1c6472b451f8d7e147a843c6d3272940ce3599086a063150c85c4e158d663852785c2a524911cae30f872a859306cc164459f8b5216b42cf8aba9d6f18ac08f8ff103a6097c82e83ab014e0a82249c61f0e5606f42494aab8b5a2aaa721c4571c85301e2a285f70bfa141e889869b0a0d20c61c082811c3917be1c08671064e4ec2246c27306f905960b293d902ca20c488f848d0d5e1b3c148871514fa4eb423983590bde0c2437d838104e608ac86f8a991fba14b45229033202a1cec40b483182ca4f644184b3f8a8a1542418c48d02ca20c453e835908e62a6c35793c9045619243728fdd0a5a29148198fc7102517be1ac84730d5e1b3c14885ef05be15743d68a99102a4f9c7ee48319d6e0d4e242854925f20ae628e86050a0d0596262816513a20c2c2468aa10d9e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f0e0ef8513154248a45058715045211361ae9054883f02dc13b81250b662b042328a3714b20fe43618a790736187422a868d0b5216b455d88610c8a255c4ad89910c4e19b41098f07089a4bd420f8511013604640bf444d816e190c1fc868d04ee04941c383bd0fca1fb405c844c8b7b189c335459f8df631821c3c5ad0b662b0455d86450b3d09261b78ef4816f23d4124812511060e6c30e80b70a5a16f434982771efe1504388855b0d821b0c4fc8641098a08ac4ec894d07ee0e1c39e88391c2a1bec37c87c2929b02dc29685bd0d263dca47ac0b70a5a4bac2de4883816e14b42de86931efe150450647c3862a37da2dec0b70a7202dc2a08a448a03280426289e284931b0c05b85411475091e12480d1048d11a61c99066872b27b42628a06852b0d7c8d84293a742285a05bc2770d9204944a688830e5a02dc5038e2113da19048488897112a224c3f9884b10223abc91a935515662a341498a3104da4ca2149c6950d1a449454d8a5108ea0ff427e80b908a6055c1de834b21ea39da05bc277110625343648711024a156c05b88d911ba27e41498a0107fa09b44f99091112e11a4731896685270a4c232851b0aad0a4e44180b7129a09dc4fc863f0d92049436086c30d2627cc1cd8293052a27fc2a1850f2352102c06180b919ed0a564f988dd11b209dc09286930d1a13942398e79140a191440485110a1a17f420585ef0b7a4b92149c0b71106237446c93870a0216f414a8381064e0ca41494295850a4e44149cf070aad09b63c98dfb10561be43068e14816f09dc4a686c90e2204942ad86ab0d261a343209091112e224c30680b71d5e18743c98ef11c2a1f0c2d4826d24522912136c7f307f202e420084531fb2261205bc64104ee25343648711024a156c355860d0f1e212c4bc93af11ea23dc47888f3141a0d9c724923508ca224c5268645256e1f249ce925f0b5217141398a4512de4b5c78192670c3e089c1cc839502760a4c14a85731c463a0413681fd016d25e62de884b0fe6190471082770e2204942ad868d06d202e44bc8453077a33a4731c61f080133a6364896312d248d44c286450b4e1f240ef82731cc525e613b86c9212222643b28895102202e41b4878f0c1a38844a685f30bce0fdc1fe901519d2258c4be896926aa25e2674c69319d248a45104ce984e61a54048871d024a1aac349868d0c4a11943e486730c0e19142d4834b25ae15cc0ab8393047a069c21a8ce90246146c2a58e9715314ebe71089d8a73b1a4c914539386ea19ca9c2c4e508e639e24bcd12512f14ca65038943128e3f4c54d52e5a52e05f295bc645088d48a628e816b24524bda883c6930d1a441a441c883066a1c74497c381125e0df2441c277129a4e1411492b704e6220c2728361098a1b2434a868d21223a0444b889303be1e3c7578e2d202a276418a830300964b9423588f3147e04b478152e58aae144428e90519c4e2912441c277256e04941b084c5066a1b2438e86ab0d1a220c139938504524ca446888cf276a414478183091d024b940ef89eb0b8a21829c2d2b7050209cc13b83610d9208ac84888970f1e40544b75329a56e4e7c13b83610d92423c4a68315256e220c140827306c2225c449878f1d5e1904994851d27221474143828504e61a54346822b1d3240540ef88f711e60c0c78388312372150c9fa5329845640549db8a44910709dc95b812506c21aac44187c90c8a4ca49c292e491074e1413b894d256e04941b084c50d921aac34692e526521914976888307014d3e322862725524e4a441c315064e0ca446789d51e0e19cc2d48882a65309dc262911513d54b9636485ad0c721c0484f871ea56f09dc26292b704e61cb488a89eca56f09dc1b0872d256e225c3c7822b202a294295bc2770d924242928c3f7277146c61158e809fb319147ec494d929a09dc36486c313fa13144ef91b112e228ec18a822906c218fc38f88970f1e405c1c051b18d8609dc82f86c304ee25344fe84c513be0a0488ac3150701253613b86c3129a1cb42de8a72929b09dc361894d20bf1cb4539494d824a1b0c4b8861f04ee1b24388855b1c4219048488369044e277c44b88710f1e212c9d78645129a1b0c3e49017147525364848907142e0fec7e98a5c8b7b1b0435e86930d221a3c346862705024aa41c091b1064e0ca42de8e951e0e11ac33692ed0bbd24be18a83728f87189c140905e87ff08ac9774297a56e13f213bc2770d7a1a3414b8ac31c9a1af414b8ac30d8629d413b8a9d07fe28240b092bb13de295442a8ef725bd0ffe35e8277052e2b0c34681a586da07c2079c0b9024e1b6c29984750e26156c6fd90091026203c40b87f31d5e3cd43b39007201a4a1c0798293034a035c1eb83bf02be1ccc3fc8460858f1b6c994429786d21af414b911513190a5e35e8a55017209dc35581250c9a25244a686c314ea0a5c4978a9d0a720ffc51986250f86282432086950d1a08bc91e8157250e4a44415882f0e7209cc3c787671132096413881a720720b1c0ef8123060627ba88ac6bd14aa24bc54e87c314120a5c38881250ab6187c9778897207238844f750678a5210d27e4c6d50e3d24be35e87c31412252c4a78fd28f871af438886c314ea04942ad86ab0d2a1a4c3468fc90f862a4436984730a7e424444a889910f21d9414889ef20ce) (ReplayFast.packedGroup 6 0x2b845ab80cf02862e92850d1791579419e07e918c94d729ac5d9505f851a0b72808c5632021415633889cf87e633da4dec9cf137a16b44e2502d8bfe181c3365029a0be29d2808c47d0d7e38ea7f4c5d50bae01ea2d2c6df0b8216927ecc6490dca4bb27e7c5c325e13ece10a8e70821f043c00581c29eff048c8188abc9ee7012c02784e284871ae41214db59b6a18ac2e08f752435090e2e082429e030d848488e2f1dc1068e1b481a29de30b6c0f44ed781ea40a275dc0e101ca43c2748cee324ae09c2740c291263539e60b0847709fa21564178eed10a939de10f82888e53151c3944e6386b2404272fd38906fd395e294843c8bdb14c423b93a91bae0d0444985ed0e3d390e1f583cc9bef1b4c29f871e9bc716a445e48678dae219a287c71925fa143a6e6d1091c5e421a6adc4751d75179e29b84f8884b156c98f441d884a179c20e4cf78aca158c2ef4ce9815a095a630cef503e50e2e2d385a107164742587c22306652c0e05b8f751ce2085416748a5843a075a43acce11b6206246ad45eb904a223c27c84f70bd619fc38f48678c763a423e2c64711491b0e044802c8bdf1c6496945898d1219fc1af87c51dc111a631d83c10aba1d1c7118e9b0fde44dc45e42cb816e00ec01c82d284ef169c9f685a084871b9432488650b121682079c36f085102de2f780f3148a1a3405b80f308d209dc16589f902ca090c4ec43ff86de3732092c36f13d903ce13b846907fe139423980b7024a1a3407986c30a7a1b02361c6c30487151412146c384922a622f7c5ef01e51b0631d8e788bdf02dc346846907fe11cc13b86cd09ca049416592bb06de4ccc6e682490e521c9c0ef81230a5a18bc76b8813101e212c75785ef07fa39e44338a048bdf29449708a4c81e702dc346846907fe11cc13b84e5024a156c16580f313b2233c4e988d10a7a190c115835d1cf227ac324911313c605842dc92910c2a185c13985ef160503ce16580b70d1a11a41ff847304ee139409286c10d861aac348868f02ca27e446b88db06c6049c29e8643260a39e44098a050f1e19248898a0127ca03cc43a907b12cd1b2e36586cf13d50ffe1ff8469016e09dc58790a112f12c3e05b8547205a1a3405b827708d20ffc092911f1606151c39483550d26151c7ee85b3161e05944fc8a0501724d0c8c78e2b109a27cc32c8eef27c2401c5004b0f8c6e185c2ad89d313b21c5411585b913c64f848fa89d50a220e6c7214b0388d202dc13b90a1160525e64bc89e0960727b40b28a0692f305944ff43ff816e0dbc1ff45b98e2a1af21ffc0b70d1a1ca42a285470a5a07c4092855b14fa2a3451f87130c2e0ffc71089fe87330e642dc8570929b16b445e48738c5a49d2433c16109f9100e20184fc8d7b14dc1ffc16107fa0ffc3e0882b088311048374469859602dc36086bd0d861a344fe846913be0d74124836f257637342ec842914764fa42a380b910cd11a636182cb13fa0a441ab82770d9e08ac05b81250d561a3451d864301724d1453686491fba444c296854714ba296c85a92c888831a2427e4403905e1d9c0d342cba14202de36180b7059629e21a3c64522950b2e05b8a59016e049413b8347154214dc1368a3707fa3d641658ac10d821b0c2348979105631841c3c55b1cc50d1e05b82cb1582255c4ad8277024a1b0436186930d221a341a386250846146c8928f7f1fd24544201852d0c86253432285a71cae111c3e49319042e0fc412680e100f6397c42d4347816e0e1c092855b146e187470a8839273a282c38a934c859702dc1c38277024a1b0436186950d2633a4409834705961c545059323012227c443980b9146e2c3c1cd911116050b2e1a380b70c6a049430b895712b60e1c2ad8693088248a41658a0b146e08ac70a83f9258121ce8928f7f26e22a52220c0b713220d1c674881304ee18d40928617070e156c34992291416059411489f1062a27ec1c0835504e64e3c83d8a950f161cec366853d1f66388c43984410cb50d1e674882b016e18d4092861712ae256c2ad86951eb22a844bc83fd250a4b7c9438225146e282c0ab8e2326220d1c3c58cf7132133a66f18f5919d1378e0928617070e1aac3068571072602dc13b9101146e1e3c349924513223f3c505816513e227ec67bc35520f533a609286170c1a02dc13b9101146e255c4ad855b15420ff42009311132111a605b8a59016e049436086c308d2187c630cf01132111a631284650c0e02dc33882731eb2184411281250ab611a441592df250e282c0ab901906aa190c829446988ca18941c381250d561834234857092f32a8496f92872402282a4a6ca5915764e1454a48f58f1e3a62441ce71064e39aa3f3c6cd1f65108e202862508ca108a20fca0b02ca27c21c3c0b714b20e1c20f87c38a7a2a5220fc387016e296420f86838a6e2a8220fc0b704ee04942d98ac10b5a2aec32285a9083e19ac2fe85bd8a3a3bfa1c3c68d024a09dc05b86c314f216b455d83870b662b0432286c122a216a42238a370d26156c430861d083e16f44c886830f8639846f1826d0a3a2a823e1c52d0f862a542a1826d15411f0e27286cd10111a0e3e18a58883f049405b82770b662b042328a370c3a296422a86c30d1a16a42d68abb10c229e42ad8693083e1f0c97a87e70fca20cc4038683044e4cba341c6832239)) (q (ReplayFast.packedGroup 6 0x50c5b7497f85da2f9c018897f04ce0304580498780a6261a4bfc1510096158c2b2807312fe07f40ff820317222ee45fb8f091f5125fe06282ed17ce011439f8bf507c6099c5f980df16011d8616c8ba7008a1d840188b39027a03ac09484b9137a2ee40ff8a9312fe098c5804a9395262a0e5418b0092ff1a64352869f0aca1a4403980c501be3dc44bf873e95272dbc0c08f8b16ad26f64de8a8383122dba535c04500862e9c1788b38937b3ac458049878ed606a45b7497f97e60f5c5f84973810e031405e49538d4a1a441688a8292a33dc45f8493f8192035457c493d8c0217e482a91130cd919463288aac91a70c844fa472f8b5a16ac55e44eb8e5e06040c18aec83cb07941b184ea83cb0794275c4eb13e107d62b28569042607d2397cb2f032a2bca047c0390ad2159c04780f7005912ce2b28569042e07d2223ca0b27ba27420f2c44709d615940f288d303ce24f445441e58aca15a427581f903ca2e7449f84b312a6254445444b383ca4752223c4b30aca15a427581f9088e1cbc5d1493f8dfa2eba397c4eb06e512ce2b284b303ce2aea259c4eb066a15942b481f906e62e8a223c1e71409107e20f8a78866f1b6431e835724b507960f286910d321c0c2238a93066e1a8c30585630ace149c256855709623fec1f7918b13a20ed45cc885f16b90cde19b81e50d221a6438184471526079427589f51766182c3528565068a0d2c4698375178212cc9c48f8b14d512ce3528691209e22a219bc1e50d221a6438184471526158c2b3833717ee47cc1dc83ef1f210cde0f286910d321c0c2238a93181e0cdc8c58b2b093229e219bc1e50d221a6438184471526303c4b983370d221a640f28703088e2a4c5cc856309660c9c95b44b38d221a640f28703088e2a4c5cc8c0f17ca25cc4c8823d048a2f04574920924e9111e348869903ca1c0c300860b0d4a158c2fc85690ace19ac336828506ea0a04072834503ae12cc223846b077225fc16a872f17ee25cc607472f8ac615944c3893f137a2f1439744b38d4a07942fc86010cda0a0414286910d321c0c27586a30ac615a455584b302a64314199497f89d627d4732804f12fd2aae0f285f90c0219ac33680e5050a13ac4fa86a30aca159c34883ef14ce12c473283cb12fd28d651a8b7095272a4c2b18565157a2aac55a4acb843e182435185f90d2210ec25880e11cc92ae61ed83d9181d29be11f8cc694cf158c2b3916c946b2d842c78b7e94330f841f38bf493eb15942b4914e935b15942b383ca931f0f2c5f8498395c22b9c24c8aca927f158c2b28a6f14cd234e46981e7127d25ce5f286a50d220b5484d8b2b093226b24b5d1731625245e24c8b2a91f745fc5bf472f97ba2f4c24c8b1e84db2c648c08b4e83cb1cbc136832b22ea158c2b281e51f520fcc30585f904b2158c95b8b95170e196456048a98c161a948ee472f84461594275856903ea182c3528375068a1cbc5d1889f93e20d5c505472f89d627c40f385651575079613686f30aca13ac2b4822303ea17e4326897312d60794198828721ed079627586990d4615940258049009e22a4469893f09be23ec48b83c117f22ea45828bfb16760f8c0f280cd243a227c397497384da17542b284eb0ad2088c0fa8ab912e625fe27585650096234c49f917b03ce245c5d78b33097e2ea24b9c26d066218042fc867108da43da4b5c5630aca0fcc8c1426d8aca158c2ec8223139e13ac2ef8077066648a42b481f50c02182c35285f90d22497c33888a506ea0b541a285550aae14b429485270a3a05dc136896b24ae2fbc1228abb13e2079c56a496b93ae286451a816513e909b62b1898f130625ac4b9826d12fd4b4e395933522114b0611189cea2b7088467b49878ac615944c389829d0f158c2b490f097df2e545698413172113ae275831513a22f245f7860b0ac63a1c4fb915aa56f2d744e84e878c1617e4743527582ee155a914c5630aca088c914525795ba2f4c2098bd8a4530fc42ef5203864a43da596cad116c608fc5af4aef965a2bbc0c48b4aa3eb084c7594e6f8dfa39ba8eed2030695456e8ad8a0aa31f081c1058b86a0ab15942b4828503e513ae5f78381050226443528bef0702432430589f70d2241541678b0705b2463c15880391ce646e40a7849109723c0c1e984eb178b0d3c50544eb971a2f145ee82070dfa13aa8c7c69120aa1a9416789d0a0ab2fbc2b1856920aa086414081d68bcf0ff42f35055a3aa2fbc30085f9231e087482a51d58d321a4438351b18416035413c51a9885e0ed2784c5630ad200ec10c8f0903ad463e30085f90cd9261e4c785ad130d463601e85630ace0fbc8ee8e0694ef14941da4a6f94de16b453b50c98aca15a48ae90c8a2ff45fc5af515b96ba26441a78b8c97df2fbc34c85630aca1a448ad87070bb1456e5f786910e1e45e45614bef862a27442b28563064217645608a93062a2f245cc860b13ee2f9484d833716bb2ac40de8990866f2f9430585f904b2097c4ad8a0b06ea456c5f7833716b9455e8dd809ea23b00cc1038b8e9db32d245ae818116fd2abe2b48567155d39be0a683df1db239ba889c2171d6544062b185651dcb01cc03885dc957315942b391d4952715945494aafa2ae3b92549ca930b6616ac55c4a938ac615945498aaea1e308640eb465796fe195c5b14ba596de) (ReplayFast.packedGroup 6 0x25fe019802f15a51f2e0fd8eb31ad11d5606b8a5e8ea7303c8cb8c008a2f00f435185630bf2159c34891f3076a12c49bf81171d410e762b289b512fe1cbc2d989be86271d5400186a30ac6159c3488af306260fbc53384bb23e60ed45688491081e145c5bf87cb131e08e45bb84b1011e462c5a58b6501021d4c1ce474f8e9e207a4c7cb7f0d3218042b185f90ad21a440eb8e8704362d8c3368b650e0a19544d647cb96be0c4c28b8b7f0ac6159c1f783b5081e47cc24884bb15a2299c06f8049007a1a8c2b2869116ee12c46ec86f9011e2d2c23280811cda2af47fd811b0caa25fc03d8b630426087c51a8b6515460e740de8753a1c6206a28bc4bb15a2158c2b383ef076a103c8f9849114ce2de435186910f662d8c068898f0962023c5a58a8b0ea61f2c28b49bd844639924c7c5630ad208e44528b2c8627263c18949ad8df62af24c7c5630ace0fc41da840f097a1bcc8e9849116e6012434c86010bf215943488b770e0e0f8c7d4864d0ce2037456590f7086604ec56884ef01a63c324c3c65322c925fe2b289c113691d7e2b185650ca23c146068c130df21cbc55b4755800615943aa8e6d16e11d5600187550ebd254635186911f411ece2b185650f651d7e2b185650ace2dcc1f78a67097647cc1da8ad1081e00bc03f80c7013e1d343af911316c2098c5b187b38cd23d8a3afcb7f0ebe2dda3b0c2f113e91d7e1ed80410d461a4487c84b116ca462c5af8209243a2cbc07a8ed723de0bc45b6826716c11d5600184550eaa2de418985630ace0fc453b91d28eb3302425f8b448eab1444361c4550aad130e33885d880171a8c34c84df17fa002c60444bd8c02158c2fc85650bb2456c33844bb8ac6159c1f791a8879b2d1c1e684bb097a2cea1e6cbfb09862d021ccc04b01fa1b0a189cb7f16ee2dcc34c86010bf21a441e6400b98222d1437c84bf138d000e5b7800316ae0c4c1cc400397ea2dbc0a580031646023c0b88b0117a62b84064800b00fe46ec04e43998732155a2acca2102c227ca1e6c7030cd61be43298abc87332dbc1cc814b17e90e660018b2316de05dc570817316ae2f4c00590e11e3e1dac06781a8837f1a6435181298096013c26f410b81ea3a82047c049011d03be2b285671c85002e11c824504822e447438bb88007000c3b08bc70212082c1038bb912a62e42001c0ef0ec22f1c0a28003167203ac094810b1506002a094c7610ab22f1a005c0eb00862fcc3b08bc7028a00c42b285670eaa1d643af8edb07a630141eb8bf1079a12e409482d905b612cc5d3400381de2fcc3b08bc7028a00c40258ab507321d644c380031602010439f87750f662e4415a91a702162d5c074800b037e1b0c5958ae08d8715a42b380370d851ece3b0800316020424352869105a21d8408489531772158c16b8263174d000e1cc875900961d845e3814500062e4401d906716ae03b4085855985662f4a001c3990eb215645dc80ef17e6261c55a804b0ec22f1c0a28031056a469c0858b570006002c833873f006e1dd4570823f037d15663b08bc70212254c5c891a71f1a2d5a1ccc0ef150603bc5f98ab50ec22f1c0a280311db601145d3839900f23aca1ccc03101de2fcc55a8761178e051476d8047135a2fc2077c0ef16ae2dbc189c1831f0a2c02078c08101a20272077cb6f01de032490c8b0081df1d845e3814503521d845e38145021200c456385590ac615943b5876d0eae1ecc0778b9112a62ee410580f1055e042c18980030de61bec3a18bf707a6372a078c761178e04244a98bb90416051401885630aca15a42b3917503b22fdc03c90c1131d03be3b687b30ed61dd43ab81450062081c15a921302160c4c1868003001603c407786cf0d5e1d0c0df81c3108a187c41c83988ec300c44bf8a6b137a1d845dc8b6f02860354799876d14322fdc11189cf06420cc44698f0f174e25440ff8b8e9527187488b4a198ec22ee41068b6f01aa050c535803114321d0a3b0c9bd0ec21d5c2b1856915262b8401b808904a22e445e982b716de050c08580e901d63a840258b3895272be43b08f1f15262c0403f809d04723a1c5958b9095272be4549876116322e445b7814321ae2cae1228bd295f325fc07289bd018e3e2c5804a93855e2f245c882b717a526f65b78b57028626f45e94a6b808a29ac4fa8ba6937b03b43b0875702160abc15b8bc9172125fe4bf8ba7137a2ee41318b0121962cac4bf8ba7137a2ee40ff8045152600c45708af917492cae4de8bb912fe2e9c1318f9916012be62b18569047208fc8618b90937b2dbc57c8b01031e2f9c4de8183167235645ab4af98ec22a0c3ab804916322e445b7814315f200dc0438ea101d22f4c15b810a95f325fc5d387610eea2a0c58c8b9115c22be45e94b198092087c3b08f1f0ac615a401d8bc903ae0944157823915c2435c545813d16ae419c59c4af9848a4272541cbf3130f035c5b747618ec225fe10a8eb292a30f4c34c86a50d3e1594348895117e91d865d38761167204f44c3804500622a0c4bf495187b245ec4a84a83818a1cfc54980df15052a4e55a8bf292ff1d845498b388ec305443b08ba7008a00c44bf8bb903fe098c5808131004202f406280df16de2fcc0a1873f156b0f8c5fa497f92fe0dd45f3497f86aa25fc555c36903c925fe34c86010e4d1d865d3876112fe))) (q (q (ReplayFast.packedGroup 6 0x239c01c80370a5205fa564c6330e2200e401b803b159623043cc8907255222bc1138275154605e448f815726be2ed45648b8495971cb443bc87712952b2601c8037048a0adc6184ac786ca233c1af91f711b12ae601b803b045e451a55ac6451f9d2a063118a80954700e401b851d02fd2a0e01c803b016e38fa540c03b007a4f3a53bc28d139d29ae32a8f5a935b00ec01e89ac94cf00f4496858312850b2e14d82ca946b24b42d98942945f149c0bf4a1b97fe38a24fac5251169162e311858a939f156c795419d833a06546a441999986066463e49c79afa32dc69e49b59b86373c68749ad8d723fba12dc62d04b525fe1e08e8292e7233c0b288d8927f233c460830b1295161e01d803d0c52161a491c72b069e3d022c3cf6d0b0e1ae42f048ed8dde02dc14d85ee8f670e6c71447998a4e3752165c31505951d86026804b0d4e1a6c18347558a7e150447547518a721504476474fa3ae166c01581f287d30fa49e1451b8db2437a28bc36f0e510146028843b018a145c5b980cd230e2bca28bc43b00a2145c2b4856304a2000c1c9845d11f615948fa84b3146a2a9228bc05108762d8c06590cb15e512ee34c86a30976137a028c51701a610ec34c86a300a2137c2598b7280a3145c068843b0e9e1d4428d8b7700a22cba28dc00307261a6430086090bf210f4232854d0a362d8c392845d03ca37643af405181a210ec02880550006158c2b28b6316e211748fa8383097e28d41e18a1b15021f6c1cd881909d11d4628b80d308762dca3a7c5650ace0f4228bc43b15a112ee1f5917a887710ec06780c915923e14572443b887625cc3aa443b8ad210ec2b2915d019225cc58484b3160a000c21d845d161a15a42b1825115ea15bc34c85650d222bdc2c784bb0e062a8a25dc45d0df22c32259c5650ace291a22ec3f30f6510ee49f90cb14cd0ee6067808d210a4722189c3d71db509e62b18569230a09446b44057937e1d848be400380ae000c2b185670a4e14a41dc41ad841a08141058b9923162f32085c2231db9023e2b185650b6616bc491407d8096042a02bc313000600f435185630aca159c348805707e2474c1da849109623fec08d840f22ea01f425d8171015e26d428b8cf70bba39540258049007e0134379864d14321d540478c03172e2fec5848baf07ae00cc222845c811f2e0c5ac8181167901f602b86a30ace000c2b191d31ff645d434884b1022e046c1f883b5062618242fc843b12fe1ecc533808f04f22efc5c3814b00fa12cc0d681fd173501f600183f10bf2158c2b383b50c1210ec2b2807d08ca3ea20d6c3f10f662efc2b3856323a612442b284b302622e6c8bd8b35008a3b440d68bba80fb000c1f885f90ac6159c1da860908761ecc1898a6723a6045c207803d0ad22c1c016807d22ad09e6047831300ae000c1f885f90ac6159c1da860908761ecc53386a323a61a442588117081e046c01e856904f2012c098802d00fa027c78f876b0e9e26b40d4474f87e2158c2b28fa9231a48a213cc003007a015c1f885630ace0ed4351869123a612c408d8ffb22ea17e4304843b138e023c18987b314ce25fc20784910aca45ec50c8ed10e9e2d045cb823f014a1d443cc8279179646c43268189030244045848f8b16b509e62b185651f52193413c49c78f66158c2b281fb231e08140ff85dd17124c4c5c0474fa2fa082411f8b31035a2e4a104d1bb0149023e02b800307e217e42b18567076a182421d86a323a63fec0478ae6835b0f644e0408f80060fc43d98ad722ea2b4c102897f0626052c00183f10f66299c2b28e6d15c6011c1ec8b8e80af0c4c00185570976082402b80cf1f0a2b2202bc003007a155c25d86a30d220fbc8f984b10236045c4e3813105b2159c2b4804b005a01f42b183b5081e0c4c2b2808f00ae052c4d68ae723160bc4736809f172e2ebc855874d035a1df2047c003007a155c25d86a30d220fbc8f984b1022e271c10485670ad2012c016807d0ac60ed42078491139e023c5868b09159246e41f3809f09721d3c27449cf800600f402584bb1f0a3daa104c0030aae0fbc8f986a30d2212c408b85670ad200f44e3804b0ac60ed42078ffb092212ec1898565016a3dac51781db237212e43e582091cda297a104c97f0192010410491e50e9a1d0c0a589ad1ab2063c5f6420992fe2ba45738ad3029608224e3c0030aae0fbc8f986a31ff6158c2b383b50976182c2b489c7139e431c0ed49cf862603242b2800307de45ec7688a5f143245f48f98491097625fc4e78ae915ce2b345718ad3097e08261048744939f000c25d897f062603242b1856707de0ed420791e50e9a1f2c3a149c78aca000c2ab83ef22f63b448f986a30d2212c408b811b1ff6124425d83130ac615a44e7808f138e28bc0ed49cf8626000c25d83ef23e612443518691096215948bd8ed114be273c01e856313ea271c7028f6a93eb0c4c067802f0aca000c1f7917b1da245f42b18567076a103c25d803d0ad2012406f802d00f601f40fd89f4939f2b24566808f139d299e06a80cf15ad27d650c89f494bf2ae45fd83e7180128660a5813f168127d639f8f1f013e2b344e7c181159d271e4bf917d161a2c2457a8ac915da2c141f3814b0412033c4e0c4bf0e8926fe023804517511d663ac8bfc936b01e40318516935b052c4c7c1491795) (ReplayFast.packedGroup 6 0x24742b5803310ce244481e88bf0d6a3014466919527062502602c03500620c848358f4d23fa39cc8a885391a312fe65fc8955224a2444433c88d06d2225c42588f110ce22f40f385a9119a2ffe190870a97f300cc9f08545209211fc916836f120a250446686b323292fde14682bc97eb0cc41978bf38f7a155a5f8c32b07012fae01980350b5615d23e6c4750f992f9e140805d0b9607443398b9306621c2a03ec6d7078218ec29783fd08ee3b542254011802201f2454c01111512abe0088aae97a700447f441c980220722418c01110612f2e0088eb6878f00441e34bc78022491a5e2c0111ef52eee0088f6e9773004498141cd802207325d4c011249d2e9e0088d5e8f7b00443de4ba580224932480c01112012e8e0089242973300447e94b9380223c1a5c8c0111df50a8600882a0895700442554b8980223f425c2c0111c35176e00885da970700447234b7980223f8a27fc01109fd2dbe008901a96bb004481d4b5b802238725acc0111e752d5e0088e06968f00447814b4580223aa25a0c0111d792cf60088ea09677004472d4b3980223952016c011005901ee008807a966b004472549c182822702595c69d0e0d2c8e490891511ee2bb449d4b1983ce219a586c241047a306204bc0970819219e4338ea3210d2c267c289ac960f156c35a828d1e692c16351869b0d421a4c9a941f38c9207ca580c3591d012be6140934e8627011c1894af78e26356a57ac36320b117b636985ec95e7187497a42cb88ae0b2a28bc6e70a2d248e1148922930f11544c3438b8c0a0e2a2c4c6410b11128635984a095db18ec7d142b98c3a0ae2573c53320112b9630e92768e531b9c39443ff8dd20ffa18cc0b706312b8e05b8d6e95c302dc8ff42d5816e0b52168c0b705a11b1605b86c4919f11f44674adf816e436a567c1530e152b36140923a8f231b943c84acb8a7a425a564c71320a52ae61ae92c8954718a47474a9f8da63f0a541c71325292a0636c8eea946b02dc92949b78e224efa249c6b5092526b61b48cf092e717f48c849578e264bba14cc6230531027e358910e802b1c6454f4009936e000a002c61925b5000620980050e9a027c00080090029252e49f89438b363dc249fc0b723490c4e06b8312880f104c20340ab80220ec42418ebd1d5202ac21e493988ee132480687f3102524b618382ff02024952489c01102d6386475549078306324a2c3c47d0b0d23ce0c7819f1a85239e346869309bd2366027804b090a21f2467c04f009621f2462c79322323852169c0b705a512a605b84a91ce513560a8919d21aa04c409b84d5087d23060018adf08262faa45dc0b90c6e114c22885f30cb24052457c5c71dd103c612080f090c700448e344f388ea1b54319835b24ce1a2c43188931dda1c7c2798340861b051415a830c90ff086c1628ec121dd21de1ee803501ae052439f44d988fa1b8426c483f8e360a7442446978d9a18d41e085af0b23164434b844a8bc70bf483883008b0f1aec2584407819e4722167c3dd07ca3832165c3f90c6a112a036c6e11e8501ae146830b13e901a605b82ce80cf00443de8fda80bb188c2e5921a807b00440258f388077401c7c192868073009420392a526fd00de2e2866a802f00446af837c802b00d420983dd1f69004600880b7007200ec71f803d0072004405b904f0d4e005401d82cd0656252c4b9883f120d00561658010802733141318d9e802301b454080131dea01ac43b887f0022019c05e88c1006e23cc47389390b0e24b42ee85ab135a22bc55c88d901720d74679401390fe2a040088067017a00dc034803b00d601b41b7836d00260ccc47988e7129624fc4b980b9120e38c451a85e319bd004e45d8a8106de01a40098131002a01740368017079624e40088067017a23cc48980b90782049c64648bb95020dbc467487f91e6019c0368037081e11bc00880bd118200e401d887f0172332c63c82b719c521fe22b8877806e250a3ccc5a90cb502fe13a923880bb1b740368017002a0f2c03480130a2e151c89c4015802a005c036824910ee482a01bc79900ce004400a806b150602fc2fb8037118a4aec91691451ce222e405e805c806f02fc2fb8037007621fc3cc8aa31176255c4579145069e2362551c7992576255a45dc8cf00d6005473888b9007a160c01b803b10fe22bc49688bb12712a0e035806915024aec1998039006e004c0088aa306f605e41b6816e95031e644ab4a678dd20dbc39349f58d6a41a24d6c067007601ac11c8275037a0a246ee491f83ce219a45ac45714d121de7ee854707911e663cc890710ee22d447383f911e521de4d68943006e00ec43b887f115d21de45a88e713ea0e6c30e89ad1286247c3208711044e1d1c4198e2911820b2c541897310ed27d645a88e714ce22bc113862113e9299e01d89ad128600dc43f49f5935a250c533891f0c821c44438889712961b24848854111e5247e2ad855d125a2a0449c48b5935a250c01e8625017e23cc4a588b513ea108c3648511120e247c23a8ac786d239024d6c64d1592019c0358289159a239c4d688d923ee233c36a87991546241c99c891e935b1cb44a580670c9a01ac5648289135a24b456688e71596230435a8ac7007200dc3cc8aa302f2241c48f8157257d2b36033806b051200dc01d803d0c5a4ab472b4ac99592)) (q (ReplayFast.packedGroup 6 0x335a0cbc9c7032e32640cf8d1a9c6b335c06c8ea49bcb454c01583c89b43483c0164d8782ce00b2020c045008232026bec7750385084e026821300f531d671a869d205d220e7ba8d7d1105311e6238c74876b149c1da4d7d853e0b52639cd871af930d60248c3498bb46cc0594c47988e060c0c08c72988f340c0ca8c768337065c0cd818f031631ea614cc29019e035c62e4c29988e034c6d04c1d983a32c40638c46982f30a460b8de49b7b36f465e4c1781a6033460b4de5989e031c65e4c29819e035c0648c289b7b23cc6de4cd7a15e42b466b43b5876a155a680c3ef1a01307606780c91839341e4a7872d12b534060718de487970fc41c283e90b820f2a5d1c7170c92483c5d1413d828604f263acc751a0e06246804ea5819632f2751c42f23553a866548df3831234aa150c04d054131b61ec8c6c9bd701046464de78196034460b49c1808627026b9c191031235ca150c2a1005a06bc16a413d828e04f46a24d05827e052c6824de5a366479a1dac11f02fe05ec0448ffb095e1a9c24083ef085e479c82e83b49b5f134c09c45818c56129e35c8e3c8777160425383ba9b3f367c6d7820d03fe37aa6d7cd9f1bca080c6f94d9f8402083c1058de69b0f080c1078d949afb367c1008dae9af7184c282929a9a4b052488e4cc383123e346164bbb85462eea2bac6d30ae9328e37584de92470c2c0f38e0c83430a3c1a78923235a124a0ceccb51af6065469d419b9a4a35f40c48ca2832f06740cd8185032e31f20cec9c7030606046444187833206740c08187192906660d0819d0331068664c8d1b0342361a006cf1d0932001c0068cc280030f7400043a7874e00b222dc1e70a7a0f0422d4e9783ce049c6a84e8f8bb20fb473691489d0b18ec8864e8388ee3e7c7f84b07960e224a740c0b70aca1bb488544f788ee14cc27b45078c22181c2a2850688b702e43218ee31d221eac2f9930a828b050425f84ec821f051415a810e873f0f741cf845a9cc3039433483f308dd396e0d78599009a0fc42bf8e6104a62d148d7419d830606726bbc07526c1347e3c7907a993b32746bb81891a3d395e2ad828f0e2a1b5c93c8d489cab11cc36d902a9a170f0479a880f1d0511a690284689957048c6a38181031232aa61ac0dd00f530be6858c3501ae30ba685c0d3019e342a725c57f03b9391e025804d05f9390e1de8eb49c7f013410b807a8a370a3428d49939326387636a933889e70a442794e1b84524dda50dc34f1435386636f85dc999309142b7898098cf01cc03c8288984308fc6334b0d961a332411f8c2098af00d4019802f18ad383636a82dc9a6316a441b4a1b851e4b4c88485a90f821efc385860d0f3e0c2450d4cad9a6206246564e078c4224da205c4651f251026204840b0059377657b88289bab11b42358b350e1619a41bf4dcf86560dea6e1c2911cc605846e1489183ce18f41b1822b052202ec4484dcb8186030401180711ce1370e6eb87a69adf082c5c74d5f86da1ca26adc6a9095a0e4c001467b8cf620aa6a4c5ab0e5534f60eb832727a934661ef83a0926b4bb449a4d0f851e273a531d0b713721adc5314cf198d201a414f8e7099c710bc1d947d582961f5266fc65901b21182665c55d07823a12661d1cb082643a219ec229272e1f0419e4cb78a7213da649c5630d721aa263cc62b243531a614d8068986300c40a180d50e6930661af908e982708640344c0d8dbe170435c8704980b1b7c2e1870297f3084497145c784ea248a045c08b016507b60f685c726292fde5a3867097d7149c34d8ffa963348f4117829d20ba18ac0e9817104bd25263118670926f1c4c8b4492b81624ab47ed491d805e00d42cfc59f18d124461b688b6920b1b847af48f18d761b7438348e58b96409a466c3ef117f038c23748ad87de11ba446d3cd0a9d22062368556901b00bc01a851307f618647e087cc8c733d447ef42b9926e0ae44a4892b0d7218e44aa86dd206a1c0c38388bf0b520c2419088cd06c6210a2bac53f024e20342ba486781c20a2231cc93712920ae44958867122218e436886b9111a1c3c38588cd06120cac44088be911b219c48886b90b52223438386e3119a18e48118574911b18e4368830906560c8445f88cd11030a341b381271e5a15d2433c6b90dc240f42ca8707117e16a41848321119a0d9c4338895207223c2433c28d0da200cc018879f0f520af416f86b70246241423e8e9690870a3480f483786121c2a3d1c36516311af61af8e408aef0d949cc42b9929215dc15c89368af31b8489645758a7e392215cc61d006600d415c88cd0af21ad445f832b0e1616a42ba8839106e3cfa2bcc61d006a00cc2bc88430f461af441c883720961c2a35ec03300620c241958bf7117d0ae6017803306421b8c7a48905057240cc48e8839111e20dc35e89550a8a0dbc82446bd86421c2c2d486e30e0e22041de888d220e24422bbc937129223945fc891d0d7a14b443389550da215dc4a0861717d620e44478837111648bc752835f119a077c22488d68aef11945fc891d0d7a219c4aa86d10a5a424444b88f10c1a24743898033006a0ff42a58387207a22b445f82810d6a19cc2d4857690cf151c47889110dae2bb475c85ab03ce250495d88cc8d7b2fe448e87130aba219c4aa9049245a23c41b6894111ae185c35e486797f2) (q (ReplayFast.packedGroup 6 0x3a441804d2380ee01e41994ca19a4606246504307863a1ba41834bfb8ce643b433843d587aa0f7c5fd4c619a8628da183cc61060d337e4008cde9a0710bc8e64b878e5a107a587c6e1110e137a0fcc1f91ce122be2ff8f1a83f322bc0fc47dd87060f543ee83c287cb1b2436a83e493d311f426f491d82a62c3a0a1c3e707be37f209ec14302791d0e346869309b90f9636889e8827b04f469381411a050ae648e82b883372e1c3a1819b1b2e0f947094d9787b20f7c70542c985920d2a65accb51b62099c6cb4f4188fe12c24bfc6d712fd3cf6114871525a13cee14882dc9bbb37747aa41a183424b4a79cca071e570a3c78043ad8d7217441d64f0d8db629da784c72b14913c1e518872d146511a61e084689c4b3aec1444401844e0ff438984010cfe1a14712939888030ff43898f531c8220ac33e84009e071cb454e4efb83ce37b23ccc2730f313bae906870a9dd30e4c87f4ed586160a3491041a186aa0682298c6d30a623e524bcca9112f2296a619cc332501227e1af889e9d8329d426289de9d7b1c5414786b721653ae613993729d6f01ec5a388ae9d6707bc1c54ea787f21864753454f9c22153a750ca510e5a2952055c62d01553a0e148901e8c5311dc366852f07823d4c741882b10961be445e42d38c523a820f9c1f305a511e62af847910f13a2e1fe8e8b1fe13a861d886bf24c93a6638f84f5912a224c27a8af69d2348fc1834e818b661caa2c8c3c10b2117b614785ec93731a644dc4e6b8e3211fc7404e358db60a4443c4e2fa692260265dc35f197622126adcfb31cd5349e0a1813d1a192bbe1409372820b041457749b98d221a943518d5a93630e148d549a9812a349a3a5c0d104161d2a2e7c5cf0b9a01ea0d8c1b121e126764dc89b1135223144ce474b84821d2c0784e11895e0fbc7fb4dff8dc61c1c34a83029beb0a6c168430580320074058823706090f861f083d51c210bd607f82f50271321e0c18181190d071e070824d011506de0e381b69be708bc9ba4de7823217545a34ddf862a39ca6edcb350701374e37191f09a2b34546ff4c219966031c624423d847a377c6108df4985b033c0648c2c9b43033c0648c2a8bfb1a6c25643a78c5a17f4764843d046208b41d34d738dbe0e2a631d36f12c5317e05b910a98b335cc7c3424598c6310416d8c5a847b08f462f82451bb508f6120823d18b1360e0718eb29b030d841b389d29af305944f54d5d8cd20e02073c0ad01cd107e20f8ac29a8f0c7c18e807a9a8727cc51984c513a9343e38a8d0e86370a6c18d8f9d0dc64cf26a0c6bb1fa934a66ae818919c93486116802c8bc70ff47bb939886f30dbc77a85e306f20bf21a3c6eb068d33ee30085f9097a19aa25ace29096a0afa1edc3db07c20f5467d4d1b985223ec07e8da0993f348464f81891af1140654e8501154134161478f2f2576272267cc6b10d5e26aa13ec27d050601ea67ac5c10b01338e1cd8a96912302e44484cbb9c5e306219cc63f0c4208a488483391dda19f47bc4cad8c1a38a2653c35f140d32360cc8cbb18f735040ca8d808333066465381891a5106660c18181191902a60c38199195a063463d400181a6000201cc0a9007124b6353892c853f400414f418782ae061a0a2c3d90289336629b937c861b081c186474f84421d3a63cc6d71d710f961f28d1a8287050c68245d387de338a0e0c1fd038108462e98c7883e708440f94bb98c3a4b625c8c1d324c11e46321879096bb009c5dc4ac98dbe2d72005cdd9001529ee1b18e9094af190c56445918c7616421e3c6eb078d290e3088b908b5728142d58a0287b733e41ed8cf4947b032406a8cd8944b1afc87e4a239446289229dca570a7614d42988a3c8a77290c29d8a7a853f3dd40fc829f00d1102620491c298f3074463c4d3780623cf2514c6170c362602512ca29144933fe67f8dd2995729341fe8a98983b32ac60e4d2f84fe09ec6b24cbd86da0df2577c50324d1116e1b1845a89d713ac5774cab81aa379a654c5f72745067e0cf8e34991f32ac64781831be5323e6548181191d32e6190836f0bc532c623b8ab8993328744f989d5058e2882645ccb91932060c0c08c8a993b32746558cb11d41327632c8c9c9963320c0c181810cb2323a64ecc9d190732c40c18181190532c665881951a6d32ae6a18cbd032a360a483cd2f1956241c6a34d739e2a3a624c3d165130e19545de4cff9ae633fc64b4eb3811202ca21ac5f90c1210d2755c5f90c1210f2652c6a50d46329209ac0f502693aa68658196976f010c5db4cff831a33fa697ccab1a5d07ce0d781f2998f36fc663425f844230d212ac5f90c16097a126c24d04aa184a2fec5fd20153a962fb932c944716cc2d78a229bd706c40ed4d65a36a46cc0b7433d82c20cf268dc3e107b6382a627c61b278130ce9f3927f154901f650289ff13f201f45004c298046346a5c3c031006a00bc6194b2d970e2cb25e0c18b031233ba5dbc0471bd5195e32685650bb2195a5c3c0d518512cb661480d901a2313a47dc02525390f5e47d8b2d13010b3e001825715ae2edc5e08cc9170d066e1eb82ce832f066c0cb4d27846e346e013816e99af120c23f926e8bc71ba42f14ca5820e2cf2156c567055901060218040993332940c48d2698f7064463d48f3991e23cc6b249c781ae0f945c7419f81aa) (ReplayFast.packedGroup 6 0x17644a88003205230cc38640018a4e14a41ee800d0006158c2b280db000205cc02b8011033603c45b98ad104aa2d2c5bf84131d0e020451182390ff503c6078801187ba003430085630aca17648ad864d24be24f41f68e8711be04440a6801104a2014419688a4822300348ad83ed11be15942b186010bb2497c743893d0c9a0f741308051131e2294088832c84c3377c76b41118876000c1c988a508c206a45f7876b03fa3c7c56a8b4d080e2eb2078c43b029a0f7400890c903ea242c74888a480af00040b980db0a4e14a4006856304c2015c0788ad116d22d2c32b8b630e962d92078c14d0c1617e412e811107ba06a43b58f1f11fa09b485c8d9f114a011456a8b9b01e22d32136c5f90c0219bc00685630aca39cc6198ed880af09842b1918b059e06b42fc86010cde04441be898700ae0bb476b405787ba00342b1898f1db2229400489248003036c29385290a3a1a94454817902ae015c000819b05a2254c15886010bf21554335852d0739066e00680030d3218042b185f906ea19ac39381e50ca240a41cd8f06800328ac1ee800d0d3218042b185650bb219347c6925f127a305c8c48e8708c200041ba87271556230202bca190bf20984305825d022228ac136825503521db4352860b0bf20974130826d05aa180433781111456000c1c985650ace15544c3852d07ea151c1e887cb00ae066a1fac00d157a07943648f39137d098600686010ac617e42b284c2800328ac1ee800d0006158c2b284bd0bb20fb4326893d11be09445b98ad112d60cb4000425180060e4c21d846117de349456c4099801a158c2b28a130131036e29385290a3a05dc0ba86a50ac615a42aa852d07ea094416a826101b60ac44df40db81b61a6430083750e4e07941b48b6d16aa060c57f439d801a158c2b285d90739098635285630ad2094416a80e107ba00343008565014e497c59e85d90f960984158839da2f20e744ce4261a3ea28ac00686990c020dd439381e504c24624275896b205113ae001803508762e3a1fac5551152003430085630bf215943388a1906fa17641fa80db09d6429c176854706e50fd600183930c1617e405380ad04b2329410d803d07ea134c8534609801a158c48b865088c3182419681a90ede1f7c2308e128c13000c01a805b171e20042308b72813300342b1856514290046304860b00223ac404c4a19801a18042b185f90aca19c42ec8987214127061e6889e937f000c2b189ab133e0e6c4dd4983892a2702469c8d30005245e0018b8d0ade2f92485c90b041e080c5ce490b979a08045d948fd80062f6456e840716a5237e8fa89be84ab095400185631e99034621d8b6301a22b42469c49509362c9a386c917181d09b600183930bf215a410d904c822310ec5b980d916c5003634c86910e0e0034136815306560442006c70d02fe003434c86910e0645842b185651f5211742fc846504da182c6c18259065645d2386c6a300060e4c386800d0d32158c2b286910a9a14a4381916104463ea423684b314fe00f41e68b35113f000c2b188df11fa0e6c485426d8d321a44383800d04da054c34c85630aca1a44381916104463ea42368b93007a2f72136c6990d221c1c195800d0de61a642b185f90aca15a43488bc90e06458422e82231f5211b4259803d00ae0f5402884eb0092480c8a7826d14310f561ea8002801b1a64348800d0e0d044607b869f024205cc4dc400d801a04440b985568223227c0be8527001a0cac088414596ee2cbc0a28b708223462c1ee85650ad239cc028898f0642453c74888a5065a04441ba88d3031606045aa48d3966207f459948a5800600d439f8b8f1e3e2dcc5a591df15a1227e93a800c865b2d7c0fe8b608223000c01a81a9171e1dac5c08f1f15ae2ef42038b4e801b376444f8baf07ba30bc51586f30ac615a4111817903521dac3b68f29001a45d458d88a5055e0cb478782391e362ce40888b27164a051458841118eae000c1c990d713060442006c3dd0de6000c01a88d3162e01145c781fd172e2e5458a800d15a5227e6ec855702ea155c2fc82230de6180430586a506962efc0708b1f06620c841ba92370a52227c6018c5c913f2c8451586f3000608e476980a722ce2cf4074889f16ee3c74589489f887606a43b5889f1d831f1c1a84c03a2c6319a5eec04909d52c7e0018bdd163e46045a94bbf8d322efc8179174977f088c30085f90ce245648808b3900ae155c1ee86f30c160964469826d1432067c29480da943328ac3798003006a3b6c5c7881f16ee25ac789426d80062e041368bbe931f2864760414d829a263c5bb4baf87ba1bcc0018b7716e62ebc58943dd80060f741ef8c029457464c5154c2f8de6000c21d8c2f16ee2dcc5d7c00d15a12c5e379800315aa2ebc5d6800d162d25ae001839312d52fb652e8a3b14da2bb452d4b218de6000c5f68b2123022d527a6cb5f16d22b446648b7e9e371a6430086910e0645c4880414d829a052c5b24ec196ee05045974e91808a010c5994e13975a07f45ca4b81840a07fc5c0458f8b1e2432705c6010bf2382c3364cf780ca018c67b4e0ba58219c26fec64717f5365e32f93ea9293191c4a44d438c46189485f916b0ce507e676089fc836b17fc0da81f89a732d042584d278c46499264fcc9f1a4e32cc0ca8d389a4f060c0c08c848603)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x302c5bd84e7019e0784771425d905621bc4148631203a09744f34581954e18dc12ec62b0b021e6412e46f58a3a152a352c5290a4e1c3453c851d1eb2290451b86f50d4a2b02392ceeb07011a9623a83fb0f2620a439c872f0e4a1a941b189968e5f1e4c415860d105211d44e889f10e5e1ecc8228ab08e5f25ec786904513011c963c9882b0f1e1ce441483fb08ea1c94352c6b715764074352822712c91c964cb89c525ce257a386c51d16de31d41958bf102321c2c5c18f368deb1864310898a8d97187431089808d530a3481246a58aba18f43a4469f845641bc34389368d330a3427a43d59cc20f520c6c18d0d321be434f46a3854214cc548469f9f4a33fa34dc369268d176e2ed8ede8d33063437e8cdc8cbb3e0c7f8400180021972348c0011b2d071e00081c6860b0004182424d80020932337c00118bd195e0008d1a8c2700048de460b80022e8a304c0011af518060008e5a8117000404542538002094a2fcc00111d917be00085ee8b1f0004924456980024a6a2b3c0011b9115960008b5c8ac7000490740938002024a252c0010949040e000810285df000417742c380020b0a29dc0012281135e00084d6887f000421f450f800241da275c0011c7503e600080f88997000426544d580023712261c0010c2512f600086a8897718cc3968e4913dd12ce1938329172511a61158f8688c30ef466c44078aba415c57a43f58616210a17ac3c105ea116a17ec40710521ea451f83f513460bf4526445d8782336221dce33013248d44be8a97163226ca21acf3f03ce16a441b8e0c880f179c8308a3a87eb1c6c4d18a3b13b2418419082a323ee20ac385888712de18342d48c931e110f860f38f3f0df233421eec6d5051a13d472443d787f2001422b87e50fda113a1eac3750e150f462ff86070cd50f36000837d07020bbc1b943cb8ffe47aa1cecf0514810e667c68e5f1f150cb600086e11e9601b426a83178796137a17ec28d15e90bd60f382cf8d12015a164c2910ec50ac653e8a451532278c500829108b50a860ed8a9c84f3399c17e426d94da38545524261943a27545068a2d133e0a3422d42559da60a049f14251988e1264645424b959a0a0411782c90701090641487a90d9611dc3148a0513d60a449a0812706b21bd416f41f5824e2b2c69541e58a5a28fc4fc900513b1076e5048a91200a27ba0e6c713152228cc52a8ab709ee18641fd86d708d220aa0dfc2a1248106360df8dad0322063464841bf99fa37420dad2c5157906c618a8df4835b2b0c9498a7883371a545954099851a02620a6c2f51469051698c81b482231a6c496410f87be0f82078c24b036103be3598bb881b700d473740d1816e073204cc3651245023e35a8e56810334f40ed40678a5e24e202bc6d724c501461f6894a801b14a4033400b8a7a3952004c207021d000e24a87d48003002c068800d19ee013c025800100061a7c2b181bf137200242328081113e1d4c028839b1261014600d8019001a158c48089030b5a23fa004c0db0d3e00044dc800d19ee013c026804b00060e4c34c86010012015c755827900a202640478495215624d2028ca5f00a2000c01a8c0f1692260c60040db837e003467b804f009a012c000856518222ec45fe87590b1d0346006800b19ee18042fc866b01a10206027804b001a33dc34f8001137206fc44f8753009a159447188e10102139485540d1801600040018393086a0026000869f13720022040c00d0ac61594508400b8002000c01a86010bf215942b485510aae12cc1ea8aaf0016220423580810a8e036c8dc8051131e45f4068866d26c645748bc890b1db6207c275814481b700042ab8aaf00161194440860116b6034457740818002155c557800b0aa212cc34f89b90d32180435186a50bf202042a584df029e3b5c7398b93062e034403482190cd9034600692c11ab902060008557155e154425986990d46152c26f817b073205fa005c0010aa2155c259869f1372003400185630aca176404081e50a8e03448dc800b01b6159407740d18aca1a7c00089b901a2234c077c09917d9034600685650ac6176434f80011372000c6048c111652126404c4081801a15942b185d90d3e00044dc80030102034406dc4951866303a068c00d2051020600685650ac617640008c3318210026025804f001a33dc0df889f0ea6158c004805680030004027804b0d321a8c294852701023dcc4e040818a4e14a4006800119ee013c02580650ac6153467d81bf00ae227c3a98009811e00244944057837e003467b804f0096158c2b2890f124e24cc39787528023008494b40018002153402b845d01ca0044068846b05024d8c5a38e87029a45e40a7808081a3000402b854d0a3a117430086990e4a079400680da810311740068003006a159402884bb219203bc0fa88df079a35a454392f321550046000805708ba15342b18569145600442598a7f07aa237c142828103ae1f2c040817509d60952040ca2b0c021a64392800d0d461a94348850f09d62ddc5be8b7f0df214ea02bc001001a020402b86010d32153439281e5001a000c01a83930c16158c2fc85650bb205dc068825d0702462c16783d70c1206b46198c0f15d20f7c0a5824111622e3a06dca7f0ebd0206000800d0022015e70583808023180434c854d0e4a079400685650ac6) (ReplayFast.packedGroup 6 0x36942d485bf0ea5095609283d7024a1474294825513c6275429c8793105e3bb413789d307aa0a4c4f586d1267109be797906e84ab049429485110daa095423a83d50aaa1904296826f06cb267c34c909084df1b541b242558daa049428e8529144226cc12a83d50aaa14b42709091152e09bc44b839b195a25f212aca010cba09544be465da6763bb444d939a87bb19143758bc507ba169a27bd00f101e3abc40284f7093e055c08492f720322b8c1ba88ae8c7311ac2598ae30702179e08c8b4689c324142a54489a7261c2a1ebc32b18ea2fc46f3870a852747e42e186df0ce60dd414943d59baa11b423583d51bb50a4e1be837b050e0cc45e987030d2a0f441a2426f9be605d412541e18c72324a092c1e1024a09bc28e852914422a6c522845707f2145c0798249278e29f42968a990d2e2a72137c51d0a522a6c244851d14fa278c2948a210a4e297428881cd1402059454e8a45056218d405c853d0486338c1eb41cd93c64eb41b6837b20263bd480084e1153104960f081cd04de149c53982d91ffa281c528816106ba08ac9488125091909be0e6826f0a3a14a47fe829313e61564506835d04564a44139836f06f90a4e0e68ffd04de186428b82fd0c6e1e4c415882f1dda22d434f89f884df09bc29385111ffa27f451d81610bcd09be4178eed1056149c2948a170c323ff44fe8a3b0c6a1a7a0e6c5270a5207345188a7313da09bc2448a8c84df14cc3c98829102229440058ab304de3f720e6c52909120a4c28e85270a5214440e642fd8a6614dc51f41cd88ea0bf40e689d5146628740b2900f0a6627cc4078a71211107360e689790a661e4c4178eed1052204441586190d46403c31b869f13a507361b690891dea3a4c0ab852d24f607344148811116a27648078a3e85fb1b7481a82fd133e098435b8649226a326217ec47505fa22d44ec8a3f0eb227e217ed0350dba0db48448ef51d26055c29688b505f90a4e29385290a22285c1498a75091218a64ef86cf14b611dc29981271f0220a43d4881115ce18a44fe829106b245dc37b82de8c53296c1b68ef514da18a451d42938e5e28ec1498a5b0cba401a244c5470dce12223acc53320051d2e3f990068e5f1b742a384899fba155498793cd026212240148a468e1b02e43c787f3200e19648fd41e18a3a078454d8aa11e0614740f08aa10a5228842938a5d0a221cbc500874b112e183438686e306422ffc38385a90d721d4e70a8a968e1b28845508a0115361c342aa8aa106e62c24522470d93c61b541b0870c8e970d8454d86331bee29f4370939b13c60c845ff87070b521ae454b839b1c2a21043f5800514891cbe28e81e1154214a45108a9b20e6278c36a83670e5e155422a93f714891cbe28e8aa120e6278c1b386d50a522884386c52d26ae2912352c1631b0d16061fc934689cf1b3c83e41e18a3a149c294851103c2160427389f30ab2285c23a882d196e2754783882f20da3bb4386899e89cf3d64273872f0a721e4c39c88990e96281c1b0888b15661a9498e8abc8d4b41b41908bff139230342d486b70d4a2aa23a5c5390f2620bc776882b0c661864396869f14121b8c836832117fe266438385a90d6e1ae43528a028e5f0fec4fe8a7302c218cc30c853909f220ac4178eed0d3d139e1fd86f509ce281c4f68e75258d139e1fd86f50c3218cc1fd8d810a721e4c2738f9510561ce433e86d50da21fa43a489d313d608a44b189d908ae0014579839319ea279237ac9fd13be05849d945818b02078429385290a222b0453c8a3714160584963882f1dda1aa456186af0dea27ec4e8870d851e41ba37ac355257d1aa651b8a790dc641b419089d10e161c1c35b85a90d722ac4352c3fb07362314549852d278916062948a3703c2149c53c8a0b02c227c442a92c6880f231455841e18a4e14a40f089f723ee0dac8468225206e0df41bd8157043e0a240728555080e40a4783826f0c66313c541867d2671101e1378a7908b228da0f0c5270a5207842038f07205214e43c984e70e7241044f644e78f261ce444c84ba880f14a451b852714f2101c2938a7908b322d452c43dd82e6220a0f0c5290a221c340f0845909ce14e41b484750b0211d431989d507ba267a2c0c9ed13361b5414686411d31139e29c84750f26139c4f689930d6e1aa21b2c3651f29139e31987930e72226472488b513b111660f085270a52285c29c85270a5211644f686d5212209bc44b85550fe611548038a3888b30fec4ef83690daa28ec1499346872f277c52d86d5212211dc4498eaf1f0107862948a370a22149c28e870d03c229e41cb840784de294c2aa845514d10e5e7ac84070dc212e422c852d072d116635b880d0c320fec3798793105620a43f4880709ce0e6c9ca88c51bf6128420d8005037616d40a3845911f247b2273c79310521adc23a88b513b6292c80e86b91f96293a203c9cb116a26921cbc55508aa29a452c41e18e1a147429385290a2229e40f089a1143e275c29986db051a152c50785551bba02e47c28b0a84bb1b6c20341e18a4e14747ac870d14f21a9428886f50aaa11544e88a410d6e11d43c9882903c227b4547901d1e1a42520f0c6b70f2620a440387cd105621bc3f483fb08ea08bc30c8e7b0836026c1c98397073609742c08ac906aa33d454a89e7051a1ea436d8af7277a)) (q (ReplayFast.packedGroup 6 0x13de148827306aa08ac83783b509ed14061b7842704f513de3e087bf0f1e1ea480a8a3f14aa268c270c12709cd132e213836f087d12ae2998cb0891308ac230c16108ee40541fe88270f1511061b78155084e09cc1aa89d9045640543c58eaf1c5a10d44f1843f8a8a09ea21ac1610a6e0ff4220415586de0db44e9843f086a055436e842706ea0dbc1b682731e9203c413d87070e16155c2a285470d561ae42d48455140e280c4fe899913fe280431b855b0c2e0a3436d926710d6196a21fd03502a910d60aa842706ea0dbc14080f1085b1c942ab427b81e215420aac36d02aa1b9450286e70d8e0dd41aa827b0502259c50489ff044e079c31e812707ba1e343d48e9b05c21bec2c9427b86da05543728a0506de393c1ba835504f609cc5048a07085a16bc05a8e2a84f70554373842706de3b5c75f843e82ab109c1b7836d04e60d540aa843504f63f745028a09140e27e405c928284f705541b7872306aa0db421384351dae10fc503871704e63afc78792f91aee27e432b827b017218ac50285ab1c5510fe092817a886b3b5c88f80f11d7e05ea13dcebf1852134c905415586da28241b68375086a28141b7835502aa3f747588545140209ec4cc830b193e30a447d920b1ab64af42a391d084f7192421f827f04f62e4467882cd0b4e4af408c8b38887f281c7ee827312ce186c113854713fe049c4fc80b915d6295a0aac36d06ea10d45028fdd06de109c143828502aa0c2c4cc854514021bf421f83c5270201ea21fc36d0502259c113827306aa27fc57388130f1e10ee80a89f882ab3ac464f81550a1627fc4fc8127017232120aac285050e0a043248fdd0e2e30a447d89a92416356c95e85bf0cca2ce4304860b0d8a045c0aa443586da28240f3836f0b1a393c1ba827306aa10b405a8f8d1c5610d437d8d4f0302362221ac6fb1b2910b60f38273085a1bf437d8e2b1b3606246a9442d9b2a33340c48d4e884f0db446e837506de0d5446882911fb20134024893b0db2079c31e822b07ba1e343c587a91c5a0b8c77093d1032a32ba200cf450c250ffe500897d069e26ca1f0c0b7177627da1eec37b07020d5479343d780963d5a1ccc43f02710ce61a7835f06710e5e0b084750a72375a1b2c34f197507ce1ff86e906de299c999829b062a46e40f9435186ce3bf481c429f827203fc14f42fda196061a16ac17d02f6432c76b890685432e4c5fb429983ce4b8474e92e6852716bc576426f8c6a1cf2130c68f0d4212c2120c2311a4107962168427098507367ba8068829b18fc200414593c62a740b28a0081e301f405b812504aa191c88f851d0a4e14a42889035029a0a842aa80f10a5a1b9477a8299034a09844bc86a30d5e05120a6c26f14b903c609282550aaa14b403e9035223e147429385290a2203c40f881a5029a25e415886a305261abc5308fbf193103c62968647223e147429385110d3a1c841bd837d06520a1c0ed81cd01e225e435181e504823d52150c54d1d9e1a7423584b30702179c168429f9dae44c416840f1a11239a40b980f105a90a4e3238623129219ac1ba85cd270212aa0edc6230b9e19aa03ec12504aa147429385290a220a4c03e8fdd0a9a44840ed426193c6288454e8a7d152e1b6c9ae41db9fba14b43728ef50c8e447c0d28979054233e40a28a5d0c52285a0a2d0b10dca29842728809193101f688f864d0a3a149c2948511028a11542a68ecf1d8a1b1c4bc82b105fa09840ed84770c521abc272807d1a0a2ae20a2d11f0a3a149c29485110aaa4f5c0e6814504df285c3148a74828b0734389852d0e3a1934288829f066a0db4844826f0f8a0e647ff82a92026055c0b98175044a05146939061027a305c8e6882b04c21cc444e88a110ae1f1c3ef87710352371c6de845f0172190c65a8af1251e0d4214fc9790d4607941208ff0839b07341584293824a095491688b70a9a0a4c2e18488852748b42a6851d0a4e14a4288922d22de22dc88f891109124f5c2d48bed0562385c29681e504c23d5432188c5105638bc501426f8c8e0db43e28ef506fa0dec2ff82851a46177c335425584de09542938293083e0a7438d8ac3016e27c42948a3714f2147455081250a2218e42aa84f70a5a2a543c984cb10562964048884b01720f744f88abb053e0f82149c26f07ae0492137c2550a4e29e428e8aa108ea27c47ac81250a22274435b828d05262b0c185836324422aec1b2882904dd0d9618586cf051a11d43d48811139e0b748078ab103be4da454a429384aa149c53c851d15420494288826f0a4e29e428e8aa10d6e11d44f88f59105620a43f9901d15762ad41de8cd914b109be9748a5884ab049428e85270a52144412a8a5d142e277c1fd86d50a721bd41b383970c82424444b889511261fcc42587a91d5e3e0427c84710d0a1a240ab826f14ea0a4c4d592f7247a0894703897085270d9c2738099024629b46518461147509be1ea8293086a29b212ac51d0a5209541b285110a521b5413784750a72410c1b48e41141909be28885290a3a049412a826f016e140454e871b0c720a742aa939b112e225442587a910224d5453e84cb148a10ec1ee8a9884df09bc1b2c9e313aa4c744f7426f8daa09bc23a85391c3a0d92137c6d5144226cc54e836706160a349cd8897112a18343d484e701320b749d68a9903be) (ReplayFast.packedGroup 6 0x232a134c35d11b9078e46481e7121900fe01f88f6827f0f0405c8cec807f0bbc2848387009e00fc024804b114e142c4ad826911a21354723831512761b440f18ed31b0a0d1c48a90870782225c6b18e03109604fc4e388bc868f1d84027804b0dde138c2a18d7f0ea20a8c24488dc84d30e1c027801d05b209a40f3834712750e1e027804d009213b2134c2d90a16256c388804f009a2454134908722424e343228ab5112e24c42d4925f129e183445984c50e560e1c46e88c307fa4c24490450b809e01347ec9207257624ec48a88d107823bea284c36912b64aec280c36311a10bbe284806300ca140428488f700c200740318065129e256c364863f0a1622cc313925f0502180c30386450ce609641c0893b0bbe2b7c0e9855d11860ccc358836b05de150446e84711f61142e4ad894f00be006400e80490472142c113857911a238cc49d9121010202e41a88b0d04e61f24059457980c6019426a893b17f609cc2a085788a1708e44ad86c90c8a24ec1138e3311a20dac46e8541091224bc13985788913230c2448cba8a1323dc284895b0b1e17dc303859f1166089c285459fa7620a0412c8bf11c09142e1aa850a8b1f0d5492f88b3044e142a2bcc3551dfa222a285c04f156a24ec2ae939f04da23a448a89b7112e421a284c8f70c8e013c55a8911084e0dbc49d88dd0ce2234438a86150c4a08ac9a588e88a03109c7ec8dfc89ef0a8c6bf44ed999e37b42228dee89bb1b2465d44d9878224ea26ac04f009a132e32292228953013c024804b1919122678c88c2889f150475044418a821a0a21fcea114b1031e1488337018e407a21bc22726cd0fa607180b28793281c4e4834f13110ea635b92fa874f151428443a38c8237da1c1c63507f2115c22740c3818626b216dc93f09790ae614886d51e010916058928b0236045c1d384631fad086626d874308fa4e9c7dc4149829203546b742099b7a2f0447940db88020c6a063c5a91d71029634685fc814305f4254817880ff0fcc71f405588fa3842011c2231671000e1d48023045e43d4155862d07d213547658f8d0552217c0d781cb036606ac0158219170a02c420782390a5210fc9458e730242054c8d08077027610dc2328003259e17743798d731112163425c80c700aa033c104405580aa36ac6d38cb3184236a424a83df23c601fc1d1881a80ab028402a8cbf1a8a366c8f282db04021df43a6405589da016402a83df014a366469f874d05b61df2050c82110361dfc78f80a50142014c6578ef118f9031e379813b018e036c6268c3718a23114624849505b6277a06dc041048a036c60f81891875091661c81891835036e100824503120b6c6128c2b092a036a122cc41187e305401a80c925e5031e6218cc318a5000e03b8003079240842fd40038276010411782390b460ae44fb836d04f61c2c2a584b9018e110400181a90eda3ca4122838318e243e46324245848a31bc635912b18b50e0e1c183e718d90e0e27684e9092a167a001cc2d019236846128c270706000a220cc3318a9031e22080cf018e30cc6624441814a3c7c3b581a918e6331a21fc529045e217c76582192516046c5f943e9845e217c1d481cb00563b2c10c80b10c5a181400685291f764bfa1d4c0b1045e0ea486342ab8556058c7d343a994861cdc0588529195205f41d486a487af14845c443a78a562d641d342b18cd2155a136c6e104da165434981290e160ac4339846b08da2cd2158c26d0e16087c37085950d2604a45ff833101e22e4c2ab426d8b8617541f4826c834728dc5168a0d0da2068a136c26d273e288413683d7273e0ac450b42c796ae04b458742b1856209b42e1939f08ea0b1c51686d1087e155c2888ac6858f09b49cf8a0c856309b488f939f146d09b6158939f04da0f542ab426d8562110416383fb07ae170c2d48905223e4e7c28882550d5241cc29c836904da1e4c27c816113f9101e2038a7884db20ac306826d0e722264244888b080d122653c888b14d911062ea85c307d315e47b385bc858f0fa429683d70b8616a4482911f058d10fe158939f07a90fa615885d707d21d0c2aa827b025a2e4a1f4c6e108721c1c1f484870562175c2e1855504f62e4c5238f4e87d31b8425e84dd02a20ba42c743d7920a4e7c21c86bb08fa0f5c1f4832d09b10f5e35d85271f710b1e5508a971532297470a86d127be20e2158d39f120a16a446788d907ae14b415841878db2061a158c9311212248446288e884d324544ad88f712761e8c468419b8d2a066c38186911f51093624b84e8830f18f40f3826882ab0dd412688f1084e0dbc21f824d02aa1104148842706ea0dbc1398355030e08ac83787c10f1e405451d86dd0e0e03c435582b1058e28fa0c3c36f084e03c40aa822b06aa0dbc220824d0dba0a4438a82731d62291405c90150f1a1e2c7168ee102ae05ec76b81870a8e29f49d686db216a19dc57588788563151c2a8424d86de109c126854704f50936265836f084e03c42ab8455088205541268a9d14aa058401d84f714e909361aa827306da0dbc0aa84cb0a0214b421380f10aae11040b284890e2e1c8c390845505620a4411584f714fa291405c8643160229ec3c8815703be48340be838b0499122652e8979091228ea158c16505220ac4285453398ce4fc2285c9791476116c53642b18562))) (q (q (ReplayFast.packedGroup 6 0x29e22d5ca37104a4b1c53c40ef932228dc4e88a79037a144c3d98ae51082055c3f5880b01dd168e0bd8e730b21167e53c8a371c2a20e452c88252509051e23a8513073612840a3849c8b2b0e6476b90e68a1f1abc35886ad134d018e4fb86ed00c6143a2c8d2ab120d163e2a2827a83d746e409c8137160a12c4257802900ee3fd20dbc1eb036d162e239855d0dae342a27cc22d2519130e83084f907f6285a081d2a102f903e607c810302f1028626180a08b031bbc33745798d721c3c2e48c0d0b2a49c475a832f239a379226dc0b90c7a14fc1e088bd08a2114c2d484550be6405c33942a1a29a4a6201bc0370c8a136c03882a0806f191423580368a171a1c71140918172152c0488c9483930724001450982522fea283c6c92122427c38045018dbe3d0a27fc6df09ef109c7a44245875600b200ac01504890b1e00a82c684f7005413d43d7802a0f5a001c01500050f8600a83e087ab00541ea4255802a0952120c0150481076e00a81da89670054259407d802a01f2078c01501e1049600a81248543005415044ed802a18e2275c0150bb5138e00a8d3889b7005475b44d9802a173a26ac01526c5131600a8d468987005432b427d802a09f2204c015081112a600a926a891300545f3410b802a042a213c01517e902ae00a80aa801b0054006440d802a244a1d3c01510c50e1e00a89bc86e300545e94347802a2be20e4c01503910c1e00a8bca860b005455142ef802a25ca164c015178d0b1600a8bc4849700545dd40d1802a034211bc0151751079600a87bc83370054957418d802a2e920b5c015173104a600a8b92815300545c4407b802a2e12032c0151705018e00a8b7880c3005427f405f802a3b72027c01516b1013600a8b46809700545a24049802a2d0201fc0151cc900b600a802c803f005403d401b802a2cd200ccd1d0312326a00ac019002a00fc22a805f00ca23dc3208369210e225c3c787f3003e11bc4a3801b20f6401c459892102d64daa00dc01f128e019401f805f08de006447b801506d2421c44b87f30f1e006c22a804f009a018c46e822b20f6401c05c90151166248422882730162491405482571d4a168c0cd90d8803f006447b801506d21b4c00d803f08aa11942c088e88033006448a401b846e0066027804b09b601240ab803f08aa006c00c854d0a8605bc0c6871b009e012c473803f002a1c7403080632756233c23e8fb9194613ac199838106f60d0c00f84650c96079200fc05f0032007c032846f0167103429d4049802a1c7401f854d00924eac467847d1a0e04a437780b308ca251a059c06300c20ccc01f805f00ca02cc23740498092012c02788e7007e065c00a871d058a341c4a38465049602ce02f801902fa0e0414080b2849700fc23280150e3a017c00d8019003e0dd40bd817d259643bc2e991150b1602cc1258372858b018400d903d024205ea134c1830302325a11bc7550029078e65781951ae9066e027804d208d02a626c88f6802b00544ad401da7922af200ac03f00c2006c00a801d27b648b4488854d206a02a4090926e81533f641b886750b522c8a00ec0151fb2018c36e8717007e017c00d806508de14a400e80a9228a0db4303860506fa0dec1a282890d4e066c9458f97058502a6030805f00c6019459f8d64803b019401f805f08de14a40258049227e02a40cb842704d100567ec803f00c2017c00f806300ca0b142328647257600541408aef244e177c1c08333220a4a8c2938e370a0e359200ac2c50c8e4aec88f803f1fb2115400e81e30a8a393428e8507180e4d9476180150d8e0e9c336835511ba0fdc0ab85a9046e23bc48688ab119602e429e812704520b2211bcf25118e232429e859083c73f64490893b11ee24540f18c78803b0b1432392bb007e119438b845500c2017c00c801d003e018c33381551d8615342a28f69098608dc844815716b60dec199811f03190b167ec803f00be018c03285e108de0bbc14481550a52018400f806300ca02c40be817f06f60c141999027058a047c1db8872860b0184032830701e6151469742ef80ca00fc02f846f0a521544032803f00be11bc294854504d31c5c01f806100be018c032837d0e460db46b2830502f9063648488f70076248201fc18d007e251a0c6c18d0092012c7eb895b12120da447b854101723e44474845707f222d41c18c8f0fea24843f7815702d61a047168ee111b907d668f8896831b00fc0c641e39276079c468418d83c600641a3801b031a15542a2816f0092012c0aa8c9c831b23dc0fa83471fb201240258065157a063446a8fd91266013c00d80190a8e1514487891b02de0f0457681610df236420fac8f706e2245400c8347003615542a2816f0a5a09a40fa83c1095107d600c801b02de3f640258a05123205841fe8477227620a441788110ece07d41774371809e012c2a384da83c70d1c7ec82690e52078c1c3804f00360064024804b017233b4677844306e236ea1c3c01b0032012402588c708520dc62a2816f032d078e026804b05b2078a1a3c2691fb201340258307068e0db439481e383c623bc74b88ea83c7012402583870172078c0938c88868f0db413483071fb2232c0278049118e02e41c38ced07821ca40f143078dd20dc427b426986aa09a4280801d0096391c151830685df3f6402580631972) (ReplayFast.packedGroup 6 0x14c0678bd501c22b6c1c28ea31715017e25c80e5052e053c26a806517862f8c5ed86ff07ce0f2c0644009801212e45b38bd717b60f8c06b80071dae00ce5ed8b67000e0a5c58e803300b303c45ef40338f2a0932004cb6700122bec01980fd03062d42019c007027100260048adb010e3b9a004c007026a04e404d91e0800f00245cf800702a20bb45e7803317a201640fd820303fe2f8c5da805f01ba03d45b3405980b22c74018803317a2001c0048b9f008a2f6c16c82970ac215740f487790efe031410d80df176a00f45eb83e321e61d0456d80cd03ad00f61f780e50079037e00380c504360b642b0855d00122e7c0f4877900b22c74018803317a20bb45e7804517b60a5c90f8bd707de00f45b380df01eb063c57d40c585b215842ae8009173e07a43bd877500662f44003815117b6156c5c581c1047203141f183e717ae2f8c0328223176a340411f8ada818b0b642b0855d00122e7c0f4855b000e01643c088590efe2c74018803317a205440228bdb052e1d04062810b17c61be42dd405980662f4400382f305d200245cf82d9158a15842ae855b01ea129473990ef055e2e2c0fe90ce8067001c1768bcf02a200245cf8bdb0abe15742ad83df00b22c7407a803303fa080c0ff8b8b17c62ed4877849107421f3c3ed826715f6097c1f68bd5078612e4099405997b60f7c00382ed179e00245cf82d9052e15842ae849900a21f5c3ec877f0eba07a40ff8267176a2bec06e8f8b056d001e0048b9f17b60b642b0855d178608040f4877b0fa2016458e800717a2028e1ef8050800f2f0c0048b9f04020b642b0855d03d21dec3ba8059163a03845c58df517b61e0442c80c917c61d5c78f829707e2392c2bf9217047200ac1db91ab0922103c058810d15b6001c05140e18ac2156c15a81c280b32f6c5e182d90ac215740048b9f040207a43c0885901922f8c3bc8769029e00cc5e88b67052e3ccc0d48bb5018a088402f403385b215842ae8009173e07a43bd87d10ef201145ed82970abe156c01a83df0e6a0e8424a8bdf02ee2d9c0678ada80132f6c562855f0ab60bc417b82fb178600cc2488009029e12945e883df07421f5c41a80c917c6016449f84bd08fa184a02ccbdb05e22f0c01984910ab6157c17b82fb158a00242528bd107be0e843eb883501922f8c3e887d9006a053c17c8bcf052e2e2c1038b6700b2031402d804703260b6c5ea84d317c1016610b8b3900fe2f545eb804710ed002601982f117860bec17b8bdb05b22c746fa80090f62214c02c8bd101922f8c9dd830d171503262ae855b0dfe083c1f385ba80b300cc1c98e9e80132c742488bc317b62b142af855b0eae1dd43e88009171606bc16b86bf097a012402c8d1917a1016658e8bdb09462f7c8548b51011205fa019c2f117862f6c16c82970aba156c0198be30dfe083c1f385bb10b21ee418840518abe156c24c83a080670bc45e182fb05ee0b6456285610ab6014419f82fb05ee2b1434980e1061e03245da805105e22f0c5ed82d9052e011c1ec810117ae036402c8bd1071243746348b8b1ce600cc58e82b522a904065ed83d9008e0a5c5b380d500b22f44953838921ba103c2178b8b14de2b6a070c0c9176a01441788bc317b60b6414b855f0aba12e42678bd5008e0f641e187e10fb61edc72c82af1ce62c746188b6681930324097812d00ca2f5c08084cf17aa0b3c0704101819201441788bc305f60bdc16c8ac50ac2156c2c081010979032602882f117860bec17b82d9158a15842ad80c9067f12f43378101927e39cc5c58b1d056a070c3ba87b10619032617d82f7158a1a4c08080c901c20c3e5ea83ed12850b3e06b8b6681932d9c06780c915b6075e8658afa81c32f6c1ec804700a20bc45e18297158a15842ad805917a218046348b8b1ce600cc58e873f056a35f202ccbdb07b2011c16c82970abe15742ad80352332016c3da87e30fb20f0c1d084e509320c3c58e82af1ce5014610b82f117860bec17b8ac500a601641678207041604045c58bb5035e18042cc8bd1073e014419f8bd51ca2075c0a780e100e61734144439f8d262f6c14b8ac50abe157425c84cd09ae04b45f08bd500ca0f0c5eb87db0822110c3fc8bdf08be0e3e3268124867f094c177838e81c3157c2ad806504be007c5eb8afb01c2111456d8413073d0b6e0c2907f16a10b3e5628201041e081c5cf8be317160bdc17d82da856f434c5a8429796ce052c5ed426f8c6618d452c41bba4620d7c34286790cfa1a1c27d41478dda0a9c25e40ef981a1704195857881a7116c093853d07820b3a04fcf0f13d1020e092855680730d741fe853702c216e434286790cfa1a1c14b4005800a14a499b8039013e264430f80830ab6282c5609073044e09d44f8836314ae296201cc0050ad613c43168003016214a401c8102813f27440418a79000a2b0450580031586027c4fb82251322185c2ad8e811072027421f409f88ea156c38985b313e2027c41c872b1321027638983fd04dd020e560855b0c2e16e452c400594f203bc51b83fb0a26020c1178a5925d20e6c41587e924fa00143138ac08107282c51b85ab10061f942cf85c90ade27440dd856d00660a3c07782390d6a0fec53c84750a26420c2508147093a106c06982b707ce256439f8f1f15160274041833e8b9316ac41c8a372066)) (q (ReplayFast.packedGroup 6 0x1fdc1f980270356077c7ba8fbd0f521cec09c800f10f631fc2b584e70eee0712158c2d904f50a7e13e82d90e523bd414f8a0513f227fc149858f14010a7e9b28ef50e520a7c5448a3f06c602e42d7848d1c550a7e77a872905b2049c14f8a4d06c6079c15490131ab6354214fc1270c6e14f414f847707fa0d8c05c908902ae100a14fc53d024e0bd454c427d853e1ca477a82b104fa27ac4e989d90b5e4d9457689e284fb3bd407985451ffa281413e89f8856327847fe89fe853f0dbc1b689d2852f0a4c4f1427d85262802133c2670f8220ac21a426784561c3212fc0b90c6e114445d86530f1a3a6c45e425b8a2649ec73f841c84ab26d424a849b1a1909361ca8ac0847f150c13d42198a8608fc28e82190b7a181493987fd02ae40c432692f90146107c4f78a09089e0ae207dc51d01f508fe326851d0a864494893888d1e1d035e06b889284431bbc2f742178162096a107d2b10c5a02c40f284f90951082e5568f8f1465081e5368a5d1476296c1fe83c10a5e19ec89d4205a37206c414f42039f560e02100c1571f0d07f607b82c283f30d6427041e99c4213b406d41d786520c9c00f41c39586263455b8a551c6627ba018c0310251019603287028383087c60941b784fa49720d7c0870e1506a605c8a54832702e452c41919b161be46c6418f9366278c1858a9c8317054c95c41739a7630dc69f8d4b199234ca0a8c0510a2607e420f414980fa0dfa0a2c44f0f8610fa086cf07146d021e043810c82630cbc09841359ac233ac0c48db882630cc4097c1290aad04b66118c3d0312312a086c5570203038407840ff88ee370a07ad1b920fe05e2076c5a723a21682075c07500ee386456740e9a2224c1c33940e180fa0c841c040df852208ac31e81e71e7e3c94845884f032a4f2a06ec07d07020cbc19881292576036e0788556810f0cc4043408d85be0c247a44087865e04a203ec07d02aa22da03ec08700fa023206cc7151c69035e1b0839680bf1afc02f40d5881a0d22067c22d036d03362878a6281930a9c01380fd0601031638984f281471bcc5c340a188ea13d2049c7131d15023612a82b10e1501f6043832b011a01f42ab408d86620a140944087850e0c8404393270d2a1c2c1b885d5058e1d3c444408785020c843718f49206e0d540468087244a41cc190939f085a14741ea870b1bfe47e42aa85a903be0214707852d0c821c7c44b884b0b2628144c289c314362a92046d0730dc60c8421c8281050e10049cf842d0a3a1c2c32f866501160282043d2250dc610e405b903d01b502165588005154101fe4b189d3069e2652034c35d13a5017e1d784d92495016e032870a80b30d741b48a0a80a740a453c4051828a2972023c0b104ae24ac43983ef009d01160108120808709ec2a881250a3a48ac1ce403d824a1542019c3ef22d647a41d94031864e4f54034402f87b20522004c64d1159001e01e8bdb16ce2f5c1f1802f163a001c59b80eb00620a5c0048823008a2074126849117be00cc5e88007166e1f8c0218bd50a524732017cbd707c6001c59b818103122d4457d81731f1a2f7c5da817115b600bc20b8cdf001101160198bd1000e2cdc25c84bf1f8a2f52021c55f0aba12fc1e1403397b6156c2af803307be0e8424a8bdf01462c740038b3702e62d440c08b66807b2d9c0038b37030206245a8921915f500ce01983df17b500ce5b387d9006a00260038b3700860a5c0c0818903162d4457d8bcf1f1a2ed406a805b041607fc106820517862e7c5f18b8b035e0bac7db400796ce2f6c0038ed7163a00245e8829707be126402887d10fb2206c3ae84e9011a12e4029400980122ed414b8b6700661dbc79940338fa6001c76b8b1d16ce00c40198bd700122ed414b855f0aba2f6c1f1803d17aa011c1e191cf178500f60198bd717b60f8c01e80071dae011425c8fc4808b2f6c58e8b5101da467c40e8bdf092247342198178807b001c76b8b1d006200245da803317ae036414b8fad1d7e2d9c5e18bdb0972082c1f180591042207c3bb883506263b6c07080c917aa01145c58be3173e06bc8ed403397b60fbc0048bb5000e0a5c5b380d5006600f476b8b1d00fe05445e1820b010a10bc0238bd51a06124402f91a317160f9c4d88be2808f035402383d91add02160038ed701e205fa03fc0071dae007c78780e302f100f6018802f163a2b6c0a780e3003d00ce0fd807500e22d9c1f78009176a001c2b0855f1e1e04c409b8ed716a2008407480ff163a00cc0188bc302162cec5f18b9f07ce011405e8c3115f602143994033804207ec0198be300fe2e7c13180bd15f500ce58e802109722d441f78ac50abe15741f380c910a2214c3ed87570eea0f0c85480e117aa2f7c5c5856508560eea004cb6717b600240038033026a2c740788bdf092e00f4207842f15b60ee4029cebf16a100f6004803d1786001c0198135163a03c45ef849700a5017e10380e10eb6484a029c2970dfa3f145ea83d909de208441a80c91cc22f8a019c009007a2f0c0198bda807b087c01e403380120fbc02f8b1d0972001c019805907ce2f8c032812b00a5016614b824d00b1014e0048007158a0f645ea8daf070a165c5f0857b0322024c57d403380120fbc02f84b9052e208440c8f290eee20d43ed876d01922f8c9088b1d0012157c2ae80330786) (q (ReplayFast.packedGroup 6 0x24bc1298046805308a453581a080271cb4014803b13a2016416c80131542086454a81270c9a10fc0a2806306c6139c3d587ad0fe61d9440a8383034e3c8c51b81571d5a014a031c72d0052064a01dc05900520b64051872d0052004c0b58aa080271cb40148063141602440098b19156216cc278803b073a0ed40a3403b8e5a00a400980631416024458c8ab10b661ab491e81570c9a0a7405b871b00b20b640ad865901e210fc01d900700a61fc44248fb910663ba455d415b85b209ec58c83630a5a064c7158abb107e051e20381c9146d024602c872d005219340318a0b00260d8c14e80b7132209d414c82271576024441f82c500a6055c04fd29114b10246396802909e20e740318a0b00260a741028059152a049c0488a5880271cb4014864d0026027c0a3855308aa3f84029803b14b1051e014864d0a52149c0868053116a10fa04fc72d0052016416c864d013e14a4293810d08b2014a04fc15702f605f476b82fc80271cb40148063141601644e8830b05b203c404f815702f605f487a8ed72196356c0cb8c9f06ea2474641865504d2004a04fc72d005201644e8828d0d621c4c367864d087e09bc04f8007028e3ebc029414785b203c4185828d0d62036c22a813f02120aec3a587a0827f12bc0bf842f1199027e02c82d901b600a4326843f09e2152c02c82d901e2115404f803b00a5027e22a872d0052193421f83fd00b22744185806314161c4c16c813f279a051c69183eb07de0fcc052809f0321051e9f885e908dd04fe4e880031f1e26445588a290ab616cc740883910661cf4436823b0cb5028e1da80a2827308a419e86851d19018e396805900520d6409c405980521cb43268147154210fc0318a0b00b2099a031c0290e5a056c55d89f104de193421f806300a6051c55086ed23ee084c4c88193250e089c13a882b0f1e1fcc1358cd903be0ef474485a680c7018c39680291416051c09f409d8d9a09f2031c72d0052051c55089f102b62aec710809d15621afc031409da3ee2644113861b13a2156c2d9872b1072027452c414780521cb44f8932300521cb44f8815b1576063c0d5864d0a32064c73589d1087e11fc38c8a0b00b208ac0d88ab10a3e1afc086814708120b240ab852d1f0e14541c141b184561cb401489d1051e09bc326843f0a3206c48e28eff02ae2a540a28f870d9a1d8c3e087bf1a1e1e3c3f984c1117506c630b855b0e2a00a432683f7080a1d240868eef070614b411b41ab8e5a00a43268e6b13a21ac423f87190dda07bc15284bd0d7e2ac430b85b32646282c02c822b0b8e26441168f0b037209dc2b98605107247143dd8200831f1cb4014864d13e2056c55d81ab13a24c8c505851d00a6016411581b10382063c2a185bd0442063430886050d8a07bc785857d2041063e014872d13e206c418f831d06124c8c326805902b62aec0d58a0b0a3a014c3578a95035a154436684730a5a063c21f819304920e0c51b84050019092631b87f10fee20f439d87010caa428a0e0c28f0e2a147435786ed0d4e0a9417282e7046e064c2a18a9507161b34239850d02ae3e647c38afd1c8906c6396802913e24c8c505864d045601640ad8abb0356274428e80530d5e06c435382a5054e08dc21f8543152a1b34239818f05de0e04286827302ae405478a8f86836314745a1872d005227c49918a0b0c9a08ac31b805902b62aec0d589d1051e1c5402986af0dda2a540d686cd08e6063c1c08eb103620c0c0ef81ef07ba08dc3c6878b0a5a064c40888791c5a2bc426381811f0d06c628e8e7302f64a2c83f93cd0105063e50589d1051e26442238e5d0f16063a0d5c51d0e321bb414d83150bf2445433781b1022a070424591b9060615440f78503005a05f40538866831f41ec52c415b80521cb44f8815b1416063c9918aa0831f0dac1be872d0052084c31885af0aba063c54a829314b1063e139872d005247dc4c8861b1c42274432681ab031d084e0ab908c8357186c326901101062ac422a8e812206196a0c7c6ef23ee26440298c671aee089c5418a37031e119c041418f85460dac262821305fd056e014872d13e21c5419a80290e5a193402c822b02b606ac4e8828f087e063c892810d0c320fe496a87c10682055c93941ab82b60cd401480590bf2063e3968029152a16bc326843f028a22f41e0884d1dde097a0adc72d066a00a409fc059154204e61338a588053056c014851722361ca411f8355056216bc06f82b68053056c0af852d0a8a04fc16c86cf02ca0a441ac81ab056a0ac409386e50c923bd40aa802902c2291452e83b50456063c7e387ab05bd00a616c86e50c9200a415a8127066a092414b4029826e04e403a8029004e39c407642978c921b946968d5511f630a432a80ed2416475c6b84249824e0d6414886cf0dfa0b7c9d287a68357057c0ad813f06b216bc06f413f8a8a193415a8249056206ac959836f052e020c5228f85079e0d7409f42498a8a3bd41248355056f276413389e2856b28fc14f8a7c85632a64526829f86ba099a14bc6cd0526268c13ec6b1038b0a3c25541ab93d60a5c4ec415f81e609ea0adc64d04fa0b64367829f06aa0db446b88db13f202e42c78a010a6e0ff415885470e461c844ff80db024e019c23b829308aa3e1420183bd077e2814803815b02be219490585a70fe2) (ReplayFast.packedGroup 6 0xfcc77c423ba572450c45684ac846f46e4064926e831f04940c740138e523bd400386dd024a063c817863700263d9411b8a051402259c4ff855d08ba0ff430d822710b908de05c835d19aa099c13a897c8027001c4fc8a4d12de28fc52289a306ba157436b8013069e11dc75e89d920c628ea110c37b228639da10cc1c71abe0db465e8ffd1dea0dec7ff81f7043e001c19880db0e06079473041f784322a320e3c36d0dba001c0e386e90dca07dc10cc9ed14a2034c55941f786f61b74374869d01e23fac0f481f71979084e4f78ab701a629520fbc21f2712348c06d828908ca07f20ebcd51226237c437e8de8838f071c37486e50dba1b9c34e836d1fd625b44b0897712ea02e41b181e703ae333c80081f719b61bec67941d79fca3e641a641c78dce071c50e821306da08e437486dd0d3a03c465e834506f635dc6338ebb043e075c19942138dd2119406d41c7881e0db437486dd0dce1a7438b83450bfe181c308837d06f6071c00380f1043e05fc0a9833303d22a32025c04b0879082e03e91be82d305a420441b18c8a188c35f924b0b0a3dd46d2938a81a7079c31e80d280ab0ebc08d801e802f005c29385570aa2102c440854b00aa20c2073c381068e43ac2848129003e06c407340178a4e3b4c9cf801681e703cc54a40df952a037c52c42018aae0fcc7a141fd89aa0a045ad405588fa05ec87384af00aa0e146ac84de83eb02e43fa85f31cfa0d420f9ca07052227b20eec63d0db249620e0cc411a9a35ac6648d70837706ec0e08e01092e344a0e0c499092a345a0ddcd151c1106c68658eb11d4906ae85391b91be9033e15280ce82cb27344d5899902ca26520d4c6e91c9904160be817f020a07f20cdc17d0333062c0bf4191816a066463d418f9f0a155a0a3d2190aad04362a18a4481ff2adc6bc8a0481e7049c4f840df93e2247c55d40cda29a077443040a388e61acc06c4079837a20cc3cf84b480e3058429c833b1dee130a031c07900e211ba02cc255136a370424b8d0880a7149c014805301e204942a688af13ee1474080852d00b22a8454e8a4514021b241af8c1904563bf202cc0f1024a153445789f70a3a3d6488a81010a5214b428880590c464cc4338862f00c629645618a7913a242945058abb1eaa11d4147932080c714b40318a75135627f4364828f00f7058478040638a5a11d403187930e72226403d8ab714121b4460c407b8a5a1b247cd4063946627cc50686c90d79016607881250a9a22bc4fb86730b52445428e85290a5a0404288808500b229945138a4914062ab431f83610d923e5202cc0cd00b2285c4fe83fb0c3a05840dd40598ab611d44628a3313e628344cf86c90c7e3ec2029c1250aaa11b423580f1098a0e0201dc441148a14e452c4029824a4aec078401386c618c40294007800e004c0148a0906da3bd455b803b15221b9c52a87270c0e02e44fb908913de3e641bd82a903ce0d8c8a78cce8077004c52a801300522824003936506da3bd455b8a9d1ffa31e40f389ee8053004c02c8a9100522adc31b803b000e07cc1ae89ef00a70a440294059802600a455b8637007602dc003864d14aa0d741338a9d0a924be47be84850bf2159c2fb815713de39b47478f251c7a30ca014c00700263f743248ef514ce0d544f780291522152452a8267153900a61488ef506aa3f7429686490dca1b6c0938029153a41bc07f84770f7e077c40890990b4d00ee003801306ba00ec4f780f314aa099c2a28a9c80770b6400989cd000e0d74147803b15221b6c0938053156e3f7437286490a5a01640ef85a7077a151454e906f08ee3bcc3df40598456273414781a914f5014e57a80df03ce028c3d5403b80260d7452a8267047e2a72014c5451fb9001e009864d00b218cc03185290052014c03d8a09028e2a748928a911ec21b4c23983611bee224c7168007007627341a7815b131a17c4100930c8077004c02c864d00c6051c54e9125152200ec21f400780260164319864d0052014c03d8a0900c6051c54e91251ec22a443698473087e001c0ad89cd007700ec086898c82b71adc7d841478026016403d8a0906be004c326843f00f6099c504407b8c9a004c21f806300b207240a3898d13de0d9c0fa90388053004c326843f00c601640ad89ef0daa00a4504807b153a15dc009864d087e01640148a0900c601ec54e853507fa056c4f786d5002a26341da89cd0922103c3198711112e2254449860d0fe63abc0c78a771a9238a439584770fba44da0c7c07b153a103c328820b05a62a4489e90f482b7004c03180150c9a051c504802980260ed44e68063002a26341a7864d087e103c02c835f110a37343e08a910f0e00a410541478a5227dc1b5837b06fa0c74712414582c217b2086c36903ea0e8a051c65511e902462fc823e80c702443268013021a018c54e80a314aa193401e852d010611541fd8059028a0fec30c86330e22004c33f867d200e1fbc7578e2309fa08940b089f7141105169a380588147004c3268091021a01640318a9d007a14b409280830c6627bc25d86d5112e3e543f99029076a152c21f813f05963b5c1de89e9014a22b407285e881230da402c4063802605ac504801300b20d8428e864d021a1544041852d0a86115421f8a9107f21b4c9a3405980262b0a01dc51d01521c64202819b2562))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c009800d01aa03042a585510a2228dc54a899114b22a8431082270c8602e4585809281ab004c1bd800d05020a1c28e80d503fa111c23589fb01b50476009837b0502216c0a981e2822700c403e8013001a06b452c8287018202e467241098d921b4c54840f58d6e29d204fca0906722952048c46b1fad00c62938030802304cc00880f480630a0414282870062046c097403188162d6a009c3750026016c14280311fae04a4293811d043d00c604f803102aa004c02d81e906e60244320828100fa0a141aa82730632013409483c50aae1554288852d01ca222c38f80eb8d922ada072c89711261e3c7578e2d0226089c80a905113f1027e018801300b607a4140807d050a0dd41aa827301ca37d418c81090252027c2ab85110a3a03ac2948a91143a4c7453e40eb8c8237dc29f88951126201c7578e2d093e28247138a9c813f19044b88a5b044e37dc44b878f202a28ea045c9fd0a622802018c01300b607a40aa8a0b002605541aa8273045600c40488aa102c2027c53c403182aa2a5404588030026016c0f4807d02aa0dd453c8ac3083e37d414d8319021200c424f85110aad022e115815506aa09cc3c4808a81cb004c02d81e902aa0dca02dc0e5002607d481e805b02aa0dd41b9820515c206ec0e4831a81cb0dac07881f5002640f40aa85510152152a02dc01302aa0dd4072906d207e020c1b9824900b631d458c80ea81cb03940aa835504e6001c55e89ed15821b241b58a07045600f42969091046a225a072c01306ea055413982d906e62b8c58c80e5000e2b0455f82d904f6036c2968455087e0d442f9869a81cb004c1ba808300b603ac81740718da62782009c2250502053c0aa835504e6004c4e6895d13a21b2411380710a5a075c848407180260dd40aa89d1044a0a040a7807080270894140814f02aa0dd4009816700e3070c9cf85510aaa144428e85270cd200ec6fc8a0901ca01c454e41c386d609ea0b3c225050205541aa827302cd004e112828102aa0d54139801302cf059c1b5815505020a1406d939f02d6078c0948455146e2a8408d8a5914d229e20b3c991044e111c50588850f821e3c045d01514b1004e29682250502053c1aa82730026022c4c68a09044e4cec3e0878f202a2952045c355044a0a0432082730d92424444b878f0116044e4b3935912dd022e11383650875004e1b5871b0a5a0a04142828702aa0d5406d939f01e205ac0f184550252199c330808b0a96044c0be81670686004c29d802b07ee0f1c0e183e521221a6c44b889513b2293442587a9051a4d42112c14f03eb001c0aa837506aa09cc01e80830a5a1154560822503ea281a112c007157a1b2484888970f1e08ac11241f5800e2af456086c906aa0dac4f681f5087d08ee84888970f1e190414793d31e0108de6948db2846b1e3c112d015087d0396072898c83af225c3c79015134507266068bf8829f08d41ba807d029e020c02d81c92799053e11a807d01060dd402d814f25164f320a7c155046a0dcc371807d01060dd41248bff0b524c9c35c86ab007a14b4443805b20c60d54139814f022637fc0ef81ef127e166c43e854b024a115417793cd0a1a217c9228157044a0e4c0eb82370c6e2b0211bc9d118b2282a0ebc2370c66075a11bc7731519075e0eb865b10da21a4419888f0ae237dc54241d78bca185c50189bb14ca075c542423580fa0dd4092842c81cb03944e6421f9d9a0b4210ec6d31e01085e50289c3069e2612103cf6114b1058e125912282232aec4f883371415042e59692191839005e073811b002d008e4fb908d06d6184411a823302c60dec42d802d0216008c01b8391264a121c08841e3a73e03c45d341838a524c32073c04d01cd060618a83768033060c0f181810031060e69a8d1d030632020cec19d190e32820f8c5870d763ee423e83f1070e15442ab8467065907661418f16837f17441d284a6823f149c08f8a2f1ff6029c08f8481090606fc02441d788e61b4c29f815a83770a6c3718321086206ae0d583028147156c05141b18a8e00f20d2cdb119c221d40c18f0f1b1d03961a78a08819308640e381a48167055400640898b7e06c2009c465016500361be800d1d86151432391c1116e06ec77a87291c9e09cc0098a0513a627e406989fe802714b4115835d002627844ec846113c5004e0098a7d1512224451f401386ba14b4109812703ae079c6558e79153100360098eb103b227b40f88197002607644f681f1085204942a291c10c0a1ba40dd8ef511f630a40648301005a1a54353829b01120de410f831f001a39dc0728082801b05fc006823b010507c621481250a8a1ba40dd8ef50e5208dc3948125237205ea0ecc0131dea1ca416c81f68377071c0f882188027193410c87170c9a001c82481250e52155c00980e5043a39dc36e8331074e013c7a1810507de0c848988455225e063c77a8637032e055c0b88207037601a61b180688027193400381250aae085c10e92370c0a17dc89786dd1dea004c12981d90e060fcc7d4857f1fce193400381250aae1b7438183f3246e22fc75241d9816e1aec35c887f03b2009c9374253800e3a5491b4217843a001c91b8607225e193410d821f00c6085c009421d800e48dc303912f0dba193477a870b0e0e09241f986b900263b942ee846f043a085a124c70b0e0e) (ReplayFast.packedGroup 6 0x2a6c0d88ac107fa00c4026808280b727b400581b115821b54018800f1536294406d83fd009b115434d4031801e2a6c29b8a50801f002c007823f0a2e2b042a08a50801f002c2a1800b047e29440078ac10062281c275816d06d6030a018ca510172002c2fc89c9001e2b04147803102ae03ea018c22b06d23c043b186c91efd003e1a9800b951a00c456086d30a7e003c0ef800b13da01341b5805a809b2a340188ac10a7e1b4c00781df001627b4026908d00b7281c45180b914a101360188ac1151a14fc3698369001e077c00589ed02ae01345039323153611dc02bc5e314a10136320871f112638b414a846904e606044e440318016009c4f6400f801627b40078ac1004f0dbc006400f951a14fc0078a8d0da6002c4f680271c423fcc5038a73037630640da8895102225fc5284027801e2a344e48027140e329c38886d31832225414783a914e63c040ab88970fe619040a28a9b238a0fdc8328a50804f00c4007858d001627b41b591f7089242344fb80270bfe08cc346926d00ea0c7413c40319392003c2c6800b13da2a345548031140e0dac8fb844913ee262461985d91bd60da40de8de080631b4c3888c19051e225c44a8f010752343c0ab8a7308ee2a6c75691c524a228c2007c00b13da2acc376800f05360c540d59332801f002c4f68ab30dda009c5038369151a1b4c4e4828f028a3c0454d815700622724007805b06d22a3400589ed15661bb40138a07028a2a6c3698cbb07920a3c7809091112a2044320871114e611cc0ad89cf15520c1407781b5153e2dd2007c00b13da2acc3768027140e2a34369828f1e0205740ac815706d2051454d9091112a19043888941128a00c453984730d6e056c23c85611742003c3bf90bd04762daa018c38b2389009e00589ed06d60a8c25b908c803b2fc40098dce80170b6400580311581002e54686db05b21c7429f83672122224c716801d140e07cc0058ee0803b2a3429f86db212222544088127004e29cc239801d0991009e0268e1f004d0076013871d151a294400e83c11565013654680271392015c0268a7280af11cc030404d851a0d9c09386db14a240e444b889510961ea416f83091e921b7c3858de31565009e16c8abd072a0d9c546853f024e1b6c84888950f5213844e480270d120b7c1848056804f2a3455e807d15660b641ca83670a7e1b6c84888950f5213844e4812710224c14539804d09920ef40138beb0b4d009e546853f0db6424444c876506ce049c303802714a101f629f86db212222543d48897109619041b3812703ce3cfc57a82e10d121bfc2ba4061851a14fc38881270db60b6484888950f5220447868af509922aa47218ab280af2a3429f8abd024e1b6c848889510224c148668a72809b13844e481270db60b640ef82e106123b8c14581cc803b29445609039112a20443d483670e222a34093853d0db60b6436f801d14e6015c26483bd1d6a2aa40268a7703be272417083092199015e5288ac1207222543d48367151a049c36d86890119013636f903911321d9444a881106ce1c44093853d0db6132453b83bd1392169c3038027817248040d3401d8dbe2a340938a510a7a1b6c16c849108e6007426483bd1d6a169c554855b0d66013200eca8d14a214f4539847313da049c36d81df00ae2acc00e8aa9004e2b041b390390c7e22542ba87a9036a0b841848c0c804f00745548a8d13da049c539847314a214f40ef80571566009c0308243157901860ef8127260a205c3d78ee309c20a2c4e4836d05522c0a013c355001900764f6801d06aa0d9c0068ac0803b2a345398a510d66156c4f6812708e614f40ef80571566013436d80271dc61e9c3d692671e6a205454d87111e4600745604057878218ec02b402793da0a344e480b714e61acc2ad81df151a294429e871b08e6049c36d804d004e0ef42ce84d109920e6440b88110f5e2254170908706122b0438481b506da359a013c9ed051a272405b828b00fa2b0472980b70e36071c1cc8a8d14a214f44f681272296372c1c680b9004e3254030848e80fb27b414689c9016e077c5468a5114e611cc09386db207218fc44a85750f5206d417086df20b5013629e847313da049c36d86070c922b04848836901721c4444988991e6a1d941459081034d002e19a824d157a2a34560853f02c22a6c38c815713da294481c863f112e22543f987a91cc6077c28e800b14e61aec8e285951a820fdc6b98fc515660f040c8845280171ea473181df1022049c36d84730016028c2648ab315520ef42d2403194a22a344f68031153615147ee81f6806314f400683fd06da39e45034011a73e0042011c0ff14d90046142809301b60134142801310b604a4089864113f61c74018828100fa0a1c13985570a2203540848011073a008c1b4871f112e224c3c78eaf1c5a02d44ff808b13e502d68518e27016a0ffc43a402393ee17fc01183d081ab0a14009885b0252155c089828706f613140268031050201f413980d5078a14b407281631d12076c36240e58a2219041b4811d01ca3064075c88b01d504764f98a0112ce27e4310814c822714742ab40438a5a010a026c04d0a5a0356142855501270474094404d8026024c903803105020a1408e804d02520f142ab851d1eb228dc53c899115422aec1fd8621086e1e4a049c1130502)) (q (ReplayFast.packedGroup 6 0xa3406e863301921b5438880c10b52039c51080310612417c80f80db007a28b422a852d0b8228347e48a2707fa225c21282650fe9039e4ea8091003a267c14680c90e3a4e3c28e8a1d01524c0483c40c1818203161848030818303044f9822b003a267c14680c90daa417c0f38a2d0a02285c07786b7253e289c2ad80c514424e3c83c8a1c818300744cf80c90daa1c74388816b00622884184905f03ce28b42808a1701de00ec8478475160e289a048c0070e3a3184320816b1442000c4b48a3313aa032436a801103d200c44cf83090a723b1c44a87a909c2024482f8a1d0322077c51381bd0b52030206ec101026200c2064c09706b627ca060c72b034220e44f9888f012e3f2205bc9ab0a26267a032c3150061002e1be800b016e000c0328082816f002c1bd80832286092a04ed07306d6001c005409786aa002c003835506f641cc0788331065e0d5404b837d010601940f28248812f04c40a4406580263fac01886950d3a0cc40324095863e039a046c51d01524e1c2a2892e8103016c003407fa00e145483740518a7a332a00bc161027100060648029000205ec06e81a7038646e4000802902fa00c48658153033a005c48e80238442036a00bc1a70022047406181fd01ca0354110807f16764af400c81e7042d000600680970e4200a40e1810d023a1c5c47d8c2903e6155c0e3814701aa47640468001002e46e40b88bb7020602542b1816d041603fc10f810b034e00c40408105007e088424881fb00a201fc011823d18c60702011cbb7004636fc1ed810f07ce06246b640238046315c3a28b8f024e05ca028cc57046e050c0118f11171e1be46db4023829605040b94017805200040e381f3023a07f45ad4001801a025c3908717021a04740148557024a15a40e380d511f60234000809502de03dc00b8c29016e070c8ec81c3021a069c06e8165241625e40118051042602740604155812a4a8204bc09704f504362a281a904f503064bc89d301a627e204cc2071ec21f0a04bc6e902a9016687384af13d20e147fc401789063fda001c003000e07a2001c16b0192001c02c8017000501668fb80f0800747dc003822f03b2030404b816b0192000c1558335047200440ee81f70356080c0188f7501360d542a5821b1a460ccc877813b02f6036c0ab845500b2043452e80b90132068c6ab8a3d19a63ccc0ff879683472974790824d0d922884051c3f9012502660e58c77092e330202ccf750132028c12a8059072647347ef825b1946068a051ca791e4233046ab82631b39026611c80a314f23c8404c40a38146095650b89dd07f6094e0498a3a814708e423a80990a2628cc50686c9014502666738d571e663b043b5409193aa026451640178122005a126ca9d1466144c53a41cb997e366c1318da2832f14642ab40fd82f603f4937404ba19605c40cb400f8a5602c4316800f1c620ec408b81cb0095091613a899081c700c41978331020a079407183e9008a2d6a05ac4e30092045c12284ac801702d400542198c9a0862048c0910015005e00b800a810f021c00540118022002a073c0e70015092e3268e768113022400542498c9a14ca0c7c64d031d090e8f4800a83b3076400541b18c9a06c20d4c1a9001507a60f4800a847f132c00540cd819a002a031c64d00c504fe326813e807b193401e41018202002a098c131001505260a4800a835f06bc00541b7836e002a074c0e900150386070800a81bb0374005405f80be002a019c033001501d603a800a8477136c00540838c9a020a01bc037001508d69bd800a80c30184005423384da002a112c64d27990886259800a843f350c00540018002002a105d32b00150816105800a83fb2bbc00541f7a6ea002a0fac8e5001507ce440800a83e3122400541ed980a002a0f1c1ed00150776566800a80bb017400541dba62a002a0ebd02d00150736211800a83933d7400541c7a73e002a0e1d11f001506f66d2800a837743ac00541b5a6f2002a0d5ced30015069e95d800a83234cc400541879c72002a094c1290015060692f800a82db14ec00541678b06002a0b1c8b90015056e21c800a82ab3b3c005414f8b7e002a0a6c5cd001505162e5800a82671714005412f8b86002a092c66300150476323800a8227191400541098c4e002a07fc623001503ee232800a81cb11b400540d588d6002a063c6710015030e339800a816b00441be40ab830e34c40ee40a38a6a178a04bd1f704f5024e2a0869a811b141404b408b8a4a13fa03ec26d024901de293935a80bf01dc02f407b86d20e8a03ac011258501861ab80c680b70c84018404d8a4e11f437086bb009a01b202bc527084d013627b81f104c23ee476b831680630dec0098380801f38c40e580ab1449002e005805b00c20f8402d804d157a00c40078a9b0016281c28b8ac10d920d840b0858900ad018602d82d900c2020c1b5923304420df2030c05b009a2af4005851715821b2401889c9140e0a3c007807b1535013600581b11582016c0269073194d01360078a9b00b6002c52883fd03622b0431f8031009a19fc041845500c201d41de844b0fde3abc27e81611ba6281a03ac05b00162944026867f0106115403086ef001e2a6c4f48b0f14e60c8c1928a6903ca28c2030c00f15360ff401881230172100c0b09073140d01360058a51001e) (ReplayFast.packedGroup 6 0x9c07e8001044e02ac7e68104804f001c3159129055608bc95a80a7015a00b40df801a802f3e2c86580bd008a05e2004c00700124e3c0418455010201440188331065e07940488017014628fa00bc00700124e3c041803106620cbc0f28091061200f400b93870a5a0d8404080b9112a1ea4028828f08aa41e405189d8802f00249c7803d06c2001c00e89a3135e421c44a87a90062001c18483211e5e41e44ca4009800e005c319803b0012392402d89e28013005c0038039148a020c02f807d007a00744d9828f06c20cd444b889511261fa43d48e2d267625f402d8031004e278c1848331065e1b5416f81e50012024475385910136066202bc00700ae00c201ec007002e00f404e816b0062278c198832f0daa036c522845503ca024c1fc8090809b05ac01c403d800e007400b8633133228049c7804313fe02046c089d3014a0a3444a87a901cd005e003805b09e203c402c803d002e14e4319805f13b228ec4fc8e490522035a01ec0170a7213c4003809d01e200c4198832f007a036c4ec8a3b03ca410c048403d800e00c404e804d00b1005e27880170073047401e40178062001c1988083065e079404880390642360400b805f00fa007429c85a302ae062c2f5817f0fca032201cc01700be001c041845500fa00741fe8539013a002c04b818f002600c416a8331065e055c7d6818b03ca17ac6ab817f01221f943278420802f017c003808308aa0ff400b809d00620cc419781e50122144c4ef86d504a5005e02f8007003a0ff429c863300c627f44d58361051e005c4b8805b006200e44ef83091c921b547964017869e005a031c0070106144c048846708c6006c018405f800e1b84831804d1e91016608e855080a31b54038404b812e01a2023c52700bd002601c8065008e002438c847f0096046c7eb803100b2018c19980510d7609fc0aa4059837604a2025c0390a22012c09f81250355012e00481970071002601c812300ca144402588fb0012335c02c811d0a9d002602588fb0072048c0328091022e05c49b6824103ee0494034812d082e1064104813522860022025c1230a2205f40928ea8807300e4288808d024a012a046c05b000e01ee28881148073055c03280910a2200e4289807b021228044fc938f07f227fc36986c3012501ee046938f008603cc320871500ca0244023822b016e26bc4d186d300f60fe40498f011126105428540f380ca1444017811501e502de1ae84691dda226c14786411e02029403d86c900b62a42046c0650122144c023815d007626cc15c828f13c63c0402d86c9049900e60328091008e023452e80b713fa28ec1478039082a01fa046c047271e4e1c296808c822b025406a8556811b04644d589fd14b60a3c10e40658162011c2888015251605f40c58030808f144403292b12512011c08a81cf041d019608f801d00060234048806502a1023600e800700220232043c0871e910006000824481e700040794111800204420afc001256d037e00080de8077000401d4151800205420aec0011e4105660008192810b00040424005800200120aac0010799052e00081ac8293000420f41478002111a0a1c001125d05060008f5882730004798413780022562098c0011561049e00086f0824b00041b9411d8002152a08cc00114f1043e00089f0821b0004561410b80022a52084c001141504160008aba8207000452c40fd8002264207bc0011541038e00089d08193026c75340b98c66029202fc6bf1e8202d408b8168803f017c00f400d8656074c8138211059a174408c801f009e33a2000c00d000102ce18586cf03ce417a014c455030d009e76b80fc801b003400e8006801b4f64006871d043200bc0588219016600a40c181551d9100360d882190e2e00340af8083071e001c018872101c6015c01340a59f9237dc4f0409983c2059a025c17d02f63b5c0254067a21206147f6402f8c6e00ba028cfd70a4e006c00480a5040100be013802f271e2a8450580910c3200e452c402f804e02440288a0b06e600ba028c02701322a54505871512aa2564048861905b2019c1aa822b00a229640c983f907061fbc3fb8e2d1c461cec2af85610d0e40541388ee1217a05740ac92dc80a308ac38a805114b1019e0138a0b012200be38a822b06ba186452c809903260fe422b83830fde388c5f48f8515f9009e013802f0362063c04893d901de3d9430c80c901b6010c112813700ce291473c8a3e80cf08ac31b8619017200e41c193ad0fde2bac711402f8362063c04893d901de00341aa861913fe236c46b89f91402115c29e80b914d2401c4fe87f10fde149c1da87a910223abc4cc913b004e03240f586db024e2b9c14680b31906019c63e802f05bd03be1fc83fb148903264f189d90072274a048c091146e4f640008a210432032204ac0e1012a00c2073c0c520f1030606e800281230304048805b13a9030600380e713e60d840608a1d0a7e1b4c04889d51832225c3c787f3109603bc1b2896900620424506831f006e08ec51640ef800e02444ea899f00224452073c091013a2752060c09113aa0274060938f144203264f9829f141903069c78a210a7208cc51986c901222754008809d222a27cc2ac8f2b133d024616c89d50192024406e863301ce3f2444a87a90181039e296827a81832754048801d133e))) (q (q (ReplayFast.packedGroup 6 0x147c780010016003c003810f021a1b3c00480fd000a0244310800d00960054082855d03ce18f400985f501c61cec0f4827102120a443d78eed1c360654171401580020222009c55d0c7a02cc3d785f4801f002411380fc801b0fe4081400b8e2a05041eb81088013000400280ff0012002c007800d08fa1afc00892b503ee076412c80a703a2007c08d8f47016a0eac0ba802d0256041c34e8e6d09bd00360068004801f000400580130466003a009c001000a001c044400b80020014009800500160036006800f800e000c0a4400b82160014005800d800207c2005c001020a18f4003810f03ce001418380e3051a124436d800901fe04dc08680030d620c2c0848069002204447418f3b0e2a08ac12c81d9041a16c43d587a7244206e40e8801f0f1e1e7423d813b04e20af406590d0801300040028007021e183c3038611045e08c411680690012038c00586bf001a01240078105040a043409383f5055a16a4016824f01f1003e0008007000a181c1178089001500360008607045e002c002800701120004003810f020a0014303822f0012038c0058109039204341858060801700040028007040a0522004c001000a001c18381f5029100160008009000e04940d58004801300040608005800a0004008800700460e02002c001000a042c11980050216001c08780e3051a04c407e861f0ab6043418586cf0012051c04b8227001a077c16e87ab0206255c005400d8002038c003810f021a0c2c0048147051a025c54081050dd6044c07e90210b4e16a408183bd0e5620e43f68cd900174e3c07b40098002001c087810d0d9e038c185828d01fa01ac249879b0b5216b43d28105037a077c02582dc800b04c4002800b000e043c07e80e3021a01ac3cd87a5001207e40844005800a03dc0b58146801704c400280f701c603f4006800b0e2a05ac084400d8d6a001c087828d08e211cc08c85210d760f5c03c81090f7e3442005c007021e1ad4146855b22661e6c06289f4800b001c08786db01c61ad414680fd0ab61c4c23b800522661a2c3cd87af0016043435d8001000e043c071828d04ba07b4082400b80d6051c004c09709c1001e00080070232002c004810c8017003c07186b10016042c366800d01ee02740e28108801b040c000809d0212003c071828f0016001c08c9063021a0054082811303c6006c8e28157003a076c11f8133029e3f1409881cd00ee0244094861d036e051c0af92150019007600780e3013a04240ef81590456190c1ae80bb08d1006e00d86ed0a4214141c581ef0812045c0bd401b8dda14840c68eb31f110056000800f01c6002c085801502622534423883b21ca03f411a80150262002c085894d1d3618ec2ae809d02121c5404883f90c3a08ac3a340158002001c08c847f0a42003c071800b0216027408486bf0a3e024400a80fd008e12c425681f3019e015200ac00107f21afc1e0863b0aba1484147871504520d3c3108f3d22be1d243a3878302ae3bbc74d91b7238622f429686050b5200a4225400f800e3fcc08c400d81c6042407e81471fd9002e04e8109000e04640818ff301c60a3c9c7852701ee155c22a807e80131b8c04340078016042c23981030922010c00381310012041402d810d02961b02004c001001204bc0d7400980021bb40898007026200340058043021600240488491021a052c366807b1011001e000800d000e05ac084800b00861244085810301c204340a586af001e0414009c113029e07f2007c71508e63a142c585a9051e409c071400d8002002c08580090122040c1fc8043001a04141e0863b01c204343f388130fe60564229400d8002001c004809101fa188400581030e32044c376800d0262156c007816b0cde04242458715045203b40ef844c801f0004004809109220034098839b0dda03f4071815f019a1ecc41c87bb002202740748109028e019c6c9400d800200440c8400ba71e001a004c001000e148c07d8556800f0004070810d0d5e0274084801101ee11d40a08491222a038c042828f0322040c082907510524b7a000c007003a002c0268009005e000402b81188003002400680fd028e0004071800f0f0a02fa007c00901c6003407e800b0216000408484730452051c2b5815f051e1ad430b855b026e001c37988330f3e036439582bf13ea16d42db8d37048e1e0c3dd933e801b00240718109051e1c5400680f7005e148c00086b50016042c30b856b000e005492290bb01624c3408c839322a20fbc0ab83b706ba3b8401587c10f7e431c30683a90c0e15c408285a925e1003600480e30002001400680fd001e0054017400f80160132006c009001600340268108801b000400480070016042c23b8335011e00bc04581048017017c004938f01ee001c000801d000900060008013000e373c01880010026001c0048131001600bc1d6810906420cc4197810f009e30d41ac8147034900060048131001600bc00383ad0d7200c41848321003602bc00680011f9a0442006c04b0012002c0178131001e3b2418282571d4a046411680f708ea00240988007001a038c005802f001e046435b8109051e019410887150d72043c6da81050aba04e4910851b108a3af415985a910064b348a9400b800e0024098801d004e004c00540278012027408780e3051a025c00386b90062) (ReplayFast.packedGroup 4 0x3c018801b002e149c28e851104460ccc04e896f12fa26344b389710a6a1b2400e4017800200440298527044604a41998239030206ac04a8ea505d60bb403983d307e2005c0ba81770082322c0cf8019027a00d484940078002006c29480910a4e147428882af001e00c41118333013a04a418480110b521854310861d018e00dc003801f0356025475282ed00e605341f8801702ea05dc01d8aad14ca0944283401f92de26144be896712e21b4429a801d851e028460c401b800200c411181290aad00561578217156e13745024013800a03ac847400f80020372005ca03118a3f5c4fe4009800a27f41b28970800f33e407a89cc800b0004002800b040a0004002800b02ce01740038f7502c60024006800f1da2042c07e80910c4204142ae810f0c5e037c081822703ce3a6c1fc83c117561d1a007c00102b6051435c805d01fe1b8403680990e0a06cc160919b03a9003600081c680170034082800b0216001c08780d30205002e0008009000a03fc003800b029200540078105029e1bac0da81bd01a20a82007c001000e002c0a48097021a003c087801b0f5602cc009401b800e043c0f3863d0f1e056413840158002001c0058149012e043408c86af021e43ec0a080f708ea00340828ed5002707a4071400d800200440c880048017)) (q (ReplayFast.packedGroup 3 0x2a408e81bd0012360c1f4834b004a008434a86a7006612b40904009800203c405481410062001c00880c301aa039403a8b5b007e086c2968091055e066c12186cb000a03bc32080131c2e225c3f98871044e11544b7900712f9001e000800f0062001c037831f02a6071c0788b5b000700040d580030249001e002801b000e147401d400780320abc00780310036005c29382230666027400586c9000e0022005c01b0a520244157800f0062088c199809d013d001e0008019044e006c29480910a3a03bc00382af001e00c400b81410a22088c199809d025216a41b289f91402002c98b814f10564b5400a4019855e) (q (ReplayFast.packedGroup 2 0x8cc4e686c90125002e0008003000a0034048851d0a4e04044d989ab263a2732003c003001a02441fc89a28007000400880310002000c003831f063a04a4061400980020042001c001000e06bc000801106fa09ec00080070022030c078835501aa03940eb8075055e00c40018b5b007e054c10d8215024a) (ReplayFast.packedGroup 1 0x90002000c0f481428007000c00380050016155c22a89a3001a26bc3698092801b0004001800b0aae268c22a8007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30368 : (runProg 6 (evenMask 217) (s30368,get4 s30368 0) p30368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6071 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6095 := (m.poolC false [6, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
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
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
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
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h23 h62 h64 h78 h87 h94 h96 h103 h108 h112 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30368 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R (R Z5564 u62 62) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1891 53),Z6646,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2742 117),Z7772,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3854,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1223 96),Z5802,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2117 121),Z6904,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z428 65),Z4572,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,Z6070,Z1390,Z1390⟩,⟨Z2325,Z7037,Z2325,Z2325⟩,Z3076⟩,⟨⟨(R u15 Z706 15),(R (R Z5181 u62 62) u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z6350,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2606,(R Z7300 u80 80),Z2606,Z2606⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3730,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R (R Z5685 u62 62) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1948,(R Z6721 u94 94),Z1948,Z1948⟩,(R u53 Z2763 53)⟩,⟨⟨Z251,Z3890,Z251,Z251⟩,⟨(R u121 Z1271 121),(R (R Z5837 u62 62) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2161,(R Z6922 u94 94),Z2161,Z2161⟩,(R u121 Z2940 121)⟩,⟨⟨Z490,(R (R Z4644 u62 62) u126 126),Z490,Z490⟩,⟨(R u96 Z1427 96),Z6134,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u78 Z2381 78),Z7177,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3256⟩,⟨⟨(R u15 Z723 15),Z5362,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1736,Z6413,Z1736,Z1736⟩,⟨Z2661,(R Z7428 u80 80),Z2661,Z2661⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3782,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,(R Z5724 u103 103),Z1090,Z1090⟩,⟨Z1978,(R Z6759 u108 108),Z1978,Z1978⟩,(R u53 (R u23 Z2821 23) 53)⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4306 u62 62) u126 126),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1316,(R (R Z5871 u62 62) u126 126),Z1316,Z1316⟩,⟨Z2204,(R Z6942 u80 80),Z2204,Z2204⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z555 4),(R (R Z4713 u62 62) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,(R Z6214 u108 108),Z1473,Z1473⟩,⟨(R u15 Z2421 15),(R Z7195 u80 80),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3352⟩,⟨⟨Z887,Z5409,Z887,Z887⟩,⟨Z1782,Z6486,Z1782,Z1782⟩,⟨Z2694,(R (R Z7463 u80 80) u108 108),Z2694,Z2694⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3806,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1128 u94 94),Z5775,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2056 u48 48),Z6831,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z2895⟩,⟨⟨(R u68 Z372 68),Z4496,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1366,Z5998,Z1366,Z1366⟩,⟨(R Z2240 u108 108),(R Z6992 u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u15 Z615 15),Z5093,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u15 Z1569 15),(R Z6298 u80 80),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7257,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3424⟩,⟨⟨(R u23 Z922 23),(R (R Z5479 u62 62) u126 126),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u4 Z1834 4),(R Z6557 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2717,Z7537,Z2717,Z2717⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3712,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R (R Z5584 u62 62) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),(R Z6674 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),(R Z7787 u108 108),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3866,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1231 u87 87),(R (R Z5809 u62 62) u126 126),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u121 Z2125 121),Z6908,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2928 57)⟩,⟨⟨Z440,(R (R Z4584 u62 62) u126 126),Z440,Z440⟩,⟨Z1394,(R Z6082 u108 108),Z1394,Z1394⟩,⟨Z2344,(R Z7074 u80 80),Z2344,Z2344⟩,(R Z3102 u108 108)⟩,⟨⟨(R u15 Z710 15),(R (R Z5188 u62 62) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1694 65),Z6358,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,Z7321,Z2610,Z2610⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),Z5698,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,Z6725,Z1954,Z1954⟩,(R u117 Z2785 117)⟩,⟨⟨(R u78 Z263 78),Z3970,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1279 121),(R (R Z5858 u62 62) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2181,Z6926,Z2181,Z2181⟩,(R u121 Z2945 121)⟩,⟨⟨Z517,Z4684,Z517,Z517⟩,⟨(R u96 Z1432 96),Z6154,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z7181,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5379,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1744,Z6422,Z1744,Z1744⟩,⟨Z2666,(R (R Z7439 u80 80) u108 108),Z2666,Z2666⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3787,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,(R (R (R Z5741 u62 62) u103 103) u126 126),Z1101,Z1101⟩,⟨Z1995,(R Z6782 u80 80),Z1995,Z1995⟩,(R u117 Z2843 117)⟩,⟨⟨(R u4 Z339 4),Z4336,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1330,Z5954,Z1330,Z1330⟩,⟨Z2215,(R Z6949 u94 94),Z2215,Z2215⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z4721 u62 62) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1497 u94 94),Z6226,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2439,(R Z7199 u80 80),Z2439,Z2439⟩,Z3359⟩,⟨⟨Z895,(R (R Z5413 u62 62) u126 126),Z895,Z895⟩,⟨(R Z1813 u103 103),Z6510,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2700,(R (R Z7469 u80 80) u108 108),Z2700,Z2700⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u23 Z1151 23),Z5779,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2072,Z6861,Z2072,Z2072⟩,Z2904⟩,⟨⟨Z387,(R (R Z4508 u62 62) u126 126),Z387,Z387⟩,⟨Z1370,Z6022,Z1370,Z1370⟩,⟨(R Z2264 u48 48),(R Z6998 u94 94),(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u78 Z634 78),(R (R Z5136 u62 62) u126 126),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u23 (R u15 Z1573 15) 23),(R (R Z6310 u80 80) u94 94),(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7265,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3469⟩,⟨⟨Z941,Z5500,Z941,Z941⟩,⟨(R u68 Z1848 68),Z6577,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),Z7579,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),Z5666,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1935,Z6694,Z1935,Z1935⟩,⟨(R u117 Z2751 117),(R Z7825 u108 108),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3881,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),(R (R Z5814 u62 62) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,(R Z6912 u108 108),Z2136,Z2136⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z466 u14 14),(R (R Z4613 u62 62) u126 126),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1419 u32 32),Z6102,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2348,Z7082,Z2348,Z2348⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z714 15),(R (R Z5192 u62 62) u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1706,Z6370,Z1706,Z1706⟩,⟨Z2634,(R Z7378 u108 108),Z2634,Z2634⟩,Z3542⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3747,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5703 u62 62) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,Z6736,Z1966,Z1966⟩,(R u53 Z2807 53)⟩,⟨⟨(R u78 Z274 78),(R (R Z4183 u62 62) u126 126),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1299,(R (R Z5862 u62 62) u126 126),Z1299,Z1299⟩,⟨(R Z2185 u108 108),(R Z6934 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z540 u79 79),(R (R Z4688 u62 62) u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 Z1439 96),Z6178,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2413,Z7185,Z2413,Z2413⟩,(R u64 (R (R (R Z3288 u32 32) u48 48) u62 62) 64)⟩,⟨⟨(R u65 Z843 65),Z5394,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z6434,Z1755,Z1755⟩,⟨Z2674,(R (R Z7444 u80 80) u94 94),Z2674,Z2674⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3793,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1114,(R (R (R Z5748 u62 62) u103 103) u126 126),Z1114,Z1114⟩,⟨Z2002,(R (R Z6788 u80 80) u108 108),Z2002,Z2002⟩,Z2875⟩,⟨⟨(R u4 Z346 4),(R (R Z4364 u62 62) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1337 u94 94),(R Z5970 u80 80),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2232,(R Z6966 u108 108),Z2232,Z2232⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z580 68),Z4726,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),(R Z6253 u94 94),(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),Z7218,(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128)⟩,Z3378⟩,⟨⟨Z903,(R (R Z5417 u62 62) u126 126),Z903,Z903⟩,⟨(R Z1817 u103 103),(R Z6537 u94 94),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2706,(R (R Z7480 u80 80) u108 108),Z2706,Z2706⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3830,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u23 Z1155 23),Z5783,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2083,Z6879,Z2083,Z2083⟩,(R Z2909 u128 128)⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4545 u62 62) u103 103) u126 126),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1375,(R Z6041 u80 80),Z1375,Z1375⟩,⟨Z2295,Z7006,Z2295,Z2295⟩,Z3050⟩,⟨⟨(R u78 Z683 78),(R (R Z5155 u62 62) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1592,(R Z6322 u80 80),Z1592,Z1592⟩,⟨Z2581,(R Z7285 u108 108),Z2581,Z2581⟩,Z3475⟩,⟨⟨(R Z964 u87 87),(R (R Z5508 u62 62) u126 126),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1860 68),Z6602,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),(R Z7600 u108 108),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),Z5671,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1942,Z6717,Z1942,Z1942⟩,(R u53 Z2756 53)⟩,⟨⟨Z225,Z3885,Z225,Z225⟩,⟨(R u57 Z1254 57),(R (R Z5830 u62 62) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2151,(R Z6917 u80 80),Z2151,Z2151⟩,(R u121 Z2936 121)⟩,⟨⟨(R u78 Z478 78),Z4632,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1423,Z6122,Z1423,Z1423⟩,⟨(R u112 Z2375 112),Z7149,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z718 15),(R (R Z5338 u62 62) u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1726,Z6394,Z1726,Z1726⟩,⟨Z2646,(R Z7415 u80 80),Z2646,Z2646⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3775,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,(R Z5713 u103 103),Z1076,Z1076⟩,⟨Z1973,Z6751,Z1973,Z1973⟩,(R u53 Z2817 53)⟩,⟨⟨(R u23 (R u15 Z301 15) 23),Z4278,(R u23 (R u15 Z301 15) 23),(R u23 (R u15 Z301 15) 23)⟩,⟨Z1310,Z5867,Z1310,Z1310⟩,⟨Z2189,(R Z6938 u80 80),Z2189,Z2189⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z545 u79 79),(R (R Z4702 u62 62) u126 126),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1469,Z6202,Z1469,Z1469⟩,⟨(R u15 Z2417 15),(R Z7191 u80 80),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3337⟩,⟨⟨Z864,Z5405,Z864,Z864⟩,⟨Z1763,Z6462,Z1763,Z1763⟩,⟨Z2680,(R Z7453 u80 80),Z2680,Z2680⟩,Z3587⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3800,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1124 u94 94),(R (R (R Z5752 u62 62) u103 103) u126 126),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2046,(R Z6801 u108 108),Z2046,Z2046⟩,(R u64 Z2879 64)⟩,⟨⟨(R u4 Z353 4),(R (R Z4414 u62 62) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1341,Z5986,Z1341,Z1341⟩,⟨(R Z2236 u108 108),Z6978,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u15 Z611 15),(R (R Z4731 u62 62) u126 126),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u15 Z1565 15),Z6270,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2507,Z7245,Z2507,Z2507⟩,Z3417⟩,⟨⟨Z914,(R (R (R Z5462 u62 62) u103 103) u126 126),Z914,Z914⟩,⟨(R u4 Z1827 4),(R Z6546 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2713,Z7494,Z2713,Z2713⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3837,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1208 u32 32),(R (R Z5788 u62 62) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2097 57),Z6895,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z421 65),(R Z4551 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,Z6054,Z1384,Z1384⟩,⟨Z2319,Z7014,Z2319,Z2319⟩,(R u64 Z3069 64)⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R Z5163 u62 62) u126 126),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z6334 u80 80),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2585,(R Z7296 u80 80),Z2585,Z2585⟩,Z3498⟩,⟨⟨(R Z969 u87 87),(R (R (R Z5540 u62 62) u103 103) u126 126),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u53 Z1874 53),Z6630,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),(R Z7724 u108 108),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3707,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R (R Z5575 u62 62) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),(R Z6654 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2743 117),Z7776,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3859,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1224,Z5804,Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z6905,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z430 65),Z4580,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,Z6071,Z1391,Z1391⟩,⟨Z2334,(R Z7038 u80 80),Z2334,Z2334⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u15 Z707 15),Z5182,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u1 Z1663 1),Z6351,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,(R Z7301 u80 80),Z2607,Z2607⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),Z5693,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1949,Z6722,Z1949,Z1949⟩,(R u117 Z2780 117)⟩,⟨⟨(R Z253 u14 14),Z3891,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u121 Z1274 121),Z5854,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2167,Z6923,Z2167,Z2167⟩,(R u121 Z2942 121)⟩,⟨⟨Z493,Z4676,Z493,Z493⟩,⟨Z1429,Z6138,Z1429,Z1429⟩,⟨(R u78 Z2383 78),(R Z7178 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3257⟩,⟨⟨(R u15 Z729 15),(R (R (R Z5371 u62 62) u103 103) u126 126),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1738,Z6414,Z1738,Z1738⟩,⟨Z2662,(R (R Z7429 u80 80) u108 108),Z2662,Z2662⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3783,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1091,(R Z5729 u103 103),Z1091,Z1091⟩,⟨Z1982,Z6760,Z1982,Z1982⟩,(R u53 (R u23 Z2822 23) 53)⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4308 u62 62) u126 126),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1317,(R (R Z5872 u62 62) u126 126),Z1317,Z1317⟩,⟨Z2207,(R Z6943 u80 80),Z2207,Z2207⟩,(R u121 Z2982 121)⟩,⟨⟨(R u4 Z557 4),(R (R Z4714 u62 62) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1487,Z6217,Z1487,Z1487⟩,⟨(R u112 Z2428 112),(R Z7196 u80 80),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3353⟩,⟨⟨Z888,(R (R Z5410 u62 62) u126 126),Z888,Z888⟩,⟨Z1789,(R Z6493 u94 94),Z1789,Z1789⟩,⟨Z2697,(R Z7464 u80 80),Z2697,Z2697⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3808,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u23 Z1135 23),Z5776,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R u112 Z2067 112),(R Z6834 u108 108),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2897⟩,⟨⟨(R u68 Z373 68),Z4504,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1367,Z6002,Z1367,Z1367⟩,⟨Z2241,(R Z6995 u94 94),Z2241,Z2241⟩,(R u121 Z3029 121)⟩,⟨⟨(R u78 Z631 78),(R (R Z5100 u62 62) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u23 (R u15 Z1570 15) 23),(R Z6302 u80 80),(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7258,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3462⟩,⟨⟨(R u23 Z924 23),(R (R Z5486 u62 62) u126 126),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u4 Z1836 4),(R Z6561 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2718,Z7561,Z2718,Z2718⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R (R Z5586 u62 62) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),(R Z6677 u108 108),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),Z7797,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3868,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1235,Z5811,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6909,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z461 u14 14),Z4600,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1398,Z6089,Z1398,Z1398⟩,⟨Z2345,(R Z7076 u80 80),Z2345,Z2345⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u15 Z711 15),Z5189,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1698 65),(R Z6361 u94 94),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R Z7348 u108 108),Z2611,Z2611⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5699,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1961,(R Z6726 u108 108),Z1961,Z1961⟩,(R u117 Z2786 117)⟩,⟨⟨Z264,Z4172,Z264,Z264⟩,⟨(R u121 Z1280 121),Z5859,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2182,Z6928,Z2182,Z2182⟩,Z2946⟩,⟨⟨Z523,(R (R Z4685 u62 62) u126 126),Z523,Z523⟩,⟨(R u96 Z1433 96),Z6162,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u78 Z2392 78),Z7182,(R u78 Z2392 78),(R u78 Z2392 78)⟩,(R Z3261 u128 128)⟩,⟨⟨Z811,(R (R Z5380 u62 62) u126 126),Z811,Z811⟩,⟨Z1746,Z6423,Z1746,Z1746⟩,⟨Z2667,(R Z7440 u80 80),Z2667,Z2667⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3789,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,(R Z5742 u103 103),Z1103,Z1103⟩,⟨Z1998,(R Z6784 u80 80),Z1998,Z1998⟩,(R (R Z2857 u87 87) u103 103)⟩,⟨⟨(R u4 Z340 4),Z4352,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1334,Z5958,Z1334,Z1334⟩,⟨Z2226,Z6953,Z2226,Z2226⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z564 4),(R (R Z4722 u62 62) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1498 u94 94),(R Z6234 u80 80),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7200 u80 80),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3373⟩,⟨⟨Z897,Z5414,Z897,Z897⟩,⟨(R Z1814 u103 103),(R Z6514 u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2703,(R Z7472 u80 80),Z2703,Z2703⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u23 Z1152 23),Z5780,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u112 Z2073 112),(R Z6864 u108 108),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z2906 u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z4520 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,Z6033,Z1372,Z1372⟩,⟨Z2266,Z7001,Z2266,Z2266⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z635 78),Z5137,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1580 96),(R Z6313 u80 80),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2560,(R Z7267 u108 108),Z2560,Z2560⟩,Z3470⟩,⟨⟨Z945,(R (R Z5501 u62 62) u126 126),Z945,Z945⟩,⟨(R u68 Z1851 68),Z6578,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2728 53),Z7586,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),Z5667,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,Z6702,Z1937,Z1937⟩,⟨(R u117 Z2752 117),(R Z7835 u108 108),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3882,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1250 57),Z5815,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2145,Z6913,Z2145,Z2145⟩,(R u121 Z2933 121)⟩,⟨⟨(R u78 Z467 78),(R (R Z4614 u62 62) u126 126),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1420 u32 32),(R Z6110 u80 80),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2353,Z7137,Z2353,Z2353⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z715 15),Z5323,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1712,Z6374,Z1712,Z1712⟩,⟨Z2635,(R Z7403 u80 80),Z2635,Z2635⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3749,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5705 u62 62) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,Z6740,Z1968,Z1968⟩,(R u53 Z2808 53)⟩,⟨⟨Z277,(R (R Z4184 u62 62) u126 126),Z277,Z277⟩,⟨Z1300,(R (R Z5864 u62 62) u126 126),Z1300,Z1300⟩,⟨(R Z2186 u108 108),(R Z6935 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z541 u79 79),Z4696,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1444,Z6182,Z1444,Z1444⟩,⟨(R u15 Z2414 15),(R Z7188 u80 80),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3317⟩,⟨⟨(R u65 Z845 65),(R (R Z5395 u62 62) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1760,Z6442,Z1760,Z1760⟩,⟨Z2677,(R (R (R Z7448 u80 80) u94 94) u108 108),Z2677,Z2677⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3794,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1115,(R Z5749 u103 103),Z1115,Z1115⟩,⟨Z2003,(R Z6789 u80 80),Z2003,Z2003⟩,(R u64 Z2876 64)⟩,⟨⟨(R u4 Z347 4),Z4368,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1338,Z5974,Z1338,Z1338⟩,⟨Z2233,Z6967,Z2233,Z2233⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z586 68),Z4728,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R Z6254 u94 94),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),(R Z7222 u108 108),(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,Z3380⟩,⟨⟨Z908,(R (R Z5429 u62 62) u126 126),Z908,Z908⟩,⟨Z1818,(R Z6538 u94 94),Z1818,Z1818⟩,⟨Z2707,(R Z7486 u80 80),Z2707,Z2707⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3832,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1182,(R (R Z5784 u62 62) u126 126),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6884,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2910 u128 128)⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4546 u62 62) u103 103) u126 126),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1377,(R Z6042 u80 80),Z1377,Z1377⟩,⟨Z2310,Z7007,Z2310,Z2310⟩,Z3052⟩,⟨⟨(R u78 Z685 78),Z5156,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z6326 u80 80),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2582,Z7290,Z2582,Z2582⟩,Z3488⟩,⟨⟨(R Z966 u87 87),(R (R Z5530 u62 62) u126 126),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1863 68),Z6606,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),Z7641,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),Z5675,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1945,Z6718,Z1945,Z1945⟩,(R u53 Z2757 53)⟩,⟨⟨Z228,Z3886,Z228,Z228⟩,⟨(R u121 Z1265 121),(R (R Z5833 u62 62) u126 126),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2154,Z6919,Z2154,Z2154⟩,(R u121 Z2937 121)⟩,⟨⟨(R u78 Z479 78),Z4636,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1424,Z6126,Z1424,Z1424⟩,⟨(R u112 Z2376 112),(R Z7173 u80 80),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z719 15),Z5359,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1729,Z6402,Z1729,Z1729⟩,⟨Z2649,(R (R Z7418 u80 80) u108 108),Z2649,Z2649⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3776,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1078,(R (R (R Z5715 u62 62) u103 103) u126 126),Z1078,Z1078⟩,⟨Z1974,Z6753,Z1974,Z1974⟩,(R u53 Z2818 53)⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4282,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1311,(R (R Z5868 u62 62) u126 126),Z1311,Z1311⟩,⟨Z2194,(R Z6939 u80 80),Z2194,Z2194⟩,(R u121 Z2975 121)⟩,⟨⟨Z546,(R (R Z4704 u62 62) u126 126),Z546,Z546⟩,⟨Z1470,Z6206,Z1470,Z1470⟩,⟨Z2418,(R (R Z7192 u80 80) u94 94),Z2418,Z2418⟩,Z3339⟩,⟨⟨Z879,(R (R Z5406 u62 62) u126 126),Z879,Z879⟩,⟨Z1764,Z6466,Z1764,Z1764⟩,⟨Z2690,(R Z7454 u80 80),Z2690,Z2690⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3801,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1125,(R (R Z5759 u62 62) u126 126),Z1125,Z1125⟩,⟨(R Z2052 u48 48),(R Z6813 u108 108),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z2882⟩,⟨⟨(R u68 Z361 68),(R (R Z4415 u62 62) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1349,(R Z5989 u94 94),Z1349,Z1349⟩,⟨(R Z2237 u108 108),Z6983,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u15 Z612 15),(R (R Z4732 u62 62) u126 126),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1566,(R Z6274 u108 108),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7248 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3418⟩,⟨⟨Z915,(R Z5463 u103 103),Z915,Z915⟩,⟨(R u4 Z1828 4),(R (R Z6549 u94 94) u108 108),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2714,(R Z7507 u108 108),Z2714,Z2714⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3839,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1219 96),Z5793,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2099 57),Z6901,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z422 65),(R Z4552 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,(R Z6061 u94 94),Z1387,Z1387⟩,⟨Z2320,Z7020,Z2320,Z2320⟩,(R u64 Z3070 64)⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z5164,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z6337 u80 80),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2598,(R (R Z7297 u80 80) u94 94),Z2598,Z2598⟩,Z3500⟩,⟨⟨Z970,Z5547,Z970,Z970⟩,⟨(R u53 Z1879 53),(R Z6634 u108 108),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),Z7730,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),(R (R Z5579 u62 62) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),Z6666,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),Z7779,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3860,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1226 96),(R (R Z5805 u62 62) u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2121 121),Z6906,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4581 u62 62) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,Z6074,Z1392,Z1392⟩,⟨Z2336,(R Z7048 u108 108),Z2336,Z2336⟩,(R Z3100 u128 128)⟩,⟨⟨(R u15 Z708 15),(R (R Z5185 u62 62) u126 126),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u65 Z1689 65),Z6353,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R Z7303 u80 80),Z2608,Z2608⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5695,Z1023,Z1023⟩,⟨Z1950,Z6723,Z1950,Z1950⟩,(R u117 Z2782 117)⟩,⟨⟨(R Z254 u14 14),Z3892,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1276 121),(R (R Z5855 u62 62) u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z6924,Z2171,Z2171⟩,(R u121 Z2943 121)⟩,⟨⟨(R u15 Z500 15),Z4679,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1430,Z6142,Z1430,Z1430⟩,⟨(R u112 Z2385 112),Z7179,(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u15 Z730 15),(R Z5372 u103 103),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1741,Z6416,Z1741,Z1741⟩,⟨Z2663,(R Z7430 u80 80),Z2663,Z2663⟩,Z3572⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3784,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1093,Z1093⟩,⟨Z1984,(R Z6780 u80 80),Z1984,Z1984⟩,(R u117 Z2833 117)⟩,⟨⟨Z334,Z4310,Z334,Z334⟩,⟨Z1328,(R Z5914 u94 94),Z1328,Z1328⟩,⟨Z2210,(R Z6944 u80 80),Z2210,Z2210⟩,(R Z2998 u126 126)⟩,⟨⟨(R u4 Z560 4),(R (R Z4715 u62 62) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1495 u94 94),Z6218,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u112 Z2430 112),(R (R Z7197 u80 80) u108 108),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3355⟩,⟨⟨Z889,Z5411,Z889,Z889⟩,⟨Z1799,(R Z6494 u94 94),Z1799,Z1799⟩,⟨Z2698,(R Z7466 u80 80),Z2698,Z2698⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3809,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u23 Z1141 23),(R (R Z5777 u62 62) u126 126),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨(R u112 Z2070 112),Z6835,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2898⟩,⟨⟨(R u68 Z379 68),(R (R Z4505 u62 62) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1368,Z6006,Z1368,Z1368⟩,⟨Z2245,(R (R Z6996 u94 94) u108 108),Z2245,Z2245⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z632 78),Z5101,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u23 Z1571 23),(R Z6306 u80 80),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7259,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3465⟩,⟨⟨Z926,(R (R Z5497 u62 62) u126 126),Z926,Z926⟩,⟨(R u4 Z1837 4),(R Z6562 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z7567,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z989 4),(R (R (R Z5661 u62 62) u103 103) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1919 u103 103),(R Z6678 u108 108),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2749 117),Z7801,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3875,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1239 57),(R (R Z5812 u62 62) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6910,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z462 u14 14),Z4604,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1415 u32 32),Z6094,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2346,(R (R Z7077 u80 80) u108 108),Z2346,Z2346⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u15 Z712 15),(R (R Z5190 u62 62) u126 126),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1700 65),(R Z6362 u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z7351,Z2613,Z2613⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),(R (R Z5700 u62 62) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1962,Z6727,Z1962,Z1962⟩,(R u117 Z2789 117)⟩,⟨⟨(R u78 Z268 78),(R (R Z4181 u62 62) u126 126),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1282,(R (R Z5860 u62 62) u126 126),Z1282,Z1282⟩,⟨(R Z2183 u108 108),Z6929,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z529,(R (R Z4686 u62 62) u126 126),Z529,Z529⟩,⟨Z1436,Z6170,Z1436,Z1436⟩,⟨Z2401,(R Z7183 u108 108),Z2401,Z2401⟩,(R u64 Z3269 64)⟩,⟨⟨(R u1 Z814 1),Z5381,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,Z6426,Z1750,Z1750⟩,⟨Z2668,(R Z7441 u80 80),Z2668,Z2668⟩,Z3578⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3791,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,(R (R (R Z5745 u62 62) u103 103) u126 126),Z1105,Z1105⟩,⟨Z2000,(R Z6785 u80 80),Z2000,Z2000⟩,Z2859⟩,⟨⟨(R u4 Z341 4),(R (R Z4361 u62 62) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1335 u94 94),Z5962,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2228,Z6960,Z2228,Z2228⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z566 4),(R (R Z4723 u62 62) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1499,Z6242,Z1499,Z1499⟩,⟨(R u112 Z2482 112),(R Z7210 u108 108),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3375⟩,⟨⟨Z899,(R (R Z5415 u62 62) u126 126),Z899,Z899⟩,⟨Z1815,Z6526,Z1815,Z1815⟩,⟨Z2704,(R (R Z7474 u80 80) u108 108),Z2704,Z2704⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3828,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u23 Z1153 23),(R (R Z5781 u62 62) u126 126),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u112 Z2076 112),Z6867,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z2907 u128 128)⟩,⟨⟨(R u1 Z392 1),(R Z4524 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,Z6034,Z1373,Z1373⟩,⟨(R Z2267 u48 48),Z7002,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u121 Z3040 121)⟩,⟨⟨Z645,(R Z5139 u103 103),Z645,Z645⟩,⟨(R u96 Z1583 96),(R Z6314 u80 80),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2573,Z7270,Z2573,Z2573⟩,Z3471⟩,⟨⟨Z952,(R (R Z5504 u62 62) u126 126),Z952,Z952⟩,⟨(R u68 Z1854 68),(R Z6582 u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),Z7598,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),Z5669,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1938,Z6714,Z1938,Z1938⟩,⟨Z2753,(R Z7846 u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z218 65),Z3883,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1251 57),(R (R Z5816 u62 62) u126 126),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2147,Z6914,Z2147,Z2147⟩,(R u121 Z2934 121)⟩,⟨⟨(R u78 Z472 78),(R (R Z4616 u62 62) u126 126),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1421 96),Z6114,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R (R Z2372 u14 14) u48 48) u62 62),(R Z7140 u108 108),(R (R (R Z2372 u14 14) u48 48) u62 62),(R (R (R Z2372 u14 14) u48 48) u62 62)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z716 15),(R (R Z5325 u62 62) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1720,Z6378,Z1720,Z1720⟩,⟨Z2639,(R Z7412 u80 80),Z2639,Z2639⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3756,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),Z5706,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,Z6742,Z1971,Z1971⟩,(R u53 Z2809 53)⟩,⟨⟨Z281,Z4258,Z281,Z281⟩,⟨Z1302,Z5865,Z1302,Z1302⟩,⟨Z2187,(R (R Z6936 u80 80) u94 94),Z2187,Z2187⟩,(R u57 Z2955 57)⟩,⟨⟨Z543,Z4700,Z543,Z543⟩,⟨Z1447,Z6186,Z1447,Z1447⟩,⟨Z2415,(R Z7189 u80 80),Z2415,Z2415⟩,Z3325⟩,⟨⟨(R u65 Z849 65),Z5403,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R Z6453 u94 94),Z1761,Z1761⟩,⟨Z2678,(R (R Z7449 u80 80) u94 94),Z2678,Z2678⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3797,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1118,(R (R (R Z5750 u62 62) u103 103) u126 126),Z1118,Z1118⟩,⟨Z2030,(R Z6791 u80 80),Z2030,Z2030⟩,(R u64 Z2877 64)⟩,⟨⟨(R u4 Z351 4),Z4408,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1339 u94 94),Z5978,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2234,Z6973,Z2234,Z2234⟩,(R u57 Z3012 57)⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z4729 u62 62) u126 126),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1553,Z6258,Z1553,Z1553⟩,⟨(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128),(R Z7233 u108 108),(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128)⟩,Z3412⟩,⟨⟨Z911,(R (R Z5452 u62 62) u126 126),Z911,Z911⟩,⟨(R u4 Z1822 4),(R Z6541 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2709,(R Z7491 u94 94),Z2709,Z2709⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3833,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u23 Z1186 23),(R (R Z5786 u62 62) u126 126),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u57 Z2089 57),Z6885,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4547 u62 62) u103 103) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,Z6046,Z1379,Z1379⟩,⟨Z2316,Z7009,Z2316,Z2316⟩,(R u64 Z3065 64)⟩,⟨⟨(R u78 Z687 78),Z5160,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1637 96),(R (R Z6329 u80 80) u108 108),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2583,(R Z7294 u80 80),Z2583,Z2583⟩,Z3489⟩,⟨⟨Z967,Z5531,Z967,Z967⟩,⟨(R Z1865 u108 108),(R Z6610 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u53 Z2736 53),(R (R Z7647 u94 94) u108 108),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3727,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),(R (R Z5678 u62 62) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1946,Z6719,Z1946,Z1946⟩,(R u53 Z2759 53)⟩,⟨⟨(R Z249 u14 14),Z3888,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1268 121),(R (R Z5835 u62 62) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2157,Z6920,Z2157,Z2157⟩,(R u121 Z2938 121)⟩,⟨⟨Z482,(R (R Z4641 u62 62) u126 126),Z482,Z482⟩,⟨(R u96 Z1425 96),(R Z6129 u94 94),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z7175,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3211⟩,⟨⟨(R u15 Z720 15),Z5360,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1734,Z6406,Z1734,Z1734⟩,⟨Z2659,(R Z7419 u80 80),Z2659,Z2659⟩,Z3564⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3778,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R Z5722 u103 103),Z1087,Z1087⟩,⟨Z1975,Z6755,Z1975,Z1975⟩,(R u53 (R u23 Z2819 23) 53)⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4294,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1312,(R (R Z5869 u62 62) u126 126),Z1312,Z1312⟩,⟨Z2196,(R Z6940 u80 80),Z2196,Z2196⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z548 4),Z4706,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1471,Z6210,Z1471,Z1471⟩,⟨(R u15 Z2419 15),(R Z7193 u80 80),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3341⟩,⟨⟨Z882,Z5407,Z882,Z882⟩,⟨Z1765,Z6470,Z1765,Z1765⟩,⟨Z2691,(R Z7455 u80 80),Z2691,Z2691⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3803,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1126 u94 94),(R (R Z5766 u62 62) u126 126),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2053,Z6823,Z2053,Z2053⟩,Z2891⟩,⟨⟨(R u68 Z366 68),(R (R Z4416 u62 62) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1363,(R Z5990 u94 94),Z1363,Z1363⟩,⟨(R Z2238 u108 108),Z6989,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u15 Z613 15),(R (R Z5086 u62 62) u126 126),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u23 (R u15 Z1567 15) 23),Z6286,(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7252 u94 94) u108 108),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3420⟩,⟨⟨Z916,Z5470,Z916,Z916⟩,⟨(R u4 Z1831 4),(R (R Z6550 u94 94) u108 108),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2715,Z7510,Z2715,Z2715⟩,Z3644⟩⟩,⟨⟨⟨Z175,Z3840,Z175,Z175⟩,⟨Z1221,(R (R Z5794 u62 62) u126 126),Z1221,Z1221⟩,⟨(R u121 Z2112 121),(R Z6902 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z424 65),Z4556,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,Z6065,Z1388,Z1388⟩,⟨Z2321,(R Z7028 u108 108),Z2321,Z2321⟩,(R u64 Z3071 64)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R Z5170 u62 62) u126 126),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z6338 u80 80),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2601,(R Z7298 u80 80),Z2601,Z2601⟩,Z3501⟩,⟨⟨(R u4 Z973 4),(R (R Z5549 u62 62) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),Z6638,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),(R Z7746 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R (R Z5582 u62 62) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),(R Z6673 u108 108),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),Z7784,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3861,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1228 96),Z5808,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2123 121),(R Z6907 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2927 57)⟩,⟨⟨Z436,(R (R Z4582 u62 62) u126 126),Z436,Z436⟩,⟨Z1393,Z6078,Z1393,Z1393⟩,⟨Z2342,(R Z7053 u80 80),Z2342,Z2342⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u15 Z709 15),Z5186,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u65 Z1692 65),Z6354,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,(R Z7304 u80 80),Z2609,Z2609⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R (R Z5696 u62 62) u126 126),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1951,Z6724,Z1951,Z1951⟩,(R u117 Z2783 117)⟩,⟨⟨(R u78 Z262 78),(R (R Z3966 u62 62) u126 126),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1277 121),Z5856,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2179,Z6925,Z2179,Z2179⟩,(R u121 Z2944 121)⟩,⟨⟨(R u15 Z512 15),Z4680,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1431 96),(R Z6150 u108 108),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z7180,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u15 Z731 15),Z5376,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1743,Z6418,Z1743,Z1743⟩,⟨Z2665,(R Z7436 u80 80),Z2665,Z2665⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3786,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,(R Z5731 u103 103),Z1098,Z1098⟩,⟨Z1990,(R Z6781 u80 80),Z1990,Z1990⟩,(R u117 Z2834 117)⟩,⟨⟨(R u4 Z335 4),(R Z4328 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1329,Z5923,Z1329,Z1329⟩,⟨Z2212,Z6946,Z2212,Z2212⟩,Z2999⟩,⟨⟨(R u4 Z561 4),(R (R Z4716 u62 62) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1496 u94 94),Z6222,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u112 Z2433 112),(R Z7198 u80 80),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3357⟩,⟨⟨Z891,Z5412,Z891,Z891⟩,⟨Z1805,Z6502,Z1805,Z1805⟩,⟨Z2699,(R Z7468 u80 80),Z2699,Z2699⟩,Z3599⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u23 Z1146 23),Z5778,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R u112 Z2071 112),(R (R Z6843 u94 94) u108 108),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2901⟩,⟨⟨(R Z384 u80 80),(R (R Z4506 u62 62) u126 126),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1369,(R Z6010 u108 108),Z1369,Z1369⟩,⟨Z2246,(R Z6997 u94 94),Z2246,Z2246⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z633 78),(R (R Z5113 u62 62) u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u15 Z1572 15),(R (R Z6309 u80 80) u94 94),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7260 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3467⟩,⟨⟨(R u23 Z935 23),Z5498,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u4 Z1838 4),Z6570,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),Z7576,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R Z5662 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,(R Z6682 u108 108),Z1924,Z1924⟩,⟨(R u117 Z2750 117),Z7812,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3880,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),Z5813,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,Z6911,Z2131,Z2131⟩,(R u121 Z2931 121)⟩,⟨⟨Z464,Z4608,Z464,Z464⟩,⟨Z1418,Z6095,Z1418,Z1418⟩,⟨Z2347,(R Z7078 u80 80),Z2347,Z2347⟩,Z3105⟩,⟨⟨(R u15 Z713 15),Z5191,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1703 65),(R Z6364 u94 94),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R Z7353 u94 94),Z2623,Z2623⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3741,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),Z5702,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,(R Z6733 u80 80),Z1963,Z1963⟩,Z2806⟩,⟨⟨(R u78 Z269 78),(R (R Z4182 u62 62) u126 126),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1288,Z5861,Z1288,Z1288⟩,⟨(R Z2184 u108 108),(R Z6933 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z535,(R (R Z4687 u62 62) u126 126),Z535,Z535⟩,⟨(R u96 Z1438 96),(R Z6174 u80 80),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2412,Z7184,Z2412,Z2412⟩,(R u64 (R (R Z3285 u48 48) u62 62) 64)⟩,⟨⟨(R u65 Z840 65),(R (R Z5388 u62 62) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,(R Z6430 u108 108),Z1752,Z1752⟩,⟨Z2671,(R Z7442 u80 80),Z2671,Z2671⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3792,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,(R Z5746 u103 103),Z1108,Z1108⟩,⟨Z2001,(R Z6787 u80 80),Z2001,Z2001⟩,(R u64 Z2874 64)⟩,⟨⟨(R u4 Z345 4),(R (R Z4362 u62 62) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1336 u94 94),Z5966,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2230,Z6962,Z2230,Z2230⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z4724 u62 62) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,Z6246,Z1505,Z1505⟩,⟨(R u112 (R (R Z2502 u80 80) u108 108) 112),Z7216,(R u112 (R (R Z2502 u80 80) u108 108) 112),(R u112 (R (R Z2502 u80 80) u108 108) 112)⟩,Z3376⟩,⟨⟨Z901,Z5416,Z901,Z901⟩,⟨(R Z1816 u103 103),(R Z6533 u94 94),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2705,(R (R Z7479 u80 80) u108 108),Z2705,Z2705⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3829,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u23 Z1154 23),Z5782,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z2079 u103 103),(R Z6876 u108 108),(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z2908⟩,⟨⟨(R u1 Z395 1),(R Z4536 u103 103),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1374,Z6038,Z1374,Z1374⟩,⟨(R Z2268 u48 48),Z7003,(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R u121 Z3041 121)⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5146 u62 62) u103 103) u126 126),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1586 96),(R Z6318 u80 80),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2576,(R Z7284 u108 108),Z2576,Z2576⟩,Z3472⟩,⟨⟨Z958,(R (R Z5506 u62 62) u126 126),Z958,Z958⟩,⟨(R u68 Z1857 68),Z6594,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),Z7599,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),(R (R Z5670 u62 62) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1939,(R Z6716 u80 80),Z1939,Z1939⟩,⟨(R u53 Z2754 53),Z7849,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3884,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1253 57),(R (R Z5826 u62 62) u126 126),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2149,Z6915,Z2149,Z2149⟩,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z473 78),Z4620,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1422,Z6118,Z1422,Z1422⟩,⟨(R (R (R Z2374 u14 14) u48 48) u62 62),Z7141,(R (R (R Z2374 u14 14) u48 48) u62 62),(R (R (R Z2374 u14 14) u48 48) u62 62)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z717 15),Z5326,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1723,(R Z6382 u108 108),Z1723,Z1723⟩,⟨Z2645,(R (R Z7413 u80 80) u94 94),Z2645,Z2645⟩,Z3548⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1070 u87 87),(R (R Z5707 u62 62) u126 126),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1972,(R Z6749 u80 80),Z1972,Z1972⟩,(R u53 (R u23 Z2810 23) 53)⟩,⟨⟨(R u23 (R u15 Z289 15) 23),(R Z4270 u103 103),(R u23 (R u15 Z289 15) 23),(R u23 (R u15 Z289 15) 23)⟩,⟨Z1305,(R (R Z5866 u62 62) u126 126),Z1305,Z1305⟩,⟨(R Z2188 u108 108),(R Z6937 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z544 u79 79),(R (R Z4701 u62 62) u126 126),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1450,(R Z6193 u94 94),Z1450,Z1450⟩,⟨(R u15 Z2416 15),(R Z7190 u80 80),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3331⟩,⟨⟨Z859,Z5404,Z859,Z859⟩,⟨Z1762,(R Z6454 u94 94),Z1762,Z1762⟩,⟨Z2679,(R (R Z7451 u80 80) u94 94),Z2679,Z2679⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3799,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1123 u94 94),(R Z5751 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2033,Z6798,Z2033,Z2033⟩,Z2878⟩,⟨⟨(R u4 Z352 4),(R (R Z4413 u62 62) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1340 u94 94),Z5982,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2235,Z6976,Z2235,Z2235⟩,(R u57 Z3013 57)⟩,⟨⟨Z599,(R (R Z4730 u62 62) u126 126),Z599,Z599⟩,⟨(R u23 Z1564 23),Z6262,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128),Z7234,(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128)⟩,Z3413⟩,⟨⟨Z913,Z5453,Z913,Z913⟩,⟨(R u4 Z1825 4),(R Z6545 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2710,Z7493,Z2710,Z2710⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3835,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u23 Z1189 23),Z5787,(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨(R u57 Z2095 57),(R Z6886 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4548 u62 62) u103 103) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,Z6050,Z1381,Z1381⟩,⟨Z2318,Z7013,Z2318,Z2318⟩,Z3068⟩,⟨⟨(R u78 Z696 78),Z5162,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R (R Z6330 u80 80) u108 108),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2584,(R Z7295 u80 80),Z2584,Z2584⟩,Z3495⟩,⟨⟨(R Z968 u87 87),(R Z5538 u103 103),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1871,Z6622,Z1871,Z1871⟩,⟨(R u117 Z2737 117),(R Z7707 u108 108),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),Z5679,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1947,Z6720,Z1947,Z1947⟩,(R u53 Z2760 53)⟩,⟨⟨(R Z250 u14 14),Z3889,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1270 121),Z5836,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2159,Z6921,Z2159,Z2159⟩,(R u121 Z2939 121)⟩,⟨⟨(R u78 Z485 78),(R (R Z4642 u62 62) u126 126),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u96 Z1426 96),(R Z6130 u94 94),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2379,Z7176,Z2379,Z2379⟩,Z3237⟩,⟨⟨(R u15 Z722 15),(R (R Z5361 u62 62) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1735,(R Z6409 u94 94),Z1735,Z1735⟩,⟨Z2660,(R Z7421 u80 80),Z2660,Z2660⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z3780,Z88,Z88⟩,⟨Z1088,(R (R (R Z5723 u62 62) u103 103) u126 126),Z1088,Z1088⟩,⟨Z1976,Z6756,Z1976,Z1976⟩,(R u53 Z2820 53)⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R (R Z4305 u62 62) u126 126),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1313,Z5870,Z1313,Z1313⟩,⟨Z2198,(R (R Z6941 u80 80) u108 108),Z2198,Z2198⟩,(R u121 Z2980 121)⟩,⟨⟨(R u4 Z551 4),Z4708,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1472,(R Z6213 u108 108),Z1472,Z1472⟩,⟨(R u15 Z2420 15),(R Z7194 u80 80),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3351⟩,⟨⟨Z885,Z5408,Z885,Z885⟩,⟨Z1776,(R Z6474 u108 108),Z1776,Z1776⟩,⟨Z2693,(R Z7461 u80 80),Z2693,Z2693⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3805,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1127 u94 94),Z5774,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2055 u48 48),(R Z6824 u108 108),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z2892⟩,⟨⟨(R u68 Z367 68),Z4480,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1364,Z5994,Z1364,Z1364⟩,⟨(R Z2239 u108 108),Z6990,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u15 Z614 15),Z5087,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u23 Z1568 23),(R Z6294 u80 80),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7253 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3422⟩,⟨⟨Z917,(R (R Z5471 u62 62) u126 126),Z917,Z917⟩,⟨(R u4 Z1833 4),(R Z6553 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2716,(R (R Z7526 u94 94) u108 108),Z2716,Z2716⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3841,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1222 96),Z5795,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2115 121),Z6903,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z427 65),Z4568,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,Z6066,Z1389,Z1389⟩,⟨Z2322,Z7034,Z2322,Z2322⟩,Z3072⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z5171,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z6342 u80 80),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2602,(R Z7299 u80 80),Z2602,Z2602⟩,Z3505⟩,⟨⟨(R u4 Z976 4),(R (R Z5557 u62 62) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1887 53),Z6642,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2741 117),(R Z7771 u108 108),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30368 ok30368)
