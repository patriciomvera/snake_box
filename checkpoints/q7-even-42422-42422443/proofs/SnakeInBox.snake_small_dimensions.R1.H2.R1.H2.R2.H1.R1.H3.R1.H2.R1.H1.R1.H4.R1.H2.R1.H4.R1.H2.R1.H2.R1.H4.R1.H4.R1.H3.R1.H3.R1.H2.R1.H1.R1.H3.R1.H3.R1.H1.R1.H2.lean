import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s33830 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473719) (lf 90119) (lf 90119)) (node (lf 88859811120682653817520134) (lf 1135039056419192944) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 140754334122032) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 7010555466210603302938) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1646737) (lf 3490145) (lf 1646737) (lf 1646737)) (node (lf 130303739076749) (lf 12080218164) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300559) (lf 1153022669072302092) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194287) (lf 1153022670682914852) (lf 16175194287) (lf 16175194287))) (node (node (lf 7674638256168252850316) (lf 94566926254124) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148170915) (lf 9298122885732774887482) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623812) (lf 7674701296663068655630) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121131093) (lf 1153040264211398712) (lf 8121131093) (lf 8121131093))) (node (node (lf 14698373275) (lf 14362386518) (lf 14698373275) (lf 14698373275)) (node (lf 105015911276715) (lf 116554675683404) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311240331416) (lf 1153006177068728342) (lf 119311240331416) (lf 119311240331416)) (lf 9445881521099734106302))) (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 7046832169) (lf 119858310889516) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489772093574) (lf 140750105632828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893003) (lf 1153035864151556122) (lf 893003) (lf 893003))) (node (node (lf 10403045515) (lf 3506539) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122137102) (lf 1135006070466150452) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125265038) (lf 5682272792713718054926) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488242360368) (lf 1153022670817132582) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 46732801122323) (lf 927837189810274350) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973740197) (lf 13825212494) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 7010438369321756573716) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523800663) (lf 1153035866567475262) (lf 8523800663) (lf 8523800663))) (node (node (lf 1548449) (lf 1089656) (lf 1548449) (lf 1548449)) (node (lf 11658900734477227950124) (lf 954876378753957966) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 16913219796) (lf 999890386807996438) (lf 16913219796) (lf 16913219796)) (lf 3514795))) (node (node (node (lf 1613957) (lf 3490125) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 9298113870836938735660) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 6493893502061884063756) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 7969822190140798730272) (lf 1958059) (lf 1958059))) (node (node (lf 5301739535) (lf 3408249) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959783715651750) (lf 113257751363638) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595473) (lf 999883789201260558) (lf 132505178595473) (lf 132505178595473)) (node (lf 132506789224625) (lf 7010609521500759752752) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 83573018345606) (lf 1105974) (lf 83573018345606) (lf 83573018345606)) (node (lf 34638441930775) (lf 126458199326806) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068487) (lf 6494001592850987663380) (lf 135804653068487) (lf 135804653068487)) (node (lf 1024123) (lf 999917878491414608) (lf 1024123) (lf 1024123))) (node (node (lf 1288063580033433614) (lf 131950321729612) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 69823216705591) (lf 1135026961187078234) (lf 69823216705591) (lf 69823216705591)) (node (lf 811075) (lf 8560136009401529499670) (lf 811075) (lf 811075)) (lf 3178773))) (node (node (node (lf 598033) (lf 3211609) (lf 598033) (lf 598033)) (node (lf 24741897609229) (lf 138550143057966) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982089117834) (lf 6493974566855176880140) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941677) (lf 999907979665391648) (lf 1941677) (lf 1941677))) (node (node (lf 2214731789) (lf 3408255) (lf 2214731789) (lf 2214731789)) (node (lf 97318524526737) (lf 117660227125306) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430150867) (lf 999890386271125518) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 7969840217733447778360) (lf 811091) (lf 811091))) (node (node (lf 10805780631) (lf 927843786745823290) (lf 10805780631) (lf 10805780631)) (node (lf 101716906541208) (lf 131956831289446) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769429) (lf 8560226080294565445652) (lf 66526963769429) (lf 66526963769429)) (lf 17249050813)) (node (node (lf 10773096719422698307588) (lf 1035945571099918422) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4765294659) (lf 846759199962005526) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1153040261929697302) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227941)))) (node (node (node (node (lf 155659) (lf 3227961) (lf 155659) (lf 155659)) (node (lf 1035920284480454790) (lf 95669054717996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 936849884207251512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642281) (lf 999900282681229338) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7379454317793767374980) (lf 3424615) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 119858847760436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945487) (lf 999913475881435148) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718415) (lf 1153040262869221412) (lf 17114718415) (lf 17114718415))) (node (node (lf 5570207763) (lf 1080958476085460999) (lf 5570207763) (lf 5570207763)) (node (lf 837768498751226002) (lf 14227767372) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564368595) (lf 1153029266276384782) (lf 14564368595) (lf 14564368595)) (node (lf 7852433461) (lf 999903583497863228) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805797013) (lf 14630821978) (lf 10805797013) (lf 10805797013)) (node (lf 9224227824150620029082) (lf 1080981565829988428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558312547386998810) (lf 7010483406417541988374) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 141304359002353))) (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 11543707692) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 138003609010238) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 1153049058291286042) (lf 909387) (lf 909387))) (node (node (lf 13624369291) (lf 3408241) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155303) (lf 13825065014) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434573) (lf 7010438366023221690382) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074417) (lf 1153025969352065062) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 83418980840614172431630340) (lf 981880385338818606) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 138552290541646) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511405016791359471638) (lf 1153003977911222292) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986667575) (lf 140752388079678) (lf 7986667575) (lf 7986667575))) (node (node (lf 846764701211852940) (lf 16912523388) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 139100906021045) (lf 9298140911126400680014) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579599) (lf 7010555464011580047382) (lf 140202699579599) (lf 140202699579599)) (lf 3227913))) (node (node (node (lf 581639) (lf 3457359) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 11677384750) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 5903624713299868942348) (lf 14564335817) (lf 14564335817)) (node (lf 1126030764565676202) (lf 7010609512704666730528) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 113811198713999) (lf 3506553) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959233624260750) (lf 1135024762163740726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422773392) (lf 6789122473134578204686) (lf 131955422773392) (lf 131955422773392)) (node (lf 8892402629997261095088) (lf 999903582692556848) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1253401) (lf 116557292929078) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 139652339056726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 6936768486617095995412) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 1153049061915164752) (lf 2072827) (lf 2072827))) (node (node (lf 1297089471455625232) (lf 138547391594572) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4228309039) (lf 1135033558256894048) (lf 4228309039) (lf 4228309039)) (node (lf 16443580581) (lf 999903580947726358) (lf 16443580581) (lf 16443580581)) (lf 3293461))) (node (node (node (lf 79791760605869320014184452) (lf 3342681) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 1135002771931103278) (lf 33538124849165) (lf 33538124849165)) (node (lf 12248998395249496195084) (lf 999887087601975308) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523751535) (lf 999913477223612448) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436088337) (lf 3539327) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 131953878499386) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698602707) (lf 7674638246268285353998) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 7969849224932702535736) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 981886982408585274) (lf 12416393365) (lf 12416393365)) (node (lf 12416516248) (lf 16107110512) (lf 12416516248) (lf 12416516248)) (node (lf 66526963769369) (lf 1153040261795479572) (lf 66526963769369) (lf 66526963769369)) (lf 14093884496544902529086)) (node (node (lf 99517413499043) (lf 1035947770123173978) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 846761398985261082) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288199) (lf 6051252716781923729434) (lf 135805324288199) (lf 135805324288199)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 7822230229749414133804) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 140754334187576) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145191) (lf 7969849208440028119066) (lf 16175145191) (lf 16175145191))) (node (node (lf 2885787659) (lf 3211625) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 12080578612) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 1153049057351761932) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856716849) (lf 6936768496512700645414) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 1135001673023848492) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 15435874380) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443449557) (lf 1153035863346249742) (lf 16443449557) (lf 16443449557)) (node (lf 2007221) (lf 999913479102660668) (lf 2007221) (lf 2007221))) (node (node (lf 10403094669) (lf 1106016) (lf 10403094669) (lf 10403094669)) (node (lf 1548349) (lf 1035947767908483148) (lf 1548349) (lf 1548349)) (node (lf 14967070875) (lf 999887088273063958) (lf 14967070875) (lf 14967070875)) (lf 141304291885296))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 15637749925) (lf 981879282807177260) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 140751448006736) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 7010510433512864399392) (lf 614443) (lf 614443))) (node (node (lf 9887797105876965343236) (lf 3359091) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403519221903) (lf 786486) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418185) (lf 999881590177972238) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419347177) (lf 1153040263003439142) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12147957909) (lf 95666572296238) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 14227865684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653084887) (lf 6789122476433113088020) (lf 135804653084887) (lf 135804653084887)) (node (lf 66528440164409) (lf 999913479639531588) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 2214780943) (lf 17046741118) (lf 2214780943) (lf 2214780943)) (node (lf 12685058221) (lf 9298122900026426048596) (lf 12685058221) (lf 12685058221)) (node (lf 139652943790286) (lf 7010591492808599076886) (lf 139652943790286) (lf 139652943790286)) (lf 3195149))) (node (node (node (lf 1630343) (lf 3424597) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 113261375242286) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 1153002877862707212) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 1153024869437767712) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 126451891093558) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839167571) (lf 999887087736193038) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 999913478297354288) (lf 974965) (lf 974965))) (node (node (lf 5972893719) (lf 9060679734) (lf 5972893719) (lf 5972893719)) (node (lf 31339772813353) (lf 14630715482) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061472918) (lf 8560117993903508357140) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 140753059430504) (lf 2072701) (lf 2072701))) (node (node (lf 87650737709102135901454371) (lf 1080980467727859796) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 140200551866543) (lf 846753702403866636) (lf 140200551866543) (lf 140200551866543)) (node (lf 134156258181316) (lf 1153029266813255702) (lf 134156258181316) (lf 134156258181316)) (lf 3359007))) (node (node (node (lf 1384583) (lf 3473755) (lf 1384583) (lf 1384583)) (node (lf 103915460059301) (lf 9298122879135705120814) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 6789149493632830849036) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 8560262115688654241824) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 11543085063) (lf 11879456911) (lf 11879456911)) (node (lf 1080961229026328720) (lf 927843783054819386) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698569875) (lf 7674674275065304383502) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 999907981276004408) (lf 2056439) (lf 2056439))) (node (node (lf 14564139161) (lf 1105996) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 17046683768) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048137830297449857048) (lf 5903651740395191353366) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 141304358953183)) (node (node (lf 12148088997) (lf 126452897726560) (lf 12148088997) (lf 12148088997)) (node (lf 945866985711370435) (lf 972865487086747680) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 135805189808295) (lf 7969714100451206758426) (lf 135805189808295) (lf 135805189808295)) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 11543347244) (lf 3288670245) (lf 3288670245)) (node (lf 127008023109831) (lf 936852083230507068) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145161) (lf 1153029267081691162) (lf 16175145161) (lf 16175145161))) (node (node (lf 9597722763) (lf 3359083) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 8043735278220454035508) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297862) (lf 7674512145478718750734) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510992464) (lf 1153018272770555942) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013756563) (lf 11678031918) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 17046683724) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416773) (lf 140752387686414) (lf 16443416773) (lf 16443416773)) (node (lf 8121147495) (lf 1153040264479834172) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805747853) (lf 16107217008) (lf 10805747853) (lf 10805747853)) (node (lf 68723570810925) (lf 139646433230924) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956382669815962) (lf 999889287296352278) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195139))) (node (node (node (lf 565253) (lf 3342663) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 927836087681400876) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 140754334580840) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 7674638256163890004000) (lf 1941707) (lf 1941707))) (node (node (lf 11610988683) (lf 3506547) (lf 11610988683) (lf 11610988683)) (node (lf 105015105872015) (lf 16912449590) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192777) (lf 6789095451536813932558) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347121) (lf 7674674293757002055728) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3691175955) (lf 98964972961844) (lf 3691175955) (lf 3691175955)) (node (lf 9002857885867424645268) (lf 138552693194836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 8560009907512451268628) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466164312) (lf 140752388128836) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228079639) (lf 113254932774919) (lf 4228079639) (lf 4228079639)) (node (lf 1135011022429913260) (lf 9372081013107238862932) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 193520556703776) (lf 1153022669743390742) (lf 193520556703776) (lf 193520556703776)) (lf 3326221))) (node (node (node (lf 335879) (lf 3408215) (lf 335879) (lf 335879)) (node (lf 12550758539) (lf 11677728814) (lf 12550758539) (lf 12550758539)) (node (lf 14698537163) (lf 8559964867118130970636) (lf 14698537163) (lf 14698537163)) (node (lf 1974509) (lf 1153025968949411872) (lf 1974509) (lf 1974509))) (node (node (lf 1140973581) (lf 3506557) (lf 1140973581) (lf 1140973581)) (node (lf 91882494582086001678942224) (lf 1144052852273938486) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107619411) (lf 7674584203072756809742) (lf 6107619411) (lf 6107619411)) (node (lf 1007735) (lf 140752387964976) (lf 1007735) (lf 1007735))) (node (node (lf 3825475609) (lf 12482723847) (lf 3825475609) (lf 3825475609)) (node (lf 66524279136281) (lf 16107044960) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882133) (lf 8560145015501272629268) (lf 66526426882133) (lf 66526426882133)) (lf 1711436586065690684)) (node (node (lf 12013854883) (lf 1144030862645379156) (lf 12013854883) (lf 12013854883)) (node (lf 139650796044462) (lf 140754333843470) (lf 139650796044462) (lf 139650796044462)) (node (lf 134156257886372) (lf 999913476552523798) (lf 134156257886372) (lf 134156257886372)) (lf 3277089))) (node (node (node (lf 1384581) (lf 3375457) (lf 1384581) (lf 1384581)) (node (lf 130304007577765) (lf 1135002771931267118) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364581849158054887438) (lf 1153018271025725452) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449731119) (lf 1153049058693939232) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940557) (lf 94567060308012) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 9298086856935755857978) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369429) (lf 7010609502809062080526) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056371) (lf 8560226100085774745656) (lf 2056371) (lf 2056371))) (node (node (lf 12550627475) (lf 14228168788) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 113257751363660) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 977398781112287384) (lf 7674539171474529533974) (lf 977398781112287384) (lf 977398781112287384)) (lf 141304358756543)) (node (node (lf 56628540137507) (lf 138547525812320) (lf 56628540137507) (lf 56628540137507)) (node (lf 11953868501719538221060) (lf 846767996055027750) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108013067185733798) (lf 6789140494130157486106) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3424565))))) (node (node (node (node (node (lf 155655) (lf 3506487) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 1144046255204073479) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630151028807) (lf 846777891659677752) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 1153018271965249562) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1384601) (lf 3514795) (lf 1384601) (lf 1384601)) (node (lf 130304812884109) (lf 113261777895476) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609573945543) (lf 1153024868095590412) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114718439) (lf 1153024869706203172) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 94567060471852) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 9298140900131284402234) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623764) (lf 7969849201842958352398) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121131061) (lf 1044957171689521208) (lf 8121131061) (lf 8121131061))) (node (node (lf 120409073868947) (lf 14362001415) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276699) (lf 116556286296140) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 6125039690877872898070) (lf 1794139) (lf 1794139)) (lf 9445881521099733975230))) (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 11543511084) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 140754334220348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 999917874867535898) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 3539307) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510375) (lf 12482723894) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092016033906830) (lf 5903633721598635327502) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312604388730732592) (lf 8560136018197622521894) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46732801155093) (lf 954858787440328750) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740181) (lf 126457662455886) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 7969669061156398088212) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 999917877283455038) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220749) (lf 983047) (lf 1220749) (lf 1220749)) (node (lf 1423205656064065580) (lf 9298113889528636407886) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 122610245099727) (lf 1153012774138593302) (lf 122610245099727) (lf 122610245099727)) (lf 3383707))) (node (node (node (lf 122887) (lf 3359055) (lf 122887) (lf 122887)) (node (lf 3154468875) (lf 8855419034664868462636) (lf 3154468875) (lf 3154468875)) (node (lf 14027399365) (lf 7674485122781442850828) (lf 14027399365) (lf 14027399365)) (node (lf 2056395) (lf 999900283083882528) (lf 2056395) (lf 2056395))) (node (node (lf 5301985295) (lf 3424633) (lf 5301985295) (lf 5301985295)) (node (lf 8781442908838841073806) (lf 116556286296118) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131955422773448) (lf 8559982882616152113166) (lf 131955422773448) (lf 131955422773448)) (node (lf 141303419117745) (lf 999902483180912688) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 963853893275631750) (lf 8926101558) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772698647) (lf 131955757547606) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 6789149498030877360148) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040507) (lf 8560262142076933308496) (lf 1040507) (lf 1040507))) (node (node (lf 1318945) (lf 131948912148487) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 1035947769116541018) (lf 4228341807) (lf 4228341807)) (node (lf 811043) (lf 1153024868766679062) (lf 811043) (lf 811043)) (lf 3195157))) (node (node (node (lf 335897) (lf 3227993) (lf 335897) (lf 335897)) (node (lf 33538393350181) (lf 139649654702126) (lf 33538393350181) (lf 33538393350181)) (node (lf 42336231399437) (lf 6789122472035066576908) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484269) (lf 8560181050895361425440) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473613) (lf 3441023) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 119859250413626) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 1153012773601722382) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 999902483717783608) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 954865384510095418) (lf 12416393367) (lf 12416393367)) (node (lf 12416614568) (lf 15436021862) (lf 12416614568) (lf 12416614568)) (node (lf 53332287332377) (lf 1153035863748902932) (lf 53332287332377) (lf 53332287332377)) (lf 9445872513900345131196)) (node (node (lf 10773132748219717271556) (lf 117656804851798) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5570601027) (lf 972859989528608790) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563297027211302) (lf 1044957169407819798) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260709)))) (node (node (node (node (lf 286731) (lf 3277113) (lf 286731) (lf 286731)) (node (lf 1035923583082487942) (lf 9297942734051098345516) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821732469624815622) (lf 972878681226281016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960348811304) (lf 8560117997202043240474) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1138699) (lf 3457383) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 12080382004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967695) (lf 1153035863212032012) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718383) (lf 140752387866660) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812127763) (lf 94566926450732) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 14362001484) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 1153030365788028942) (lf 119311307530437) (lf 119311307530437)) (node (lf 2072821) (lf 1153025970828460092) (lf 2072821) (lf 2072821))) (node (node (lf 10805797005) (lf 14630469639) (lf 10805797005) (lf 10805797005)) (node (lf 9224227824150619963546) (lf 117655797940300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696388194831515674) (lf 7305631311597431685142) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 141304291885296))) (node (node (node (lf 1597587) (lf 3260741) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 138550008840236) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 140754334285892) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 8560027928508030550048) (lf 909355) (lf 909355))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 14227767350) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523155985) (lf 7305586271203111387150) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303419363537) (lf 999913477626265638) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10182981059645083369476) (lf 95666572099630) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101716973625493) (lf 139651802185806) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110882003) (lf 7674539170375017906196) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783975) (lf 1153049060707205182) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214813719) (lf 16912449543) (lf 2214813719) (lf 2214813719)) (node (lf 12685107373) (lf 1135020364117311566) (lf 12685107373) (lf 12685107373)) (node (lf 1144036915530088654) (lf 7969786155846221561878) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3260681))) (node (node (node (lf 1171591) (lf 3490127) (lf 1171591) (lf 1171591)) (node (lf 11611234467) (lf 95665565122606) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 6789068428839538032652) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 7969840204539308245024) (lf 1941613) (lf 1941613))) (node (node (lf 113811198697611) (lf 3187075) (lf 113811198697611) (lf 113811198697611)) (node (lf 1450033) (lf 119854821228598) (lf 1450033) (lf 1450033)) (node (lf 1080978823360086160) (lf 7010483402019495477262) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9445818464107209818288) (lf 1153025970023153712) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1677910037) (lf 119855827861558) (lf 1677910037) (lf 1677910037)) (node (lf 93696104703966975552176150) (lf 14630518874) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 1153018271562596372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089211) (lf 1044957173837004888) (lf 2089211) (lf 2089211))) (node (node (lf 10805772432) (lf 139647037456460) (lf 10805772432) (lf 10805772432)) (node (lf 69823216672815) (lf 1135039055815114848) (lf 69823216672815) (lf 69823216672815)) (node (lf 15637979301) (lf 8560145016600784257046) (lf 15637979301) (lf 15637979301)) (lf 3326229))) (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 927837187193028654) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386380) (lf 8560009903114404757516) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584211023) (lf 8560226086891635212320) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219409) (lf 8925921287) (lf 5436219409) (lf 5436219409)) (node (lf 797232803100295312) (lf 12483231802) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134467) (lf 999895883829346318) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 8560145035292481929272) (lf 2056437) (lf 2056437))) (node (node (lf 14563877013) (lf 1080966174076698682) (lf 14563877013) (lf 14563877013)) (node (lf 101716906541208) (lf 138554572243056) (lf 101716906541208) (lf 101716906541208)) (node (lf 103971162662587912732344344) (lf 1044957169273602068) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1720444884832141374)) (node (node (lf 11611185315) (lf 119855828107354) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 138003608715290) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 6789122479731647971354) (lf 135805324288167) (lf 135805324288167)) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 8043591158634331406380) (lf 3288670247) (lf 3288670247)) (node (lf 118211393151171) (lf 855787289937690684) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638257833) (lf 999903581216161818) (lf 15638257833) (lf 15638257833))) (node (node (lf 5033271307) (lf 3260777) (lf 5033271307) (lf 5033271307)) (node (lf 26941189349415) (lf 138550545711156) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439662223) (lf 5534689832924518449166) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129722695729) (lf 7231916401692590342182) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403111059) (lf 1144008871808172039) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 16107044940) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564368533) (lf 999917874062229518) (lf 14564368533) (lf 14564368533)) (node (lf 16443416757) (lf 8560226102284798001212) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269909) (lf 15436128358) (lf 1269909) (lf 1269909)) (node (lf 33539064504365) (lf 1080983764853276748) (lf 33539064504365) (lf 33539064504365)) (node (lf 14698504347) (lf 8560009908611962896406) (lf 14698504347) (lf 14698504347)) (lf 17249059056))) (node (node (node (lf 106501) (lf 3211591) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 94564443062316) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 140754334384208) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 8560036935707285307424) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105904807) (lf 15435874358) (lf 105015105904807) (lf 105015105904807)) (node (lf 62128917192781) (lf 8559964868217642598414) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856721) (lf 140752387883046) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295670933) (lf 12080685108) (lf 14295670933) (lf 14295670933)) (node (lf 9002857885867424759956) (lf 126458065109076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 7010483405318030360596) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528306077753) (lf 8560226106682844512324) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 4228128791) (lf 17046683655) (lf 4228128791) (lf 4228128791)) (node (lf 139100905971885) (lf 1135023662652194900) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332287299617) (lf 7969822184643240591382) (lf 53332287299617) (lf 53332287299617)) (lf 3244301))) (node (node (node (lf 57349) (lf 3473749) (lf 57349) (lf 57349)) (node (lf 12550791339) (lf 116559910174766) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 7010438364923710062604) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 7674701306558673305632) (lf 8389501005) (lf 8389501005))) (node (node (lf 927837190414786694) (lf 3416479) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 62125695672361) (lf 1135033558256894006) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107603027) (lf 8560009904213916385294) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 1153035865627951152) (lf 958563) (lf 958563))) (node (node (lf 2214797333) (lf 139647037456438) (lf 2214797333) (lf 2214797333)) (node (lf 31339772813337) (lf 138553095848026) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 1153022669609173012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1711436586065756268)) (node (node (lf 11208532131) (lf 116557159006292) (lf 11208532131) (lf 11208532131)) (node (lf 12819316910) (lf 972854491970469900) (lf 12819316910) (lf 12819316910)) (node (lf 134156258181284) (lf 999907978994302998) (lf 134156258181284) (lf 134156258181284)) (lf 3490079))) (node (node (node (lf 1646727) (lf 3490139) (lf 1646727) (lf 1646727)) (node (lf 95119232770189) (lf 981880384332185646) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 8560036924712169029644) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 1153040262600785952) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940559) (lf 11543830572) (lf 14026940559) (lf 14026940559)) (node (lf 1080961229026295952) (lf 102261024456762) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8043744303020015894674) (lf 999900281875922958) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 1153030368606601272) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 13825515598) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 139654889193596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441764553) (lf 6493947550754970746902) (lf 119311441764553) (lf 119311441764553)) (lf 141304358953151)) (node (node (lf 12148121765) (lf 131950321729632) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 138003608764448) (lf 1613893) (lf 1613893)) (node (lf 1108016365787996358) (lf 999887088541499418) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3244337)))) (node (node (node (node (lf 1138823) (lf 3244349) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 113261241024556) (lf 3825541157) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 972880880249536572) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080992019110232232) (lf 1153030366593335322) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10403029131) (lf 3391851) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994319) (lf 8855392017465150701620) (lf 34637904994319) (lf 34637904994319)) (node (lf 8191291231262545068174) (lf 999880490666328078) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510992432) (lf 7010591501604692099110) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161240211) (lf 11678048302) (lf 14161240211) (lf 14161240211)) (node (lf 93091568007182266614972436) (lf 116562057658446) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295802005) (lf 1153049057485979662) (lf 14295802005) (lf 14295802005)) (node (lf 8121147479) (lf 140752388063292) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319061) (lf 16107044871) (lf 1319061) (lf 1319061)) (node (lf 1423171021246464044) (lf 1135039055815114828) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1794261) (lf 6789149499130388987926) (lf 1794261) (lf 1794261)) (lf 3227907))) (node (node (node (lf 1155205) (lf 3375437) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 8855364991469339918380) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 5460875833932270125068) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 999895885037305888) (lf 1941675) (lf 1941675))) (node (node (lf 11611021453) (lf 3539315) (lf 11611021453) (lf 11611021453)) (node (lf 131403384938639) (lf 17046683702) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901283135817486237712) (lf 7010456380421731205134) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057660081) (lf 999900284157624368) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838921751) (lf 98964099989511) (lf 5838921751) (lf 5838921751)) (node (lf 34638441930803) (lf 139652204838996) (lf 34638441930803) (lf 34638441930803)) (node (lf 122609976631495) (lf 1153009475469443092) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872496543863466164280) (lf 999917877820325958) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228079631) (lf 119855827861580) (lf 4228079631) (lf 4228079631)) (node (lf 1564735) (lf 981902374564741206) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 7010609507207108591638) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162383))) (node (node (node (lf 598023) (lf 3424599) (lf 598023) (lf 598023)) (node (lf 6862972516324592599178) (lf 126455514972206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893197963) (lf 1153003977374351372) (lf 13893197963) (lf 13893197963)) (node (lf 16980517101) (lf 7305793446681575456800) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214731791) (lf 3539325) (lf 2214731791) (lf 2214731791)) (node (lf 11216124826914795126800) (lf 12482871354) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839151171) (lf 1153011674090078222) (lf 5839151171) (lf 5839151171)) (node (lf 974947) (lf 1153049059767681072) (lf 974947) (lf 974947))) (node (node (lf 5972959257) (lf 12483354682) (lf 5972959257) (lf 5972959257)) (node (lf 66524279119913) (lf 983136) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287348809) (lf 1153025968144105492) (lf 53332287348809) (lf 53332287348809)) (lf 14020088513050675347516)) (node (node (lf 801734203301724323) (lf 981902375437156438) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 17047216302) (lf 846758100450377748) (lf 17047216302) (lf 17047216302)) (node (lf 1892455) (lf 1153035863883120662) (lf 1892455) (lf 1892455)) (lf 3391779))) (node (node (node (lf 1646725) (lf 3408225) (lf 1646725) (lf 1646725)) (node (lf 130304812916909) (lf 9298194936729743179822) (lf 130304812916909) (lf 130304812916909)) (node (lf 12322920481182758551566) (lf 7674674273965792755724) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194343) (lf 6789194542823244169252) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879587985) (lf 954857687928700972) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 7896161328929044070458) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 999902480899211278) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 1153035866164822072) (lf 1728691) (lf 1728691))) (node (node (lf 14698111123) (lf 14227767303) (lf 14698111123) (lf 14698111123)) (node (lf 105016045559987) (lf 1135020364117164108) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311374647448) (lf 7969687076654419230742) (lf 119311374647448) (lf 119311374647448)) (lf 140204310257855)) (node (node (lf 56628540203047) (lf 1080990363466727526) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953868503918762827780) (lf 936839988602601510) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1108016365720617126) (lf 8560036932408750424090) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359031))))) (node (node (node (node (node (lf 286727) (lf 3522871) (lf 286727) (lf 286727)) (node (lf 783718705347707014) (lf 138547525812344) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 56630151012419) (lf 855785090914435128) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500754985) (lf 7010591495007622332442) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1646745) (lf 3359079) (lf 1646745) (lf 1646745)) (node (lf 6936768500368374268044) (lf 116560312827956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967751) (lf 1153025967607234572) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 1153025969217847332) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 1035922479140667399) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 1135009369001033786) (lf 12550824099) (lf 12550824099)) (node (lf 12544308434414017740820) (lf 999903580410855438) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566549) (lf 140752388030520) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073868939) (lf 14362402902) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911211163) (lf 1135023662652096588) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558312547387064394) (lf 6493974572352735019030) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 9445881521099197104318))) (node (node (node (lf 1335435) (lf 3178821) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 126455380754476) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 936853182742134846) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 1153040262198132762) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155307) (lf 102262634922038) (lf 105015240155307) (lf 105015240155307)) (node (lf 1712209) (lf 6493929531958414721038) (lf 1712209) (lf 1712209)) (node (lf 141303419363561) (lf 1153024869840420902) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182836929063844724740) (lf 954858787574546478) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 131955220676686) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419557713788998) (lf 999881590580625428) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798679) (lf 8560262132181328658494) (lf 7986798679) (lf 7986798679))) (node (node (lf 1548437) (lf 1106040) (lf 1548437) (lf 1548437)) (node (lf 103916399665325) (lf 9298122896727891165262) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612375) (lf 6789194535126662774806) (lf 140202699612375) (lf 140202699612375)) (lf 3178761))) (node (node (node (lf 188423) (lf 3408207) (lf 188423) (lf 188423)) (node (lf 3959775267) (lf 1080958476085887020) (lf 3959775267) (lf 3959775267)) (node (lf 14564270277) (lf 999877191997177868) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 8560118000500578123808) (lf 2056363) (lf 2056363))) (node (node (lf 81605370723237347941498886) (lf 3449251) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715651726) (lf 1135023662652096566) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912791167120) (lf 1153006176531857422) (lf 114912791167120) (lf 114912791167120)) (node (lf 9445818464107210014928) (lf 1153024870511509552) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 117657945956486) (lf 9060319286) (lf 117657945956486) (lf 117657945956486)) (node (lf 34638307581975) (lf 14362280022) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 8560036929110215540756) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007707) (lf 1153040265822011472) (lf 1007707) (lf 1007707))) (node (node (lf 6509830169) (lf 8926462028) (lf 6509830169) (lf 6509830169)) (node (lf 69823216705583) (lf 9298239996915272777818) (lf 69823216705583) (lf 69823216705583)) (node (lf 15906709701) (lf 7674701301061115166742) (lf 15906709701) (lf 15906709701)) (lf 3227925))) (node (node (node (lf 598041) (lf 3277145) (lf 598041) (lf 598041)) (node (lf 26941055082509) (lf 927837185985052718) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 7674566187574735667212) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1153030366995988512) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 3473791) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849705) (lf 12483035194) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916739) (lf 6789194530728616263694) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 8560136028093227171896) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 954865384644313146) (lf 14563877015) (lf 14563877015)) (node (lf 12416614552) (lf 138553901154406) (lf 12416614552) (lf 12416614552)) (node (lf 66526426865737) (lf 999917874464882708) (lf 66526426865737) (lf 66526426865737)) (lf 2089087)) (node (node (lf 10773132750418941878276) (lf 1135024762902249558) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 13356277955) (lf 138003608682518) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 140752387751958) (lf 131407277777095) (lf 131407277777095)) (lf 3309861)))) (node (node (node (node (lf 548875) (lf 3309881) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 98967589650476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 122058139525176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282196222757367775272) (lf 1153022670011826202) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1006739467) (lf 3539303) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 126455917625396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439695047) (lf 1153040261258608652) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040714415) (lf 1153049058962374692) (lf 16040714415) (lf 16040714415))) (node (node (lf 82814444134824463330082835) (lf 94566053412871) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638579221) (lf 14630469708) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916741) (lf 7969930266636251168782) (lf 14295916741) (lf 14295916741)) (node (lf 16980549813) (lf 1153029269363392572) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684894363) (lf 14630838362) (lf 12684894363) (lf 12684894363)) (node (lf 9224218816401005428890) (lf 1135024762163740748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967070931) (lf 7674566193072293806102) (lf 14967070931) (lf 14967070931)) (lf 141304291885296))) (node (node (node (lf 1597603) (lf 3293509) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 139649520484396) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 140754334302278) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 1153011675298037792) (lf 811083) (lf 811083))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 14362001462) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192783) (lf 7674521152677973508110) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363505) (lf 1153035864956862502) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10182981059645284720644) (lf 1080959577006932014) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 134702591025301) (lf 117661971955796) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 8559982885914686996500) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 1153030369411907652) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214813711) (lf 16912539772) (lf 2214813711) (lf 2214813711)) (node (lf 139100906021037) (lf 1144027563506270286) (lf 139100906021037) (lf 139100906021037)) (node (lf 122610177982670) (lf 999895884366217238) (lf 122610177982670) (lf 122610177982670)) (lf 3293449))) (node (node (node (lf 1237127) (lf 3244369) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 102266258800686) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 7231790286609372577804) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 999902482107170848) (lf 8389533805) (lf 8389533805))) (node (node (lf 783705509597364358) (lf 3219847) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688749) (lf 1135026961187029046) (lf 62125695688749) (lf 62125695688749)) (node (lf 131955422724240) (lf 7674566188674247294990) (lf 131955422724240) (lf 131955422724240)) (node (lf 9445818464106941382832) (lf 1153029268558086192) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2214797335) (lf 9060483126) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 126458467762266) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 7674674278363839266836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056411) (lf 140752388292696) (lf 2056411) (lf 2056411))) (node (node (lf 2617548835) (lf 1035941173053407310) (lf 2617548835) (lf 2617548835)) (node (lf 8523341879) (lf 1144052852273938552) (lf 8523341879) (lf 8523341879)) (node (lf 15906414757) (lf 1153025968278323222) (lf 15906414757) (lf 15906414757)) (lf 3162391))) (node (node (node (lf 1187975) (lf 3391835) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 8486430111093989425198) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124496039062568972) (lf 1153009474932572172) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584210991) (lf 1153035864554209312) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 1089543) (lf 9731956877) (lf 9731956877)) (node (lf 1080961229026328744) (lf 138550948364346) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134419) (lf 1153018271159943182) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 1153025970560024632) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 1144016568994218042) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 139654083887216) (lf 1531963) (lf 1531963)) (node (lf 103972048106303450790821912) (lf 140752387735572) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1720444884832075838)) (node (node (lf 12148056227) (lf 1135026961925505114) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 140754333941786) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 7010483408616565243930) (lf 128108608413863) (lf 128108608413863)) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 11543167020) (lf 3825541159) (lf 3825541159)) (node (lf 127007486173379) (lf 882808887701962812) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404873) (lf 8560145018799807512602) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812062219) (lf 3309929) (lf 1812062219) (lf 1812062219)) (node (lf 26941189349391) (lf 139650057355316) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532684431) (lf 6936642382528994508814) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722499121) (lf 999895885439959078) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013723795) (lf 95666571755566) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 983116) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771141) (lf 1153040261392826382) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 1153035866433257532) (lf 2023543) (lf 2023543))) (node (node (lf 1269901) (lf 15435874311) (lf 1269901) (lf 1269901)) (node (lf 68723570860085) (lf 1135026961187029068) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245001371) (lf 1153009475603660822) (lf 122610245001371) (lf 122610245001371)) (lf 17249042672))) (node (node (node (lf 172037) (lf 3260743) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 1080958476085723180) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 140751984681048) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 1153012774809681952) (lf 1958125) (lf 1958125))) (node (node (lf 9887797121270329483268) (lf 3424627) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 96218744414351) (lf 16107044918) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395921) (lf 1153003977508569102) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057856689) (lf 1153049059096592422) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7822230218758660702340) (lf 12080701492) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 131955623329876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 7969714097152671875092) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528305946681) (lf 1153035866970128452) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4228128783) (lf 17046757502) (lf 4228128783) (lf 4228128783)) (node (lf 16980091061) (lf 9298194957620464107604) (lf 16980091061) (lf 16980091061)) (node (lf 193520556769360) (lf 999900282412793878) (lf 193520556769360) (lf 193520556769360)) (lf 3260685))) (node (node (node (lf 139271) (lf 3490133) (lf 139271) (lf 139271)) (node (lf 11745452171) (lf 117659421818926) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 7674521151578461880332) (lf 6107553867) (lf 6107553867)) (node (lf 8389500973) (lf 7969849211738563002400) (lf 8389500973) (lf 8389500973))) (node (node (lf 927837190347636870) (lf 3441021) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 62125695672337) (lf 138546787582006) (lf 62125695672337) (lf 62125695672337)) (node (lf 5704933443) (lf 1153009475066789902) (lf 5704933443) (lf 5704933443)) (node (lf 958547) (lf 999917876343930928) (lf 958547) (lf 958547))) (node (node (lf 3825410069) (lf 12482723845) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136309) (lf 139652607492186) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 8560136008302017871892) (lf 1777753) (lf 1777753)) (lf 14020088513050675347516)) (node (node (lf 12013838499) (lf 116556286296071) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044462) (lf 846754801915494414) (lf 139650796044462) (lf 139650796044462)) (node (lf 129757942939812) (lf 1153030366324899862) (lf 129757942939812) (lf 129757942939812)) (lf 3211553))) (node (node (node (lf 1187973) (lf 3539291) (lf 1187973) (lf 1187973)) (node (lf 103915728511141) (lf 9298140893534214635566) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920481182758551622) (lf 7674638245168773726220) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735119) (lf 1044957170078908448) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 94566926090284) (lf 10805715085) (lf 10805715085)) (node (lf 1080961228892078224) (lf 1135009369000869946) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1744981) (lf 8560117990604973473806) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 7969930289725995352120) (lf 2023603) (lf 2023603))) (node (node (lf 6107127819) (lf 13825531982) (lf 6107127819) (lf 6107127819)) (node (lf 94905178124558541550600218) (lf 981897974504865868) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441764505) (lf 6789095455934860443670) (lf 119311441764505) (lf 119311441764505)) (lf 141304358887647)) (node (node (lf 6641602578041397330052) (lf 131948912312327) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 140754333990944) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365787996326) (lf 8560009910810986151962) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3260721)))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 116559775957036) (lf 7046766629) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 122058407960636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 7969930273233320935450) (lf 909421) (lf 909421))) (node (node (lf 11476770955) (lf 3441003) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 9298113875234985246772) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781587041621250719886) (lf 8559955861018387841038) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225344864161882050265136) (lf 7231952430489609371686) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7748434236364146507923) (lf 95666437718062) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 117661569302606) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9002984002601856041108) (lf 5903633724897170210836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 1153049060572987452) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684894349) (lf 16107233392) (lf 12684894349) (lf 12684894349)) (node (lf 1423205656064114740) (lf 138546787582028) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 2072795) (lf 7010510428015306260502) (lf 2072795) (lf 2072795)) (lf 3260675))) (node (node (node (lf 1220741) (lf 3440973) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 8855392013067104190508) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 5903597691702104670220) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 1153018272367902752) (lf 2056431) (lf 2056431))) (node (node (lf 774698310208405636) (lf 3252619) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131404458745999) (lf 8053686326) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901350691461298454544) (lf 7674539167076483022862) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419314385) (lf 8560118009296671146032) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 84023517546404981246148614) (lf 1089590) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796951) (lf 119861129461846) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609976631447) (lf 6493992585651732906004) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872496543863466033208) (lf 1153040265150922822) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228046863) (lf 9060483148) (lf 4228046863) (lf 4228046863)) (node (lf 34638576148527) (lf 9298140915524447191126) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401054597152) (lf 7674692293861860409366) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3244303))) (node (node (node (lf 335877) (lf 3473751) (lf 335877) (lf 335877)) (node (lf 1417261) (lf 131953073193006) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 999883789067042828) (lf 14698504387) (lf 14698504387)) (node (lf 16175177901) (lf 8560172043696106668064) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473615) (lf 3359103) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 113262180548666) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107586627) (lf 7010510423617259749390) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 7010609525898806263864) (lf 974931) (lf 974931))) (node (node (lf 5973155865) (lf 102263507484730) (lf 5973155865) (lf 5973155865)) (node (lf 11511025036863824265240) (lf 16912449632) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526963769431) (lf 1153029266679037972) (lf 66526963769431) (lf 66526963769431)) (lf 17249050869)) (node (node (lf 1351717) (lf 981902375571374166) (lf 1351717) (lf 1351717)) (node (lf 139650796044462) (lf 1130531059751780372) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731273252903) (lf 999917874599100438) (lf 57731273252903) (lf 57731273252903)) (lf 3178789))) (node (node (node (lf 1253521) (lf 3440993) (lf 1253521) (lf 1253521)) (node (lf 130304007577741) (lf 12080037940) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300615) (lf 999900281741705228) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734831) (lf 6936768495413189017636) (lf 17114734831) (lf 17114734831))) (node (node (lf 14027071633) (lf 963864887317676076) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 954865383637680186) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 8560136005003482988558) (lf 48933972254741) (lf 48933972254741)) (node (lf 1126035163149123762) (lf 999917876880801848) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 12550627467) (lf 14228185172) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559963) (lf 1144027563506122828) (lf 105016045559963) (lf 105016045559963)) (node (lf 977398781112287384) (lf 999883789738131478) (lf 977398781112287384) (lf 977398781112287384)) (lf 140203773386943)) (node (node (lf 88858040197222780681601030) (lf 126452897874022) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295802051) (lf 140754334040102) (lf 14295802051) (lf 14295802051)) (node (lf 1908841) (lf 1153012774407028762) (lf 1908841) (lf 1908841)) (lf 3408183))))) (node (node (node (node (node (lf 548871) (lf 3178809) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 139647037456504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 882806688678707256) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642313) (lf 7674674281662374150170) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1646761) (lf 3408231) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486564) (lf 117659824472116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858267791) (lf 1153029266142167052) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 1153035864822644772) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 1080958477495304236) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 13825065036) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486509076) (lf 1153025967741452302) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566517) (lf 1153049060304551992) (lf 8389566517) (lf 8389566517))) (node (node (lf 981886983751221386) (lf 14630469637) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029098) (lf 981902372551442508) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558312547387064346) (lf 6789122477532624715798) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 9408965512754617893054))) (node (node (node (lf 1597579) (lf 3195205) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 131952938975276) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 972881979761164350) (lf 4899528773) (lf 4899528773)) (node (lf 1007727) (lf 140752387784730) (lf 1007727) (lf 1007727))) (node (node (lf 11476885643) (lf 3375473) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510351) (lf 622646) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412365) (lf 6789077437138304417806) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074449) (lf 999903582021468198) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182981044251920580612) (lf 963865986829303854) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 99517816152213) (lf 13825409102) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788950) (lf 8559964871516177481748) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798647) (lf 1153040264614051902) (lf 7986798647) (lf 7986798647))) (node (node (lf 1548429) (lf 16912449541) (lf 1548429) (lf 1548429)) (node (lf 12685107381) (lf 8855419053356566134862) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612367) (lf 6936768487716607623190) (lf 140202699612367) (lf 140202699612367)) (lf 3211529))) (node (node (node (lf 319495) (lf 3440975) (lf 319495) (lf 319495)) (node (lf 3959775243) (lf 98967723868206) (lf 3959775243) (lf 3959775243)) (node (lf 15638012101) (lf 1152999579327774732) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 1153022670414479392) (lf 1663147) (lf 1663147))) (node (node (lf 96216999387275) (lf 3473785) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 117655797940278) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080978823360086160) (lf 6493974567954688507918) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9445818464107210014896) (lf 7969849220534656024624) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 117657878806662) (lf 116557158711350) (lf 117657878806662) (lf 117657878806662)) (node (lf 93696104730989123407855654) (lf 138552827412566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 6789194534027151147028) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007675) (lf 140752388227152) (lf 1007675) (lf 1007675))) (node (node (lf 6509830161) (lf 9060679756) (lf 6509830161) (lf 6509830161)) (node (lf 8523341883) (lf 1135026961187274842) (lf 8523341883) (lf 8523341883)) (node (lf 15906709669) (lf 7969849206241004863510) (lf 15906709669) (lf 15906709669)) (lf 3277077))) (node (node (node (lf 598057) (lf 3293529) (lf 598057) (lf 598057)) (node (lf 33538393350157) (lf 95663954690094) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531386436) (lf 7969714092754625363980) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211047) (lf 7969930276531855818784) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 3506559) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833321) (lf 126456320278586) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916691) (lf 7010555459613533536270) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 1153024871048380472) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780629) (lf 963872583764852794) (lf 10805780629) (lf 10805780629)) (node (lf 101716906541208) (lf 139653412798566) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769417) (lf 8560262109091584475156) (lf 66526963769417) (lf 66526963769417)) (lf 1720444884832141422)) (node (node (lf 99517145063587) (lf 119855827910746) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624713411) (lf 140754333909014) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 1153049058022850582) (lf 131407277777063) (lf 131407277777063)) (lf 3162407)))) (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 810742496027377708) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 1130531062167699512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605859799080) (lf 1153024869035114522) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 1812045835) (lf 3178857) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 131953475846196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113813078204559) (lf 140752387670028) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 6789194543922755797030) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 94567060668460) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 786508) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564368581) (lf 999913476015652878) (lf 14564368581) (lf 14564368581)) (node (lf 2007253) (lf 1153030368875036732) (lf 2007253) (lf 2007253))) (node (node (lf 1319067) (lf 1089632) (lf 1319067) (lf 1319067)) (node (lf 9224227823600260169882) (lf 119853210615884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967070923) (lf 7969714098252183502870) (lf 14967070923) (lf 14967070923)) (lf 17249059068))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 927836086473424940) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 140751447810128) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 6789149504627947126816) (lf 811051) (lf 811051))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131404458762415) (lf 14630469686) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750395977) (lf 7969669057857863204878) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507191877809) (lf 999917875672842278) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147925139) (lf 1080959577141149742) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 119860995244116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 1153006176934510612) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 7969930296323065118788) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228128795) (lf 17046683653) (lf 4228128795) (lf 4228128795)) (node (lf 16980091067) (lf 9298239990318203011150) (lf 16980091067) (lf 16980091067)) (node (lf 139652943790294) (lf 1153018271696814102) (lf 139652943790294) (lf 139652943790294)) (lf 3326217))) (node (node (node (lf 1368199) (lf 3375445) (lf 1368199) (lf 1368199)) (node (lf 11611234443) (lf 11677564974) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 8559955859918876213260) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 8560136014899087638560) (lf 7584194637) (lf 7584194637))) (node (node (lf 927820697673220230) (lf 3375485) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 62125695688745) (lf 138546787385398) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 7969714093854136991758) (lf 1728595) (lf 1728595)) (node (lf 9445818463007429755056) (lf 1153030368069730352) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3825410071) (lf 131950321729590) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 131956025983066) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 7969822183543728963604) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056379) (lf 1153049062452035672) (lf 2056379) (lf 2056379))) (node (node (lf 2886000675) (lf 1035944471588290644) (lf 2886000675) (lf 2886000675)) (node (lf 8523341871) (lf 138001326563388) (lf 8523341871) (lf 8523341871)) (node (lf 16443285669) (lf 999906879482658838) (lf 16443285669) (lf 16443285669)) (lf 3277079))) (node (node (node (lf 1253511) (lf 3440987) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 9298086850338686091310) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531337228) (lf 1153011673955860492) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735143) (lf 999917875270189088) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 11543814188) (lf 10805715087) (lf 10805715087)) (node (lf 8855234388183685070992) (lf 139650460008506) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698569923) (lf 7010591488410552565774) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 999906881764360248) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 1089612) (lf 14563942553) (lf 14563942553)) (node (lf 34638710399003) (lf 16912449656) (lf 34638710399003) (lf 34638710399003)) (node (lf 103972048137830297584074776) (lf 1153049057888632852) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 14093884496544902529086)) (node (node (lf 99517413531813) (lf 1144034161180262490) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161633475) (lf 846764697520144416) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 7674566195271317061658) (lf 131407143297191) (lf 131407143297191)) (lf 3457327)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 102266124582956) (lf 7046766631) (lf 7046766631)) (node (lf 127008023044291) (lf 891816086956720188) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404841) (lf 1153025968546758682) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5033385995) (lf 3342697) (lf 5033385995) (lf 5033385995)) (node (lf 34637904994343) (lf 954862082686812212) (lf 34637904994343) (lf 34637904994343)) (node (lf 131406606491791) (lf 7010429358823966933006) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129454063665) (lf 8560081975002093977638) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 837765197128482862) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 16912449612) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307415701) (lf 1044957168870948878) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 999917877149237308) (lf 8523817079) (lf 8523817079))) (node (node (lf 1548443) (lf 15436144742) (lf 1548443) (lf 1548443)) (node (lf 68723570860077) (lf 138546787385420) (lf 68723570860077) (lf 68723570860077)) (node (lf 120410684874907) (lf 6789140491931134230550) (lf 120410684874907) (lf 120410684874907)) (lf 3162371))) (node (node (node (lf 303109) (lf 3293511) (lf 303109) (lf 303109)) (node (lf 15637881001) (lf 94566053675052) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 17181925598) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 7010555469509138186272) (lf 2056429) (lf 2056429))) (node (node (lf 9731940491) (lf 3473779) (lf 9731940491) (lf 9731940491)) (node (lf 105015105904783) (lf 983094) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418129) (lf 5903651735997144842254) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419347153) (lf 6936804530807277813808) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1237015) (lf 954862085975212084) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 14228062292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 999887088138846228) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 8560262135479863541828) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1812127759) (lf 113254932774917) (lf 1812127759) (lf 1812127759)) (node (lf 16980091053) (lf 1135023662652391508) (lf 16980091053) (lf 16980091053)) (node (lf 193520556769312) (lf 8560117995003019984918) (lf 193520556769312) (lf 193520556769312)) (lf 3293453))) (node (node (node (lf 204807) (lf 3359063) (lf 204807) (lf 204807)) (node (lf 12550758563) (lf 119858445107246) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 999881590043754508) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 999903581618815008) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 139646433427510) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5704933395) (lf 6789140487533087719438) (lf 5704933395) (lf 5704933395)) (node (lf 958515) (lf 1153040263674527792) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 12483338298) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136297) (lf 15435874400) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287348821) (lf 1153024868632461332) (lf 53332287348821) (lf 53332287348821)) (lf 1711436586065756220)) (node (node (lf 11476983971) (lf 116557293224020) (lf 11476983971) (lf 11476983971)) (node (lf 17047216314) (lf 936826794463068174) (lf 17047216314) (lf 17047216314)) (node (lf 134155989450916) (lf 7969930271034297679894) (lf 134155989450916) (lf 134155989450916)) (lf 3244321))) (node (node (node (lf 1253509) (lf 3318163) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 1080959575597514798) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322785372643846045710) (lf 999895883695128588) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8523735087) (lf 140752387833888) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 94563100622855) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 927843784262795322) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 1153022669206519822) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056403) (lf 999913478834225208) (lf 2056403) (lf 2056403))) (node (node (lf 6107389979) (lf 14227767301) (lf 6107389979) (lf 6107389979)) (node (lf 94905178115550791936065562) (lf 1080977167783411788) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311374647496) (lf 7010456384819777716246) (lf 119311374647496) (lf 119311374647496)) (lf 141304358887615)) (node (node (lf 1368103) (lf 138547391594592) (lf 1368103) (lf 1368103)) (node (lf 11953832472922519257092) (lf 846766896543399972) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1071984270166769830) (lf 1153009475872096282) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3309873)))) (node (node (node (node (lf 1335431) (lf 3309885) (lf 1335431) (lf 1335431)) (node (lf 3825606697) (lf 117659287601196) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 1044938474623098940) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 999913476820959258) (lf 893027) (lf 893027))) (node (node (lf 13624254603) (lf 3457387) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 9298140896832749518900) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297806) (lf 1153002877996924942) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488510795824) (lf 8560118003799113007142) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 95666571935790) (lf 1220629) (lf 1220629)) (node (lf 103916265447603) (lf 119860592590926) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 6789077440436839301140) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 999913479236878398) (lf 8523800679) (lf 8523800679))) (node (node (lf 1319053) (lf 983045) (lf 1319053) (lf 1319053)) (node (lf 1423205656064114732) (lf 1144052852273938508) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2072789) (lf 7305658333195195957270) (lf 2072789) (lf 2072789)) (lf 3416479))) (node (node (node (lf 1351813) (lf 3457357) (lf 1351813) (lf 1351813)) (node (lf 3154468899) (lf 954857687056285740) (lf 3154468899) (lf 3154468899)) (node (lf 14564270279) (lf 6051171644292049518604) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 7010591498306157215776) (lf 1958091) (lf 1958091))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 138546787221558) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178595529) (lf 7969687072256372719630) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419314353) (lf 1153022671488221232) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 118207768879251) (lf 442375) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638441930791) (lf 14362083414) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 1153011674492731412) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643491687329514818043960) (lf 140752388145222) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1288063580436086798) (lf 126452897726540) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 4228341815) (lf 1135024762164019286) (lf 4228341815) (lf 4228341815)) (node (lf 843875) (lf 999902481436082198) (lf 843875) (lf 843875)) (lf 3522835))) (node (node (node (lf 335889) (lf 3490135) (lf 335889) (lf 335889)) (node (lf 26941055131661) (lf 11677925422) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504331) (lf 1153006176397639692) (lf 14698504331) (lf 14698504331)) (node (lf 2072813) (lf 1153029267484344352) (lf 2072813) (lf 2072813))) (node (node (lf 5435957263) (lf 3383707) (lf 5435957263) (lf 5435957263)) (node (lf 97318524526761) (lf 116560715481146) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107586579) (lf 7674593210272011567118) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 7674692312553558081592) (lf 974899) (lf 974899))) (node (node (lf 10268893333) (lf 102263641702458) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 17046683744) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287332425) (lf 999913476418306068) (lf 53332287332425) (lf 53332287332425)) (lf 17249050861)) (node (node (lf 88253503491431971867082756) (lf 117656804655190) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 140754333892628) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 8560262110191096102934) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195173))) (node (node (node (lf 1384593) (lf 3473761) (lf 1384593) (lf 1384593)) (node (lf 130304812884133) (lf 102266661453876) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609573945547) (lf 8560117989505461846028) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175194319) (lf 1153018272636338212) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027202705) (lf 981879285827190828) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 963872582892437562) (lf 12550840499) (lf 12550840499)) (node (lf 64327135043605) (lf 1153024868229808142) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389599349) (lf 8560262128882793775160) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698111115) (lf 14362001413) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 981901273039798348) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311374549144) (lf 8559982887014198624278) (lf 119311374549144) (lf 119311374549144)) (lf 9445881521099734106334)) (node (node (lf 88859811084653856798556166) (lf 1135033558995271782) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 954873085387358340) (lf 846773493613166640) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66528037642343) (lf 6789194537325686030362) (lf 66528037642343) (lf 66528037642343)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p33830 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dba136c26d0c91425633d86c6a12713642c34849915e2122407c591030d1d6e3ad880ea1231d1c12083bd06e1420e01d803f2105423e01d803f05c60924144508d8c821b2a450c8a10dcd41e683c8068a1170a9c156838ea107093484150898cf617d2843c51d210b15542da486b90d6237c43c85b4a1070eac1465081879a2a8a83fc66f0bbd1ea645e87a900d112f625e884d909a01a2833c06920ce077a3e6c8cb0f9922ce46988b30dcd41f683e8a17072a283283ec397073229fa3d5c7ab00d141ee43087c3919a1f0a83cc7b10f4d218e43188bd20ef1f5c0e4507582ca0502404c8090fe541ce20f84a28fff23143ff48b5918a22d43735071917a218a3ddc8cb0f7541b68368aec8f6323343d8506f82de03ec044506d87822ae25fecc3917fa1774616506b81fa0222834c0bb05152fb65f681ab17cd419e3ef87a6a0cb20443fe47ab8f56049c45287c6909b1ea445e884c8fc322f43f0506381e60222830c2e320bf1a04162505d9eba1c143108752a0b703f40e5808509953d9e1d58f66a0031d2c3459000a0b31d1417e81771ef2161c40cc819104621d282bc74b0e561a0c3c050558e8e0f044404f839f0621aa829c0fb039540a6814878090b7231442d50518cd612a4827c633113611d2425c883109541364118818a0972004445c8af11153f563a383c11fa941263a382fd077e0dc2823c87b0b6d41167c388cea08713642c250418e8e05dc2c4503f810e0bd281ec74f0ec61bbc1c3503b91a621ea7f7c74f07a21a2c324859508be11747f7838e9087237c42150398e3e19bc3b3503781e2033a7f7c3051fdd40d620385de9fdb21b47f6503384660daa818c44701113f067e08068a05f1f5c404c8bd1011226e44d88d31089203643b880ca05b1364293502b8e9e0f443c250298dea0e1a813c6690ecd227e44f8632a04b19f43bf50238d020b02810c13b1bc9407e396877e9fef1d3c37d8305060e3fdc2cc479f8f3e234280ec4a90d3d3f7e3a284530ca63f7a80dc2530c911e8e3a2886d0f463fb280cc74f04a60f4434583870dea1e1a3d1c86b0ece1e8c36888cf0ea5405e46f886a9fdb1d142c485870c523fb23b6c7430ed906163a78259030a0e3280ac87b0b71404e33a876c91bb19f43c248818e461daa436c74111ba23843d1879f119e21b480947a18f4222027e1c0691f860d7a809c5890b0e188436a8752a023044c0a3500f8cd21dba2bdc5570a4d15de2bb80850af5154627284e7005d0bc611a82ea85db0bc403f82ec8a971544379854a8ed319dc3a1872307961da2806c67f0c91402e22d8457005d40263a187531f96401e3a1871f0cde1da22f1c5bf0bc5401634284190e5e17ea801c7890f0140061e887809fff08ac11285d29ec33d843b348998f4622643194ffd8dde3d7c7cb822b0ba521ce3d088729ef7194c264c74309921d4c46787a310d623747bd44c988aa19d43a186d10daa1d9c26485849ff7234c4364ff988be3fde22e802e9feb1d9c264c4c910d93fce37e83ef81520fbc08d802e9fe30eb433182869fdf0c1c01748899112238a7f6c6dd0ecd3fae2568f209fd31c843b3483f915e20fa7f3c69b1fcb234446988a89fc73d6c4534fe188a61d0c7efc8e10f3e21b446e87a3119e1d4c36a85849fbb1d0c3b44fdb8e16197c2e94fd984a60b127ebc6611f5d3f2e7e588dc91132314444436586ca18ca7eac2fd06e13f4e31186310d3e0a5423d4fd184820bf41bc47678e861d9a7e7c17106d53f364358fcb91be233a3f7c8af0fdd3f26102868704113f1e08781349f8b013c10286871f2d3f0e4058fc1914a1eaa19cc3e508390cbe19786ef06713efe3e188cd0fa9017602f805d011e02ba7dec2ff070d3eee37a86fb0a913ee629585310df939ae7358e71086e399a735c439086a39aa7dbc03d02d202227dac5ed088215027d9c5ef0c91398e7d786490e9a061a72ec227044a0a1a72dce5b1cc6109c72e4e5b885a10cc72d4fb1891a0fac20d4faf8e9e09343244541809e15027d6c04f045202227d5c3d30d160f5a7d4c21f06b91506104802d083d14ee2a0853b0df93e9e028844101113e9673c8fa38d2e39b27d0cd3b0ef234da7cfce3b0ef238f27cec74b0e561bf27cdc369010a186a3efc8cd0fbd3e5e1128f969f3305b40e54f97809e074c1044f95809e089c1054831919620c23adc7a3119e1d6a7c9c741101e205c3d187a1119e21cc2c385890daa18843ad4f91849a0a340ca838c9f1f1d2432f870b0ec51dbe3a18723079a1dba7c6c44b01113e2e7c5875b119e1e8c40788b106e218bc3734f8b8c3e188c3738371114322d446288129083210431987a111413e2634684a29f0f237c4074f859eee16d27c1c8df10f113263cf88e08987130c04084c89f03129c228846a9eb33d642cc4f7f85fe0cda7bec5570b693dee3a1867508aa1d9c36e85849ef305dc1bc4f779eb621e27bac74d09d2168c22c85989ee71c1c32a83990ea93dc6470881191a620427b7c2fb06e13db625385b49ed7111c30d4f698e8621ac43687a30f3e233c47087530c3a1d9a7b3c24d07153d960bb82410b0e1b941bc4f638ac21cf27b0c63311c20d96469889a86c70d9404183629ebf0c141044f5d8e8a134c2c24f5b91be23727acc4ef09e200ba7abc3eb08453d56228840708e93d4e03e808305e9) (ReplayFast.packedGroup 6 0x45128a5c87b10f21e7c7ad91498ea618743b351479eb616148a2c6290ecd44fe2fe84010be53ffe43985868bf317cc2fc86350d0e3ffc89f8204a2873f2c3aa514183aa07d242ac85511b144fe0e985d2a2770bec1ca913aa27b0f9420d50c7a1ba129c86388d8a2771d5482283728fb7217c3ed51398356373289bc255018e0b1289ac1410a9d44ce7368e6508e63352898ccf71a361cdc68a512f84560812896c70521b944ae1fa882100d144a67aa849ca24f220c45f51259ce639942918d94a2471e7c42c512187221d52874c65f21d1447e05080cca23b043c0a0511b8f3e230288cc113222f058c0a0511582e21602889c24d0719444611b861aa08f2334823510f90a221ba886c3a70719442e37f8561119a230439e510990b621ba883c7f70f4d441612983869e4b43d42c44e719ce2377c0d98f24a2070bec1b951018142035287fce791ce61cdc72350fd8f4e1fdc16e50fb83e60cc287cc8e121ef3fec7ae4fef9fde3d4287acfcd0ea943ce32a8754a1e3088c10a88b6919b3fec3cf88cca1df0ebc1e950ed827a1f343ce50eb8e1e1742874c70b0ba1439e0509036a1cb028406750e38d16407a870c68b0f09437e7c185b6a1bb194c3a950dba0823f343ab48b9894e22e286cc6ff21af194c86290d59f9a1d4a869c0f301a543464248870a19f1a2480f50cd8ac216d2865c1ad0b714326297857ea18f1e842da50c589b2430e2298584a183235c424909aa17b33540d98cb4a15311542c25093905e21ba845c113028141fe38085610e7141ce2298588a0bb152c2a484ed028141662ae8738a0a309041bc5043846a186a81ac6890efd40a607880d2a00708ec44e449b8c7e126a7feceb10bba3cf27f7cf050e6e3d327f0c3e5083d3f4e3cb879c9fa3156439c4f5d88a63d7225ec04909793e461298fee9f1711448284f798cf23f4a7b7c74f1f213d961e18f649eb31d047c54f55809642f246fc01b20e5234e1df9058919b1d0482e48cb8e9a3d62462c7252069230e3a59028917b19347f048bb8e8e3de245cc6711ea922de2df90a891631d3c84548af8e8e3dba456c5bf20fd22963a1909291471d14821489f809e3ff2449c74b200522161de8fd091031d0c44043758e8e0dd2092c0350249177e2df85de83c300dc0f041e3806e078a0efc03703bd0fde01c83f687eb00e41fa43f980720fe2059c033016502be01980ae816300cc05840b5806602d209ec045027904a601a8128818b010c06241ff808e07fa100c047040107f602381fc825b00d409643fb80720fea0f2c03703c904ae01a812a824f00d4093440b8092102a204c0490811103e024840e881b0124206476b8e861daa2f0c5bf0bc1074646981d08f5f237c3d7488391be221242bc8df10ad1fee46f87fa8fa3237c3e84011914a0042415c8a510551f8e45287e28f6b22943da4835914a224a3fac8a50fe920a645288348f3722f43cd4823917a20a23e2c8bd0f890436411810c900b208c402485f9106217a42ac88310a91f4e44187d2913b22bc44f4897915e22b2428c8c511851fe646287f8905f23144284821904220ba44ac821112d21a641088689073208441c487790ee225240fc877103d1fde43b87f68fd721dc3f547e590ee1f923ccc8cd0f31209e46688268f2f232c3cb47e791961f9a373c8bb0dcd1f6e45c86e68f7f22dc37347af91621b9a319c8a30c651eb644e863283a31f6c0e8410d8f7e0432034c7af00d11e9e3d680688f4b1e9c034479d8f4a01a2008c79d00211e6e3cd80108f331e6400850138e86404a1b8c74706e10de63a3837886e71d1c1b943778e8e0dda3a9c7410ea51d663a087588b131d142c445858e8a16122c3c7450b0d162e3a2858aa147014485150a580a24292850c04b214141d60269074a06f012c81b4f678e9e3d9a830c24920c123763a588dca04b1d2c812502b8d1640aa80fc74b203d3f161128fc49f93013c7e44fc7807a3f1a19cc05106713fc61268ff0a023013480850bf8cea3fa27dec74f1f793ec60288fb09f6b08ac7da4205809e0812103c04f040d08260278208841b013c106441f80a2107a211c05108451076028841c8837014420d442180a210827abc0511ead1e0e3a587828f031d2c3c047858e961e123bfc74b0efd1e1e3a587868417013c1054f5f809e3d7a1c7c74f071d16663a6859881a3012c06840d5809603520a1c04d0285051e0268146828b01340a240d38096034a066c04b0199033e02580ce817b00ec05e4135807a04d20a0c04d028107d601f81f487ff01041ff43878e9e0e1a1c4c74f07110e2e3a7838a871b1d3c1c64f738e823dca3b1c7490ec5429e02590a6a13b1d0484e508f8cba423a44dc89b0c6531be133826318dd1e5e3cb8010897b10a425e50bd819a028c85dc0a50c9142e639b8f449bfb37f471a81ad19c53ab675a86971d5942de68d81ad1c5142d62ae8de0a1672dac53082cd145542c612c82570dfa42be27584ed005d42b67288f150b663c62855c47f098942a633785e0a14f03cc24090a0a14b11f4851c3eb0839428605280cea13f012c02782c2a13b1d143a38b02a1371144253847aa0e7009c22d90728eb71d043ad503b8b7e19cc393909a91a340ec468509b83f617823aac7410ea942667418d5706263b9a84bc4551eb93a6e0fd8e9a8eaf1d043ab4f6f8482)) (q (ReplayFast.packedGroup 6 0x222c3df52c38fce07fa94ac0ed25294b0608c86fca57f041409352bd844a081295dc125001202ba95cc53702854ade28f8578a56b1ecc05752b3820e049a958c4830a86106a957c7e70fb94ab63f287c8a5570d0c0e68200a55301f426252a7860600ba952c08d01894a8e030806704ce0b5a950c09901da033a94fc6db0dc64a767ee8f7106e13f9e7f38752a537402c665529981f63e62818c04120614a5e3a7874920fb41f45498a2b07262bb294ac09901794a4e274854ca523214439d528f94520e5c575528d8e361574292528b8f5e22fa944c6df06e14a1e06e80db1c714a1607480df198d4a0e15c83daa50305a419b527f8c3a1d4a93ec16306d149ee88d8756915b1c7c8038889115949e603e8368a4ef02640665275810a0da27f0c43b1fc149b642888e2a4c307340ef5229855a03c41754a9b8e4647b242ed2610b3616742c8885d24da480c5b58a9b24ea233c7ad9228a4eb437458952738eda49c67bb85b8a4df194c589526d90ba2db2935c561218d499e1c691650711490e1269267248549a6126838aa4cf1bbc1c6526589a2140a92bc161028947ce07780d299971a143244b77836e332a42ec85d16ee421e2ce8b4e90bb49842d285a70b22166c42e877916d648047b3908711b21e845ac8b43164a2cd45899121894e3df242ed2610b36169c92b8b6b166a2c4c42e88590e0a194c424879f224247ca8fdc3d123f5498e12991f4a4c32ddc5a7525f87a2094c80086f5071d497637f8756a10f2a6c843525796ee2ad492e8b4f0b36495a92ec5a5169d47ce8ca91f2a4b713448ee52598e0a43ca92bcb59166a46a45a1525587120e2c37a86410f01494e2ab85b6a4a31ed43e3524f80fa0bca926c253071d492e229846ca48b3f0492252498e2e1daa923c173071946561e89194a48b21942b652438cc60eb43b152418ca61d6291fc113028548f636e86290b0948ee17c8348a3f3094c8fc9104a47309341d58386a46f239c46c876d0ed618743688752a46b04ec1a45233878e2ba25bbd233246a21cc4738b7724522db291ad2191eba2c4a919cb6b16ee2db45898fdf245148c638b91eca45f1c4c37e522d8e462ad2915c87510e64134473921ea453489455a52278d0a1cbc20c85f2a44b0f34440522385f222d2910c3cf0ed5487e1e3876d0ed618ac36f8378a38f0f3c8e3521d872a22ba8e3c6770ed9421e8ea875297131c143ab4b7797122ba40bb8b77238e421a8fbc70d0ec5421e5c48ae902ee2ddc55a8b6b17122ba41df82fd02ee466c1ca8a8f10e221d480b883f209a21e445d86230c62421c2d491f6a10f2c942c185ad16b24874270871302662c4c253846707e6421a90ec5830b412e265c4921d243e2c942d48b43218a2c4a90fd097243148765c491c7956a405c43c8b5916d2487459285a91686471c5894b898eca2e245b5521da432433490dc4a7162548662cf8b34a42f1c6445a52158786090445d521384920a2a908c2490589483e1248648a41b038405a520b82ee0dda8eac65323a948262698586a40f1a2c1e88786a40b07cc19b4b8997122db2901c3a722cf0bfc8b39200a3eb0e9c7de4b898f2a47d25bbcb890b1216a45bb5201874e47328ffc2ff21623ef28c5c133231547d655a8b5923ea16a43968b252002115458991f3108a3fec3cf858523fb1b5486e51fb84a640048ca86f523f3065c1c751f796b247d65a18b13238e2da28f9cb59164a2c4c8d58a5ca3e3114c82051efa016192287dc71121f547b63a98fcb0ed547ae858838ca32f1e0c3c286f5232d455e3429156a3d31c442e851e78c5a16128f2c38f032e0e1a8f1c6550ea52a6e3838705153547860f9832ea3bf194c3aa51dd8276476e2ac8526a3b3187c3aa4fed9ed23fb28ebc1f30ba5475632a8a34a3a7222481d51d18e5e17d2825c72703f640ec8258346a39f16fc39388b4a39b0bfc1c451cb90da1daa801c6792005472638981330a39471e38e813b09b215748e0d1c12189471612c838aa38706ac1a44b898b12161c22984d917114706884852696ef11542298b76a37f0efc17e91bd82ee0de43189040a37708f41cb9048a373214439e51b7835606bc6e351b5828e404408a8388a3671ea43de51b1810e020c2c051af87ca14728d6c1fb1d51442e38e910aa357030c33c909aa35304ec394857b89a215ea8d3c6ff21b9469609d902ca347191c14551a182761ca4816519f88aa030c33c847aa33b0bf41b9519b9f260dca8ccc1650289465e3208386a32b1a2c12988c2a3270e143244ff38eee1dcc7f98faea32305bc2c0918f8102072a8c6c6250ecd462e3898332a31305b41b4518790e6236486e51858f4223228c1c07d0999460617f8332a2270eac889517f9bba06c4689427f84fe19228bec161028145ae33a9013094e45ac84d517b8f861e928bcc1f322ef19842ec517580fa16028b9c70521ba3f347ae5171847a0bec1bb516f8d1a19228b6c24d070d45ae0da85b8a2d30bfc37e5167871a459612983da909b20bc42888b50a060c3439e44bb886e088c42684baa2c721cc473876aa2c323843cf8752a2bf028c06a515d849a3ef28adc25722b309642a8514589a645128abc419093145562cd857687d30fa41ff51538e561a0c3bf51519ed2161431086290ea6453e7e58766a29b1c2445a51458e0a23347b4858511c2) (ReplayFast.packedGroup 6 0x4f8e00a801d01114f86009801b01114b9e973812ca7bf01f4040857f09c216029eec117276d0cb602483e122550c8e09a8323065a1bf29edc15325654f6604e809f0c914f5e29993d2a6c708949b147ab806a1eaa9eac03502ae10d43d540b3811a119405953d382ca48fa9e8c4e10aa54f3e240848b0c914f3622484cca797209c41953c98d121e1a9e3c5a9240d433e2d490cea78b16840cb8f8ea787123c24a8648a7830a9c1588648a77f041c1898124a77b01f404284c4a777020c04285ed0c354ee622085ed21454ede0b2853302854ed63d3880d06b941ee093907b0ad54ece24890a0a763044c83a53af8926106a8c7c16f231e4b329d6c211039a078a9d5c49321c94ea635984c6a74f10ec249913c9f1b03fc7c653a58556081c01280d0a74700e42188fc0a743110c28d83fea73f420457783bf157542061e39080a73b119407280b4a7370c440aa8124a7331124969539788921602930c31524c14e563e38126a72703b493b5391807e00ec146538f9f821cdc405835ea71b03849c5c08f015d4e260b585130b014a061b1928106d1419e0e69066a70f1f1440d5385a70a1e9295dc7a90f4a1ecc3e192baa70b1f0c0965383913a20541bb538180fe01f41b5537f810a021c1b5537d8ef21e4a9bdc6310b154de624492a0a6ef13642c3537588864dc607c84cca6df441c16b536d81f21312954c2e30d8d475e3c4902493ab05fc0bd802e8fdb19a438b8fdc8be31c448eb4541808a32d45ec804719c6012468585410be2275408b87ed257234523f6d36d008e338c3f68cf717b2012468585410be2275408b85ed1a36176c02d80590e6e183441a886526ea4aa40a1511d83b20c2249dc6610ba115060238ce30092342c5ec893b041200a40ec89d50a7e15040a149d58e1e275249dc04719c63e5c66d80491a16021c041893b1a2a14dc20f802b028524ee0238ce3045233dc1158d1b01064db439b893b0626447464f536da6de011c67180491a16268c9b6816302ca150467b8d150bda1cdc68d536da6da2754389804719c601246858bd926e14aa64ea84f500ae016c0b0816519aa34549548570a6eb275427a80491a16015c02d851f0a6e15b468a536da6da0124685843f087602144ea87130a3a4dce27084e702854db609989d58092342c9b689d4a6cf20ac43249d5a6e634540248d0b008e338c7da8d1b028e4d9c0878c9f0e224d9c0238ce30fda33dc39b89d5127613f41898d090b9e336a9b9c0491a16059421f857ca6e3050c01581170be2107a2a3c117028114fe29f85470df94d9e9b3936f8092342c9b6c5431a314dae3ea87c302494d9e0238ce30092342c9b385f117b24da608b8146a6cf011c67180491a163f847cb8fb50bad150604280830a814d96087815f02854aa60248d0b0b66344468c843d09064ac42a1802b2552050a7e3c15f1f8d4d8e0e981f4a51b13649465361860a095c1c3535f8bf644bc2f9535d8bb208c42e84a65896612b4532535b81de447a9acc6bb0d5e19227fbc6fb1fed4d5e323825704b2232a8dcd1b911c54d563918fdca5f74bec45f53178f124c5a9a9c72f245d411e2b09046a6a3196c1d491f6a45f1384917534f917e1cf29a6c72109b245429a5d1430ecd1b3e26c93448d9b1b3c31a86cc918b16fc462534986aa3c029a3c16102854d163a98fcd21514d0e7c190cca6831d4c88d8738a19712b422a866b0c9a1d4c46b88cf11b2212480b87a108f6432c2c4533f8832489c99885530bf641d4115933d8052081299dc5a50f0d4c6e98d8698a67310f4210533782c60512441c883119d4cd646b88970d313fde2cc845f1fed4cce2748548a66310643978548a65f1e7c3aa50778f5241da996c66105154cae2288474a653238c4288738a54f092c12792a6a64f41344748fdca64b1e243b147f1845a0baa16cc0af0fe20b62991c0e305ae02bc3f8c7b10fe14c867ee862b06e14c7e3fc8851116a0c6427c873ca63b1cec98dc85111554c66308867b0d894c5e33e901e8f7f22743df5315a4da3f72989c2f90f5d4c461f98466a61f21cc46c8758a61b21f42da530b8cd2193c984c4b30d314c1e11e8370a2b31bec976915907194c160f98661050d4a4694888e2a60705bc980c0fd03954bfe33488bd0ecd4bf6181812f06654bee7ad8766a5f31c1c1ca87549fc73f8c3b351d78cc2475a8ffc74f23fd4bde3828752911b2234402834ca5eb130c26680f309454bce18981dea5e3050c08bc117022a1bf2977c25104061a1c16052b982ca4ae2976c30504ae0e32975c12525d30d74973c80d0f914b9621383e1024e4b3c1fa41eb83d619842e952e381c200cc0a9812d0f8e1ed47e0800101611fb60b1822906cd10362ee81ff081a20e43f652e1806603943ce52df81c200cc02281050f551a9e35986a70c91018e033806300be218c2b544a18e22176224dc49b09414b7602480451ba54b6e3418786a58716cc7a647dda5861f7296cc3f50f7320843dc52d78c364b56041857ea4eb021c93a52d381fe13327fec07d0afd3d3e7fe8f4ea49f020c927400f801e07f2968c127259f20843e552cd82de15fa7f3c6971ea10a863268fe6853f10b43d44243810e0bca11fc4370d2e0a7c150823f0486037c7e952cb8c72191c14352c982be4472963c21b006e01140a78fc08a17142c28a86fca58b))) (q (q (ReplayFast.packedGroup 6 0xe4019846eaa6f041c0924505806a00e428255358bfe1c6439d55338f664e32a98c25504a200baa97c11f0a0554b62df8671113954ae33888989fa31c047e843758b1618c41ba54dd8e025372a8fc7012a3d54963359524aa531a3422c8648aa4f1a3424c4fd18e363f42a92c4a90d31548e7a994e4aa4303847e9551f8b7e1c64a5f54a586025292a8ec6830e5617d2a8dc5590a05544e3a3886f10ea22d4826862f06f14c7e380931ea94b092ca5254e78cc245e4a739512aa33094410181daaa2f1a0c2fa551583ee17d2a09c4a12826174a8edc71b23b5544e8bc94130be154460158186aa1f046c0c352058e224812911c71d244554369fe85d4aa171cbc8445509818633caa83c08300fa0baaa82c0f70179540e0c8828caa03195c44e54ff84660baaa7ec3e708c153ee6df81b119f553e67219487a90e36d2a7bc3a522b953d60d58db0a9e7134c22a858aa03b19ac80e54c383f6530a93cc07f24f153c61e894ef84a60e2aa76d3571fee0e32a75c6f30b3149361e8924ca9d3134c229858aa9cf0f9c32454e584660da2a71c1ed005d4c4698885d0a9c352d4a6283fea9bf0f9c1ff54dd8e36156439e54db8bfa07742e954d980a2105c0174407880e3cea894c6410c8e44a2a6bc4d30b1553569fe85d108824d72a69c0ff05e9534616090370591533e9b185eb0ba553367dd94cba0ea154aa64c027019d531e30d85d2a6bb4d7430d85d0a98b52d4043844703ea174aa61c7190cce17fc2f091270e75530660588c1297f1d1426988b2a97b174c7b585d8a9770da419a54b981e20bd2a5bd3571fee0e3aa5ac5d926ba07d2a59c899114d52c632e86caa95f17f434d54ad84a63ef2a55d337028a057c1994ac38e2e1c8c5614ff98df60c0c7fc8598a95313a48b454a7a5020cc21f6c02d07da522aa52c1e903b5528e17f9112a9431d548229048a93f1974a4ec24d050d4a4694887eca7071d1c9c1549b8492197432454998882106aa4bc7551f964892a4acf731f96471a792c4531e494c7698e869aa07b198c126903ca287450c7ee521da5f2411490e530785f60e4c983549386aa1c7439d51eb8e9e47aa8c9c74f232552263219488a2c319348b054858c9a5212196c42706590c8e0b48322a5d7055497551dd8e524772858c74f21613e2e3278f8a9ecb1d1c7b253278e464c9a2b6c42b0ad91ee621787b8a6971c5c9a552df829a4b7a96bc44d25ad4a7e312929ea4b71ca492d548d85fa5232a45c68329154d563349354a8df0544a37506b809a41aa9dfc155277d5036115940c8167037c0595261842249829d4c44b27514e9607893a4a923054c09352f384364bca0e8c5c303a151ee07b947aa8f30594a3c548f8912434a242c4410909513e225944ea81308aca0453c78e5a4f1a462c67111894c6632c9318a56310f49585243875a490a952c0d925494a1e06f9286a50b03ac94250f18e3e43c28eac64d23a922de38f88b6912719f444948858e8e2212a36c0ed28d915060218540a5b71cac96d51798e2245e289ec43b2279429621e90a49f8b074c7e2433988760ce2993c3c1264e3f52a46c23d07820dc2a45c72b26bd522608d80a9030d521e0d88cf2a2c345849aa544d86065132a42d14326a9520e3c48f8ea0f7055c83d548185c6484a8fbd04d11b61d5a1d9c3b323ed51fe9fe85f2a8fb1874311929ca8f708b413b82f4a6cf08b40fa456d82a20f8429183f926ce15b2a3cc539028551de45987fd068d51d621a80eb0f3951ce38785d6a8e310f424184208f73039423283fb0f7202d2a37c523021604f2a36c09925421a34066546ba3d207d2a34c67f05e5519e033805f016a1ee41fb546584aa0aec85d546381e6122487254618466493c1b4545f82ba1ea2a2ec65d0d91516e01c88230f52001c1fa545981e2447aa2bc6410c8e128aa2ac2b70c91514e07980d0a8a303e405e4f8d846a3e322f2c0a9014e1922242c5e5090a1072a27c6c120855136180802ea897143c9fe52bd83a64af2a24c489288f03cc2624183830600baa22c65308a6119a835c16120d5419617e834d20ca0dc28b4c74f22d1510e1808303201551069e08ffd81e23d5236cc45108cd0b1e0408ffc857f0b1c32082be8c671b6c36c8632a87f16fc3338898a87b23a43b6543b81de4392a1cc4ad01863442a1bc64d25f14d2e37f934aa86b344c7a084731e754afe0a592bea867150c0a154319f8221942b752c18cb2174a206c0cf019a11c4148840c8237046c960542d811a50b2a17c08300fe072aa16c0d9016109ce1398648a85707340fe5429807210bc7e05427887e0222a12c43d090e106aa11c4932541508641c8068a83f044c0d4541581e65052a0ec68f0985506e9e792a0a8331eac27a83fea82f023c072907927f1505624380cea827111c1ff5411901a0d7a147c16f0b010a16142863b051d503e2268580a81b179c10386810c35502e2f58208a6d716cc9b581c8a797102c9e583f8a81317b4104540782e20da2a02c441083d500e226857ea80324ec0fa53ff9062102c28f8144a7fb0f9421d83fea7f711142bc53f981ca119405853f7811e02c29fac72d0b524f229f9c42908114fc611b8088a7df05bc9f6c0ef03954b9623292e4a7d71f540e44fa784623e9a3c2c6890f094fa611b836aa7cf1f1409653e5889215fa14fc049053d) (ReplayFast.packedGroup 6 0x568aab0c5590e0255822fcc5d127fa17e294fc35507820bf438b874726424a7ca9f53f3a8424fcaaadd55b0bed547e2288699227e11d2a8bc65b0e1656ba8f3c8d5119e22d480b91e6a9e716fc2ff928aa9831964af854bf88961312a3bc66922c14dee27485a32c0a3dd2982c24926094cce2d29332a4434dec1bc51db847a0e5c92c904506e13016aed8c051d8f160caf94c05980a5804aed8c27875e3e3a602cb4b09a61d14558871d0e0213d47638b5f244230142bb8b3f0ab2309c44088e310b6214445a91db067a5372910cb4b1d8e3ba65af83cd156130165a58ec716be5804aed8ab10e3a3ba4763879316be134c3a296012bb62ac438e8991131e1c04a8f8b570e5e57f4545836306aa3014a3b94bf03ee230484485fd29253ba61d782f7220a488452c4ec7ac02576c27a878929e615dc59f855929822ac41d78ee91d8d530659f855909ea15dc558871d0e020bdc17f8a8b06c60d54a6094dc9dd355fc1e48a589d8f2ac476382ff1dd13b1e5ac957f2472296451182ed059a3b1aa79cb592c02576c5588991131e1cb49fa95fd15160d8c1aa82f92a2e580455895db0e3a1c041d78b2116b2134c3a283c914b2094c1c5817329e621bc58784c3116a12a460455179562576c4c789910e5a5804afe8a8b05f20d541b184d30e8a1c743808c05297e51dc46081f7292654d42fe951716ad58263a3823d2a031144a804ee995160d8c1aa8ee8ac0f415447188b50c4a56a2b02c72f08324cc49d88552ac031c04558871d15ca58045a5859d2bb5580e0fd953cac030efcaf4c2fd0e8e134c450c1772c02162c318862d114222eaaedcb5d1562576c5af87012bd248928eec85923b9576eaed8b3f16ba134455891dd2bab21643cf87012ba9576e5ae874115621c74380872d27ea56cc59085a51696134c84b886f10e62364b008ae52bb61d4ca7b861f24462a2ab00c3bf05fa05dca8955ff8e2e409aafec70d075247faad4c7450ece238cad488e0aac7433c590528b8e021344945555389a2558a283c851105e1c0428395530e7155863d7884f117e558294ec3c50cee090494e4ff58cee3fd2910d22111c23fec7ae8b0eabf703cc9e655f9916a57de4378584a127140c8498584abeb1c341da8762abe716745a555f18c221b1aaf7c67908a22262aa7c4552a9d57b63c087830d1216b2af5c18f1ee90a2e320828aabd323843cf95d4abcf19dc9a555e58cb21742af1c65d051105fe0bf845f0b31578633a8766abbf1974145552b8b7e54aaaeec66f0bc5576e3808b4b1642288c32a958cabb31c6c2ac84d110b62144292913f1fa1575e38084d10ab21c6c60d88b4abab43745875259872e49628fbc39523ed574e7e69208aba33e1c90555cf8f2a415aa63c1f5298a531a9d2c2272749572e2f281a8a13f0f0c90e4bcb81de033a5d5cb97175612a45e546198302444a30ac66104921a0417186cb0d8e0a2c30c936c8823238c440413f8cba169439684e907620924171908f0516427c14380bb03de07a40ca81a32b7a3dd47fc90a12b960b0c08e813f1f2e4f8c30a84112af9573678c8f1d0e6e3b9aae5c64708ba117c9c8802eab931c2c2e955c78c7e56f2ae2c72d0df9570eac98fab203d570611e94a0a827538ca0955bf832e1662ad9c7832b661e1aadec4e90b4a16628b3c18122cd56ee0c08f74ab7300fc01e8336ab6f1a2c99d55b58b4e4f2299dc72d267556ce33e8794a1f31064397868526bd38de87c876a99cf38dc6d481b119cd56c61c786f50f0d56be33d947ea48f134c3a288d5119e22d480b82f7248e53a27facff51eb956b63089226a8ff1844a3f85d0a45705dc9158586ab5721cc7ae55a9916a569e7fd91e68dcf1d0c37355a5a2c62292ad1c6771fb956867ad87ecab3f39cc6f081ab1c4956763cf8756a643204c99046e7a53e1b9c45a904d2643238c990551fa00e547c470529f8c5e4a7a8fbd1f7115d406e340901aab373c6478684fd1aad526e340949aab3311142c05597844e0baaa98c54d0a961bdc27684eb00a254c2acac74b0d16406aac9c72d0b4a1e0a121c0810485564668a81b11bc1563e2d39034ab1b435484b501f8b4a407aa98d5310c91562e40c9208ab130bfc1d3957eab0f05dca745577875255daac2d4d926bd560e1d6916ca1bf437c9045343895a4d0c84b558182de072aabfc3d122094c4e38e9312aafb1a0c2f9528b8e364a2c7e8520f8cc6483a420c8410db155ee252849aaaf3225c43f486b894e21ac7ae54e3808200fc2ec5413a9c6504aabbc3d1295955d68b482ff09d647aca09817d03da42baab9c72d0a9155c61f994b49f073e0c7ae556f81de3d528aec24d0e9645743bb94e6aadb17f491353118bfa4c42ab5c28503460cba88ad37f2229546e268951aaad313448ed55678302094c886556583ee422290bc5bf242d558e2ac95619fa2557eaa98500aabb1a041ed453f80a242bc29f811caab74ff42e855599ff21bf2aa6c2fd0e0a55327fcc3011ff1555e1d890faaaab513437e554d89a25532886c2ff221948d63949234aaa717f41f985d0aaa3114444e554f8cf22272aa6c7291eb1552e02780510bf555263238288aa8f021c1035545aa7e23543ab553f8e3a54faaa1c6532a83114c235553f85f24c7aa9ec6670bfe1c642f053338e5a4ccaa9dc4b701c21a7c314846aaa73)) (q (ReplayFast.packedGroup 6 0x2eca2fbca410c2a2d4c1e088e1102223943a3859b170a097411e888514c205cc33b8f7514d22ca42fb8b16970b238c4288b851671185630a8a4194822d4a8ddc55d176129062cd87650f1e2d1c9488b388c2b2d4c17e83c111c6239c3d088e1102221440f0836d0b36185411e8379162e2ce40b985611eea3db459446158eca1e3c1eb874d170a290430a8baf84921984a944b858e3a158483f85fd0e021c7439e8a2b06aa17c4549461594822e145d18615094e130c7904b9b8cfe127253dc6e1218529be36a90c28bef2124a3e84a708a216fc23a840114de19ec32c86110be617dc95e86e90ba529be8d58a7a94d346ec44b87650f16130c5378baf14d22e6c1668651095a1a7a5d7d47d094e30ba537ca6f175e2dec16694c18966193c34f54a184ce4c8aa3ec6752a014cae32e8286a3df129c9954fd5a29616d25c8c67f23dd2e1e023804506992dfe329955096eb194c8f644f9872e45ea1d1c71d0e0251f20fcc3c10fda239c3d088e310a220bc38e870b0cbe07e45bf87010ac23b1c39c9553170e17f42ff8b75244e2e420fcc65f0e160f043f688e11022238c42887ff0ff2239444b883f0cd21d4438e82fd0e8e193c25986990d3e17f4ae485d103ba0fcc233846f0c6218b407183791faa099c9c587b30f6e1f1440f83a306aa1c0c18d92230e7a0d2427c814b256507463cb81f903a14c4625993110d31524e3819492a91b1d1c11e8651113951f617e874709a6581a990c7492c294aa625985b4a52343dc2b087010e3a0bf43a3851f09a215dca509054941753047cb488585fa0de4442823d14151b9e33d955a8767198c1d944d7a14e0b0a0f0c3910dce45ec26b81e111d34a4454944d78722523482688e920a907861c883c105fa1c7499088510ffe1fe426b83550e06524c18c831706920d1c10b81e10f924afa0f0c1cd03c14a7e2ae85b4a53b092434082e305814a461d88a2aa2f71c749484129a2f604a2948c6ff26591f760e687dd03c51b9e373870309ae0ed42cf8a848dcf167c1e0876506da1b9c185835506c64a443c983d71dd907863f281e0a5230e441e082fd0e3a4c84373835510a2524c3fc831703ba17f432d95c88dcf0ed454284d7aac60e44380953f07821c7417e89a713561b9c990947d253e135c26984d109aa21445498b53168e571c94e8b6b0cd21fb499388e5048e091444b92910be14a761c887012a7e558c38e83c105fa1b9c2698b5309a22d1cae3932110a24a7453087650d020df43c785610e7217f432e92a8ab8f0e44515823d264e19bc33a8b6526f62ca2ab1c3b52ac556762b0837caac71c041c883c10e3a0bf4373929f09a6167454455578832154aaa9c4ad0b6954fe38e932ca37719dc8dd532d85fa0f04a3e87552c2e5862962c2490585491e31c863f0d8d48ee39786870be946ee33a8a6ea07716fc962903a88230f34208515d849a4cb287bc37d15613b1e380955286fb46ec1be8ec7184d30161aa923a86fb491c5af90f707222d74380837d169645743ab437da48e2d7c8dd8c0521ee0df4763953f167e5536ae3901eaa7f2d74aea925aa48f30141dd888121ee0e445ae87012b3a238287bcb0f237643dc5af8b5d1322263c38090dd11aa457442d8b4b248e1694aa65247a4b62cfa8d2c24d05d5457676388d5119e216c80b91a5212e558c59f50f796ba46ec38e8c0507761c04587865321ba402446a88cf16ae216c7ad95db1fba2964312867504a62c849238b4b24b64dec59f4ec7a3763b1c1d791bb1d8e0e9c3808b5d161e437446a8c050f1e1de43a08ec707222a2c1b18355181a54fa763d1bb180a3b1c5a595572bae0f443b9878914b22d6487b915d151543de587870109ea0d54a618b570e16197c2fc85fd292643dc460515daaae575c3c48b59237630141e88a590ee61de44c8898f09ea1c3432f915d2aea288c1768577167e0b342ac8ed4abaf3b1c5a58b5f0e3a30141dd8e37161d555e76384f50b413b1e76391bb1322263c602878f0ef255360c094eca827196497cc711282546ee8dd8b4b09a62b9438e8c0507761c0445051bb8b3a2b9438e8c0507761c0497c91bb07223014b0e8b5d2c362b941dd95c32a9a2cfa8ddcae50e3a30141dd870123764be6af48b4aa37730141e9961d16ba586c3a58ae509ea570c2bb8b3f0ab204ec8dd8a232bae2d643268de125f24cdc0a38a8b0606555aaebc2490cb254a430a51bb85fa1d1c1cb91bb2bae204ab0ecb5d180a586c3bb8ae505fa30141dd91db1446586c3a584f507a60924587865325f2539c545561b87ae3012b0cd47d2285585e467862b1f0e3f522cac59523255856346920eac271cbc2fc56118cf61cbc30885f2ac1f0bf41bc51a58e3a15648d255fd803a57f2450c2fd0e8a2282a75c5a708b253acac7560d822a051a7c4c75b06e127563a684590b463dd4a9482b704a23e2420989d4aad70e5cae054c18cf65302a3ac1f32ad54a462fe879725221ce434c869b06b20d5ca3a54a191c630d445a4411a4b6216c20852f98e821c041aa839525f2528446a862f2a7d52163349484aa2b1a0c3959514ac1753642fd551b8e02546ab02d1e72c0319343a955fd80de04d2a86c72f2a1957ce20983f0a99f1ba4a67550d8c2219ec32c935f2a1a4222aadc6590c22556aa86d2bd2a1957c62c0854eaacb1cbcab255db8796) (q (ReplayFast.packedGroup 6 0x140439e873908660d641ab860b11221f0c0928103020a051c5f1452986fa1c042088b85152e1c743a382fd116a235486e901d0a522a023afc5f12ad6287a386c0e72a7514a632c91d688232e1409f870109ea1c7417e87470e1a10441b18a9306aa1cf446088b30aee302a208c70d082214a427a875f0cfa16fc5b286590e221caca3f475f827e1c345a387010e3a0bf43a388b323b91c365c284110a5204fc27a865b0f1257d42bb83630e023c042ce835511422a22294cb85027e13d417e874724b20df42bb870d16d61e54a798c350a522d92386c71d0e1a0d8c3af8c0b0b3a0d545408a8923c221bc862475f8e3a0bf43a391be8e1b1c74386859d130e187c3168625186a1d7c8f0883d10de22ac4518b4f26222c324c3c71d05fa261c848452988221cac380871d05fa1d1c459928b10b217f4abe8401027614a292cc13f0e3a0bf43a38b43168e1c2c32f837d09f2478430f862d0c4a20f4455931116152e162b090f68823025c09f841109a22d22208c411027e025c38e82fd0e8e2d2458c8659170a2dcc385837d2ac24784316886f0b3a228c5aa4b858822196404b813f169215643808a9721ba2e1454a51d78e2213e28dfc70b0cbe13e62b08701116613e2763c049008a14a21bcc3bf06f12e1646a871109af20bc4288ec6882304fc38084f5012e1c7417e8747169213442ac85770f2630d445a88b30f5e2354460884f29ba14041aa83f3152a45e43888a2d2ac2496432f8b72827f135c8df8b8505fa10441be87010ac22a5c33e933b06da0f4c33e933b0776476c2b0867d26761c048eb813f211e197449a8a8113aa431c54151d7943223bc479865913aa431c50d504f8cbe538a3fdc079007e00f403b8369065d104682784d7237e169439684e90e0213d438e82fd170a19f48eb933b06fa2a4c1dd856106aa1cf446088bf10221fec9838347069228ac0fb81370a9a154c21f858100fa10425c2c4d7237e0db4ae18b850f29413e26b91bf06da413ca2e95c2a09f51d426b91bf0b4a1cb427484f50e8e0db433e91d726760df44d489ad145608f458b865707a6196438895af13aa3eec5b28b29080216fc33884a708a2413aa3ac4d7237e0db4ae1945d0cfa4cec09f83d2a8bb16743ca51bfa37e2e14380809716e62a54ace8a96a37f2e1438080970e3a0bf45b9837d077e476c5168b19237e17c2948c6110ba9488646b883f208945d60409174908311444205045894e1b625c3c6670bfe2e1a5c2c59d09ad29a643d85b48a0f41142834893a3c221ba2efc66b095a1a6226bc70109ae0df42b08a97130e1c7417e8a890bbe295c1de91db14421c045c285f1112623522efca69130e1c0426b85df06fa158454b8a890cfa1d2c27a82fd077e476c510824929cd135e53485df06fa15844c3870109ad224e2fe885120fd135e33e872d0e961c7417e836d16a61e24449865b077657d41e98a8906aa1cf446088bf10221fec9838347144207dc171920f0492135c36551bf8bfa437488d907ea24f1c742ff9603224e41fa2efca69130e1c045a791bf06fa1584910837d0ac2133c53489870e3a1c2c9488b4d0cce17fc83f88c71192222c3d085df080251747ddc74b0e5a1bf42a98fbb261305942a352918ac2261c27a871d252217f483f8851261151762d485b5263712b458f530990fa16d42598b0ca523197c3859612a37f29a44c38b4f0e021c7417e837d0ac242442df861f0c4a2d348df922196a61e5480e90cf11b22c7c3d09552a37f29a44c3871d0e5a13d4385865f237e478632f870b0ac21c04417885109a946fe45585f9161a17f498450918e8e1c042b088b50f5e235442788bf203a140483f8b5320ab0fcc2fe90e8a03b1d4c86e864d1625398e0fb834c970f4c6c83f4b75951e291c1668a0c95330d545234a978e3a0d541ca927b0e7929a604b8b55130f134c38088a18e3a18561df88a08bef0884991450785fa424227cc7af1182213c26ad55f20fd10462d284e902fe19f499d836d08220f4c12482e3019e0b0a208c65d0cfe116427485a31eea05fc0b9817b06f208e473143a384820dc20fcc64f203907863979556812f025c82a41d185c6517204bc0970e021b5427c88e11ff616742cf8a68812f185427c85f709ea1c3418581e105fa1c741e088e30ffe2e1c47387a111c2204442888e50e8e0df41d1907f0ac216745108987161a17f439e8f6d03f208f4208865706b22c7c5a78379167a56b432d85072b922d3408381dd0b7e19bc8e78125113a13543e0809703a117de27c88e110223fec2ce859f237e2cba0f0c5f709f223847fd859d03c21b543808a69965e430c58441e18eca13e453486632bea1e4c471885103c21c742f885fd0d7e1cec1a7947494d317dc27c88e11ff6185436a87010e062a5c2ce90c31531185630a85f711c6214438e8a69165e2a241aa873d0ac22d2a534c59d09f117de2cf84f991c21e7c2fb86ff09f229a486e8a1894d32dd42fb8a690dfe23843cf88e310a21c742f885fd0e721bfc86e917b961e15845844b85a1ba2c32534c5f722f60e5437f88e10f3e29a25bac5f722f60e5437f81e107821c745c2834f17662dd45404bb3826647825c2c6ff11c21e7c47188510e7617f42f88a69a1ba2a02520c8111ff64882442c70f127517de2fb861591c220447fd91be8bef2d4c2fb859b06fa) (ReplayFast.packedGroup 6 0x6c46dd51058cb24d8480d910507ce1bbca5a563786624a061149280ac6b1c4419b8333045e4622b19cdc3036233fab18d00105d958be80b8f5b0b12161c31486dd1fb93a6e1e48e9aa2c7458c2c4562d8d1e1e4ab15c711007e00f419a54bb8e2201e401f803d00ee52eaaabd557156558a666781bd1b1d589e3e2879b00ae0492b12c13f15b9588e33e83d32675588672e820aac3f33dc6dc81b11c8d5876b0e8ab4ac37586c570561d827e2ba2b0dc13f15591f863f08ac88fe72bb409f8ab88fc304fc58047a98d1e1e520efc21905ae1fcc3f087a9000a077a801c047200557263a395c8ac3305dc90586e50b0d585e3ca90ceab9305dc22a95c9102a21c490a86e50b154d5e1c29356a0b31c6c82c409d813a0e32b0ac3971459520632e9480ac270c6c55d559781e20aacacb5607827e2a9ab01c3cd155d2b365818097159957a633f8498a28f405c8a355dd9eda2e52aedcaaf155a4dec55455d788261262817c159039240bc1ae55d59fbe4892ae9c2d505a64ed2944c3c7251149962ab9264a5131db43b5862b25115726120954eaa27544c2c555c7810a072a280c4d10a01532e47291c68f7f114c3df45018aae14022a4c6ed0dd2532c2a444b785a212dc34f55af8aae2efaacec723156d55f6334876caaf712b497b88d11ef955b69279052aad710549af55638b4e5582996c72326593d9680b8f871ec9558622c8598aabf193497b533f8d0a4cfa35ac6b50c91556eae992f6a237446c8965557827e2b9aa9ec5330aed220e326953d11061d4aaa9d50720a5554607780cc954b0f345525545abfe12cc7c2553f8d121262a9dc43f083d54a687e821f04421cea86ac6530dba1b4486a90c2a46f3f7c91b876b10e61b74861551b8e0e432aa87c8d10b7141a632e9068aa1b1794a87550181f60bd2a79d251257d51fe0118142a8fb044ca34c0a1030d4fc622593f0a8bb34640d88de4a62316d4200957aa54f1c84813528b8e2e1d9a93dc76d119a2382935c6d50ea543ee2c483bb22c5419e11381d705460812801c21120cd3ff60788ffd28d2034a7b1ced71a9613f47664c27860e0e3a094c157020e04a23d6c0f705e90c6e18d8b730e3a16745aa87ad02e6167c59d8b5f1632134c44994e88f5b0c6c5b9850715de1c746138b190b3e2cec5af85611ec60934516865704a608e42ce8b55075e4bb43c98a631632114c59d84d30e8a478443790c5169254345b385bf0ce61eb27b1c9b1136a16745aa8b1916be0ebc976874f071a0c1c32f8f8f0f2621ac5c88b2a8637141c577900316aa0c6c1b188ab874e459a18dc50715de2c6418d86ff11561c4c59d926b16bd22ae455900316aa1c7487d88d510a21bfc2cd8b5f1ec62cea87dd1a71631400e80188ab06c6160c18d84710ea21e3c2d88f04a0072c6418d84510dfe141c57790fb2006094c8868173242f461c2c4500385fe114432986ff0e82298c2e88a2d20061b848c390a8a1f72c6437f88d721b917461ed923886372cac37f850715de1c7458c90dd11ae2354467888b105e214480b831b16da17441d382ff242e0d3c3898b3b0e2243ec8c08a2d023e546c5a4927b22ce298c5aa825329d205cc886521796da1bfc39d95350bfa2d9c913945d1691174637f871d11561cec39e95350bfa2d9c98892a686371bfc58c90dd11aa21443fc88d7107e2cac3a0850715de1c7494585fd28fa22ac54a873d05f24c445a4922716ce181490b8659063656ec5aa431b8ca626cc22984d309be2cec38785d10ba60fcc0ee944508da0c6c07293d4a8fb2cac37f90dd11ae1c441d385fd0cfe20fc3a8916716aa19642e883f3288a12943c786c4a54f489c5a4528b8dfe2c6486e88d510a2141c577871d29261cec54a834f0e262cec83f8b5e8e270e9c0998713230145be129916ea4f71bfc3369603059a2d9cab682a0a03b13648544be390fe16d2283c09717c6407437f8a63251649ec5168655072e141c3aa528b877a025c37f91f7152949ee04b89b5136204fc59d9091876204cc8bc9091240a0ff49535259820a1eaa5f1c09706da40743a8925906c622ac9458be307721e3c7734be397c60b8c32e809724b22a5480e928b0dfe1d44340878f0d8e17f493d9492a8eb114c44e545d8dfe1cf4988c55d16bd3f6e7ed93630be92f8e04b836d203a1d443c68be324b20d8c455928b1dce0ee404b928b11561bfc17e871d152a2db4a1b870f0cc223543fc8851062e536c39d528b872a2a5292cd01d0dfe025c92c8529145949665f18097049226c44da90908fbb08443ee501b8e9e406a907c74d2a51477638f95dca3af1d24907503d875a40f28dfc44d222108fe336823e9fe71d3c7f9484d8e062132206c2170819407604b901d16e5424633083b1026645e40f9828d240a0ff405c944ca03b167c5f1c13f012e2cea54bc1530f55261e425881691570d5454a48a1889213123c1c72b2af91d7e4378875116a413431783768a531954ab544118bfa177a1bec77f1f561e0a09fc5290822134409f837d150d14a629484110dc21c043a38355072a55121bec41109a204fc1be8b0b0e021c7429490dd11aa214483f85fd0ca604fc20884d10ebd20f60eb820c8a5304fc20884d109a62d1c2ce8b3c88231c042088b85152e1c743a8813f09ea15dc29485bf0c3e30d43a9879511aa1a3c41788510a06))))) (q (q (q (ReplayFast.packedGroup 6 0x1d62486c03d00760054009859b16ee2f941c881a9121a061a5f2c59b17ca24344c48d4f02ee255a6a7cf931a9e21cc46c924112dd353e2c48a0308a625725f2c59f13512dde03b80750395280e82086312c3127d63298f24938706dc6c8499b88ca50b2486c077007a010403d890d240e1ba4379872d0afe1472486c3d1007a01048fc86ef121a244e37d851c921b1bd480083d104a61a2c03b8075002601e403d857f0b5214bc06794d1058a3d7c3c186bf00b61e52484cded16ee3622482c64d2af523de32a874108a6550c12f943e8bdf05646a744958c9a556a177c72d252501864d0806105de255c09f893c88131c642ff907e80c30184177c07b00ee01e403a897880c310241d789a908120ebc4d8868b07a2094c0098017003201e403d81972b62497c03085a70b4a0bbc20d879529a20b1410486bf0f0501864d883d124c60182204c9b107a2498c129838b03020cb4030d66f127a2624499806113410cb602d89a885df01d400982d98b4e033a15dc6552d290a0e12482f48417446c7e841df8c9a402202dc70b209d015e027804b0c8e18fc164405587c201a4196883909ea4adc2044053841619640218cb125ba0aec02b8c5725ba014c6f19641138601540ef405380b6015c62b80530416010c65880471b4208ac2e285c71b9e366423288f704ca36b407882ee83bf016c02b8c5704164b7448489c308ca373c1f283ff0b9a143c6cc89f51bba09a42d98dbf0342364202dc6610415015e105866100864a546584055887a10ec6ec84651b9d014e0218cb1008e368415c8dc9055636b4148805300aa015c02d84951f2e366416c825d050636fc14281df062a34940c881991afa06bc6c8428385b2082c1418c5704ba010c65880471b420aac6d682910002016499142d9808e368424a8f971b32010c65882ab1b5a0b64132826318ae069c6df42d985b212540218cb1008e368415c820b0c6a4b7448289090bde244c3c3872d121a3ed42ff8de28bdf011c02491dc85b3011c6d084951f2e36640218cb1055636b4148820b0c72000402a805917ca1a3ca4d929518ae099416c44958416196496e80471b4217b46f1804319620aac6d6899b0d2e0aee6ec80f32da5082e0218cb1008e368496e8be5092a020407880f31bb2082c15a82b9057603246e486492772428c6f186c925b6590455a83cd1405082e0218cb1092a03cc6ec80ed18ae03c46d6807f008e368496e820504164af40eb85ef0bda36641448de30d920994b208908892b010c65880471b424b745f296d52a8e4f0c0eb849504095906b2086971b59125696e80471b425b5c2f68de317ca010c65896d52a8e12542438dd9044e36b4364869713355b5e96e80471b425b545f280431962551c41e93c2aa8f03440138025014602947d9954708395b560218cb1008e368496e8be5056a51949e180ceac831a3c0238da1008632c415582272c815b4e21e8487098d4bce97992ada55a4efa16bc29905ad5b4634b843721f9298e53196cf878e2932885c5a9266108069138ae680c30d54885405f839a018402f87eb0fca21dc10093ad06aa1832b66c2ad01995b2e1f0840887eb00341fa56c981ce0722b63d25127ed5b162148fc0ad8710b47e053eb825a1f0c9f556a981e25aa2b60c10302855afe08387aaad7b08dc81856bb809210ac83b5203a4060f5ab5cd66f16615ade3618794ad6b1d843ca4fb7846e3edab59c21304ce0a64991525982964962a2fc42b28bd5ac61cb8754ad5f1de42d84af5972a05dc57a456f8ad62e142b756ad811e038c05756ab811a02bab54c2ad223d5a9e27a8580ad37041cb4d56a582c65392b51c047042e1e92b50c16f20a55a7e07d969d82c2072ab4dc153024907f610a834303f95a66025804f05915a5e0479322a33705dc8cd5695847a3e22b49c08d264559e6b3c8b6ca863148ca185691ac262dc2b47c2c307b55a360b193e3222d5a2e57783bd15755a261158206ad0f10a43d5568588aa1622b41c5910b615a0618992eaacff00dc10d9076a05f039c817567d85f60e5418b567b831e0e32b3cca63059a28b2b3bc2f9068d56e631d86410d8d47fe38895b923fd59d687b8b30ace7114c22a8b06a0c7112483151dda07222248ee56719c5a31b41328e3cacdf43dc5ad566d94ae0b34510566b9da63a1c1328c8aa69f1c5c3808b85228e4d3ab34cb850e79599e32986ff0bfe4cd486e56658bfa5792b29c72d09d2594ab22c4592c89598e03780730afe160439684e12ca559862538a6994d2597e7fd879f23fa430ab2ec6752515596e341872b2a95596633f863908fe1b12b2bcab9077a29827d3c03f1f4d5956015841aaca701340288552a99b1bd4a665651a7823d52b27c5231bc925e64bc897d011159361a18200a84f0144a1355f1828257c2b25c3cd079e292ab24c1811ecd41c60b1923e911b41c42b845e3911a178a8e2c0cd223e4712b23c1ad1a09591634484a2916f401c44488b6ac870bec3838f88aaab1c443a6845f2aa95566388874d09d216943969558a29b134c8a6564181e20bca3adc75b06ed11be37086d30db61b8c7ac446988de1884234535587824d52b1fc64d0ea958f632d95f4ac7717ec2fa83eb293158e61fe870f03ea52d4a3986390cb2186c22083f09c931c4495e820504520cc26ddc30504ae0e3a67cccf91c92) (ReplayFast.packedGroup 6 0x81e2328206927b39dc79481b51a3124e6318862f0e8a134c8a695f6926f18d431c849c926706d40de8d8c925b084c88382d69247072c47d44ab82b6056439e40c188a212ac060847a92331c5c99495e0920f374c2398dd891f701440258e6919a211cc73048b9a18a434445c41838026095c0c148efa7823ff20e6c1cd25e523b624b84910c910cd6388833491d714cc8cc47fba702072a3f7c0ef1f31185e0b18141028a151408b44c78c2e4252250c2672d5911e600993f087c70f8421383f8865b00cc07287a6854300cc06c879c852b42949ac429381c203a464542898092158c2ab93f2847f020403f861a840f03849fb41c5806a00cc62441098cd6225c42484a92a3d034642887ff0e3a0d54a4983470bfa545203dc4510cd611d203cc4b3218a405c43c929e80ef087c0aa96be80eb055c074936a80c31c44181833680b72e14b37855715fd010612a80cb015500fe25984a915ed00f640b904d10e6236c2c586210eb100ee38290f529ad005e01c8465085e44aa009c01712ae004c0209179002600fc02084a111de00ec19683970ff60cb400987111342196437f89990eaa19b4166828911ad00ee009803f0082192c2504017920e004e009896e802b346c795829d1d69004e00a89730ff623ac00b8013094e27ca009c8eb126601d403d8015098e004c03080d100ee00f403c803b01863264189836119e100ee475807500f60054263801300c2034401f80c319b1005e196864f12661d0438387530952193c33c845100ea01ec4758015098e23ec009806101a2005c03c88d7119e212444b869f0d3217f401d847917ae1004af787830526081c66f403b8952193c030801700f20a5414c95ef040a2fea018c7072c01005600a89b100c224640188109059a0b2c499805b007600fc4d488ef0c9a0a1484f83ab12ad04264758998806323ac4cc832d12661c1c49187fb11d6018403b8075002e01e4179898f0396081449e82f911da19b432683bb0e8200f401880410ea60a847cf88d711aa17f40e287ef112e547434f899303f6473c3008e931a820f8c084823e924723ac01f804100f201ec49186e90e56186c2eb4923a7ea24cc19687070e8223acada89991302262449e84d905f21ca4b02491d836a06f46c248eb926601e403b836b00c201d400b807b065a1d043838919134224742fe8d4f11d625e41038993127a1c6401e804105f20d5481d81fb1d3a13ec6a1491d807e01044e4490b8aba3c02480cec518f209a473f48fb802a26c2144c897007e0104a7185d70c9652ba035c7111efd005619687fb129e005200cc5650fd9005600c807700ea01e403d8979002a19a4382916112790066030801900d6233c7ad891d0ed2250a035c019002a580437f89c480330054326868f0ea21d9403a803b007e010403d84cd131e12cc3c58e871916006446b91a721ba1d6449c826922f2242a00cc015131e12cc020803f0cd2193444b8da10d31005600a8b690dfe1c5c030892d0cee25bc8a790dc802b25bc329828900c2240400a895d1a9e24dc4e9892311f60e6438b867722860f2c4a3401580d6005400980191a9e504a48bc7170e792406480804122f124064b78653122e1fec480921d12652406480895692bb1c1c49b491780c2245c1e28918922f1974030894f2106245a4a7c3cb127924e637f8707127124de6a7893691d719644754289851224f2480c65d21050a260308289123123ae01f804125211fee030891885130a243b4469b8e0a194c87a8f5c8bab409c2b2cfcb2c010d9e7c38f5b25110c6669b8d5f0b663592144cfcb225a25ba130c04524b101862b287fb119e3d6c03089a104c200fc020869b0baa196447589330ff623544288061065a268437f87170512270439e4289865a0a241cc807900ee15941b387fb11aa01844d086ff0e2e1d0c020893d0ff20d5417c931f063213f460348ebabfe274234dc7fb11aa214419689a10dfe018438b85fd0e76270449985658ff6235442888d7112e0cb4144865500c2268437f871704c200fc020807900f60c2c38889070942175c32c85fd0c361cec39c834f0aaa58ac37a86fb0aca258c4b5895d0ab219a434c8967095224044b0456582ba00c404b894711d6253c2b286692ba61a6a3fdc32d051219544d086ff0eaa0e443fd832d05123dcc49949c98cb21752144c8ef211e26641248061065a268437f803b007e0104334864d0cc20a249c882cb072258fc46b88970d3617f42ea49c186aa24f218bc35505f20c5a488c04521d9241e17f94ba920301dc00a8419226923d67b68f772cb9118e36e902684c336fc03087650e8601d401d803f008201ec2318b5b138a016c38785d91a9e1e2c325866116d21334130890a88c7018401f804108c6016c38785d91a9e27dc33089f30dfe241c480446380c236fc3b28075007e010403d805b0e1e17646a7878b0c9619842668463139223d44e086ff120f478c4678f5b2bfd118e3a1803b007e010448389111402098633484b319163a1c79a8c2f0d32118c13094b292231c5c01e80410dfe469c46a88cf10a2405c39c90590aaa147426784e309c2430c4ed49079222241c8d386691b9f12cc99a4dbf807e01046d0c5fd28e536662598f489a9f00fc020870f121b19642ec47db89b21f6c8d0406180c224344d84be58aba1c6c39e4b778c9a)) (q (ReplayFast.packedGroup 6 0x3fec53d83648027012c009526188864b4a14fc223006a055414f525982ae056c0ae8d30a49700d495d523d81de4ebc24994c88af305bc2bc44d58e0213524e1c1ad13850c260128308a44707641044c7d98fa119477b4a3b894e28ea90ec5b31c4128e62598a38a3ff16cc6b151f781e202228f5cd3b1a5e06ac69451e79c8e3c042d98efaa3bb358c69d85b31ad10c260118308a30b05dcac5920aa307013c115808895e708f4b074a6d8cda19ac3338a6c94ef4b0c7a34a6b94ee12a45354af185fa08f445d4a39895228e201fc03f15e612b457851819c06388434b8e28a2df18ec31a9698a2d31c8c1a351619be635f40d88cc0a2b70adc8538648a2b3188436a8584a29f12cc93850df8e0e0e5499650cd89d2337a836c21f20ed402e22e900a91a316e44688758a03b46142da4f838e0259a2603cb8521bd2f167c190cc977b0d5438e873c977719b444c4b95810a460a5c7c8a51f2d2e360d09634971731442328d629603069c0d08acd98da397c2328e6c959308c411b8334953f24dc3654a718762462a332c653261e4312292c5252d2115962b292a68a4b1494538866494eb0e5c56d4a7189c2133c2cd8a7116d22a7c368872114ea2eea54fcb5125fe2c5253ad151269a43545c54a718b361bb428695e50c222d4458a8fdf20722d8a473d54b13f919962cf8b170b36167c267866510e6430c5a9466589c2167c4738b470e421dac3b390390cca167c5b283bb0de61bec2cf954b20da3db48f248a58c225792292c59b0b3e2e3c26786fb09c229c438b850d14ea238c47088e710b621447fd87a1159215742db85b50a4a149c56684a508022a7c0d588a4953f15743768b95175255145e291590cfe27b427386f70dda1c0c54f86590bb207b46a78b910aa2028c24e4acda03a5772564cbc121862e5a53ac71714ea3fa43b58677077629e48fc8b05012e2b3a53ac7170ece1dac33b83bb159229d48fc8acc95931c5c3b386290ed615748a3858510f221bc2db885b0366149a538cbbd171a430c43988e711024a2c1dd867714e247e4580809715912e3e2cd84e1180e2cf428686ed0b36453c37f88e311c221443cf90dd2c022e3c5c99159acca41628a7c6ff0e2e133c8ac914f0ece233c93f51598b362d2a8a7c8570dfe1c5c2ae852722961dac0d985b6980f1bfc38b84cf22a1001e132938c800b196c33e87890d89000e08396808003001c00280030002301c95a514d86620c041025143820a4e6a89ac0d9271544ae01980e31f8144a607793aaa23703949fb44bb871a4bb41838b90895703a439e8739095612ea847c66b095a423a883c6290c4a57e287ad3f908ca4b62876c1812005434658982cd149d3ffe7ff8880a17f56ac440476d91021dac3b68873247942f601a815301ce1e72858c2212da142be116833095a310f4243944686e71b941b9488195a2239c4408ac30ed522062cf88e7249223643b5876d11021b4430e875315a92b46473924911b242bc4408ad511ce1dac38a90b109ea545c9248ad0a163239c3b588e70e4655f455a50afa4f6187497b5007875e1682568d00711022b4226ac56109a9428e9ec80bca13f126422592f4a12b112c26643a5874a528c12682ff240a19840f99502a12317ac7cb508f8b6a55e434c504b8e8a51d2234c033007211a21b0c22f06c10c7601b8035063923168898faf060e353a444c8c5111242fa716c2f9209514162e58e2c88d312cc234431d905e1fe428286e50639420e01980390ca6492a837cadb072a2a02835c22f24f9418e93083150fc6413e3e380168027004c831503b80265562805c0132aa940260099426a007004ca5b500180264d5a7fec01321212e460098b9093ab004c4ea4ff9802656127fbc0132c153fce00994ec8a7f004c29f4fd1802654c27dac0132ae93eb600994d89f3f004c7fc4f91802641aa7c6c01328853dfe009944c9eef004c7c64f6d8026456a7afc01322b13c960098ff69d3b004c94d4e93802647aa730c013215d374e0098ff29b7f004c85843ef80260fba6d0c01320dd36160098f909a9f004c805455180261542465c0131195350e0098fac805f004c01740898026022261fc26704c630fa02ac42700a9350664182651d05118633e955c815302a42304cf1a926255c45f4cdf8e965712477c0130df20c1c182824d17210b96129874f29a20b2416080a505ca1ae44774cd9874e0cc264cc6f30dee1bb49b44c49a17a06f40da8d94980f00d4b13470d8c9e1c324a1c04912852fee3a2914c8ff705b43fd42d781ba0b5a5ebc04928bd2e1e17f91fe96ff0e54b214aff8df65332500c037200527de382958c92df19144b74183814e060a03dc4a900f527ce3a7916e879f0f3cb6749db8e0e59f24e9c6552d61274631f963a91071bfc44140178296005a4e4c1072735271621396ca938308aca05404188b601024d8c0f12d9926a6108942a85df169417749a189d657ca4ccc5a72c89264e3889180931f1c448b449898e224bf2198c71106610cde388833686671c441994053808a014a4c0c5a52ca51036216840c92f31c645c349738e8a479a4b7c63b225125ae38894aa92cf1cbc99f49638e822dfa4b0c70723ed25763a2954e92af1c0c989494f8e06488a4a3c013089a08d48374017820a0492006c46528b61ecc0588001001a005a4a1c0e92d89) (q (ReplayFast.packedGroup 6 0x7f609989890b3e05045ca80a78f2a358a005c00b014e07f47228713032e382c0d78eeb1e060f5c3bc8f0683fb07f405383b500161c4c099830b09ea1a3c62787951cf1313e10f819718b24ba41a08343035606c46fd8e1519860b5e15c83d283fb029c1da800b0e261a3c3ca8e790d1e0ed43ca81330e220c2c27a8de71872065c85b8e29035e3cac7a883d307ae1dec15c81172626349a053c00b0e2604cc18584f50d1e26240538e451aa2039c0a9812d0f861f540e481fd1b6e06ac0d88f031c1633d4050880e83fb41d40a08eff172a16cc77c40a79312002c3898133061613d410f81fd014e0b5c62792e9068638cc0d58dfa989f316469c42d7843e04cc18584f50b36065416b92e9257e0d0c3e38e331d4631cc3da80e704ce202e057808b030d0b5e0a78045043e1a3c6a28d391aaa3564627834301ce099c0198fa9276a202c21284b90fea358416b84cd01e632726acc21f1a8a34e41a1902e814f07f4005918b0df604cc388830b09ea1a3c05381a90b3e33f43ca8d27843e0b2c8c08ead1f4a011c07381591ade04b4b5f87c30faa072425c8f4899fb4dc49ba8c7f889214723c6c33f25d1029e0fe800b043e462c37a89890e260b2c18584f50d1e1e340aa92e9025a1f24406835f0b3e166c16a8c7f1f56061c1e980a1014e0b0a63fc68f0f2a1e0434484c31d5a0cfc795478d93121c4c0998d451a4e34e46aa804701ce05640a09075010a01f42cd8d67032a13340c38c4f1ac202840198267086a24b464e41fd8016087c8c586f502660cbc4c48713061613d43478fc51f2e4af42f982910b3e166c0fe814f0f1a4ba495f87c9101a0d7c3ca82d50f020ae463f81a91966039c06e8cd299670b2c3478261084a4dc48c081ab1f4931fe10f814f09ea4afc3e387b50fea1f043dd80450b3e166c84e8401032a061c0458c9101c644ac94d80b12546097c60f8cfd1f164a923c6c1331a721e340ca8c59835634b23c6c2910f1a0ae40d98d5883fb462c099832f1f8a1bd47cb821f13121c4c18584f503fa0554974812d0f9220341af85f30d1e167c2cd82d50f2a454c6f38bdd8a86051a16ac71d0a0e584c5768ae325fe2b6a0fed2bd05223f1437a8f970be6013c37d86f90266349c95c91c907ca3dfc2e6946527b21e32005c00b03fa06840998d51009e13d48c5832f1dca1bd47e28f971ad6067c2f98db718fe099c071929b011602340478f7f19ea382c20a943a83fb06845ee800b02660cbc7cb81fd09ea04cc95e8291033e0ae43c6821f05961a3c0c7859f0f2a303c8c08c91011e4c8c95f87c70f6a0b54130826727ee12c4789478d843e35546278c9d04ce5a4a0fec14f043e04cc18584f50d1e063c0fe92bf0f9220342cf92e906be573c3c641fd83fa35625eec00b1d1e068427a871102661c4c5ee8155061604b43e387f5006a087c1978d6b257a370414882b91966010c06e8fc12546067c62c4bdd97ba4f0c6934e8f843e002c74784f502aa0c2c09687c9103e2034974835f03423a7a3c6d6130f1a0f347954e9f82660c2c347832f1ad63e5c6e08e9f2816415a74fc68f0a0e0e743a8878d1bcd3a3e0998d271ab24fb464e8d6b031a06ec6964d6b82c226240a0400b80161a3ca058f06981f03f45ca81ca8017303c005810505963a3c18592eb06863ad4403c68f2815002e0998d45181e0b2c747830b00163564389813307ae35bc3bc8d6a8017002c6aa818d03fb06e4696400b829e0d0c7d488070fce0a5c0fe800b037234b40c594a1189d303e3898133181e35446938161026635145ee82cb27da327414c8e9f1ab205140a093fb07ad3a7e1dd833f057e2922607d3910e260b2c9f88db71d3e303c14b83bb27da0afc1df8a4ca7db05849f653f1a7221a3c9f893f31bce502e2cf8794a7f71cb4181922ea7e31c4c34793fb067e0f5c9f853fb8f263ad29f9c74b0e224ee60b093b8a7e31e4c7954c0f8e22303c7758db7278705841eb93b9828a05043968116a7230b2c747830b09ea4ba46db81610d1e4e4478353ab8f661f1409552e982aa4ba409653918e2205040a2830309ce337c3c9536b887e14dc0b2857ea6af05bc9fd534f986e1d2c3a4878ea67f13d49fe5335885e505a87ac42f07c243d2996c7790f1d0c9e38883270df93af613b95049d1f3a5c747822104263a7a747ce971d1e085c75e4e97842a088c10f8e96a6533a841098ebe87370c441cd52cfa59e0f8a993c53d19314c7e0ac967ea6272e540a052fd8aba4682979c4d3269d4b761838afe9fff134c7ff52d996d212cc2568b78a2d30d540fd91689bdb1a143a783871d3a1bd4aa5435986b20d240a8873c9aef16fc2ff8cf0997735dc6f681b119754b0e1e48a4ca56f4adc0dd81af0372328a95bc909035a06ac65449c3a56e270c0d58cb0a5770adc8af52b79be6270c66852b5896628626cdc213043e366a94dd4f3015d4a4e67684731d9d350610d821f1cfd0036217800c92032404637cc6f1a8129be25385b510fa21ec4288ffb14de1cf25ddc24117754a4688395a8a513195411d874108aa19e4944889d10e2235c85486d523c54a2637086d32689220e0fd8882a4ff110c266527b87e200ba30ac4d90c2941563278897107e119c82a8698a4e30f4c82b51d382da03f423c4a7b8cd208f41cb93268ed3474c3b448a98e8a12cc229869f1152) (ReplayFast.packedGroup 6 0x358c0a9812d0f8e1f8c63d83291d0e59ac0f24c7b8266358c0a98c8b0442039c1858f150a1e099c79a8001800210cc92540b5861632440cb8d6f1f4a054c09687c70f6a039c63d8f49096602d478e4c7b9f4a31ec34b8c3b1ac531ee7d28c3b1add31ae0d88d7898ab08bc19b480b8be6002c1658133061613d463d880b100e3e9462a8329032e460400386970442358c6458ddb1e8a10e496f4c559f4a31ac34b82211ac63d1421c8c5498d73e946488d6f18d630ec3e390ad0f6a099c6cc920c98ab054c09687c7006a039c1308fc11b7a31541338000816b099c05a480b8b3e31ec2f9800b059604cc185868f0f2a3e94073880b0352460419480070d2e08846b18c8b1e8a59ac0a98c92800f32446b7969b0f8e1ed40038e8c992710e4000924a98f717cc00582cb02661c4418584f5032a201c7d29181193a324c63d4c9d81ce1a5c1108d631e8a00d40a9969b08721f0cb5f96a30a823ab40d7939305723c82649cfa51ade30ec53b8c390c2d31ee0d58de69007013c64945f38be606844014c6b825a005c0ab8dde9007002c2f988030652143ca39480398f603cc06b868f0be6069c0058329076a0c2c27a8803006a32740cb879518d608842a08df71ce610e40944c6b9bea38ac6358cd3020e09949d59134993b200c01a8c7b01e6035c34785f3034e002c19483b5061613d40a9812d0f8e1ed40cb8795216e08842a08fc10872323474480071c49200e2f983b502661a3c4018c7b01e6035c34781330be6069c0058329076a065c64e8795044234bc6288d691a7e150401980071957056c21c9078993b34b40d68c9c98f731ec93a800a992f010c6554c7b8d1e1332633c0dd01c630f2478c10502791ea621682608be717cc07e8f99001517ce34784c3172a167c0058133061613d447881a90f52112428784cd01ae03cc2f98795223235b473b803502a6328c09682210f8e15047e084331e1a321c6e88c971a1117ce22484a506161a3c24193d718ce17cc69d8e5b198608841308d948be717cc01a8153025a1f1c65182210a823f0462c84331e5917ce2f981b11a51319e3c885a90afd1ea6478868f098604cc18584f5100e1ea463d8d17239249fc06b80f319ea071469d8c671ce9345e37990350a4933d60738cf5006a054c09687c7192a08842a08fc10872323478c8de1192e345267acc81193d31ee09988f10352202e88c800a8f53201c09988f10d1e130c18584f50912120c63d87a9038a34ec661880b18cd330e6c98e4f19a631ac06e8c969947379c0d88d1a8f53039c27a87a9006a054c09687c70f6a328c6488f1d1a36099cb554ca38442150462c8fc108723cf263dc1330352044c9894c678442319c6678ca308720982633c221008631ec21c8c671c96363c64bc267011a4a6a64acd170362378a649cf7f005e074c19b4c818362349263fc1b118ad31ee631812d0f8e3f0489580dd1879318e0ab814b1b1d07f663181fd192531ce0a6815b1a45318e0d881b51a4123c6347800b24ea4dc2405c0dd19a91ea669481b1193d07064cb85ff1349029e9f09450801704cc388830b09ea1a3c0058697014e07040c7819f0342462c37d87331a9a381c63d8edf020e4eac25041c1814e002c34b868f0382502c77d41c18b3e029c005822102660c2c34788f109860704238880b032e1ea47238d53190238340a980352d361f043e387bb0f6a31649c68ef3059a2b449528cf69017029c34788f10382166c3898133061613d44c481a9100e391c6a98c811dce054c133812d0f8e1ed44054c5980925b0a627ca23059a296261dc153025a3efcb64499582a64faa0e0c0e701c6318a053c00b02661c4418584f50d1e029c0aa812d0f8e1ed40e0859f031e067c0d0918b0df61ccc3ca880d8d2e0b2c6458f15094246020e0c1c100161a3c2cf880d0f2a3e8a406c59b0b3e13d40538155061604b43e4880d0382002c11087130d1e2e5426187a925d20d7c16a8737219e4f9473948f182661c440d38cfd0df6462a053c1c100161a5c09987110d1e167c47881a123161bec053873381fa1cca478c68f10071e5469d47d385724af2399c4cd24fe31fa349c439271d070600582210d261c4c18584f501ce05640e08391076a0ec43e98035025a4ba43e487c3101a0d7c39986070f4a25644d595c111e11f4e3e9800b03820ed434b81330d1e1e546b18d2f098606b464f84891ad91f4e0cb81c08be7358c6b69463193d07060ac80e70386002c110869702661c4418584f50d1e462c37d81c10fa617cc0d48cfd035634aa3e9c12d04c21f2430394108be726241108713026617cc2cd81950362061c04580a1193e06c464d8c9518761de4133932305220f722f9c9890e2604cc2cd8187014206c40fec1b3192d07068c586fb0386002c1108697059604cc388868f038206a42cf8cfd03fa35e46ed81af1bb237143bc878a83fb1a3c388813323161bec0e181a919fa26240ac830b281646046b18f1513921f24406907521720d7a0e0d18b0dea0bdc4c4815901ce002c11086970e260c2c27a868f02e607f401a812d25d21f1c3e487c3101a0d7c2ff87370e3a181cb518fc10086313c2f983bb069a200c3e981c08be7010c4ac89950a0e0efc34185f319522b446e24c4f828241d4042807d0b3613340c380a11a1907f6005869702661a3c0fe940b1a51)))) (q (q (ReplayFast.packedGroup 6 0xc0c18f830106420814287857f0bb243e431a84c326be3fdc80480b7020202840d440ab823a001c40380010266143c055411d807e00040038237100e167c099868f0b3647241f985cb1ed6047417f836900de3ff493885ea823b0cdc1c883b114cd00fe0008007046e501c01f40ab82e211342bf868f237e0c2c27a935318562f7c5fa8153025a1f1c41583e3185a14bc9a7403f8002001c11b81330d1e47242238f6b0d0e171401f86f9063e285c3c695ca807f4724000868f000e111c1fe85c5046e3dac2e58807059604cc19b81e52a320e9c0d3819724f208dc05591c9088e166c099968d023a00fa055c06f06d100fe343802f04aa01041eb85b1058a0b0461b9464800f11bc284803f034200fc34788070b3e0ec40038391000211bc226871302661c4428780ab03ca0f4c37a90570f0218d49ae41e58e222b247ce861a81570c2c27a80aa818f434450c40b5859a297a055c68f216659e41ea83cf0bd23bb46ad86ff043e52149744007807e0ec4000846f0e26201c2cf8133061613d4347825b05ee1bd4181832520ea166c28781a7032e17ac345837d0f020eec055807f212a0b2c31982d32ce247acb358c3b000e02d425992e318b502ae37a844d0e22186c2ec81e50c7218ec16a8041015616b4063857500150b5618083031efe0fc420a8fad0b59096e01f800108de113438988070b3e04cc388868f066a2b242e5861b1f3a166c0cb82d504b517ae2f482d5ad220b5438b8ab9155e4bfc55345e9ad222dbc5148aeb14f62ada12dc44d1592186c34387111f3a0cd40f685c705960c2c27a8b5b04b64d4c37e857f0bd617a40378165172a299408e802f07e2115c2d592d91e8d30462e58a170669096e5ef825b1821285e50b8c911ed5285e3438c928f1b1bd437c861b07fa1a1c0f293d91efd09969f387b284b7087c1af41e58d0e552a01fc68f000211bc099832f0462113438988070c36099493880010d1e04cc197823108de11345d9880704ca1c4c30d967907aa00fc34284c3079e0794790403f8266201c389918b00021a3c197823108de11345d987110b96099430d859f2cf20f5450b859b0b8e0c0437a86f9131215542fe825b02de063c39992cd039643e401f425baa960f540d485e5079e3fe412d8f0b1d3a1e3250bc19f032a4a541e788e99cb2385c0d68d0684cb04cc388832f0d1e00042e5859b046211bc22685c71766186c8c586f50df2155438988070b3e17f434388e92a1a09940d4816f0e664b340e59617007f03bc2a0803f1aae3b9c6418f0d1e2a383c01a8155043e4cd234acdb91c1a06dc67b403f807e288c5158a1b0c9a423a01fc65104ce318c6458397007d0996388918b0dea04cc197868f0002166c389823108de11342e3861b0d0e1be440388e92a1a454c9ee8bb30aaa167c2fe84f519fa067c85182c72c2e285c6198695007e318c1cb826498c72d748478b289867388473681ab1bb523a6165846f00021134099832f0462462c37a868f0c361a1caa585cb0b8e2ecc18089890e2623a461981a902de4b340e583d701de44dc1628f7f1f5a191c1f84c3388de00042268133065e08c48c586f50d1e186c343859b0b8e1be438987112a19285e6ab8f15016a370a3c6c5ab0f1a099c64748e98dea1a1caa583010df22624165929521464f641638f7f1f5a0fc43238c628f1b5a445118a1b143223d4514446f8d1e0004403859b0e26167c165813308de1bec270833523162b241c883b10a4a069c0cb8c3909c2139c27286f30dee1a2c1be85ad00821a4430d8f9700e630ca348d65b03da1542237c0010b36167c09991c907e6172c19783910762299c0998001100e167c389859b0d1e47242e5832f0762069c0cb878d0b8a0cd418086f505ee1be4223830b0d160df43c083bb193a0b2c12a804114ca19242d681f72812113c2a78137072242742378633872223a450b919b144111be34784c305961944b358691007e08f41b88815209a2274319846f20ca2ae23c6c68f0b8a172c1978391066a0c0422383f3061613d45338c7b0c8218fca06868d0d0e186c038820f07fa3dfc05582bd0b623c146b68f290f1a3aca63dc5cb066a1be42238c7b193b324c30d8c9180e23242649c6f52a9632461fe8f7e98f70b2c12a8a6528ca318e1eb82c4987342cc61c8a191442199450f4c398d1e0b348688a570cca2952619c5c703da29940174a6b82a6318a533c68f189e42cc326875911ae20fc5358a1914ce2882535c68f059a434452b8a67896651121afc15525ce0d7a532c25521760b0a406c4b309522c82405c68f14ca29ac53345f381ba33320f2c1e504cb28e450c41e58d1e0b3486884a914a1002e30d965b011100061658133061613d400585f303ca201c8c0800104ca1a5c6b18c8b020e038c09587c70f6a20349c583292cd509961858c911ade038c083812b0f8e1ed49c584a104ca3a341948f1c8003067c00041e5831e000205ac0eb000e098416992b51445001e25884b9161d00062f9800b059604cc185880b100e3e9407380b5230207940d483290a1e001c34b82211ac6322c79a966b02a600020f2c5f3100e3e9405a84f50266002c0f286971ac630cc11080e70e2232cc6ed86171e8d07967d282cb23021c440d58c391bce185c7a840b58be6201c7d2880b00160b2c099830b09ea065405a86970442) (ReplayFast.packedGroup 6 0x6094812d27da00fc09688070d1e1c4409984b1023a000418584f51dae352c7698e3d01d20a4a1f3c6f3279104a627a830b0002047401f868f0e2204cc096880709620f9c0c781a1033e3b5c6a58daf1da631e47018435006a17ac02280e5011e04a43e3929b0f6a24049fb93f909663b345ad85cb0c123b6a258c4c301e649fc2448d170a390f9e403812d023a00fc2cd8001026613d476b8e3d1a9636bc76984350b66041483d851f0a463b6476784930b590d7e031907685ab0d7c701412d82661c4434782d507ce058409693730e6504b61f3880705aa063c0cf811d007e0004099830b09ea3b5c7698d4b0a8233b47018c79086a055c072812d0bb204ac148820f03763b2c93e871307a50f9e40382d5031e047400082f599da380c0db8dae85ab0bd4403868f05aa130c2388b95023a00fc00081330e220c2c27a83e70a4a472467e8ed71c7a352c676927f18f2055c096807f0f821eec95281b505223b2c1ec927d0e250f9e8678e3d19da06b491f8e0286bf38f40d58dae85eb201c08e800107a90b56000811d007e04cc18584f5100e079476b8e3d1da6352c149c5b3132909e62d98ed4840f31246838e590362373208ec11d0d1e08cca91836900de3ff208ec68f026604740d085e917665402095c0352709047601f81330e221a3c08e926125a6147404386fb14e2534a08ec68f02661eb401f830b09ea201c08e85e923160cbc0d486fb2392172c095829304f215041038d691aa631446b785ef0066099213cc6f9009603c4a5c80a105e609e47bf83e7278109961118692840f201c01f84f5061604cc34787ad023a462c37d91c9065e172c0958989176613d418582930d1e172c7a9814105a904ae7398d3b1c8e39e4111873706bd047601f88070d1e04cc3d687130b360c2c27a83b1032e0bb47a982072972565c156820f046a0474181812b1a7634bc0d78d5a825704ac14982651c4206bc790426582a604b43e187c7006a050413284351f8209840238da284cb39c41328eb0825700d47368e731c6a37dc735812b008e04a2103c2071c4239b40d68d10840f1a442a0846f0d1e0bb41488f53061613d401a899b02a604b43e387b5040e14342588fc1041e0bd40408a6507ae24f42d88041182242dc111860923ce2d6a532c30b02a604b43e38541006a3f043e1868f0d16299482b878120861bd485b833504465a8c7cb8ea094cb1c441548a65028205141818cde94cb37f410a961e896310d42588d15285a323250bcdef199a06dc6c645efa4b217ba3dccd7b036638423d6c1a728f60cba095c0e501d231b2058c15502a6052c6c3403f8d1e00fc2248b95099a01fc1b4803f0d1e112426680f301ae01b403f92d309861c4409985090e662e542878001061613d4a0580b107aa186ca01936b0a6630043978685245e3e3484f40b19db638f475f8ecd1a9615041118153007210cc9c2403f807e1ee40588237231102c63d6868f0b3e1e5401f818f033e143c0008133061613d46a58c792302041c09587c70f6a20ac0588ed28f7300fc0c7819f0342143c00081330f5a201c7628ed31d7e3b346a58c791c06272407284652d8d1eb6b50803f8a1e45e401f478d84ca3a621fdc04b23ed0fd606b846f00960222058cedb1d9a10dc23283f527f100fe058859f000204cc34787951a9602c4000850f0d1e167c3ca803f06161e3476984f502a604b43e3882b0d1e1e5463c8ecd085e11941fd478d8d1e1e5471e403f8002065494a803e8d434f8405e4265886e5a8a058c68f01621a8493c82f481631a3c35087ad026609940d482f501ae52e417682910a1e166c2cf830b09ea1c4c4c487950162355c6b18c511aba2e2c3dc8a75162d02c64cd80b102a604b43e3882b190e322c217878d07f5266e7238c6d1cda33540aa85d9025902c605893b105a502c60a9812d0f8e1ed40c3808b01621e3625989948bb31f043e387bb0f6a176495242658d1e1a84a5c87ad0d1e167c3ca819702661a44347859f0f2a065c287830b09ea0994083812b0f8e1ed4103878c84cb37dc4cd815304c9081e4cd81ad1a2234241038c469337388462f8cc5133638623c6cc6d1602446c73646a3a56e32ec0da81b319411a862878235045a51ca348cd3b193e06b469746339f5651541e945eba57e04b40ab8daa8bd308b4119832e8bb312a4a1645c78b8e03840748c748b8f31840728e38815702ac66380d918c111be23785d90b8d0df61be8ccc8bb3039406f8c3c8b8f319406c8ccc88df038407480db1885105620a846f036206ac662446f9b0206b465a44159bee33540db8d9487ab38f467681b11b5d0df64998e52865306c46754325a7c2061a16ac54105aa365473c8e6d1c8e052c0828223086e1eaa16ac541006a054c096961f19461f1c1118fc1086e0b4e68881b11bb5096e0ac814d1a3d0796943928519d104761168233066902de0998c552315001e22180068157038406d8c40814f1a8c30e86a0807f33b471e81ad1c05001e07c80a6800300fc37d8133171a000400382370d1e3e6c01f852509c6138400388070b3e000434780ab07220ec419481a7032e30e48a9965b09c6138437d95190aa201042d640ab8a4a1a0c37d8133066e1a442e386f727b2572a01fc001000e08dc8c48001000e08dc16581330e221a3c01f811d089a46fc0b880ab0dea)) (q (ReplayFast.packedGroup 6 0x3ffa321c83108150f7632183d686f7270c8b0410186f604041ee4055825a0b540588cb7061e386c70c84ad00a9071605881c51cda38f469d8e4718da37dc6ca911b043e01143d993350f8a397c9df85048a6b1a3c64a8d310a1e144400084c3244e4f3403f84e1089243aca398c4d0c6a18dc31c91411f721bf429a92f48a8f14cc29c8c370a8d34c664a8d2f8d1e11248ba84cc992b34b40cb81a1192934b634796b49a57143cacc4055809201525f9cf750b412fae5f58bf2990b517473b4c5b98be316c0dc8c8499d309741dc4c9599d214cc64a44878bd6122424393d0801b03940064d29a9f63932631c22718c517be0a985ee938705cc4e14af1877e2bc218ec7090639349e32685de9a4b084495548f1829623c2639c15318e5348e22183fe9a43260481d49a188ae268268fc3a71f69339e1c18dd28a7f00a429f492d808e24b2663c4e52c7132f607590b0994b199cb334c618e5e3fe2614cffd29cd2fd638894a8975b1cbc7fb4b99975a12a45cc4beb985206bc5f54a639c6a368c0d88ce2923b339c48e8ca50366331a321c6fd06f617aa1e7ca63079e5a2a31ec63d0c86128a5f3cd6d197a3c125eccbf517ce06c45ec407798c2399469d8e471cda37dc2148076997b0c4c7454c9781ca5b1a64acf471fce3b62170c64703b6353a160c6350c760b0216fc2e105be0222633c1810b5d310e1c183d698573f8c34f4807900e39da533c0f3223d201e71381ab1bc91eee0ca84148d27325473a403f8aee201c01f869322a61a3c28792d7110a1eea349c68f18861a4a4cdd15b1ea91a4e8cc8693231e201c01f91530d1e15dc16392d70a1e33a4872911f0d1240ac4cd953b0b3624224cdc4990c7243aa349d199100e00fc8a9868f25ae201c8c78c968baf038c0728ed289e7065c20a40ab98ce02aa194ce3b065236b220dc15302b2354a187c0b10d2632dc7068e19043e106a138d6331ca104661878c2a807f13cc2d38577007e1dec65e82710e96142428881190df913ce2798270807f463c347880720ae4b5c2bb803f1336314465e827127ae1644284850f032e14442d689092a76081c53380292802175a666cdaf03663b2a65ec271231e15dc16393d7100e1d2c2848511032e465488f820719471dec3d64c97992e328c1ea869705a532ce06d80e1188d13ce2c885ac85430fb42794119823200fc1504cad83ae0812632ccb31d311a4e72f8c6d1c7a37dc3499334861f31946a3830f1a79319e0738c668a1b05340ac8db883cb07942864c6b868a0d0c776433f9b9a368c19f8db884e309c42bb4a17942e32b40d68c6a995b32f40d58cac84e7085475142718b3616b4344851304e20b1cac081a90a1e14443a58ccd09224a541399176999b0b1cac08ccc9a2f288c1cc8a8a99fb344471081b71bb533d6156902899d3325c8c081ab18660b5434b8de699a71dec65dc2751bee36540dc8e589277144c2bb427584ea385c0d98d8084eb06bc89c427184e215dc28785090a221a3c3a5803f12764b5c395827522ee1eea49dc68f12761eea4cdc07300de15fa138c80718a21a3c62185770a1e142428882c70e9600fc2cd81a1197646642d693b30d12124c66992d713361dec37e827128e5334e82b872b1f3a17ec1bd82b9267a4472666d199100e1052661c4912ca1266e4cd8c96988711245ca857e933746044cd8c43035e1a5c790427184e2450265dc8072332068420a42d385a639b265bc9330356366c62d93351ba132ce023893318f23b3475f8e03042a4cd2650c231228132762cd85ac901b203458384ad161d325e7d28e3c8557124c15585fa987b4bb461e4c43988638540d58dca992729fc5428a7d027e2a4204dc09b017932462c885a099171e0c1044101a3060ae408041d98bf6522c0ec8f9c8fe71fcc59c424b8496232a643cf7f0665201e403857698f7555c5994c758e361c645a04c6598560c541888e7a98c70aa41794a65808a2992630c049008a362a62ac4590b4109b613d826c98a3021c96a4c4d8cc24d72624c23507f5310e0d781b31afd31060ac8fc2851718e48d1425b8c6a0a2a058c25b016109fe3838a9084e309c413f43098e9654743c183091f6502d605a8a28864b4f8c1924c3da9e2081261dc399143130e61df92c2985b353c24e4c2b9cfa3adc1898d4898232a9c2598ab0850329f41cc8a1484e70a041394bdf8c7255225d9ca51059a286a5c6d2d916b52e2e017855107e12c0658b84b316b92b260a996be84eb08b413a91410df929ee13a82ec94eb197ca5a4933806a00e40198c4c8b8f171c4994a71836606c46804a67814251a4248936124f529960248c96816302c468e814f1a61266e4cd81af035636a24cdce01036635ca3ddcf530f75171e07385c69267171c07580e318c9242601395108f770b1c81f857e8f5b0e0c37e4733830e5224050849e8df310fc86446a386820d1471745eb8d4617aa349c21f042638ba348ce1f03563762304ccad126637122f9c689093e126c22b841e883700e4074841a825b011409641e581ce07922f5c909256e32dc0de8d708bd30cfc6c1450d8a1a07922ecc1ab0366384a12dc15304b514963a5877306f61bf2286c0eb0be512c60509414883710bc83b430987d6106a150c309030d0a4e15087bb254904b602480471b3d04a602782270111047667781b3194d) (q (ReplayFast.packedGroup 6 0x1bfcb004d9f8ca62862563c723158d366e596961b1689318e5578b2f027e2d425dfc2cd14a92ec663182352a391f865df87e117613666379851c9b27581c58447398dfe1ce2563c717158d36461e08aae8fe71fcc5b7475f9f9649721f5c7050e0e2a121bac3eb0151034617c80d086e70dcc1ba44db8b82136c45a458b8ebe162a6c7c70713e9363647188e12b4e2fea084c64f02111d7e3a3875e9b1717f40ee92c09b07094c8d24d818d020b8ca584c4f989e2d6214ec3ad24d10a4e021829285370a6c14e8e949aff18e431f86c49a8b59645cd45d99a8a176472b4d7d811a5aca6bdcc7314d634d26bcc215043e3a62674c0331f821e943e387b12a6e4e2c1858ce89ab720346ad4d738e224da26add21b1649340e2b3855b168932be22093bb23052ede5db85612b5d0c9e1938284976f46ec5db4c8d810a01f42654afd8d8649fa57dcafd0aba2bea632cc651671321ea7791c48f731ee46f88e550372363a484c9931212321a35dc6bb191a371c0db8d02991b06e40dd8cae94ef48746fb47f7843e4c8a3dbca771ced12866468e2485b7038c25082670f6e1fdc16d4d559ab63322667cd55199e39521eec3dd1ced35be22194de999f35546f881bb199d32fe6b78e268d7732fc70881bd1af51abe85386bb0d5e51026b8ce6f035e3c8a6b7cd711db1323676b8f191e0232346b78d689ae3323c6b68f1b1e0a35be4e492510941359e31c863f0d9135162ec8d449a7734ecb144d59a82a009ca124cc1998206bcb234cc19c2606d466045d99ab217646be4d6381fe1b0484a4d619d7a09dc0129366970715742ab8b829abb37dc66a81bb1cb1356e6f581bb1c7d35660d781ab1b91092e3a6845904962e623dcd1b70f7135566aa8e11035a340a6aac1af036a32fa640cf290366379263fcc811935311607080db188929166348c7f188928e66828dc90362395a519ca33147229126a8c44b26e1353637f94968eb71c1c17d875a9a9305440ae8d869a8f05640a68db29a8b37cc0dc8d909a7f0b3471d4d318e0a34c269ec5ff15cd024e0498091113934ee0d981b5195d09960ae8264813703e404d4d39829e363a698c7170ac23f52697c443087a0fc2656c229195934b637f92309a0f18ec1614cb78e2e4bec39d4c7798ee2cb42b08b4491eb158447a4c95951243145404c778aba155c59b4c65943a0e5c56f4c4d8d561adc5f6c0f921452f6654483991441174e35585d2973319748064b8b8c7218fc3654b7d93862da254ecb69156a0d545474a7bac223e5a499c3c71265270eb0e8b3492674c1c7b892489163134c94846eb8f2a58c22e9c6b70c9115d66ea8de70bba368a2b9cf3f1ea2177475945479aea32e40d88dea8a6b113422486c88a6337640d98f1e894719fc251450b81ce038463b44f3889a1124366441d878625821bfc7170e0648941aa91b8861f2aa41aa8a8285bf1c0c3808a9c85634134a1e42a78096014424d427b89a6424a13acd4f093d09b69128aa2839b1d648ac8756838b134c9169150816342849e040558162167c347805501620edc29a40b180aa02c40e281cd0a6214bc15885730aea0004187804b01e2125c24883fb025208b413682a701960b7c1dc874f04ea05e41bf81db0a162e2a13ac04b116236ec183850f171509b6347924f14f6090c1768c4904f609d4136430f832e02c40e6868f038a4fd43c8853300aa5a8420a41cd816207149fa868f0f220154b50830f056215cc2ba8001127a012c07883fb025208b40e680a128b20a9c16f83b902f20dfc0ed841d1899073602a96a10d1e4fd43c881cd100d1076209802e839b0154b50868f27ea1e4449e804b000215d42b98537039a0b7c2e941cd80aa15d42b996a10d1e4fd43c8893d07f608b40788129000240cc17683ab034a1a3c176825d079e356c7548eed1d0a073470b42b1832e2fcc05841c580aa5a84058868f056214cc2d48791038a0ab427942b180aa5a84058830f0d1e1e5486781c5055a126c29b8c8481631a3c058879500aa1074298854719ea0ac43c0859b0b61151e02a841d0a66065cb50868f0f2a105220ec0b1000215d42b980550a8e012c078903721ce40a46248129004e0b7c91d841d0ba70ee496e88b08a8f02c4347879500aa5a842ba85110a8e3212158c2b1205102c634787950b420154b50830f0ba614cc2d280b121ce06041eb82068ba70c3c4068f468a6b3d4c8ba903f0b0104b60968b99095a2df2243c4e92b7d0f760d78f28861f1a3c9cc8054855f0a94157864884eb1bac2e941c585da0eac1ec405583420152096c4b3173101de03b8101820206e40dd8cb4820333140de8d8080ef341c6e681b71c2d01560cb8d2d034e14d464a8535038a0f7422693890a1e15d427a89c300aa270c29a81c507ba11349c4857509c2144427a872f0162433c20c90050b8e113416a807704ea2fb408086fc8163203461940558162171c499844d0d1e08fc30d9183041e30cc63288070a5e04b403b830f096601521eec68f0a6a07144e184c3089a133411f84e10e5e433cafd851117b20f7424349c3838a14442ba8546838b14d42269389281e05c40b28d2f1866071425996b8838b30cc0e282750776270c5c0cb5b21ee2e024e1c4ad160e433c7ba90071385325611b940698db0f84213840a989b353ca9349c3961a2c645848adb02ee) (ReplayFast.packedGroup 6 0x47c4b428a7f035e06ac92f83d114fa398c1724fe7992a2a1a7f2c65b20353f8e32d87892be909de07b827686731a3434383389d57376477b83431d553f56671834319691cd639585fa8a4f0d2439a85269f9704ec7724fc582e610527e1c2fd0482234c36a81771eca414446788170ea621cc31090409f4b428c0d44c8d991a05127b7c2271f491e0e969844b087a1e0a673c13b2169100e201860311590ece3a7824d0c920e0c7b792bd06ea17ea1d6c3ad0cc6093438882ff23ea528c1d98ce703d23dba6c6c3db1ecd2e0e23d884929950cd60d2833490bf189c6c648578c9e5492308c61121124d8c96047338b3e59d208dc11b0e65161e7e28b151616167c5c08b830b3a2c3438d8fc311921344385865f23c21354437887d109e161c2db8857035615ea19dcb1516162a9c2ce8b0d0b3e2c2438087210e862e0497988b106760cf4440885f0af53f162cf8b089f87155c7d44fbf8f263e3a7dac3db07153ece8af90bb01a93eb611e82fb072646127d5c717249249b483f467b8cf618447ed4fa990e61e8442f93770b6e06ac8164e259ce638940d68d1497274c6c5c94fa5a57a4532783cf0714a53e8e2918ef09f371bfc9a04f8b95c62b8486c8ada9b3f19546cf4f71ac2a2bba1eec3dd1c4d3dae8158ead9d5a201a7b0d10923413d4610e8e829e9309341d59113032a577a7a1c39515113cf638894a69e6f31ec5b14f33855e1b2a797c65d1f5d3cb66a795d7005d385e70b8aaa9cbb1bbca4082e30d021974950809f258a39744529222954b0f1c5524d919b222b8a795d49b214e418275bceb7169928c632a865314613c8647785d09e27318c5714f07949a292409f8a5e9e070c8c0d44eff8832455c82e849b0c7201f47aa4ef98186343a775c3a713253b9638e8c04807705dc38282fb072a1d5401d88cf0c625742100c5fd0bfe08026c9cd9315b53b7e3278657144d364e6c98b149dab1384ab94eb7955e07ec52b4eb582762ae2758d5a1114d3ab688f8c84857b434c15e915a9d5303cc872476f8cd257fc3b78ad49d470fcca224e2d86aa38b2404c80915513a7e1f0840a9b1b36343b74e958da25802744c67f0c76191c7444e8f8c76190436242758d1209d2746c147028a008c03e80ce8f5b1d2c3b987ac83a31a040e84e8b94ae0f2c557445d804e00b422e88ca9d1338e424e4e85836a36c266eccef19ba0d0c6544ca38e96328a73ecb6f1572141c5764e7b8cba093425d4d37a4ea4442401c803294931fe63f8d36816340a407880b09cf353e434987371ceb45fc7374e7184424dba736c3cd15712efe5df8a1e9cd73f94a924df38e2e1cea660ce6b198237cc0dd8cd09cd7330472b4d5d877635725d8c07f17611d6e1ca875a856319dc1584d459a8a126a732c5612a89396e17c8e5a92d758344b544c7a0ce131a71ac3ad1c692bf607f8afc86f30bf41bc48ef8cba23ba04fc09f29f90b7e37f82de851310a414447db8e521f6a68fc7111a3d0d6638e83589153193c45442e58d020b9272fc6272b51396e1e591689bdb4d846f64e55806a4cd225dc74f0975189e3139106998f52b4882479d805a331a155c6850555000e10d80028c87190c3ce4e538b3a16c215dc39705752fce5f988a09c9f06042d04e4b8a860512722c29914c51fc6039806d099909de13b87f09c83196c9924e39892219fc24494410d95386e79085b31e4d2026b128b268d6b2aa42538aa68d531aa435a43418912130a19fc33f0682386a263c63b03ae131a1aec21f05ba20241ae4e35a4d21de49214d799af24ca26aecd5d036a06bc6624deb8cb252d26bacd75037206cc6f54d759b0e06bc6ba4ca78cfe192423f86ca8a8f151c6538cc9036e361a653c1ad0356329a719c74f1b061ae43244e3188fe174a6e6cdcd1c7d29de53b8e249b9b0d0c718424f804a006c011824f172131ae7548c6b1b99352632c86ca9a8f4cf40a04d399a92351c69c8e4099971d3422c8cca9c5f015401f4e2b8cfa19fc2d8448d891a17ea6ccc6e91b3138a638b93150e79316610b8c589c4335ecb484e1b868a3a8270ccdf71501385e1e58a529c2b2dbc54983551571384e8ba87b6898f131c1024e118c764232703cb8b297e491a263c4c7041909ce11182729c0317b4b444dfd96b637f45454c4b806a00cc6254d7b8e2e567269acdfb14fd347637d854e98e713842a743a387463c5a535cc7314d502d605a8b689533292454c8a5e94d729ac6bd81511a3932be69a8e011e8610cc797423f995e17b411f4d35886a381a2f7c5ef24b234d26a4c15b1a91382e56e8b270a0e2aa269ace4102aa056469a4e07885e10dc79b4e01886210e479945e98bd2361a6e2cdc5145937f61aa8ab09bf72bac1aa8aa29ab7356c4068b589bef2c541aa8aa69beb0c3c593492d81ba24b26f8c24d0cc6096c1458648974f2af42538ac097272e4c2538ba69b7b0eb46de4bbda29e4a9a1e2c55d17790e8e78885b31c990ac61e282b1074537be0688b409bcf13644b94de38e062ef24b0c96114ad377e3a1867704763d826e9c7170dfe1752312c62d0c4a41526e8c84d11c5372eb368b4e917b22f486a90269b93012c02884a29b8f2a1459b83551555371650a83cb141137061668a529b7b4c849b08d4e9b6f16fc6d9c673209536b6016841e9b572a24557835516a136a63908ac69b47)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150490285cb1a36085c2ee842d2256182c03a868f2a0109a61349062842334240268cb5029604140038cd500a2342c039805d09ea13f41478d1480bb4b3c093400780a2342c0278ce3003e01c4195800719b607d412e8315188e32cc02e8c9f042234241f0851b042e084ca338d1b00ea119417a451b80a2342c6848427009a32d4037807325be13d427e85811a2908460278ce30b96346c10b821080bb01c400f81f504ba013465a814d2bfa017428d8d0880bb014468595fd0f7a13d4019854107c6209c41187a50f6601743504315809a070c3dd421180a2342c0268cb5004201cc2e583ff1a3613d43d44007809a32d40a680511a16013c671806f00e200dc108853d1a121ec40d18c9f20c60c5412e87c7000e250c68847b18a7a34240278ce30656013465a8c4704d2418c64f851b2bf914f60278ce3042200dc0268cb5029a01446858541084e14f46238cb304d21e9483187b1193e4e34350c193198914f629e81a3193d14f60278ce3009a32d4037806d00e201cc350432b809e338c0268cb500de01b403880730656327c29e8cb301ce01d43eb8cdb0d43418c12e86a08faf006c75e453d8616013465a832b193e005c3e3882b006a05343c68cf700a2342c0278ce318b2346c3eb8cdb0b96342429e83e28faf0c2c0268cb50656327c00b87c70fc6013c9d68ce286570c2c0268cb5029a1e3467b80511a16013c671802100e60cac0998cdb0fae068c62382691402109c1ff8d088faf068c65947bd884e10ac68485171a291e36027804d1faa25022ebc2150686244229ec4f509fa242468a4315862a005a17acd631a210ace9ba867f26d90676195936280eb1e3403a8e3d033a0acc17a80ef02ce072a0cec0751c7a0acc3c682f51b5e380c0dc8ecb0fde3afc76c8d4b0a7a31e40ce942327263b1476782b922863a643e083430f9a51bc9f78ed68a7b01d471e81a11a9601d471e82b30f1a0bd46d787ef1d7e3b148a187c10f8e1f3429e88f10a3e01d471e82b31b5e1e347018ed905ea03bc9f781cb1dae0214a37923d1d9d14f603a8e3d05661e3417a8daf1c0606e476587ef1d7e3b641a18e990572523c95e8ed30bae39fc29e92c68f1b01d40c78e3c8df3110470085ed1b590b560e9940885670acc0c78e02856705849f6969d01024c0476986f90336352ca17927d1d7e055467680f518f2023406b8035020e0b54952829105661ecc9fc91351d9a068476289012736172c3e18edb1a8e1e32159c19b1a9650bc93e8ebf02aa0aca16ac19b1a9650bc93e8ebf02aa1ef4159c7c505aa0aca37cc47125263b64a1985432ca9179e7458b54864714b419145458896460a1eac7d706b6223216ad53713920c5475f906b1cfd0ace0d08ec4823f120c89e40758386047c16a82b3023e36bc0e182d507aa3b640c98d4b020a33342c894631da614f4050902f008a01d476d85e7152e13d49e24075823e36bc0e182d507aa3b640c98d4b020a065c762854528c63b4c37c84f512123b5c7b18075062a172c73f490982e2503a37cc5450386047c1ea82d51b5e3b64a318ed3014240bc8168105257e1f0c3ea81c90b663b5c0b886f91a563b3c9728ecc8bcf087410b8e7f0fa63a622a2c1c3023e0b542f385451d7e070c08f82d507aa179c6d78ed928c63b4c29e80a1205e012c022902d205231e40c98591032e352c4848ec522861f1c3da92c71f8239fc6bc822326c63b6c2e5825d273a3b322f3c0350066352c0c88c788a8b047c6d78ed903860f5416a80a1205e40b475f94631da614f4022931f1cfe333483b87d31af114f621a8429085e3b5c7678ecd092614bc89e411f823e3b62159c19518f1047e81590331dae40fc2a18ecf085601242a2853d207640b4600811f1c06064c6a580350bce16cc769946319da06d47659117032e3afc762831104ca3b6c2258c41041e35e46a081d30b92422c7e492bd0dfa01f41598c43215619242d493a8988300d409585611881179e8198ed7207e150c767811f1c06064c6a58035205610ac024902d0bce41da815c0e901c2036c7698c7926f233b22f3d033207e147c76b966f00c5047e819903f0a863b3c2a2851f207606b40d78ced1d96445c2f3902b035a33b476b842b0092047c82881c70b66415c56450519dae10ac083811f205a41ec82890579ec6410c76945e79d7e083c6bc82231a82074c10482b91db6179c9af505181d200d4b5d50438912110ca23503f828e40ee8198ed70056008c081810f0226380c0d681af19da3b2c817903f0912124c7698ecf0b66012481d9337028a352c76b808500fa033415c8d7927aa13d41ff8f62a0773b5c21a810f1a96040c81d503f8226380c0d68ced021e352c081802320663b5c067807d01e63b4c2d98435028a40ee28f9037acde41ea819c8eb1db140be06b80e9019e1224769502d829a054c6d7902ba592352a814ced92542070c2448ed30b663b5c0ca88eb05a9403632c90a29f474e4c853949b2529328e32e824e8a1314442848ca29de333cc77b84731de132c67d18efc920f241c6584d69a3fe35a26b2cefd06223592804c5b31df93fe60e182d30b6656421cdc39b270e450a7fbc30702f2444a731c4551cc605cc2c4887311b2469c5484e6395222a2cb2f88452356291c253887b0b721ff486a8f7b152a11c432986ff234e4d1446786e5202e) (ReplayFast.packedGroup 6 0xa0c1dd965b00e201cc30d804f0096070400a428387760a0c02b892f057e248449584ad0ded0afe15385a70b5224a4493892b123e01e4498405780ae45bcaca42838506246c1e1895a85070eec3a5806d009e012c03882bf00ae45bc34582830c91003e005800f00960134103818f00ed0b4e11d8db6801f003c005897500de01b40e5804b00a244cc003804d05a606c42398dd4880704ec4a2400f801e002c03780510096013403982a70cfe2e6c54f844f08b2100c20285a920a615fc4c291251ff2203a202c06f0096013450389cb13de1bfc82990dd119e405c7e285888807012c028893706d626b2007c00b00960144007867f17362a7c227845908061014502871713da0eec037804b009a414c7e29162880b0eec02580511736116433f8405009601445cd8459077649244b88fdf131910164f589c71fbe40e43b5871511cd100e0258051126e0daa007c00f0016196c1b5c59f027b57d400f80211f1e1c2c1db94e0801f25d44d6800b2632265c4d286590776404c470879f11c62144472888b0016012c003806d00e21bfc1b5813d001e0a4429682eb0bfa01d414c88b6827b19d465b85fd0a59003e00590f10776100c38f86590096001c026852d0bfa22244568739116e11cc202815d1bb618f41a186cd1d0e172c79a800f104a0f8c89683f6801f1f343f3800f02791b369d692af135114b60368051009e01c43668bfd1afe0abc175436b8776404c47188510016012c003806f00a201c429685fd0be20dac3b489079df611cc77947698776404c47188510e6e248a296c00b1b021bfc38f804b000e013439d88ad116e11cc6ed8343122a002c02580c3000d002e00587510f1e14b43b4806f00da072c0258779009a16442f548b985f2379a3b4c52d00161da43bc806f00da072c3a88795009e007400d804b009a01c42f5818705ca0da448d894112ea030c1e48cdc8ed3002c29685a90ed22612407cb5b137a43644f34769934a1bfc4c690d712e116ae00e801b101d002e4d289ad0a5a002c3b488b90f1201bc039859f0b022534028804b120e0f3c02b8b9b0b3a16aa483c8b90f1201bc039859f0b022534028804f0b3a16ac33f89070e2a17ec63a4907920e141c4b6896512d238dc4af490792a625244a58e37128922e63c4806f00e6167c2c0894d00960134038890706d2259c4c083cf11722494199819b032617aa45cd6b9076a22e24c0c04f00961a0416449678f12014402586471736394a4a6c06d00a20ebc47d8907070e47e44b78e52920f014402686f51a391da6005859f0f120eec4838769124b5ae445cc97d0ac222e438b876b11c62144491c9411bc624d245cc31b12a51da61d783bb2d72196c037804f003e008403880730e220bfc1ff83691e7a0ccc0c994a3221a51ac12986e70bfa22e44ec89cf12921da4492490780161e241eb48fb8b3a16ba45ccfab1369002e3c9859f00de01b40388073001600841ff90e88def01bc036804b009a072c1be463da9262502296c04b00a2126c4ba852d0c7a22e402589071a1e01bc03680510096072c47d85b30ded241e0258051009a241c037806d0362248a45cc051009601344f3898113be241c09d894c8c7b14b4028804b0c7a1bdeb3194348c7b14b431e8051009a15542a589848c7b2644b2d80510096598ca1a855d13fa22e44e3452d8f1e167c0258051093625d4b5c8051009a01bc03985810a96012ca1a897d0aae2612263c5b1200a16ba115c04b009a17ac20a932d06f5080e329922125ed078639595d88193390c6da81ab1c11004e913844d200a08ac39786852a96080c0f081650112004c24d80c912cd004e10181e102ca489ca0790050456004c31e84998e1e0c52101d22709c2503c29684ed0dee401439786852a9601f40b784c70932126c31c8d4f04063d52263c4e10dee1bb4913900526f62e5435e86b3098e16843b1819706f5131e9e782b5098d3146176967900e92bee75191c883b31cac0ec47338e662d6a02dc05b15f5310e2ae90c510de405c42d887926224a32620c55d1e9930067d488d88ce7597c58945e38ce6178a5d8cbb105e52e0e3888f7f0df91c9e3f882a68bc71c9c0fd85e294e32a1c5568355168922366289406866b0cd4198424f8cda5302125c65d0e9a093c12547f3911a166c3f9488d911a0e545388af38b362b7a538c88d072a2bac446839520de469c5c288d510a2378c5514a018cea030c5c149c9a1ba235c46788d910923d6c3d0916a9223092417194812542417a446c82b1512217e2cd8c92905729fc5498a910dfe41bc8c391f08faf2a142cf8a9288c721c447284630b091ef60b9886c8c130564073906c86fb0df453886088f7705dc8f8881915e51ec66d583631c8d1ea617f83a924cd1e3670d8e5880834f6402046a1903247c229ecae31266288229cc0b500e9146e07a81ca86c30efc574432b9c0a36c40db8cee86471c24269872305f2217a190c7490cb62e4218ad3090a724662145c19f05150bd6387802f07fa37aa134c11322f9005e087814328f20c8a003c00719fe065c0038cff0342013420a4007800e33540cf8016842342cc03a4017800e33540cd8c470f1a33dc0278ce3009a32d40378c9f04d2336c1088361193e013465a830b002e1f1c41a804f19c609a466d878d19ee0c840a5800719aa0e440288d0b00e2)) (q (ReplayFast.packedGroup 6 0x87610e8ac88f8b130c77d469f912e20fc327846b0d3e02b416592128f6b114c45684628e4f046c34783b71f7d1ab608d83b70eca1a3c7df411b82361cca1d6d3bd26010e866b28f1685cf2cbc5c28b5080130e8440d881d0f8a1ed40578009011a049464d405180a2390a08dc8ef0eca0eb41db866305ce0924a40811b0d5a065425d46ad8b3a0edc171868123ae092472e8f4882370edca4080bb05c61a048eb92cb0492198c3a483d720463cac9088f9703a61b2495093b30e16332c19090910236045c0cf85d885cf23e4477876507b60eb41db86630e9223cc2ce824d11ce17446c6872726c21bbc0be81951be20a3417486bf0d5a0b9c71994fd280123ce477859f11e523e6477876507b6167c81e88f38b3a1d946bd8d931e26141c7fa8f0691df0eb41db94832d21239e12691f505fe0f6c1718f48919710048f78b088a0f2aac56f8507166d0cee19d8b18875b421c90c8b692c3a2da490c83b70cc62e141d68173053a4bb492187930eee2c4c31e886b16490eb690c88cb0f260eb455a871d153a2c4c7c1910f29d1232e1db8f8e918f058498048c581e6266a45bd22b0dca0f1c8de48ad88a612cc82a44038492100a445c8511bc52226176807480271064009450b8a1638ec0718c6890a7190431d80f31ea9203e17e83708fe3405c85444d590a6231c26a4007800e2e0a125c00704950eb600383ac85eb001c17a4321800e0c823b4c0071e591c9e0038f208e4b001c73d445d800e117213ac00704e91c7e00391d28def001c61646cd800e36f2170c00705c11a8e00390ec8977001c25d463d800e231230dc0072d7917ae00388ee8307001c0c145e9800e251a23cc00708f1175e0038fb68b57001c805457f800e400a2bac0072001156e0038ffc8aa3001c5c8452d800e2752265c0072825131e0038ff288e7001c97c4405800e347a201c00718510fbe0038f9e8797001c7c643c1800e3dda1dec007170d0dae0038f6c864b001c7af42f3800e3c9215fc00720610a9e0038e9c8507001c7494279800e3982115c0071b7d070600383ee827b001c6d04089800e3612039c0070aa101c600388ca805f001c017406f800e0222036c06d0d463732036c5e91b11015e13c8ed080a3402477b404f9e4616cc78f404b80963782026cd691f41012e6ca85b31bb5008633e8648803b19a4615400b9e9a593c79f40078016167c0038941003a025c4eb8007001616744a0801d0782025c58a90bf13d50076003800b128200744be895b00420ebc1dd83cb29de246a010c0070b3a25c485f898c803f3e143b3400b8016007400387650f1e01bc025804d2602105200ec01d0b2200740b9801f000e1d9402784c7000e26344cb8fff0e3e25f48e5859f1359007e0108006803b05cc003801f003a00861e68940803b013400380510042152c4c2801d131900862aa8007001612944c885b510f258bc4c6401f801601b40398593098a37243f8401d8e42569200dc4710995001e00389b4802b0ef47e14007800e005400f800b00de01b4028801d0036012c026807309961c9c4cc8779030e072c2f5401f80de01b40e5800b0f120144025807100e608ac192899909890056003800b00de007c038801505fe0e9c02b86b70d861af41b48f3d1dd60084a35824d29460644aef40219dd6002c01093a0802b015c3c489ad00ae002c35e874b00de01b4039813d049a13147188014827b01bc02b8789001601b4028804b00e613144cc81cb045626340b9893512e204f46c74015acc6072c00a413d873223ca00ac07100de0da4025804d1cf22692003c00b00da01cc4da84c50016433c03793e500ae014402589990016196409e859f2cb6433c238874b000e1294141944f0bfa01d41538ca7038208e400a89e513be277458589e314d2194cb2f90d50dfe159c8d385691182235c39d883f1b6e087c1499542802b1c9400a880f13f1005600a89ed13d626ec329855d1f3500560258007009a0afc4e3855d002a378215fc04b000e013c02690c510e2405c41f88790b7216d40e1815b057e156c33295432106298c133892c854f002c02b80510096266432c813d0b3e0a0cb2d944f00ea1c3c86786890e9640946e494570de60a9c1798bed06d631bc47c890311fe23f4621890e86d7012c02681a119090bce14381a717bd0a9e005944f003e01c42e5851d2392068c0d295df03e90a0e028804b1332433cb2d804b000e1294028804f009a07042ba8f4f057e0a0c15342bf93f227942ae8a04854f100c58542838506277c4ee81b12cbe4052141c13b129643644a841c193d226fc4ff89e121b227f209ec13d0b41015e3f8800a802b16d443d8ffb036e4dda007c14f0bad002e005800f135a197c1b5400f802a26d4007899d0c9a0a0c02b81c113190a0e382870712fa000449a41c1932200544da800f133a25c44e4856512ea26142d182a680af013c264934d0baa25d44c2871f200a265a00ac00f00160054037806d009601340e58c850b56105200ac1c100ae005414182f3057e24ac7f5892085e70a0c0e080152cb6012c17989f1080a273406184ad1a011016b2d89f1054e169c2d489e913c226fc03c89fc85e707044a08015009e46b2141c1c100ae250400a965b009e27ec8d6892e83830f4448d806d00e20f44179806f0396013c025804d000e391403a4015933a) (q (ReplayFast.packedGroup 6 0x5cc27c427583b22cd413a8b3b075e0b9c7f282531662196c13a8b2f15862a1459b8aab079a48941bf83031102238c2aa8c770b622c6c42587ff0cea301409b88cb0a950c0e22784bb08ae116c0b98179005e43ec9b042e784ea371c5988b3b150a2cdc7108a531556385c38186772b460be47148cb711c631dc2fe87ff1cb60d1cab28b3284eb07641d79483166907660268b2f05ce0764abb8b31037e2874529823b2aee294c33688a9161107661d78303037e1a3c17682e704ea2cc458484b303b20d8c6e38eba83b3197c38582ed0ef21dd49b094c514ea53841f483e503b20d8c6e394c71d7201fc93f430385ce2cc459783d104a60ebca77838726c205cc3778b090c9e114c259858910e220fc23383f314e909d613a826085cf2cbc59d8b3116120a1633487b484eb0ebc8ca42618d1e0bb403a81bf9b8228720bac25902fa0e2a062c3810455016e062805b0f122b942ce8ae30b3e2ba457588ef15bd03165768ae505ce0314571826115d61bfc142872d0ea256cc2cd8adf0ac2431c56e86590a5903161308aa312b2255457591a711b21e8446787d1202e235442887ff11ae20fc37f82850e5a1d44ad983bb0d161d2c148845322e6430c2c48adf099e1b940ba8359018a06ac7728a7f245e0c0c18081bf218e29a456e84a504ea032c3b441bf8aaa16cc57d40c58e3a16e42db84a7096a12bc2aa854d026e06fc1a480c506ae46ca130caeb050a16942d48653234e098446b88d5119e2364270883f0ffe405c3d08add15c6129cb3086d92d0a16e42aa83f3035e06ac8e48a7f1dca2a8a142c28515c10b9e3a8879500b50a76274817f000d0a16575851f1f16469c46a885b1546496c579426195be45cc571405b84c22bb42ce829d15c62a8c22984d90a3e167c2c296b900b63d82130caeb0ea20df4173829d07360c9c8a98ae7053a1c6c329851f0aba469c1428f9b11b253ac30186050f4240442da8f4d1bca12d42bb893b1ada13d4130439b8b4e0a1457b437d85ce0a7418783278b365ae2187c6ff0aba431a173caeb15da0b9c86c829c85cf0a7428f8f8b16050a76173829d1f1e2bb2173c29d061e0b9c575430f8e662c12173c29d05ce2bb42cf8ade85cf2b8486795c3053a158417383b5160621ac57c42e789ea0b9c8ba88a106c62b8c551880914fe425c38e84a706aa0be44378c0917f50b9e1b185611e020c3c4358daa853b2bac3458ae12b861cb4867878107762b948d388d90f42233c80b88d50ffe235c41f865315c62a8c56e917321865984253829d208a5a1456f84cf0aaa16e457483f3035647247728e6285931c1c37f8a9100022da214ec64f112e042469e9524850b1bfc2ae90c715b907ce341874b0e5e16a420c801320ba2e5477f411b8c9e02ee2598978814f1a14ab5404d809a198c08d868f014e1e4cafa40a78cc60edc08d868f009a029c05d87110be207cca5e8235050904d62598d92817701340f9804d0346029c1db811b0d1e0cbc69b85f0814f1a0c026874908061a0c39583b70cc6013408d868f0b3e1d2405380bb0bf64ff48bc40bb81760cc41978f6f0df6068c19340bba8c232b414340a783e6013633184d50e4e01343418faf076e0d8c2cf96b9049a3fdc2ce811b0d1e1d2405d8e3502e605f40ca8df1051a0b2c3c1813526c237b42d694fd21d231842fe829d014e21c443f84f9172642145c982e71de9029e44b880d014d0a766d58dc71bea4d0c34f8b14826b1a0c7d7872b07a20ecc95e848c8177198c26a8727009a1a0c7d7872b1fee167408d868f0b3e0edc3a4901922a61e1c3ae80bb1be23fc405c8195257a4bb431e8bad13a102ee341872b049a3fdc5d8924f017603ec09a828d03524af41d987ad200a0a82026c4d50e4e0edc1268ff702361a3c331804d293a0a340cf81951c6a53c4927939302820dea026c4d50e4e0edc1b1859f2d7209347fb836d02361a3c12e87510e920a74abf9583071a063c0ca81931be25aa41168243249e4b4c0a0858107ea29ac02683a300a2291463f831100110136347937d009a012c8f3839b21590a7626a87271f2e09347fb83b70cc61d2437786f50df60c143b1829d0f5a06546f8837d0d161b3487382c886fb13541db8749032a37c40c786630ec61c9c3d6859f02361a3ca6a96b91fee090c927945925a60504af8858709660df214ec6630b3e0edc393811b0d1e1354a6a87632d723fdc3a48e3529e20a747dd87770b0e051c7eb863d0966113c2618a6d1f66415443f8a17038616e227cd2090b12114c58444d589aa1ab45b884d50d5a584a26ac59f09aa2cdc26a859d0ea21f5c08d859f2d722c245978079165a1cb456f84b30cc61d2438584f90d16475ca86881b02ee47c470f88710b5222b43358b1a89f32c2417d881514a513562ce859f2d72046c4698d9311ce1354571807915c11356331859f0236234c4738d932d7212cc2ce874711e62a2459e82fb0e161c6c26884f90c4a1352479c11b0b3e5ae4477c4b31789239e6c9864f2d7212cc4bc859d11ce2f1463148e795ce2b8c5c2874509a64d0c56e8a7f0b52489c00985fd06c62a8c6fd8c0b19e1234e58a8aeb0b3a234c5a848158cda22b440a921491a7134c2cf96b90236561c43888ad0c56234c55b469f8966114c33590970d3e21c240dc11b0d1e167c1db86631ade43a46b18d512425) (ReplayFast.packedGroup 6 0x11400b81ab036206cc5f48bd518265aa45ff80e700d2084c110821917f2307c5fb81d3057244ba059cbef012b01940c98be880cb00440d58be0808f068c5e84037904a00e40238065183613f401b8bda80cb20b43f5805d10461ecc4108825007200445f08045002e170c2e080951832560406b80fb01de03d40348bff17aa2f44032821f043202cc0468bf918062fdc12e8797033a04145ed409582de011c27a939680bb00445f085bf086210bc21984271836306460f8c1702de03f42a2871f1f4e2fe46018d2517ed011e41087cb00222f8402392bf17b5011e4128039006f00445f080450b8617040cc818917a22fa4047810b0f2d0046301803704d22fa40838011182a005c2df92570a3e011c4198c6d182e14dc60d84fd25a2089a023c03704d22fa40838011182a00e42e185c1104e089c60d8537182e01240aa403797de00dc02392c917b6004460a8017086213f40ab8827104221843e5856b27b6147c8088be8808f4b245ed8011182a16fc0238c1b086213f40ab8c1d104a208441887cb27b652445f4810320222f7428f8e9f182d011e9648bdb01ee30640088c15002e05942249075233214dc0818c172d4e0172008c0951832011c0088bef01ef16cc01bc54d1835004601b8be925922f6c0088bff02c245f40878c1f025203dc60187e30b961f1c0a1410fa4ae147c0b0801117fe025460c85c10b7e088421b86970c16223c4188c1d0816392c60b4047a592025460c801117fe16fc023816122fa043c41a87e301ee307c11084370d2e182a07bcbdb0252300c10f81e301ed043e023917d02c200dc5f492c917b61f1c0878c1f0252300c2e58143a77e2fda094d3e90b960182087c865008e495c28f92c917b600d40088bff012a30640758017044210dc0a6856f1835011e0088bff002e2fbc02387d92d91011e2a6882925922f6c5f78035012a30640088bff002e17042df8c1b086a011c60b81430816300c28f9336808f025460c8c1b086a1f8c41a803725922f6c0088bff008e147c99b8c03043e085c0f18c1f01ef172c5fb404798362f6c5f48107267e41ea01bd2c917b600d40088bff012a3064075801704d244649d8901117de300c60d851f0b66087c21a803710ce21943f2887712863f040f18217182e011c5fb8c1f05aa2fe204acbcf012a306c2219075062a00ac28a83fe812b110c0088bff002e043c5f7809501ee4b245ed812902c6300c0a18c1707ca4ac460e4143843e039c024842b02863f04836851f0f8e155c0a381032921050e2e085bf0856190a094d2c900de422c07c81a881ef00d40198bdb17a2057c07c806e81bf0f9424285c5281217b40eb90a50c910256107808300fe043c5f7844300222ffc2e185c1211605040a292c917d2008c08181150a3e2f6c06f80351806186c6a18c1f17f210e402380f7217a2f5404a8796821f110c0088bff002e170c2e081611f2209a407e820f17d2495c8be92c90a3e008c081811517b600d406f8c030c36350c60f8bf90872011c07b8bd501ba02547e940f78b8650542068c1681bf2f6c011820f0b7e037c60f82310a8a2fdc5fc83130fba0a4414c80cd17a9037e5ed80230a3e2f3c2e085bf0872085c447889110621f7c20581e3182e2fdc2e7853e8023004457e8c2080bf08cc28b4037802e15ba008c05f002200dc28f8bef1832306c2d9843501d2306c5f7801710c615ba01bc05f17de00dc5ea8147022606b45f44037806e2f4402f8bef013226c46098147022606bc5f44037a6ca017c0a380ad283d004602f8bef2d4a300c60c80170b8617040b28445006e307c11a8c49057e2f5407b804317a200cc04680df02864d940818bdb002213d42be40df8a66307201bc16501d2005c2e185c1044610dc01b8bf7045a01bc1fd80f717aa2f44021803325c202340a696c10f2d00de1118037029a4f4c9b28be917b64ab40f1405fad4a300c06f8c1b088a17a409e814f183e09cc1168bf917ee466401b85bf021e053402f883681bf03ec0b096a51806306400b85c30b7e10d421d812900de2fe41078235045a011c60f8bf7042e00dc447889510ee01a43f3832d01be07fc5e88bd5052249da21dc43502c217042df84470876307c60b821727fe223a301d2c917b5158e0b1908b035115364758c1c8a2f110c07f968c844f10c40ab41e38b860c4c0f142178b7e1cdc11184390c19055e2e084fd07f105563cc808f033e2f420a7c2270279053629b8c170092005c087842d2841043e2e085bf0a3e14dc60b842d08150196109821717fe17a460f4017829e2fbc0a68be102a62f6c08781591806056c60d806502922f3c2e085bf26ca005c95c851f09ea145c60b93cb1829053e0ab8c0302aa053c5ed92c917c1055e0cd8bdb02962f840ab8c1b179e0d8c296c711062913e60cc8bd089ab06245f441fd83fa34ca257c14b006a0114215943086831abc1a0448d80564eba22dcd55035e06d465c43f584824c8a1f4c8d711ca3a5481343b78c9e39ac89643b38cce4c721cdc3c308aa05dcae486e10da61b6c371951287030134516437d85c60924af141238246158c28143578f223142008c01127290c0e27383070df909d62cf81d984ea07641d487111c822cec13a83a9165e0c0c4398881077652b470b4303965e09d41d481d90e22390427c81730f5107660ec8b3485cf)))) (q (q (ReplayFast.packedGroup 6 0x87c7e09429086e042c786408d8892044c707800d1b8606dc0468f1a82273c6c9819463001a09c2087cf511e39012667a82b9009201d2070c19b01c1040e0c58e0e81ef047c78640e19ca2064c707800d0356370a02fc1ab1c1d00360068f1a80b33944070813d190501261098ea4801b23ac006403981ca39543d58f0d09ea4d5a006c00d0072012464180e5118e3c5201cc039190601260cf800c8073017c7738f1902ba0164707800d02c201247878543007250cc9b2802b0206355c9588f15016601742328f0d01ee041c3d540b389ea4ff4acd404980b2383c019805f1dce3c640ae80490856043c5eb8fc10f4e1ecc3e388772716097405992c91aae566c9df95371d060c2c2e59363170a3c7475285dd0c1902ce02f8ee71e32057421580330092043c7e087c700b2383c00692b30165043e02c8e0f011e017c773800d02c2087c11192c9020e3b1478e801b07823c5202fc00d285e49f202cc18f0019006e786959b21e9003600d901100364d94728800d11d642b470781ad19fe4de40d4400d80364cdc0878f0f003639440898ee702b2050c78c8039029a124c9d38d5925424d94786959b1e2a320c02f8059001905360878f0f02863c6401c8e510036044c2a0936500bd050e0878f0f27ae383c21f801b1ca206b49db848d19fd043e475801b26ca3c642158e510092006c089933700bf355c01a8e511e32056c02f959b20ee041e773821b021d017e728803502b641dc7738e5102b607241ea899480373944089851f0a66150c78c8f0f02b6012421592c91aae00d402f81071906006cb37835e821f043c741401b9e3210ac0248e5102b642b40a18e511e3242b47738d5702b601d400d821f2256410ca3187c72b364acc70741439dce355c01a8f191ac603fc78e95cd04461e9c92288772b3649fc347860e820f4b2429985431e1e394408390ad26f233fc0ca81ad1c1d041e6ab8f190856147cb37907b020e050a02fc14d0286017c9648d570a663c642a18f0f0856147c083903680bf308c30b8711029a058c9648d570a663c642a18f0f085601247288113215a03e423c81951e3a383c083805f00ea088454b911709ea566c0158d2280bf058c07c84791e3a355c02f8d612b360874741414da592158a089c0e901c2036c78a8c8326f233fa046d44919fd00e621a806525623c5200dccff1ca23b9c03a81ad04e23c6c707808d1d4a0a6408993b71e3200cc67f8541043e39440ac80e721162f74042807d1e1e10ac01c90fd052642b4347801a811b044c9db8f191ca201d404680ad0066087c073908b17ba3c3c5eb80390f6642b4057890114162e52034c1510a463c3478e842d006601140a68ec507c615b44128821106231b44e285db0bba18142388ea500d24e9406c8cfe829b10b401980e304421e9441383e282870654707413d984603a407380db1e2a3b1467f929504de09f4a0d412986861f4c752410f9dce088c085c5cb1e3903de0248541274e3c3a07acd5703ba3b9c84c92c7209d035e21f852f0af102ce0cd8d56812b063c7074065885610c478783e51e19017664b92b2808f1a3c5ca4039809210ac3044037845a04f200bc44301f20acc80693748023005c01b8c15088600e45f780fd098a11c40328c1b00ba00445f080b317b6041402380450b8617042df819f17a2025460b840f10661e6404780f4812b005c2418c1c80cb00dc60a850f006e305400b844300720a3c5f7405d8a3e005c01b8c1500222f842918c1d023e305a00bc017008f00d4019804717b5005e610801117c2005c5f78c1d00ba16440d98c1300ca30642e085bf0ef25abc2d784710926147c60b8429081e20e406b4065802e2fbc008812917c101765f48065002f00dc60a805d1836111460c801117c2011400b85c30b8205bc0c78be90216067c5e8803301ca023c3cc87970f8203dc5ea80ef00de083c04a87a517b610a4959933f182d03de00881b717c102562e085c300222f840c78be90216067c5e88033008a023c3cc87e91832039401b8c1500ba306c222801700fe083c3d280f7086e307a02ec01117c202545f7805d020a042c26a8bda80bb306404a8bef00ba03d4087801117c206e40db8c13183a2f5421a8c210fde300c0088be10ef2067c5e880e5001e4a0c5fc410f806a00cc27c8bda80bb02545f7801117c201745ea81b701eb063c5f4405d80ba307204acc19086a16cc04a8bdb183a00445f0803501ae06c45ea805d002e21a42b7405d806e30540088be10a3e148c9d38c16806f170401b805d183610c411383f717b603d402e8c1b006e089c5ed819b00722fba02ec0370b82043c60c844902862fbc0b7805d2d4e0fe202ec10f183211240a18bef02de03f4037820f01662f6c219842700ba307c60b87e90e3e3e9c3ef8c0303c62fda0a1c10f00723062032c06517dd043e2e08037085e0fdc2328bd1021e067c5f7410f8b8200dc21783f708ca2f440088be1032a06ac5f440b3833602ca07acc1908ca011a01cc01117c206ac0d88be917aa518c60e4037807200445f0882d104a1fac01b8bef01ea10940338431085e10cc2138c1b1832307c60b810f17b603dc079812983622f52087c01117c201142e185c1020a1e5c0d8808b282a2f5207bc01117c2170c2df816b0bae460c601964d17f103d601b8bef104200e406bc01117c2) (ReplayFast.packedGroup 6 0x19240fe815503ae049479e41638e9e03f417f838d020a1aac35b85e50ba61af43c78163097e01bc0eb806105c2079c19041638b26131405494fd010e064c016946b066d03f60b6825307b604148e6908b04a6019c12b825904f20934323816328a206040bc802f1a5e01bc07e84c10b62247451c8a451a52099c6e2416385fe473403f8087020a064c0b1833680c30444030822f066507c614d8ce1052e33aa0b6c2ff01fe074c6c1416987fa51aa0b1c1f100dd04160b48253020a019c0ff821302da058c10341ffa2ca05a60ff82ff071a041404181e30e9e3cf4092813102d21a0403e80850666058c0fe82c326b20a54855854a83fb518c05094150a9505a6340900524763aa436082c2824b3ef41548a0a820b4ef417f821302d20cdc0b1816d0d6e1af436186ab0292078c185874f06da489c3c78f970ea2167c4558f4903b231340d4821504a60e14033891d024a085c0fe8cf9020a36746548d7d18a5049609282179a762e140ab412583fa33e409287c9103e0e7210ac74f1f7a4f3cb4742138262264a108c1330b41083e0c9926683c70bfc0f1833302e20bfc1998337045e0da20ffc3db1f79078e0b58449026616020ebc229044a0cc20e9c233215d07261169228833b3574474415f89c2337a0aec4b3253d056e38b84d31126430a0acc8d511c645220abd64b16e1055631a8d0682a33b046d383451d21053e0cf915c829b393c1c6414b9b3216820a1d407065d00863a58020809f013c72b413d8cba0a32094c1fb1621049e2c6898e82471e2c006411f91b21c6c2ae8fa8822b410440c920a822708f41cb81771f26280c1bb88730dae23644e9410f82ee4974085cf93119e405c50141078eda2384408888110e622da081c2cf05a23f0207bc2ed042103d61dc907d001903ae2fd94990be901c62c6807081d31ae415740e581a619fc7aa40e39d4e3b2414c8d0481c311443a38241235619e444d40df8e12048a06bc74d053902ce3a38bba814f2efc5a14095877e1eea02cc49700b10236381831680831794020408b805a029a034c74b2771019e322885280cb1d3c181401380264cc202fc7450fb501763a288b080b303c4661404982fa00ba022c33f18d500de134803680731bbc48940378712009e183917c803705040a284ed022a337a007c48b22b6214c9e7400d801e0164007800d1b86006c67f80d9036e040c641401b9e36067c0078c23190603940718f1506823b12007c00f19fe00346e1808d04e1003e78d800f1e32006c212843528923c5200dc037001e0124787805d1e2a42b40c780ef1c1e006c238819f1906017c01c8037001e3c640708d57001a370c0338105029600d402287ab00ca0f7c144401b81de003c0068dc301c2355c5e592a1004e022c641801b00be0194033c20f020e05b40374065820a052c022941880bf03bcae3405d801e3c640068dc301c2122495094491906110c225959b00d1012601b800f001a370c0248e51215a518c02f4049892603bca11912917964ecc64191f31c1e028c024843d289101260068dc301c2355c082814b008a308c78a8039067219249fe84f50b8a173408787aa8073003c0068dc301c2355c0a58f0d2b36119402e4037801e3c640328f0f01c2355c01c8049001a370c0338e510356383c13881b31e165aa403a8037170a12ba033c09500ca3c3c0078f1901c2355c01c80492b3600346e18b85095e06dc08387ef19fd019601c80e1001e02cc024c00f1e3200346e180e11aae04140a58c2320f6049c21a8431087210ac03287c11e2a3c3478e8f0f0b8a1f3424288f101be3a941a283431e163b9c462871f04e100e60078f19001a370c0708d57020a052c022851f1e36148c7878049024e1f1c01c93d5274603dc78a4039801a370c0708d57020a052c02481270f9621a40078f190a463c3c78d851f1846019c2b880391ca2035c77395cd043e08542208ec51d4a3ec437c823f05461aa206bc0d71e3a088494c8ec481af00346e18441247a33fc046c1b7012901260078f190ab22d6a01cc1c3001e3c640068dc30a463c3c78d8271035606cc2498e0f1e16012488040378426086475287d31d05003e78d8039031e00e401b800f011a3c540068dc301c2355c082814b006a39441389459220201d424981271e1e1f1c4a1821304323a9495e8e82807300346e18e0f007206ac72840399c1e00dc007808d1e2a05bc0068dc301c2355c082814b008a06dc67f939323e6414c3f78c83092601d477380e51e1e087cb434037801e023478a800d1b8603846ab81050296011401c816f01ae383c0db81b919fe3c2c82987ef057201d47738ea51af203ac1a187ab024e4ba421280370f8d035e0c78039801e023478a800d04e200346e180e11aae39440748291020a052c02281270f8e1f0c0d987f50faa3c2c0e482ad057201d47528213152e12e416e400f801a370c01c8e5103663c2c13881ab1c1e5aa403a8f1b011a3c5407484f501c2355c082814b006a01142bb91750a3e14bc88f8f0f05220ae42148cbd1d4a3c7400789091dcd00e60b784f5011a3c540068dc301c2355c082814b006a01140c7819f1c1e320c0db81b901ca3c6c67f8f0b01ae414c3f78f0f00ea3b9c214821f01ea3f0401c8e830f9e147c09488f0806f00346e180e11aae052c01a80451dce426401b807501d6)) (q (ReplayFast.packedGroup 6 0x57602e811d0e5a0014185804d02ba16942d4859f04662cbc5108b1f170a194425682358b7625e443f8b4d112e1a0c2088fda84670134381822f170a4d0c2db887d10a2378c554422f83b2287456f8b1b0ca20bec0bb8393047a19ac22a93830dc21b6c2c5415d861600142cf868f02ba1fec8c88c0f1dee3bf4259917a82bb0c2c0ae93811c850576347830b02ba08bc2598e431cd24dfc266422f96122e14737415da22a390a08ec11d0e06167c63b815d165a167459e822f0e7a23047fd8f5d0b0d08be38e8aac82bb00142cf871b18ee0474381873d11921e840ae8586823b167c1858a710aba0d540028aab1822197c385811589ae4c3202fc11d1b0e33240de8e3e800b167c002908700ba1e242ce8f8f075e3c4a002c05d0b0600145c28c77166a076498b85a9009a2b7c58d8a1d05f608f41c98455022900162c1804d045e00140ec8a1d15be0bec11e83932416205c43991f116110016185836300ba134c3c4804d0e8a1c0c11988bf00be16144378005142a3e3c7d683af1545001638183550e3a253c39f8c0d181617f42bb9175000a16a4450405f8c5a59cc22990cf154e017c58542338e8a405c8618585154e18b44ab423189a61d14381827b0a0618b4229884f12ae2a9a117c30b166a01345138fad15d20d8c26987450e062ad454e82f90e3a189c49c885d1626303476f87be845b06dc706421d8e32087202ec05d2c2504c62ce8a2080bb1674098804d0a7a01742cf8adf12662872098c1310b3a167c5978b8506fe2aba098c58304ea017638b870325e62e1402e830d026218a413d4229809a287a113c6811e6508963348eb10d31087e1768dcb00e908762ff83b2843700041b14219875e2baa10bc8510ff2524ca6d808c842b0f0c551405f85f2017a109cc811ced08464048b1a807b1d5c3ac86d50dae188c01e8376841f343c2d98d12814f029c03a41ff85f61c0c45a41fd9dc61de476e41f180b629320f4c301294a07a419882291e7907be33684b68313000454440e3953207c40714183874e06240c141e38d163f620edcd5508b638140d68cee83af32c46da41d39aea3814a7a8e3e8363372c8598665014d047608e81b11d090646704818599e606b4721418385fe58d20b6ce0919e606dc6da4169837e2cd20b1d39305c64a520aac711063e1bf20a6c6911bb214c40d896a91a1d015e02b8e3a82972e14380871700ba134c97982f7228e0d3c199884f2a5d015602a857682631c0c38b874309a64a2c6e8812b8dc21b8c72f4125896628ea020c68d00810446703859881fb0bcc88940f98d4a1ac432440ab866208dc79e409b80c2026c7088fbd08c2352204dc09b26a202ac108819300e30bfc0c287110e9e0e241c692ed098e191c038877b0df902ae9a8809b1156084204dc2ff0666074c04d957f06d20e94a83409b85fe0cdc04d838d04a609dc0d4409b85fe0ccc0e9809b29ee52b4a83836881370bfc19b833326a20184388874f2d52446405580f9013614ec2c885b11c56351407e8c910b961bcc8e440fd8e9e1c4417f853b18e62fd42d88c550939026e17f809b066503e617f833303a6501a055c2ff0666319c04dd1192d523212030c0ab0136002403080f903c60bfc3a7800d24ce25ac0ca8c850d5e35648ae8c8f00ea002c1338a1e81bb3ad45a3409b81f201848b385ae8013018407c800911f61e3a004c0ab0d6e1af436180f903c60c2c004899326ca02dca7c8e750d260ca439b89a3133e0994073809a816f1d3c85380f32036039204dc0dd19a1002603082ff041e01843c7875103c602ac07c86b70d860bfc185874f06da3d2462681a920e249e493a84c50012039412993ce8013142c5358d29148a0ca4133800880c301840c080b680c3026c07e87731f7a09643239361239a53dc3b886b70d7a0bfcabf872b0de61c4472080f903c6019c03094571fc247242d04061a77a0494017811100c20da419941259a5e131403f8f3d02d2168207ec7111c8208441d2809b05fe0ccc93c83372afe02dc39586f301f253fc07e877b28e23ef49b0864704b256e42e583f102f200ba07ec09b05fe0ccc93a92792afe02dc53380f90e5619f40f184c511be0bfc19b87111c8205e42d0814b07fa07b401740b781f2026c4b580ab05fe55fc1c4838d0ef6019c1bd40ab85fe58d40989300813703e43a7871105fe1bf409284e503c60534192836b1f7a25ac33e80fd2afe299c04d9025016e4d640558074816f11fc05440ab8e221bf42729025059602ac35986a7194e02a2055c2cb0cfa1964363409b81361c4437e84e509ea0c2c36186bd0ef2174c054847d016e04cc8c58a65231202ac5358c7f0d260ca473a8221087204aa092c74f0e220bfc37e8125029b16342779025098e060c35b8597004104963888e410b4103e617f871101f23904866815f0b41041617f871106624a040aa40fd85fe1c4479781c103d258dca5240f9824a03f47de874f01f2526c1ed40f9829a049417f80fd071a0414361949f2bbe07bc07c819100de49d4199412585fe03f41c6810503c61d3c0b184c1024a174c2c985b106ea422c2a5416382c60496092814d8c72078c17f80fd071a04148458fbd08c21d3c0a69353214a152c23f85950b6105369a882ff029905560ed817d04f104963a780fd26b20bfc1c68fbd020a078c23083db2116) (q (ReplayFast.packedGroup 6 0x37c38a8da915ae1d2c0908b8911b21e841dd8f7d119e405c0989377159656d45d34121872a2e2446c87a1119e3e1c80b82fb06e222bc8ed8631149628544518acb157a44845d78ac081bf0e545c488d511b21e8417d874109a21c247ac88b50c5e187c098875a8023324c38483951712235441792650242140426880df063a1d0417d885110b6147c2bb85570e36213482c94dd09b63b1c317861f002210cc1ad812f0eb504c60d79252825f170c0d381a117a62fc40479520824b1bfc38d855d1802580208ed60111ae225c424864d095a4d147bc86e112b904563a5837b19821dcc6b94105800a319207bc0051ee22dca07ac00501e902ee0028e7c816b00145a3407988a22802026c0050f2203da016c2ed0a71001605a8105005a013403c8115146e28d400287892c7a283a03cc0b500f20414016804d0176289a08ac105005a01342cf96b9022a04747f18a29009a16740028b85025e284a08ec0b5005a01342ce8a4316d204945e24115816a0414016804d147e28f40028fe3142102d605a8115005a08c208ac02d009a000450e8001023a5ae4016804d022a23bc5144115805a013450c4079805a01e41144105823a0414016804d016a28a45068115076a052a08ec02d02610456016811c820b0e04016c02d0b3a167c59781d9047d02ee2d49316805b041401684f50b3a3c4a016c079020a59bc0ad84f50b3a2cf45868b510cae08cc5aa88f5163e04543978b4d01762d3c3d483b500c2196c3a4817902fa064c2658eeb005a115c20992790aa23f944b7415b8b3a02d454440a785da029a097c86b15050416082865709ea59bc0ad812f03ce08ac10e8f3709ea3f8c05d8b7c8457056c0f38fe3025e59bc0828079045608ce39681148457195c5a28b4101762d0a0f3c10502b6079cb48411589ea0452097c1052cde056c0f3812f2d2213d47f1821d11de270a10ecab7012a2baa097c4f52d22197c38882ff1f3a0ea4abf872b0d0601342ce8749043a4bb41418e49054254744c4812f0c26462493c8fa4843b0ea417f957f0e223e741f6817902fa11ca0f3c765217e4e7c1dd83a924c6052cb25415b816a59bc0f3810502b62a420f3c4f503ce02d4119821d19261674803948283cf59bc08284b3016a2f1454841158cbe1012082c10509ea364a082c0b5150201e458584f5020a2c641d7814b1629041617f8711075e2e04026872d1c82562466f83bd050608ac17680c7030605f40c9810504f2264c0f3940706d22e5403a877900ad01e6399859d016a01e42cf8a85192a21bc32f870b09ae2a4203cc59f0a3e1c441da811500f2196c720833b18ee4314437901710f216dc127825709ae2dc212bd0c510de216c39090bf036615ea127c59d03b2141a03cc59f022a1c4428f8c7700f2093c862886f202e197c26b887925522da2127c51f0b0d01e659b8b3500f22c2211fcb0915be025455541158e2216745978b0d047e2d3c2ce84b30aae2d4432f8114847f16741da8b510b3a1c447208b550e42196c59784d711c61dac7f483bb0cee295ca568d90846b195c169400f801e0af2119c0b5151d08c60268a0c824b28cc0928a2f095a28d2117c3611569087605a8a948433059497842018f1e1cb4ad941f38c3206042c782f2837f081c8808cba8263013409840b5809a0014185874916b628a405a859f0b3a2cdc58a8b511eba21c432f870b03e62dc414281bf217e2da411c823d077638ac3248aa50b6208649b0845729c107ce002859f166e2c540268a290b3a2d4405a8f5d10e21c2c32f883f08a6195c5ad830b1f5a07cc57594831f1e2da49be84b326c255c423341bf800a2c540268a290e16197c32b8b5b06160a145b481bf16c619eca6786e6837f16fc337904a816b1674385800516a207cc0df8aeb0b3e2cdc0268b151eba21c444b80b516e20c8c55b40b596b640647208a5f016a093c5b441bf800a01340df8a2883e700140268a29043206fe7d6859f166d0476026811c82bb1d0c7ad918d0f5d04762cf8a1c80bb14cc16340058e660174002811d02ba01342d485a50b3e1a3c6ad81bf163e2c34597866b08a241545c28be2837f1a3c6ad8703045e2f149a18b0682bb16740ae805d023a1cb4002868f061601342cf8363037e08d49fa81f3278e3c4c1008dc715be3aec0bb8f53055a3824845948683e7017408e80050e5a01342cf81bf046a4fd418583630d1e1c0c87783d305da07cc0ec8233170a194410e8ebb1d860c44118421d9b5608745a6423586160d8c3478235240e0764176823f1b563aea11fc363268637d475d41bf823a0174002859f009a1cb40df8235240e0764b369343176508d63818f13045e4d0c40441bf823a0174002859f009a06fc9e38f13040228745558adf15e20e4c409865f0e16085a100c74509a608047d6813f1429080618583631bf608045518c0d19e106fe08e80050d1e01740df966d03e6134c3a28233059a29246bb8a5a84672854512912714110576185815d046616746d54233846a05741aa834f023a001402e85830b3e08cc867823f232209bc0ec825684df2e143b0819b074108fe026872d047e095e5558aa302ee301a11fc68f240e285452482ed1a7d08d608e800500ba16942d482350b3e08ca11ac05d000a047402685a90b4a1cb41858b1f046a167c5974235895a28843288b850469) (ReplayFast.packedGroup 6 0x3d343bd8f27071246d46f081b3037a39cc9ad8d14809f1bd4abf872d0ee21dcc7918389236a37740d981bd1cde4d6c68940458e561cb438a86e9008a0e9c55b82a1156629f47b988d510a21ce42fe85ff156a4b04af28f971fc23d3c3b88eaf0bba3cea022c00d0ee23c5a015c01b00121bd491c877b0ee63d3403080298aba2ada00dc72d0dea006c16392392332463c3bd877307a23ab200dc01b0e5a466416386f5231e3dac3bd8cbb040e447c0cb957e80371cb43b9877100120184150888d0aee1c4c8cc918f0d4628542ec8173155e4ddc43988d91ee629f2004c0610e5a011400485550aee22348cc918f0e26006c3b986a3027617646da81731b5646848849376803740840304009808a018439686f5001248e4889877320224082004c04500c200243b990210ee6018439686e926ca006c0a393371dd6020c01481f518822f9c5484009808a1cac39686f50dd2013c3c282bd0012006c0a39011010a01f40158023249a0e3c066841f0c8e128a004c6f5001206840c783888013013c03680450f0a0af4351872b0e5a1bcc37a86e9011a0e1c1c48647001257a40c98fe1040100269b082bd0012299c2518fe11bd502360cb85d880db1bd48fc404f8dea47e40228393073a05e40be804f011a063c036408d8e561cb437986f506c649d41d391f508424d848cb863b0c82191c01782bd07e2002436485cb015501b61ce872b00da08340cb936080db1bd404680450d460184395872d01c60e9c8c5822a809f1bd4046804507261cac17695071f2a2374a729053060601b402781b5041d0e7602286f5071206842ec40e386c6038c028933903ad0e4e39686f50dd201a400d901100fa49340698cc086ff0af40164045873a1dc43bd804500c21c5437a923923f2166c1d7837f043e28c41d487530aba0e841d1437f808a1dec3b8839d075e1bd491c806121ae0e4c1bf8a1887271dec1ce86f50b3648e41c943af8dfe1c1c1648a9107430e9c1d092008753087c51883a90dfe2d421d4c75311b21e842db81c30752026e1d3809a875323544288dab0e7a0e8e54882f90e0e379c5a8439d84561bd43bd91f90ee2169c2c8808d071206840ce4045873a1dc43bd872d0dea1ba402280690036051c808807d00464934066819c808b0e8c1ce87710ef6018439586f5008a3e5c66c8333027636e21d1c39d0ee21dec37a836324f23e64a7b83a72afe026c1a2439d80c21cb41ce87730746157409043a39e9a15dc446871306663c121cec12100c21574030872d0dd204ec1d18069202246641ce43a39bba15dc4468713066636d21cecd711c450e4e51481210caa1cac5b185bf00c22d441c98a5f04762c548628db310e10e4e09086f52afe49341c88173162a363c1d38a9087030f24556408d868644041c740618e561cb438a86f50dd20e045568b41168a1bfc1c98a1f00c22954abf839121e623543fc8851074e29c454395350e7602346c58b4280c30e043968393143e2d1437f8aad0dd20a440538061072243cc46a8659042e0e9c54340618e5a0e4c1c08291014e287c37a839d001a01841cc863b150e0e341d0c18301350e763968aad0e562d040fd82910dea1dc43b98387107a0f2475340618cfa287c0068399150e018404d95530d950e4e1c0872d168a1cac5a08aad0dea09341c98a5503f6220c5a1865d075645b43bd87732c423aca1c9c6f507a248e21c0c72d0169029e15e80a686ff4bf489191e286e346ac0f84369970a378a12ccdbb29de0e2c1c4864104b20c1c63043619c4e37940db8d1886b70afc0064357a0de0aba140c28105410d1616188888687094c8af4171889a05c4037434194922aa4557928914290cfe2a786f70b59080628e822a800b001410041b1800a06c206ec00501b9048e0028122867700141ab4339800a1fca19bc00510550cce0028e1486630014736432d800a1dba191c00517e50c8600287e0863f00145db431d800a33a218bc00517550c4e002907c85bf001416f430d800a1baa181c0052d6d0c060028c9085e7001458042e1800a4cb216ec00515e90b56002965685a30014b0b42c3800a42ca15fc0050f1d0af60028794856b00144d342b3800a28aa157c005162d0aa600289aa8547001456942a1800a2ae214ec00514c10a6e0028ba4852f00145ce4295800a2f02149c005178d0a3e0028bb8851b00145674289800a2a82143c00516c90a160028bc884fb001456c427b800a2b5213bc005179909d60028aec84e700145cb4271800a29e2137c0051651095e0028b7284a300145cf424f800a2daa11fc005175108ce00283b884630014549422b800a1682114c00516f508760028abe8413001456241e7800a2ce20ecc005176906660028ba282c700145288a5514c229744828a5282b731a462b81ab18b9045e183802e81db16441d14099800a33042ec92c903524e4ca77815b17d64e7c04c87911e51026607680992726058c08b825125de408c05e8f972655045e0b180ed254251b404c939303320ad405e8fa30cba0a1c36485511382172408b4199a7264a7494a415b800a33042ec92db259206a49c98099254203b487093f5028e05140148083041202f494e87948297059c0cc90532bbd04c60028b5c825f00145a94121800a2dba06fd55f224646a2008d6b919260e545c488d510b600448d483950a3e))))) (q (q (q (ReplayFast.packedGroup 6 0x296a093c3ab008b049c02294f7009607140a786890d16294414e8a59148e546c52b414f80120af43c04127ac920116022808b857a47ea022c08b02e6012c0e28a09053a19440228399148e06040008a572ab6294a022c1c5009628243288a4905da022c0b99361001205a43c3814f024e0bfc1de8e4912d601140a84169838a296400686890eea4404528841b095a416c788414f948e0a740b98a4f1b1e060452b408b857a4952024c17926c205f401781810012022c02485ac8163068426340a787264052025c2bd00950236256847a80c30a84aaf8aaa8097029c02580b100c20a4404685ad03020714046874f029e05a48f9905b101a33f20b4c1bf082a1df43308fb2829f3fdc0a3408d838a00fc004877f011a0e844038c8d0f6d04961d5814e811b40448808c852ada0232053c04b014e018409283631bfa3c12092cc9d2d71012e05381c500c200fc14880092b1e57b41dd836302d201d4927905304860514969804b1bfa1012025c363038a479c0258dab066629c411582c90276435c0928abc82d30d8c01f829104b605a40988333121602d20b4c6ff2c0205a446a8b3f15622a2c3ff8fca83d30d8c19980dd1b7105a637f960111aa233c80b81e902d23f9a0f4caad024a2aba0b4c8510dfe220c1e28dee8163029c0e28061007e0a44103822f00ea0b346278b75075e0d8c9a48a14814f01841488009131e0e9405881c5040e029c117834500ea193437f8c4f17661b3c482821f09c605a2058c1c5074a00244c78061007e0a4481a9327040e029c1178075059a313c6738a1480c301840c0954c80c30714148800900c21c44000898f05fe0e9c141817302fa09e40f4821f04c212541a240618522433c1b180611bfa0ddc59080c319ee034c06a910100fa008c0a080b086ef0a448f98cf701862c82030c3630522433c0e2806123e6416ca1c8df5101a3bea030c363219e07141bb8061163e36ac1cb4061a19e0714148837f00c20e7432688cd2ab627dc3fe81ab035e2c9c5548ee515050e76137934302410dfe1b190cf038a0dfc1378333072f12b43e2437f838a19341648753023a23545938aa91bea2a0c1e480d129862c8a1bbc363038a1ec47238df50666432c16483ea82571b6c0954107878e041a1a0c33906fd01ce1d88072861b4f1c1a042d38d120e720f7c64f03dd08de1d188aa83c70f440f140898112038a0b8c23702e109667318230849f1914744422f80120c320e2c22f15d2093c0e283a7072d093e1178ae908420eac2128a27049e2a3c383842716da0964467901711ae21241bb8b59038a21740718b1314ba19948d590c305a62d0c59284cf00262d82210c1c5072f0af40064259838a1d5c127422f86ee0db40e2824f156a08bc17e919a838b0ddc0e2824f04b20db41ca8b35072e156c19b425988562ba45ac825914ba10b4422842f16862c4c8d58420885f10b442c8ab506ee4bf45b4442d86ee19cc1274259849e0e441bb958907a253bc54781730e0e2c4c86e8fcd20e501269b0948b04b2105c024442b884e2db2214c86d238d01260bc8048884f2ad41bb824f244a3f7c5894425a3aa093a1bbcb4f0b362cd40e2c24f084a0714127870506ee2db49198ab50e4649bc8f6437786ee2d0c2d282d11ab6130c15e8f4688430b4459241c5884229741bb8b43049e1c142138b25278e2db4add81c5169d109e1278b590e0a2c4c863856116d110861278421084b2d3c8b98b1288430ddc5a184212b762c92210cb59049e1c1433c80c31626430486e437796b2093c3828b1321ba235442d91a9156900ee0bb803b072a0bec311862106ee2064a6b43a187560e8220dce4d19f606d478441878b36061a209c4d92381104663b96b8881f41cc9bb8b0a881b34a4a7c831118fd102eb54948f186510166dc8e472c3e06acb548e0c87ff106c964850c87f74a3c090439b825e09bc13a839b0539085661c821514910fde03e908a87e325640bb898a87db0ae4a7740f1a0223264ab0402b805603c470840b19c1a391c0d58db880b3016405840ff81fe384a1f3d08b27622e543db43df9c4e06e46f243d598fa3bba1cbc397144d0f06131906287730af403a431f863e5ae219ec7170e861344ab494dd067a22ca1dac3d123f200e40d2819329e1086e10d8efa876728945468399050d073643a88db03990ebe15e80a70aba00b21d4d3c707a20b921d1c18100e30e9c038409f8e9e526ca4082e3032a068c7a48725013e00e2174c2e920d10e86ab6814e873b16a424f407382661394273880300e50e4e7fd879f24d642a21c4c18104550e1e23e837486ff0cdc54440cfa8fe033a1a0c05b15b50bc66e790dc858f1a8445d425b84b62a44103868f057a048452f8b150062235c42482c716a206045ad8d8d29d646ac59342c784b62a44090820705962c5401888d7107e0b1c056954309662d6a163c3ab22b9096e1d28206841f1c1c39488b8840f1a3c1bf41bd8b4e0f9cab140e38012481a055c70f0c2102360c5818d04b5020e88c8c27222d01b668b813080c3079c1f58b3514a6047458d4045977e0b0c6e5930f26ed00ae70882f11d1d00a67768cf7037a36e200dc19d24ae01da004c00916b6006c37f96b900c2166c5a590d7161d006e0988009801200ac00d80610052011450a404f86820a82022c72d0dea01141c8957f009e) (ReplayFast.packedGroup 6 0x946022827705260a5c5ad866908a6193c2598463107e225caa094c1015a0876165915c83b3011430c96490dde1bd41dd859b2d7204840ec8251051e09f42598b85203a378a0ecc7ed11c621440ec821d06d22c220ecc7ed11ca225c732930b0bfa17fc33085f903b1061e1188a91008a061c6d188cf1eb61fb454a4187808a2a541e68a7c814302840c3443b867234a221cc339001910ce004804504fd100e79481bb1a310e260858b7686671c14aaf885524c9080e0c081ab1b1a07cc166415d8d16100a063c52b0aed0316a028fe121d5022e0ae88be80cb2d5457190df155d00466fe8e1900960044045859b1b560ccc08b90d708a6031c022806514e1022e02580110666045c6fa8e1921ba022c25388d7119e236442490170f42426c2dc81ad20e60312063c333022e031c86d8d34838b06c43a582c908660bb2025d6910666045c0e2804b1c4217520e2d69100220ccc08b8a71269a03162cd8daa80975a446fe8333022e012c6fa89c91c31012e02585a300ca36aa025c01109c25a44199859b002636ac70c8fdf20720312008c43f087a0eec6e38333022e37f40e28c93067200446fd8b8914e20bec4678f87220605cc7ba8e191bea080c86384f700963d620e2c3331bfa10f421c8117071231dc21d81c5008a1d2c22c85a70aea11060d18648871310f421c83d1153237f46e383331c3244b446b8849235637d41c48f74887f371c6d5833322e6386221ec439087a16940029592887b10e46fe8333022e29c463b8011001256d421dcdf5218e3862008cdc70666324c0088dfa887310e4b488333156e0f3408b8a9b0ca6386221ccdc7087259bcb488df511ea386221cce212d22371c199811721ee0afc6e9820702b234c442884a520fe17f40d18126886f38848a241c5808a06c2032c065038901163478044809b1a3c02643a9875207121f3c68f07cd00ae01581c4815702ac0e2402d8d1e00b204fc09f0389026e04d81c485d30ba40e2414b829607120e8c1d1038903e607c81c4804300840e2411182220712091c68f024504f609e81c4816f02dc0e240e581ca0712074c0e903890cee347833a86fb0df40e244339e5e0712125c24b03890bd617a81c4844f089c0e244319e920712127c24f038910be39281c4885b38e40e2442b99460712213c6a7038910966a481c48843329c0e2441b9c220712205cd6703890f165c581c4877b174c0e243b9973207121d8c90d03890c5e3478316875f14d40e243a189e607121cbca7b03890e363478b8c86ff12ec0e24377914a07121a6cb8f03890d162f581c4866f331c0e2430fabca0712168c68f05a10c16a4081c485db588c0e242e58aa20712171d50b03890b3680d81c48593526c0e242c3a112071215ed061038909fe81281c484f31a3c15e42618d82071212dc6bf0389096635e81c484871ae40e242398d6e0712117c6b10389087e34081c4840f19fc0e241b18cfa07120d5c65d0389068e32c81c482d30b8c0e241638d8607120a8c6cb0389053e36481c4824f1b140e241178dfe09fa032c11700ca37f208bd5ad018a0ccc08b93f51c3249044679017024e0f4c8f8805a824f0ccc8679241119e405c46b865327ea19649e38a991b6e41cc86182390d3605cc2678dc709761c3c29241179c325a44ad680c5066649044678f5b207103165468ab306aa2d8a032c3331c32194c1c880c7024e0194b488e21246e4bfc2648fdf077607146fa90392b5a0ecc2f5916c80cb38640638127008a19640048391066645ccb2f8dc7108a1384387806519be0c140628df504b246ac08b8a9907a22442062c009008a1d3c9fa80c50aa105360b99072824f0ccc538812715221bfc70c90d70665049e199870721ae386208bc333073228a41aa8280818f0ccc19b83951bf5022e063808b1b55031e1999661066619e454c862b0ca6155406389f71b8e045c37f91a7268a235c372883f058e41140f883f30769045e19986530c5619e454c83930ffa129c05390d50cd607142388a910e0e2dfc86e934503e2233c37291fb07a20b9480b81f720e606ac1a68ab6818f129c1998653014e19ac0e2833304b21c1c86e88cf202e06bc839408b8cf22a643158333011629c41878a910e0e431c2ab859b1b8d022e32995b707760f440f88b7f10bd012e19986531bea129c468875911b21e842da88cf1eb6012c22888d710921b4436f8731011611d423b862b0cf22a640da8ab71f121ca40f88a7107a256da045c555080214849998a70809737d4b4886751af61d9a022c08b018e012c5278a57053a045c0228243249e0bb40e2956d25a62964259965f14d23fdc43d8555028216e40a6877908163fe208bc0450116049c17640fd860a045a063c08b0096031c0c0804501fa0bb2022c1c50096022c52c829d008a0e8c52387072c02235442d8a490302166c52991a914aa0af4aa640c794b2169c2d2859b02c50116045804b008a031c1dc404587560714025822b029e01143bc877d22ba01d47fb83ab033e065405c9393082a4bb40a38c610b52096c52d880b053a3294527414f87563fdc126915d0742065405c81a327260c941c692ed06f61bbcb068aff005e41d48d740c7838a372c0638c4f0586292450484b314d243548b9855514a600045ba80310e0e0e6417c951b11ae233c4b981b114a220fc47b84cf2216)) (q (ReplayFast.packedGroup 6 0x11bc18882ed1b260714148805b07f6041409f835c80df166c08196b90aee45d40378171281e05240b2816b02de13a42d280892ac656f4850837a8113065c12c825b045e13a42d281b126761cb42cd80890042464c09e82d303ca0ca421d94f9081a1c4419782ed0422172c1a682911b260d742538eaa827b0adc88f408988b216ac8508181087501be044859300de068c01040898b3646440d8857709d2169499d91b122ea558c69095bd064618e4850840b06f63f1c0a1813d01120064175413d827a08ca0a1c17f098e06a405e813d83a20f4a037c59b0aee16943239191090e18ec0d8859b0aee1694274933b0aea1cb48d89175027a0ebc0a7806f02ca154ca2585a503624cec3a5800f23d210ea09ec59b0aee169427486470b32064c0d8933b0aea46c48ba82a505d609ac0a18fcf067204960088ee28207166c0d8901f0aed016631c8059014903f608b875281b70afc06140c58a96123c7e840c387be3ca205cc6ef062902de11c80b681530afc40340a5a14e0f1204fc26f09520aba031c59100ad010e052848128a500a667b8eed005206ec0da8e0d04d2391a00cc3a5000b09341d5801905d206ac05c800500421d3c07290a111da038a002c043022e093400c81ab017200840f980050756113c04f8063085e05cc58a921716a1027e0b481e280c700141b1801100c62c9ca848a5e80c7018c0218005017209341d58363002200640d5802103e63fdc17080db1ece4d8402480fd041a2f0c5398e9b1595018e00280b9049a0eac1b18011001200640d5802105d209fc8fd809f2766297c8678cf701862c9a021c121000b02e412683ab06c600440048019036206ac01082e91fee1d3c021800504fe230c8fd93b319ee018c867842f0842051c0c7840480c709bc061829c800b09341d58363002200640d5802103e600240d882e91fee031400293b305c216a491c8f6726c205d437786fb06ea53f4031917d2b020eb419f406380be4b244758200800b031412683ab06c6004400c81ab004207cc1748ff70e9e001407180e500c6040c704838306ea02a42a484eb19bd018e3a7824d0756006417481ab01c60394062800507760d8c008842f068a018ca7c8137276204941818430824b014424d828d04e20a24200841905f2178c14240638756006403140c5849a0eac1b18011003206ac01081f300120ba47fb874f028e036c07180e529f256040e58125010a058c12d80c5085e17cc0c582c3257a04f2062c3091eae075c778829a808702e412683ab06c6004400c81ab004207cc7fb8043013e036c12683ab1fee051c3a782e90356038c07294f9285e56040a5802103e60024115818f0516444c1bf816304b630f401c82c307fa03140eb8ef11639036e3a782e10b5a4d84172409f849a0eac7fb8147035600840f9800905d209fc9d985ad2c3e018e0c7842e808702e412683ab06c6004400c81ab004207cc00482e91fee1d3c021827f219e4ecc67b822b00c645f40c7822d1b71018e27a8cf70a3e391cb0f80db07fe050496484990a864ef46a98f011de63bec48391e7006a018c25e40438a3e027c05c824d07560d8c0088019035600840f982e91fee1d3c07e800501c60394679822b008613d427081031c120e0c3d6818f0326065421885110a32390c2f78c451896058c12d8efd00a232bc1af410399e606140db917d1b6903f608b80b9049a0eac1b18011003206ac010844f03620ba47fb93b305c23d9c9b08175057a05cc630820d0b1221cc46c90dd154e293c74d8b10813f02e41268019035600840f9822b0172093400c81ab004207cc09780190172004408b824d035600840f9809f0e3a2aba04fc24d035600840f983ab161a2abc54490dd05f223543ff88510e7a155404f8a570792034475b8346817300641d59691040603f438b80b9022e0afc0088363029a580c081414d9e0a3fb42d88173085d040e58686531a5902e6b4880fd01720064101801104620a8417c871707560cc492488e30ffe214477283471bc6524c06e81f70aaa17f417182871cb6027c14e40fd8242006410196910756045c58a8b511ef6437459388cf085e405c0a640b9ad22006410180b902422cdc21b8b50817302e415780b92d221c5c19880fd1c6e079a07ec019040604ba05cd6910e2e0b7c00c8203075602e407e86530206385c91841038ca61c5c91891450bcd03f616f90dd11aa214446b883f0ca61d3c1648305089e02b4008873b0bfa0744252846a81735a4438b801904062c248a28b0c80330114b4880b9022e1934334801901fa0eecb248f6702e60f343d18aca81fb51dc55b40198172045c00c83bb2c92580c7b381730cd202e432687a2817302e4022825681730abc1d5818703b2094432780fd2cde2cc414a845302060eec05c82f3044902e638b8ff7075609343a785fd0bfe0a14330870f110a07ac1fe82a7005e0c5c05c821d0039040e14a87171ece0a340b983cd22c503f61d5818703b2094408192391ece05d40b980fd065a399447288e1112e3fec98590730bfa2cbc1fe8884820719a41d5818703b2094438b83bb1fba239444b94c1107e193c25982250c0e0114b16812308d209dc33487171fba238c42887ff0c0e1c0c1b6825d073e207402285d1053a0aa415082f706b2040a13bc3bb0cd20974148836324e6071c1ff82a91ce1) (q (ReplayFast.packedGroup 6 0xdcaa8832a802f0c4c022806d00164a5c01794f106c6004402492c903524e4c0c881db05c223ac8f380170456514401c809c8093002c2a380c903a64e4ca4782e10352479c289822a805f004402a831300a24d84004804503621e1c005802f06c60124106804f07663a6c02fca47053a0e64504402f80a24fd402a831302fa05e49b0802f008a06c4004878700160d8c024901100be033403f879d04550156189817d02f201449b0802f008a0cda028c31300da002494b8383070a0f441b18011010a1bf402a82e100a24ec49ef911f29f10146022800b00a1015694b83130706002404286fd00220d8c1e8804500da06c43bf9327017a01548f340bd8a12031a042c313008a002c04280998a2208aa042c313008a06c4004929700da0d8c00880990efe0f448f38a672c3e422c808808500fa16a4262409987a20e14022800b05c20264028c051016e0ef4a7c822b070e3b5480840998a224ec40d1917501ca53e202aca672c3d0136022962d003200b6026833b1ba600b2021c0d3094a02642cd857722ea01540cb81a109d2121cab086390c7e42841bd8165281e010c093409981a603b4081809903021d3415f835b067214b407840998206034c8aa84e90b3605fc8ba832701da12942cc9561098e0264850837b259205940d4940f017a03e40e883d88207166c8c840d38b36464407696b90aee168c07c953d22ea16442aa8103094e2c2408a80d301da129c25282af043e1c1458a965d123223842fe879f25ee192c092c2bf024d0456b5c8103094e03b458c40d381a6010c20a410381da15dc2d18b2b0aee040c2d196b9022a2de45d0912d119e3d6c9128ba6822b15542bb953d0206168c07696b901f2164437f8717229605642db8851022a194c69683bb008632ea08ac9b7137212aa081c5a304dd03e61c684b3095a04b46e9822881e30f5c10940ed801601142cd81352d7103ae59884b3161103a6394874109a246a442c879f23b222ca071c3d907ae0af2065c25716922c641058b7081632d9c8078ab28083032c020825504860b12039c42b00e5028e6fc87fb1bd1022632684ad11a1018e084806304e501c68cf8987242901be0bb84d90e360bf430a813b077e29043fe88590a4d018e256866b1092225c23a913f0bbd015e03180572d7201bc03896b900ae4d0c0f34071ad7201bc1ce819880df05dc32686ff2196556c58d406380ae2cbc09f8aae80af04845a8864d008a018c0bb83892ab6015a031c04515d5015e0118001166d014e33385bf02ee193c22984b320e621c441f889720965234aa094c10d32090412386012645010e15f8279001500d66ff8da5036e3392012c17700b60b72011c3950681002e00585910016169c2d2874b00460094004807100861de401a8343071e0e2c37781a126d200440e94035804a002c02187790b365ae42d2806f006a31dc0d080370d75010e005802500e2008c2d385a500de166c8fd96b90022010c01a92570d29010e8f9948f23cd009600585a70b4a01bc2cd80430ef25ae4012803518ee3a343dc40258086002c3bc85a50b4e1d2ca17805323e603bc5e590a103960094051808501f2008491e824319160b02029c00b0b36010cb5c87790b4a01bc63b92570d75010e2cd96b90046002c2d385a500de31dc02183ad0342066c0cf8f4509425a7c6f08d9b02761ad2021c59b2d72002c2d385a500de00d4746959e8047002c2d293370b4e166c3a596b906c649e47cc803505b24a84011858d00861dc4669404382aa3c0a01ac00b0b4a00d43bc806f0b3631dc712403580161694037859b18ee333a005c1b1001600d4044859b2d7201bc3a580431a4256f400883630c723824028800f0309010e0d8800b006a02243a5804329d603c41bd80530472003a029c00b006a010c078837b29d611640d8808908ba1d2ca9f805306c649d41d1841f0c660b5c117951c80a7166c005804308b254fc9fe803501e20dec125929502b600cca7595630df61bb40d880892d7201bc3a580c91a7200441d1833507a618cc0e4834d052208bc02b85c71d2e014c65790fc8087002c01a859b2d7201bc021837b266e05149de87b700a2045400840438362002c01a80890b365ae4037874b00c60f4421983a3008600441b1805080c706c4044845d07a60ae403184230e5603aa031c1b101120f4c15c859b0e6a018a044d33b037a17647468cc08087010ca2980a30779018e63b82111b36101c79b4035801602c40d080350df6066c03196350671018e0cd86fb2c6a1fec0924035806a002c22e874b0b32117c0cd8063000e0ce41b1812480c71bd43b99635087100d6005859b2d7201bc0d8933b0f0e15fc37a819b034258d41b18339002231dc770400b81124044005818f0112166cb5c806f18ee3c8c73781b31bb9002e0c7859b00de022407181b103021d2c005877f032629ac2c996b907a60a4407480ed056e0ef407c80630632104401a80531e8232f47a540ed882239d2005c59b00de022407181810ee65ae46cd87b7190a12c400540e3a022022603782ef07ee02240c082ec811301bc17781b12676038c044901f223213a41dd95730e5a065c0768011067207f2076c71101ae0f94187408983624cec03782ef09d2166c9649119203e5a742f796b9045e096c12c805700a20c640c08593004256fc0ca813d01da) (ReplayFast.packedGroup 6 0x235c44b81f9044220fc254845108d6212401a801f06e22bba01ac4a9006900e6228866b002a19343a08b311676011456f803905e2349c36983eb114e2264059823d14a6057450e403995be005432685fd00a6235c44b803903f1014e86e875907d617c40824039844212a422880150c9a20fc235801f006b09e4617401f88a219ac3268741291a258c04983f4803b001400a864d0eca19a4b16801d08e21144254941d185e0fa441f889712c601e423581f910ae024412f85f6803b0054334859b000a193401a8b3112f625dc0758b1b00722cb47f485650e422ef447288e30dae1c1c00e801f01ce225c3ff930b155609941e6923480731d94b168f752b76168caf583d707ce084a01ac765000a0054382912d119e3d6c01a803900a64dec9cf81df0161014e554935515b900e6add900f155100d60028015225a233c7ad8669254e2b1c3b34015802a1d9401a40158242095c09895ff11ca225c00a930b0009005601c851f024217f42ff8015050d00e605a805304ae4a9c4708ffb000a166c01c405380aa014c05a405583ce048409882570e2e57fc471885120fe10242fe8287244e09bc47a800480a7095c09081e70ab2147c3808279254e15dc47188e1186a216c428879f067a018200ac0b5244e09bc335872f04f20484002809f0c9e1144a0e8c2f1862005412b965d11ca212444b8063113a3de4343829c802b011400a4035808a00d2028d3ed0805013633688d90f42233c80b88d7112e20fc32685830966420c839954303de530453485b90d320fc49c682cf195500f60008051009a0c4c5bb803d14fe2a8c1078ae080a3000402682330626048c1e9803d27ea29fc3838a4d023a2b72027cfdf000900f60bb810b007901260328a88808f09041e182c6807f06bc8b84035806a095a01cc0b5218a04ba01ac131006a03b400a803f000a00e4023941d028a1a242d3859b06420c7c6ee813b04f6082408d929f0546078443e4039806a03b400a803f0072169c2cd831f1e8100e6076803f007201242cd831e8093375c80892571d1a387473381ad1a1900e6076803f007209e47a24039863e000413c813703d100d60978015016a0a8413a806f0241005601a8015000a193c01c839a80771144229823e807309e4ae14035802a00be1e993f4802b0b4401785a5283a027c002805b002a09e410d8056805f09e48714015800a005407685a505a25074017805b0e8e0aa41378131054219ac17e859b03ce00d419c82311e220d441a98e2f034e06940d0819706323d046448e691c3e157c0e3831c806b0a8427485a50e5a1c4469080d71f76064c20b83e50802357c1438f3123de13fc27d91cf108d00be168941d002a1694274817f01da03541378ef9053900561688015000a193c1cd809f07760014327829100b60aa415a826f025e0a84228866b208205dc04a82fd10e221d4163883f1092225c12282472a82119c03d80c1015e1fdc1f087b30d3a1e6c14f813909be043200ac72d000a193c9fa809f283a09d41378131002a114414e868b2b6e04bc820805310e204241434015878630940704005855e001456d8035161a05dc01780230712005201ac02f0b362a9c0028adb1502005401a8b19161200ec5868b0f286e233c7c388d710920bec38380230c9a0efc82480e9227618ac3188b0b02e613a4ab18b07011206b4046402f802a00040028d92802b00d458c800515b6002c586802f149e0054553402f962a00d458c800b161a001456d8113143205a40878391260a0d5a002c03506da012458c804f008a56248fd8a81161e1c1c0028b151b3e00bc01c81cd119e047c402901716160c341d48b0703ee4d14b4286dd0dca2a9c6fb967703720d2a024cb0f0092013e01a8b19161a01140054049949e012400c8a18809301241e48aa6809301248f186ff16290126467901711aa216c3ff8035163200245538b150e3a4bf458580491c322a04b3b80d1025101263a78711074e0bfc91782e7050500d63b2804f07b6012401a82af1432293ca4a8a81074e22ac8e68b0d02e610a2027c049006a0abc1298a19154e4894470879f1ee62a04ab3910d0f7a2c32024c019006900e601c82af005e43cc50c40398e0e2a0201acaa715b6025c58a40298626005c01582bf007200a40ce8181006900e600b83da806b005c189804d07b608ac00b82bf00560c4c0ba9361005206740bc82f480531fec0088028805f2a0461d82ae8057005c15f802f062600ac880945914ce0134016c207084900ae15f8fb500ce00b4015402f802e0c4c94b8363002200bc03682bf1c8e5a447108281079a48947768f0511c61ffc01a92671c1a0bdc8e1403583020e0ca3185af23ce02647dc402f81de0c4c0088363002e0afc9f6942f039636e40b3818f1aa64bb41f694ef03ea3a84156807507823a0200bc017031e0c4c97694f1002e0114a17820503ea554c0088363038606c494b805f005e08c415980490072013c1318034809f028c66b81b71b2d0126964816127da046428d8c3f04ce0a64638402f8626005ca78836300220a0402f83c9005e0114aa9806d0362002c94b811717b201245488a0d0e3a478c94488d5150600e442880370e76231c92b85fd08160b4a024d4f1005e070c02281b1073228a48238a1d007200dc38780688073068cab740378d2a0b840b6402f82ea)))) (q (q (ReplayFast.packedGroup 6 0x263c5434025800e0014000800b0042007401c85a9167a2d1452a91a711ae233c80b8f6521862b8426780190012263c50f823501562d02003c0050042007405a802707e626849fa83bb0b521cb4000800b025e00bc9e3830d004a0a84839809510ea0acc8268007233a0d8c00883911c120654182402f8042007405a85a900721384009828727ea0eec396829d005e0004005812f003201141598235100100be010801d005e02d2013c005004e0a7400e80b500720004005812f0076195c15980190e1e09d40af82f7008d00ee000800b025e114c010801d016a16a401c84e100260a1c013829d27ea0eec396803b100221c4022904104e901160908719131e08c400882a1007f07ecb3b403b846a36dc1598241003209d2013c021003a02d49fa83bb0002002c097830d054205dc00282fd012a41cc22982c7056621c443a8623107e4134236919d015a0122010c0390002002c00280210e5a1384013812f04de00fc00c898f0566195c01d83f3208a20ec80b884320e646ac0b9829d034602ac92691fb113e0ea201dc005004e0004005803f00320acc32b812f0e8a00ec1378045009a0a7411d91ab108a3fec1b286e12151013601380210e5a00e4270803f131e08c4002826f094e04841da85550b6a21f444582a0808b0084396803909c200fc4c7802704de0484000800b025e001433c829d076a0a8400885550e3a29ba01fc005004e09bc2538001001604bc01d802104ea00fc012907310e221d441f904d00aa41147c083f3015a01343158044809b212400081b108ea11ec20080bf009a08f4159837d02d20e5c962404d8002002c0978745007254b4026828680ab188c022c379054100fe0138275000a09bc2538001001604bc01c829d0cf2090401f83f3008a195c159855b04620bec0384045894e1d14822884110761b843f8403f804e09d40028001001604841cd829d000200e432586570566156c38790eb06ee08c42fe828705420b5471640278002002c00280390e82194c0138b51163e469c22888d7107e41141f9804515c600fc52b82412a5a2d34026c70f06ed00fe000800b004e01145718005163e194c5a891a711ae20fc7c080ad208a0fcc46c87a1119e3e1c46a87f9094e1bfc01c802109c2431c2aa85b92392008c544803f14420df40ee801113b5011600286530002002c0138b1f16a2469c46b883f208a0fcc42486ff007246ac8638a570aaa0ed2013c027008901261c88304808b001443888d7234e2c9c8fe90a8804f00e4010870f02be00040d19673000a194c3a084e10e5a13d441f8849004e2c9c25390451f020fcc1bb83b116c607542df867108ea024c23d83e301b2208c3d980af04ba5824a5a898f15d5009e01c80210e1e057c002865309c2469c4679017008a129cb3080a70ace15540134045800a469c46a86ff00720084270872d155201142ad898f143614a456e404580721c3c00081a31506085c00b839500322b72013c0390e1e00040d1865309ea16cca229541218641cc1f984dd239243ac1d883f91942208c12e9532804300040058005003a00e427a80b512fe260c59e8b1d168a1d043299673094e1bfc8d38393268a29a486a88d7119e221c26f84dd1a0620fc80b86d91f02103c1f9808f07f2068c38790eb06ee20942fe8b410f2e54ac33881cf0bc10076002801d0002002c5a890c510e6236409086530072068c3ac80fd072204cc2ad83fb0012263c035836b064a07b40e08020803b0014022802700720004005812f151200748d381a30e1e235410b8aae808b001401c8133004e0004005812f155e1bfc8d3855b11aa28844288be50a520d3c7758ae2800f00e4000874b085601cc003401d825e00747a1801915c5009e013855d0e36147c06e84130009005e1c8801680730004005822a806b00040058b4a806304bc4b08a88804f4364002401fad3e0b8420d8027034259ea00ecbd9025d005679c8c8f08ca3d1a000c015000a00e4022801f00020074018803500462a2c0bb870723be233c80b8f8706e600f61df8ab0806b00c401c804515c900c60028015003a007c0008039008a00d402d81f114fe00f4018825d009900d600a8005003a007c0008039008a008c5bb88cf202e47c200ec01d169600e400a801d003e06243838001008a2b8c7a18005083a00d4557403f807e4c1a01ad0dd119e3e1c46b8897107e12cc32683bf0a52203c8ce862b0c625304178803508d500e600a9691009200e400e8005117a2cbc0c48a211ee6233c7ad900f155d0126024801d16aa00e459d8019000200545778023152a1c1c3268755119e405c7c38a0315dd012600c801d002a01540248015117a001202ac015007200740028001117a2cba029cae7244e2b8201cc4f5003f08ac00ec0150b36007400f8039008a06045af8b2b16763dd45a480df157500e600e859b00722cec00a8b5f2abe23643d088d510a2235c44b883f0e0a00142598aef003e2cac4d989af2c5a19343a08b7112f22e1418d8b670b7a4dec3868b490aee032c26883330e362f9461a82230c0e07fc0a993b48073007c2cd8005002a03b401c8b1b0b4e09e459b9153194a31ea01cc01f0b36084400a864d25ee23643d080ed04f25ae48678f7d1b3500d61109696803f00742cd800508e2507400f80452d21007e3a680392d7200541db864d25ee) (ReplayFast.packedGroup 6 0x1bfc2528261001254e403a81c700290046009800700161bfc3aa88cf1eb6492401a800f0022155487f8fef036a06bc0cb9131091229da008c0070dfe1d544678f5b2492235442889170022008c84040138016001c37f875511aa21441a780130bfa2f94467934b0cde003c1b383630046014a00ac93f2a51004e37f8df3196e230430e932e800f001c09780010026048401382310e06005438b800f020e04ac002827508a6006415986571bbe0a74198801106c60a8401c91631dda0be447181730ffe0d2409b803709120ab4016403b80423ca2009c0270025001e0038231004f008c0134007802a002c185800704ba003c09080f52b7602d42cd855d03ce134401d82a0800f0acc00081ab06160054003833904ea0bec158829d0492483c007403b8e2e1c0c17c808b1bc500e600a9225002a492413d402380020bfc04d83a70306008a003c007040500d6003835a8063001c07b402f800e4e7a014c00702ad009e00380ba804b001cb094023800e499a00fc007057d007600383d8802f001c5b84015800e095a009c00706c6008a007c007057e003c00a8017046e0f5c009942f231200740d085911ad601da00ec74d000247cc5e58059043e09542204013800e003c00b8237273e002c70596910cea404c4728849002602fc84d80048027001c00a800f002e08dc1eb82bf0026067200bc00f002a163c003801f003a005c15f8001004a009c0d182cc804f001c1ed819c804b001c00f8343004a00040d182cd07b50096003801f001e007400b874d057e002c1c78cbb060e02e4041804b02824ef48f3401f800e007400b8015001e1d3415f8001001603d40d5801f00b20b241ec83cf01ca523c0df805d0f19007e003800101c6067200ec0130029005e003800f002e06040c6833906b5005e3fd800f002a0eb40d0800700020d6c19c8019005200aca77804b0776007c00e4015800e003c00a818f0342005c1ad84c70671005e0cd81a107de58d200ac007001e0afc00a893d002e06041eb4017800e0afc00a8c850016005c9de81650f6d005e003800f0b360afc005802501fe0054642893d0002005c2cc86390c7e009c3db84c5010e49f478280072406012a013c007281e22840924025800e003c2cd82bf002a3214000802502ca0e842c04025800e003c15f8015190a24f4000800b0f6e4ef400b811100fe0f5c93e809b0047012c78240178e9a1bb437984e925e10056003800f0e9a0afc000800b002e33d405280150b3602a42cc86ed0de613a410c8c771e99005600581810029005e00583dd0d4600560bd90e51d52020403e87b701421602007c007057e000400585b1186e008c00a800f002e084c8738ea928fa106c3db80b923c9003e003801500460afc2d88c37000233d400780a522023aa40d18226802b001c15f85b1004624f40078e7728ba002c002822b032a00549de908a8047001c2d88023031e005a011c007057e16c461b8001075a008c01291f319ea02941134025800e50bc15f80250342063c0cd836124fa5a7c65f4025800e0afc28d818b02c20d82011c0010345003e00382bf0b62389c61b8001001602a473b81ad1a324a8467a92bb014a0014115801521a64ef4213800f15a203cc10f82b90ae6192c06791d1050e2d9c59184c9169900563db850f0029008600383d6802f001c15f80db07ba01447134013800e5a0a005c007064e2d2c5af813100162d6c027924880173ba4003c00716b6001c09886ff001600bc86b80048017001c09880130dfe00e400580071516005c2ad8a22802f001c396803909c2263c572874b15620efc91782f70575004e0038b3e8017001c59f8021002e1c0c003800100162d2c0bb8013007a44ea00bc007004e008c1858017005e00940108703000e000451190f311aa1ffc52c91fb075207dc558830b002e008438e835505f259dc1a580050372363a017c00700690096003800100162d2c0128004804f0064572402580421c0c18580070ca6008c00c801714461d5411d88d711aa36dc55883c9000e03445ab4023800e2b92010c0070261007601b832a8027194c0024009aa1e469a003c01d007200040d8800b0e96008400380050012004c00c93c707a247ecac48017167a010408b89f502e649346dd830705e9004e0108009000a001c00e80010016016c00993f5167a2d148f88fcd234d004e004800500b600840008007003a00e43a58013004647c4089887311b2469c5a28a290e5a48bc1e582c8804700e4000800b0e962cf45a88aaf0e5a48bc37f852907960b24510401380120eec002805b0042001c3298001001600740d8811700460d8c008875511aa233c3ff8851202e3e1c8f88b3d16a22a24557872d0b524c1c89d8de31dca28840db8555026e06ac0628cf2801300040058021003a002400c802500262cf457193f5077600c2012c55b0071004e00380050ca603f44679017000a114c0108009003200741e9904127ea2b82004c02100124fd41e980210012433c9fa83bb004a00e427080130e5a001c00286530002002c4c7811701fa005c1b1801111aa1ffc0138b51155e295c5a68a890e3a00fa013c039000227d47718525034e068428c83d5016e0612004c007000a194c00e800100162cf45a28a55143e469c089823b11ae23544678ae11b6e405c0048b4121862ab41c084cf01a2)) (q (ReplayFast.packedGroup 4 0x194c00195bb046e004400b81171b5200a48f640118002002422c81a313e50026001800716a2001400b95d5156d000e01280070e2e003c23886ff0016001432990dd1ed2452c69688cf079a3d6c81c8003094a00242da81af0aba41ccaed8ab28007002c00380050ca634b437f871722963da400185550b6a16dc02181af20e6580a001c00b000e004400286531a5a0eec37f90dd119e3d6c81c83c7079a1c5c7b480030f6e004c0ce81730b2241cc55740138002003c10384910926093c009874f0c6e1bc410a8ae705560542009c0010722003c1dc802b013600ba008c005000e1bfc00590dd11b21e844678f5b0ca6070c38b80091a5a1d9c2db8435096a19dc009800b031e23643d081c30b6e004401985690e2e233c7ad87670cee0eec7c388d510a2000c1c8921f079a00540778c8715450056000818f000e1c5c37f8541020254a4b4f807480270004008818f00060b6c03a80132d3e0402009c0010006004416d807501f6000c1b783bb031e0e44643826c80230eec0cf818f18be06ec62d93ed188d000e38b8007000618743af8766800700d40d08007001600d400887170dfe1d5446a88510bfa37cc4678f5b2492235c41f95e71a9a00142fe87390aaa004c0cb81a5034e29dc8ee81af000614145664013800217f439c85690ace) (q (ReplayFast.packedGroup 2 0x12248cc802f0f1900060008009000a11643a680070592000c0d083fb0019004e7ba956101860f74278934680230004002800908b21d3400382c90b36065c180800d0062420401d4007800a002410a801d000e168c7944007800a007410a8f29000200242c88005003a1d340d1842d003500160048007000a) (ReplayFast.packedGroup 0 0x3e003c0028021001200447ba80050016004c000819d1976)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33830 : (runProg 6 (evenMask 217) (s33830,get4 s33830 0) p33830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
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
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h91 h96 h102 h110 h112 h114 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s33830 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3577,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z941,Z4714,Z941,Z941⟩,⟨Z1765,(R Z6492 u64 64),Z1765,Z1765⟩,⟨Z2673,Z7334,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z170 68),Z3762,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1121,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1121,Z1121⟩,⟨Z2007,(R Z6838 u64 64),Z2007,Z2007⟩,⟨(R u117 Z2836 117),(R Z7521 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z384,(R Z4162 u112 112),Z384,Z384⟩,⟨(R u121 Z1270 121),Z5557,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2157 u46 46),Z7003,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2949 57),(R Z7726 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4434 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1484,(R (R Z5665 u102 102) u112 112),Z1484,Z1484⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7187 u64 64),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R (R Z5119 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1816,(R Z6565 u64 64),Z1816,Z1816⟩,⟨(R u53 Z2724 53),(R Z7387 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3808,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1154,(R Z5401 u112 112),Z1154,Z1154⟩,⟨Z2028,Z6901,Z2028,Z2028⟩,⟨(R Z2884 u64 64),(R Z7587 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z450,Z4212,Z450,Z450⟩,⟨Z1316,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1316,Z1316⟩,⟨Z2197,Z7044,Z2197,Z2197⟩,⟨(R u57 Z3011 57),(R Z7786 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R Z1525 u14 14),(R Z5714 u124 124),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),(R Z7224 u47 47),(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,Z3337⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3677,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),Z5155,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),Z6719,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z7439,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3859,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1177,(R (R Z5461 u91 91) u124 124),Z1177,Z1177⟩,⟨Z2066,(R Z6929 u47 47),Z2066,Z2066⟩,⟨Z2904,Z7643,Z2904,Z2904⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z4320 u32 32) u91 91) u96 96),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1347,(R (R Z5620 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2232,Z7095,Z2232,Z2232⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7834 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4498 u102 102),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1566,(R Z5821 u112 112),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7255,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3726,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1082,(R (R Z5245 u32 32) u96 96),Z1082,Z1082⟩,⟨(R Z1919 u102 102),Z6781,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7471 u47 47),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3882,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1211,(R (R Z5512 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u121 Z2112 121),(R Z6968 u47 47),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2926 57),Z7692,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4378,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5643 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2254,Z7161,Z2254,Z2254⟩,(R u110 Z3200 110)⟩,⟨⟨(R Z887 u50 50),Z4604,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u1 Z1663 1),Z6193,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z7286 u64 64),Z2635,Z2635⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3583,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u91 91),(R (R Z5060 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,Z6509,Z1787,Z1787⟩,⟨Z2684,(R Z7350 u47 47),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z174 68),Z3787,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1125,(R (R Z5344 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2012,(R Z6871 u47 47),Z2012,Z2012⟩,⟨(R u117 Z2846 117),(R Z7560 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4175,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1282 u91 91),(R (R (R Z5588 u32 32) u96 96) u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u110 Z2163 110),(R Z7015 u64 64),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u57 Z2956 57),(R Z7738 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4438 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1496,(R Z5676 u102 102),Z1496,Z1496⟩,⟨(R (R Z2319 u46 46) u47 47),Z7193,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),(R Z6592 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),(R Z7397 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3827,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1160,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1160,Z1160⟩,⟨Z2033,Z6908,Z2033,Z2033⟩,⟨Z2892,(R Z7604 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z464,Z4224,Z464,Z464⟩,⟨Z1325,(R (R Z5606 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2213,(R Z7052 u64 64),Z2213,Z2213⟩,⟨(R u57 Z3015 57),(R (R Z7795 u47 47) u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4462 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1533,Z5730,Z1533,Z1533⟩,⟨Z2444,Z7229,Z2444,Z2444⟩,Z3353⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3684,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),Z6733,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7444,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z317,Z3863,Z317,Z317⟩,⟨Z1181,(R Z5479 u91 91),Z1181,Z1181⟩,⟨(R (R Z2080 u102 102) u112 112),Z6935,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2908,(R Z7657 u47 47),Z2908,Z2908⟩⟩,⟨⟨Z546,(R Z4332 u91 91),Z546,Z546⟩,⟨Z1364,(R (R Z5624 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2236,Z7108,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7842 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4506 u102 102),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u15 Z1570 15),(R Z5845 u112 112),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u114 Z2601 114),(R Z7262 u47 47),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3732,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1093,(R Z5256 u102 102),Z1093,Z1093⟩,⟨(R Z1946 u46 46),(R Z6790 u47 47),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2808 53),(R Z7476 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3886,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1224,(R (R Z5517 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u121 Z2121 121),Z6976,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2930 121),Z7700,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4392,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z5647 u32 32) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2261,(R Z7166 u64 64),Z2261,Z2261⟩,(R Z3233 u64 64)⟩,⟨⟨Z895,Z4632,Z895,Z895⟩,⟨(R u65 Z1694 65),Z6253,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2647,Z7293,Z2647,Z2647⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),Z5078,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1799,(R Z6532 u64 64),Z1799,Z1799⟩,⟨(R u114 Z2693 114),Z7365,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u1 Z181 1),Z3794,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1129,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1129,Z1129⟩,⟨Z2018,(R Z6883 u64 64),Z2018,Z2018⟩,⟨Z2869,Z7568,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z418 65),Z4182,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1300,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1300,Z1300⟩,⟨(R u110 Z2174 110),(R Z7026 u64 64),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u121 (R u114 Z2981 114) 121),(R Z7756 u47 47),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1500,(R Z5682 u102 102),Z1500,Z1500⟩,⟨(R u110 Z2325 110),(R Z7199 u47 47),(R u110 Z2325 110),(R u110 Z2325 110)⟩,(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨(R u68 Z1012 68),(R Z5130 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),(R Z6671 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),Z7414,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3833,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1165,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1165,Z1165⟩,⟨Z2042,(R Z6914 u47 47),Z2042,Z2042⟩,⟨Z2896,(R Z7626 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u78 Z478 78),(R Z4244 u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1336,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1336,Z1336⟩,⟨Z2221,Z7071,Z2221,Z2221⟩,⟨Z3062,(R Z7805 u47 47),Z3062,Z3062⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4466 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u78 Z1543 78),Z5759,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2451 u79 79) u112 112),Z7239,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3710,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5236 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),(R Z6747 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),(R Z7452 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z330,Z3874,Z330,Z330⟩,⟨Z1192,(R (R Z5500 u91 91) u124 124),Z1192,Z1192⟩,⟨(R u57 Z2086 57),(R Z6943 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2914 57),(R Z7675 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4360 u91 91) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1396,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1396,Z1396⟩,⟨Z2240,Z7126,Z2240,Z2240⟩,⟨Z3158,(R (R Z7852 u47 47) u64 64),Z3158,Z3158⟩⟩,⟨⟨Z833,Z4574,Z833,Z833⟩,⟨Z1594,Z5989,Z1594,Z1594⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7271 u64 64),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3460⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3738,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1107,Z5283,Z1107,Z1107⟩,⟨Z1977,Z6807,Z1977,Z1977⟩,⟨(R u53 Z2818 53),Z7481,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4139 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1232 u96 96),(R Z5521 u102 102),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2128 121),Z6986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2935 121),(R Z7715 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4424 u32 32) u96 96) u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1469,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1469,Z1469⟩,⟨Z2268,Z7173,Z2268,Z2268⟩,Z3243⟩,⟨⟨(R u114 Z905 114),(R Z4656 u112 112),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R Z1706 u113 113),Z6329,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2659,Z7302,Z2659,Z2659⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1808,Z6545,Z1808,Z1808⟩,⟨(R u114 Z2704 114),(R Z7376 u64 64),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3801,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1135,Z5374,Z1135,Z1135⟩,⟨Z2024,Z6895,Z2024,Z2024⟩,⟨(R Z2880 u64 64),(R Z7577 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4202 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1311,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1311,Z1311⟩,⟨(R u110 Z2179 110),(R (R Z7035 u47 47) u64 64),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u57 Z3001 57),(R Z7762 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4454 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1518,(R (R Z5692 u102 102) u112 112),Z1518,Z1518⟩,⟨Z2347,(R Z7212 u47 47),Z2347,Z2347⟩,Z3319⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3651,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z5141 u112 112),Z1023,Z1023⟩,⟨(R u4 Z1838 4),(R Z6712 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z7428,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3840,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1172,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1172,Z1172⟩,⟨Z2047,Z6921,Z2047,Z2047⟩,⟨Z2900,Z7637,Z2900,Z2900⟩⟩,⟨⟨(R u15 Z505 15),(R Z4302 u124 124),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1340,(R (R Z5615 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2225,Z7080,Z2225,Z2225⟩,⟨(R Z3073 u64 64),(R (R Z7816 u47 47) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4471 u102 102),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1548 u96 96),Z5788,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7247 u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3718,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1911 117),Z6762,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7460 u64 64),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3878,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1205,(R Z5508 u91 91),Z1205,Z1205⟩,⟨(R u57 Z2095 57),Z6953,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2919 57),(R (R Z7686 u47 47) u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4371 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1404,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1404,Z1404⟩,⟨Z2245,Z7143,Z2245,Z2245⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u65 Z851 65),Z4588,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6100 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7280 u47 47),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3758,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1115,(R Z5296 u112 112),Z1115,Z1115⟩,⟨Z2000,(R Z6828 u64 64),Z2000,Z2000⟩,⟨(R u53 Z2822 53),(R Z7488 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4144 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1239 57),Z5540,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2140,Z6992,Z2140,Z2140⟩,⟨(R u121 Z2941 121),Z7721,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4430 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1473,(R (R Z5660 u102 102) u124 124),Z1473,Z1473⟩,⟨(R Z2290 u112 112),Z7182,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3247⟩,⟨⟨Z932,(R Z4668 u112 112),Z932,Z932⟩,⟨(R Z1736 u50 50),Z6409,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2663 u113 113),Z7309,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z956,Z4719,Z956,Z956⟩,⟨Z1771,Z6493,Z1771,Z1771⟩,⟨Z2674,(R Z7342 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z171 68),Z3763,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1122,(R (R Z5341 u32 32) u96 96),Z1122,Z1122⟩,⟨Z2008,(R Z6847 u64 64),Z2008,Z2008⟩,⟨(R u117 Z2843 117),(R Z7530 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z387,(R Z4164 u112 112),Z387,Z387⟩,⟨(R u121 Z1271 121),Z5564,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2159 u46 46),Z7004,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2950 57),(R Z7730 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z644,(R (R Z4435 u32 32) u96 96),Z644,Z644⟩,⟨Z1485,(R (R Z5669 u102 102) u124 124),Z1485,Z1485⟩,⟨Z2295,Z7189,Z2295,Z2295⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1817,(R Z6568 u64 64),Z1817,Z1817⟩,⟨(R u53 Z2725 53),(R Z7389 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3809,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1156,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1156,Z1156⟩,⟨Z2029,Z6902,Z2029,Z2029⟩,⟨(R Z2885 u64 64),Z7595,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z456,Z4214,Z456,Z456⟩,⟨Z1317,(R (R Z5603 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2198,Z7048,Z2198,Z2198⟩,⟨(R u57 Z3012 57),(R Z7788 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5715,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2438,(R Z7226 u64 64),Z2438,Z2438⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3680,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1039 53),Z5168,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1857 68),Z6725,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2749 117),(R Z7441 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3860,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1178,(R (R Z5470 u91 91) u124 124),Z1178,Z1178⟩,⟨(R (R Z2077 u102 102) u112 112),Z6930,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2905,(R Z7649 u47 47),Z2905,Z2905⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4322 u91 91) u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1349,(R (R Z5621 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2233,Z7096,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7835,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z758,(R Z4499 u102 102),Z758,Z758⟩,⟨(R u15 Z1567 15),(R Z5829 u124 124),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7256 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3727,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1087,(R (R Z5246 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1931,Z6782,Z1931,Z1931⟩,⟨(R u117 Z2788 117),Z7472,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3883,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1212,(R (R Z5513 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u121 Z2115 121),(R Z6970 u64 64),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2927 57),(R Z7694 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4382,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z5644 u32 32) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2255,(R Z7162 u64 64),Z2255,Z2255⟩,Z3206⟩,⟨⟨(R Z888 u50 50),(R Z4612 u124 124),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u1 Z1668 1),Z6213,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2639,(R Z7290 u47 47),Z2639,Z2639⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u91 91),Z5071,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1789,Z6513,Z1789,Z1789⟩,⟨(R Z2689 u50 50),Z7351,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z175,Z3789,Z175,Z175⟩,⟨Z1126,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1126,Z1126⟩,⟨Z2013,(R Z6873 u64 64),Z2013,Z2013⟩,⟨(R u117 Z2847 117),(R (R Z7565 u47 47) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4178 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1288,Z1288⟩,⟨Z2164,(R Z7021 u64 64),Z2164,Z2164⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z7740 u64 64),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4439 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1497,(R (R Z5677 u102 102) u124 124),Z1497,Z1497⟩,⟨(R Z2320 u46 46),Z7195,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),(R Z6628 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),Z7409,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z225,Z3828,Z225,Z225⟩,⟨Z1161,(R (R (R Z5433 u32 32) u91 91) u96 96),Z1161,Z1161⟩,⟨Z2034,Z6910,Z2034,Z2034⟩,⟨Z2893,(R Z7620 u47 47),Z2893,Z2893⟩⟩,⟨⟨(R Z465 u14 14),(R Z4228 u112 112),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1328,(R (R Z5607 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2216,Z7062,Z2216,Z2216⟩,⟨(R u121 Z3036 121),(R Z7796 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4463 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u78 Z1534 78),(R Z5736 u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2448 u112 112),Z7233,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3686,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5219 u91 91) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1863 68),Z6737,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,Z7448,Z2753,Z2753⟩⟩,⟨⟨Z323,Z3866,Z323,Z323⟩,⟨Z1182,(R (R Z5485 u91 91) u124 124),Z1182,Z1182⟩,⟨(R Z2081 u112 112),Z6937,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2909,(R Z7659 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z548 4),(R Z4340 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1365,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1365,Z1365⟩,⟨Z2237,(R Z7117 u64 64),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7846 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4512 u102 102),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1571,(R Z5848 u112 112),Z1571,Z1571⟩,⟨(R u114 Z2602 114),Z7263,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3733,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1103,(R Z5261 u112 112),Z1103,Z1103⟩,⟨(R Z1948 u46 46),Z6791,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2809 53),Z7477,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3915 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1229 u96 96),(R (R (R Z5518 u32 32) u96 96) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2123 121),(R Z6979 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2931 121),Z7703,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4406,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5648 u32 32) u96 96),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2264,(R Z7170 u47 47),Z2264,Z2264⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u114 Z897 114),(R Z4640 u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u65 Z1698 65),(R Z6284 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,Z7296,Z2648,Z2648⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),Z5080,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1802,Z6533,Z1802,Z1802⟩,⟨(R u114 Z2696 114),(R Z7367 u47 47),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u1 Z182 1),Z3797,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1130,(R (R Z5350 u32 32) u96 96),Z1130,Z1130⟩,⟨Z2021,Z6884,Z2021,Z2021⟩,⟨Z2872,Z7570,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z424 65),Z4187,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,(R (R (R Z5594 u32 32) u96 96) u102 102),Z1302,Z1302⟩,⟨(R u110 Z2175 110),(R Z7028 u47 47),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u121 Z2982 121),Z7757,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z4450 u32 32) u96 96),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1505,(R Z5683 u102 102),Z1505,Z1505⟩,⟨(R u110 Z2330 110),Z7200,(R u110 Z2330 110),(R u110 Z2330 110)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3644,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5131 u102 102) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),(R Z6672 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),Z7421,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z251,Z3835,Z251,Z251⟩,⟨Z1166,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1166,Z1166⟩,⟨Z2044,Z6915,Z2044,Z2044⟩,⟨Z2897,(R (R Z7631 u47 47) u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4262 u32 32) u96 96),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1337,(R (R Z5612 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2222,Z7073,Z2222,Z2222⟩,⟨Z3067,Z7806,Z3067,Z3067⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4467 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1544,(R Z5772 u112 112),Z1544,Z1544⟩,⟨Z2472,Z7243,Z2472,Z2472⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3712,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u117 Z1064 117),(R (R Z5237 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),Z6755,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),Z7455,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3875,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1195,(R Z5501 u91 91),Z1195,Z1195⟩,⟨(R u57 Z2089 57),Z6944,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2916 57),(R Z7677 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4368 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1397,(R (R Z5630 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2241,(R Z7127 u64 64),Z2241,Z2241⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u65 Z840 65),(R Z4578 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6009,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7275 u47 47),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3465⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3739,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1108,(R Z5289 u124 124),Z1108,Z1108⟩,⟨Z1984,Z6816,Z1984,Z1984⟩,⟨(R u53 Z2819 53),(R Z7482 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4140 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1233 u96 96),(R (R Z5525 u102 102) u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2131,(R Z6989 u47 47),Z2131,Z2131⟩,⟨(R u121 Z2937 121),(R Z7717 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,(R (R Z4426 u32 32) u96 96),Z599,Z599⟩,⟨Z1470,(R (R Z5652 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2270,Z7176,Z2270,Z2270⟩,Z3244⟩,⟨⟨(R u114 Z908 114),(R Z4658 u112 112),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1712,(R Z6340 u47 47),Z1712,Z1712⟩,⟨(R Z2660 u113 113),(R Z7304 u47 47),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3601,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R (R Z5116 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1813,Z6549,Z1813,Z1813⟩,⟨(R Z2717 u124 124),(R Z7382 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3803,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1137,Z5378,Z1137,Z1137⟩,⟨Z2025,(R Z6898 u47 47),Z2025,Z2025⟩,⟨(R Z2881 u64 64),Z7579,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4204 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1312,(R (R Z5598 u32 32) u96 96),Z1312,Z1312⟩,⟨(R u110 Z2180 110),(R Z7036 u64 64),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u57 Z3002 57),(R (R Z7767 u47 47) u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4455 u32 32) u96 96),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5703 u102 102),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u110 (R u78 Z2381 78) 110),Z7216,(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,Z3321⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3671,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),Z5144,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),Z6713,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),(R Z7431 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3841,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1174,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1174,Z1174⟩,⟨Z2053,Z6923,Z2053,Z2053⟩,⟨Z2901,(R Z7640 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u15 Z512 15),(R Z4303 u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1342,(R (R Z5616 u32 32) u96 96),Z1342,Z1342⟩,⟨Z2226,(R Z7081 u64 64),Z2226,Z2226⟩,⟨(R Z3074 u64 64),(R Z7824 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4484 u102 102),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1553,(R Z5793 u124 124),Z1553,Z1553⟩,⟨(R (R Z2479 u47 47) u64 64),Z7248,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3719,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1070,(R (R Z5242 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u117 Z1913 117),(R Z6763 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2781 117),Z7461,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3879,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1206 u32 32),(R (R (R Z5509 u32 32) u96 96) u102 102),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2097 57),(R Z6958 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2920 57),(R Z7687 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4372 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1409,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1409,Z1409⟩,⟨Z2247,(R Z7144 u64 64),Z2247,Z2247⟩,(R Z3183 u46 46)⟩,⟨⟨(R Z859 u113 113),Z4590,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z6129,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2613,(R Z7282 u64 64),Z2613,Z2613⟩,Z3479⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3759,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1117,Z5305,Z1117,Z1117⟩,⟨(R Z2001 u47 47),Z6833,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2833 117),Z7501,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4150,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),Z5542,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,(R Z6998 u47 47),Z2145,Z2145⟩,⟨(R u121 Z2944 121),(R Z7722 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4431 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1474,(R Z5661 u102 102),Z1474,Z1474⟩,⟨(R (R Z2291 u112 112) u124 124),Z7183,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3256⟩,⟨⟨Z935,Z4696,Z935,Z935⟩,⟨(R Z1738 u50 50),Z6425,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R Z2665 u113 113),Z7330,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z964 u91 91),(R Z4724 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1777,Z6497,Z1777,Z1777⟩,⟨Z2675,Z7344,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z172 68),Z3784,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1123,(R (R Z5342 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2009,(R Z6855 u64 64),Z2009,Z2009⟩,⟨(R u117 Z2844 117),(R Z7538 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4171,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5570 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2161 u46 46),(R Z7006 u47 47),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2952 57),(R (R Z7731 u47 47) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z645,(R (R Z4436 u32 32) u96 96),Z645,Z645⟩,⟨Z1487,(R Z5670 u102 102),Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u47 47),Z7190,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R (R Z5122 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,Z6577,Z1818,Z1818⟩,⟨(R u53 Z2726 53),(R Z7391 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3823,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1157,(R (R Z5428 u91 91) u124 124),Z1157,Z1157⟩,⟨Z2030,Z6905,Z2030,Z2030⟩,⟨Z2890,(R Z7596 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R Z461 u14 14),Z4216,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1319,(R (R Z5604 u32 32) u96 96),Z1319,Z1319⟩,⟨(R Z2210 u47 47),(R Z7050 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3013 57),Z7789,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1531,Z5723,Z1531,Z1531⟩,⟨Z2439,Z7227,Z2439,Z2439⟩,Z3351⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3682,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5174 u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1859 68),(R Z6728 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),Z7442,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z304,Z3861,Z304,Z304⟩,⟨Z1179,(R Z5471 u91 91),Z1179,Z1179⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6931 u64 64),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z2906,(R Z7651 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4324 u91 91) u102 102),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1358,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1358,Z1358⟩,⟨Z2234,Z7105,Z2234,Z2234⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7836 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4502 u102 102) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1568,Z5833,Z1568,Z1568⟩,⟨(R u114 Z2598 114),Z7259,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3729,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1088,(R Z5247 u102 102),Z1088,Z1088⟩,⟨Z1937,Z6787,Z1937,Z1937⟩,⟨Z2806,(R Z7473 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z347 4),Z3884,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1215,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1215,Z1215⟩,⟨(R u121 Z2117 121),Z6971,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2928 57),Z7695,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4384,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5645 u32 32) u96 96),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2256,(R Z7164 u47 47),Z2256,Z2256⟩,Z3211⟩,⟨⟨(R Z890 u50 50),Z4616,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u65 Z1689 65),(R Z6224 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,(R (R Z7291 u47 47) u64 64),Z2645,Z2645⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R (R Z5075 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1790,(R Z6521 u47 47),Z1790,Z1790⟩,⟨(R Z2690 u50 50),(R Z7352 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u1 Z176 1),Z3792,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1127,(R (R Z5347 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2014,(R Z6877 u64 64),Z2014,Z2014⟩,⟨(R u117 Z2848 117),(R Z7566 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z410,(R Z4179 u124 124),Z410,Z410⟩,⟨Z1291,(R (R (R Z5590 u32 32) u96 96) u102 102),Z1291,Z1291⟩,⟨(R u110 Z2167 110),Z7022,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u121 Z2979 121),(R Z7747 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4440 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1498,(R Z5678 u102 102),Z1498,Z1498⟩,⟨(R u110 Z2322 110),Z7196,(R u110 Z2322 110),(R u110 Z2322 110)⟩,(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R (R Z5126 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),(R Z6652 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),(R Z7410 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z228,Z3829,Z228,Z228⟩,⟨Z1163,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1163,Z1163⟩,⟨Z2038,Z6911,Z2038,Z2038⟩,⟨Z2894,(R Z7622 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R Z466 u14 14),Z4238,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1330,(R (R Z5608 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2219,Z7066,Z2219,Z2219⟩,⟨(R u121 Z3037 121),(R Z7802 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4464 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1535,(R Z5737 u112 112),Z1535,Z1535⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z7235 u47 47),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3691,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),Z6740,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),(R Z7450 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3868,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1186,(R Z5486 u91 91),Z1186,Z1186⟩,⟨(R (R Z2082 u102 102) u112 112),Z6940,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z2910,(R Z7666 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4344 u91 91) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1367,(R (R Z5627 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2238,Z7122,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7847 u47 47) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4536,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u15 Z1572 15),(R Z5872 u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u114 Z2605 114),(R Z7264 u64 64),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3735,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1104,Z5263,Z1104,Z1104⟩,⟨(R Z1949 u46 46),(R Z6792 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2810 53),(R Z7478 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3923 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1230 u96 96),(R (R Z5519 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2125 121),(R Z6981 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),(R Z7704 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4420,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1447,(R (R Z5649 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2266,(R (R Z7171 u47 47) u64 64),Z2266,Z2266⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u114 Z899 114),Z4644,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u65 Z1700 65),(R Z6292 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z7298,Z2649,Z2649⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1803,Z6537,Z1803,Z1803⟩,⟨Z2698,Z7368,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z186 1),Z3799,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1132,(R (R Z5351 u32 32) u96 96),Z1132,Z1132⟩,⟨Z2022,Z6891,Z2022,Z2022⟩,⟨Z2875,(R Z7575 u47 47),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z427 65),(R Z4196 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,(R (R (R (R Z5595 u32 32) u96 96) u102 102) u124 124),Z1305,Z1305⟩,⟨Z2176,(R Z7030 u64 64),Z2176,Z2176⟩,⟨Z2999,(R Z7758 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z4451 u32 32) u96 96),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1507,(R Z5685 u102 102),Z1507,Z1507⟩,⟨Z2336,(R Z7201 u64 64),Z2336,Z2336⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3647,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5134 u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),(R Z6685 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),(R Z7422 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3837,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1167,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1167,Z1167⟩,⟨Z2045,(R Z6916 u64 64),Z2045,Z2045⟩,⟨Z2898,(R Z7632 u64 64),Z2898,Z2898⟩⟩,⟨⟨Z490,(R (R Z4264 u32 32) u96 96),Z490,Z490⟩,⟨Z1338,(R (R Z5613 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2223,Z7077,Z2223,Z2223⟩,⟨Z3068,(R Z7807 u64 64),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4468 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u78 Z1545 78),Z5781,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7245 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3713,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1065 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),Z6758,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2762 53),Z7456,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3876,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1198,(R (R Z5506 u91 91) u124 124),Z1198,Z1198⟩,⟨(R u57 Z2091 57),(R Z6945 u64 64),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2917 57),(R Z7679 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4369 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1398,(R (R Z5631 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2242,Z7135,Z2242,Z2242⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z845 65),(R Z4579 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6061,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z7277 u64 64),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3741,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1113,Z5290,Z1113,Z1113⟩,⟨(R Z1998 u47 47),Z6823,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2820 53),(R Z7486 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4142 u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1234 u96 96),(R Z5530 u102 102),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2136,Z6990,Z2136,Z2136⟩,⟨(R u121 Z2938 121),Z7718,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4428 u32 32) u96 96),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1471,(R Z5655 u102 102),Z1471,Z1471⟩,⟨Z2272,Z7177,Z2272,Z2272⟩,Z3245⟩,⟨⟨Z911,(R Z4659 u112 112),Z911,Z911⟩,⟨Z1734,(R Z6348 u64 64),Z1734,Z1734⟩,⟨(R Z2661 u113 113),Z7305,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R (R Z5117 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1814,(R Z6557 u47 47),Z1814,Z1814⟩,⟨(R u53 Z2721 53),Z7383,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3805,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,Z5380,Z1146,Z1146⟩,⟨Z2026,Z6899,Z2026,Z2026⟩,⟨Z2882,Z7580,Z2882,Z2882⟩⟩,⟨⟨Z436,(R Z4206 u102 102),Z436,Z436⟩,⟨Z1313,(R (R Z5599 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2186,Z7038,Z2186,Z2186⟩,⟨(R u57 Z3003 57),(R Z7768 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4456 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R Z5705 u102 102) u124 124),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u110 (R u78 Z2384 78) 110),Z7218,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,Z3323⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3674,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),Z5153,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),Z6716,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),(R Z7433 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z277 u102 102),Z3854,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1175,(R (R (R Z5451 u91 91) u102 102) u124 124),Z1175,Z1175⟩,⟨Z2055,Z6926,Z2055,Z2055⟩,⟨Z2902,Z7641,Z2902,Z2902⟩⟩,⟨⟨Z517,(R (R (R Z4318 u32 32) u91 91) u96 96),Z517,Z517⟩,⟨Z1344,(R (R Z5617 u32 32) u96 96),Z1344,Z1344⟩,⟨Z2228,Z7083,Z2228,Z2228⟩,⟨(R Z3075 u64 64),(R Z7826 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4488 u102 102) u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1564,Z5794,Z1564,Z1564⟩,⟨(R (R Z2480 u46 46) u64 64),Z7251,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3721,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1076,(R (R Z5243 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1914 117),(R Z6776 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2783 117),Z7466,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3880,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),(R (R Z5510 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2100 57),Z6962,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2921 57),Z7688,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4374 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1415 u32 32),(R (R (R Z5636 u32 32) u96 96) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2248,(R Z7151 u64 64),Z2248,Z2248⟩,(R u110 Z3196 110)⟩,⟨⟨Z864,Z4592,Z864,Z864⟩,⟨(R (R Z1605 u79 79) u91 91),Z6164,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2623,(R Z7284 u47 47),Z2623,Z2623⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3760,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1118,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1118,Z1118⟩,⟨Z2004,(R Z6836 u47 47),Z2004,Z2004⟩,⟨(R u117 Z2834 117),Z7502,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4156,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),(R Z5548 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,Z6999,Z2151,Z2151⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7724 u47 47),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4432 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1476,(R Z5662 u102 102),Z1476,Z1476⟩,⟨(R Z2292 u124 124),(R Z7185 u47 47),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3257⟩,⟨⟨Z938,(R Z4700 u124 124),Z938,Z938⟩,⟨(R u114 Z1746 114),(R Z6448 u64 64),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2666,(R Z7331 u64 64),Z2666,Z2666⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3581,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z966,(R Z4728 u124 124),Z966,Z966⟩,⟨Z1782,Z6501,Z1782,Z1782⟩,⟨Z2683,Z7347,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z173 68),Z3786,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1124,(R (R Z5343 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2010,(R Z6862 u64 64),Z2010,Z2010⟩,⟨(R u117 Z2845 117),(R Z7556 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4174,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z5587 u32 32) u96 96) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2162 u46 46),(R Z7008 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2953 57),(R Z7732 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4437 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1495,(R Z5672 u102 102),Z1495,Z1495⟩,⟨(R (R Z2318 u46 46) u47 47),Z7191,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R (R Z5123 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),Z6581,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2727 53),(R (R Z7396 u47 47) u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3826,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1158,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1158,Z1158⟩,⟨Z2032,Z6906,Z2032,Z2032⟩,⟨Z2891,(R Z7602 u47 47),Z2891,Z2891⟩⟩,⟨⟨(R Z462 u14 14),Z4220,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1322,(R (R (R Z5605 u32 32) u96 96) u124 124),Z1322,Z1322⟩,⟨(R Z2212 u47 47),Z7051,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3014 57),(R Z7790 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z4461 u32 32) u96 96),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u78 Z1532 78),Z5728,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2441,Z7228,Z2441,Z2441⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3683,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5195 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1860 68),(R Z6730 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),(R Z7443 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z310,Z3862,Z310,Z310⟩,⟨Z1180,(R (R Z5478 u91 91) u124 124),Z1180,Z1180⟩,⟨(R Z2079 u102 102),Z6934,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2907,Z7655,Z2907,Z2907⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4330 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1363,(R (R Z5623 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2235,Z7107,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7841 u47 47) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4504 u102 102) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u15 Z1569 15),(R Z5835 u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u114 Z2599 114),Z7260,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3730,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1090,(R (R Z5251 u102 102) u112 112),Z1090,Z1090⟩,⟨(R Z1945 u46 46),Z6788,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2807 53),Z7474,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3885,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1221,(R (R Z5516 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u121 Z2119 121),Z6973,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2929 57),(R Z7696 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4386,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5646 u32 32) u96 96),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2259,Z7165,Z2259,Z2259⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z892,(R Z4624 u112 112),Z892,Z892⟩,⟨(R u65 Z1692 65),(R Z6232 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,(R Z7292 u64 64),Z2646,Z2646⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R Z5076 u102 102),Z970,Z970⟩,⟨Z1791,Z6528,Z1791,Z1791⟩,⟨(R Z2692 u50 50),(R Z7361 u64 64),(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u1 Z180 1),Z3793,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1128,(R (R Z5348 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2016,(R (R Z6882 u47 47) u64 64),Z2016,Z2016⟩,⟨Z2859,Z7567,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z415 65),(R Z4180 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1299,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),Z1299,Z1299⟩,⟨(R u110 Z2173 110),(R Z7024 u47 47),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u121 (R u114 Z2980 114) 121),(R Z7753 u64 64),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1499,(R (R Z5680 u102 102) u112 112),Z1499,Z1499⟩,⟨(R u110 Z2323 110),Z7197,(R u110 Z2323 110),(R u110 Z2323 110)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z5127 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),(R Z6669 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),Z7412,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3830,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1164,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1164,Z1164⟩,⟨Z2041,Z6912,Z2041,Z2041⟩,⟨Z2895,(R Z7624 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z472 78),Z4240,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1335,(R (R Z5609 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2220,(R Z7067 u64 64),Z2220,Z2220⟩,⟨(R u121 Z3039 121),Z7803,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4465 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u78 Z1536 78),Z5748,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z7237 u64 64),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3707,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,Z6746,Z1871,Z1871⟩,⟨(R u53 Z2756 53),Z7451,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3873,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1189,(R (R Z5492 u91 91) u112 112),Z1189,Z1189⟩,⟨Z2083,Z6941,Z2083,Z2083⟩,⟨Z2911,(R Z7672 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z554 4),(R Z4354 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,(R (R Z5628 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2239,Z7123,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7848 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4572,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u15 Z1573 15),Z5914,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u114 Z2606 114),(R Z7269 u47 47),(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3737,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,Z5266,Z1105,Z1105⟩,⟨(R Z1950 u46 46),(R Z6805 u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2817 53),(R Z7480 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4138 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1231,(R (R Z5520 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u121 Z2126 121),Z6983,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2934 121),(R Z7709 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1450,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1450,Z1450⟩,⟨Z2267,(R Z7172 u64 64),Z2267,Z2267⟩,(R Z3237 u47 47)⟩,⟨⟨Z901,Z4648,Z901,Z901⟩,⟨(R u65 Z1703 65),Z6309,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z7301,Z2658,Z2658⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R (R Z5102 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1805,Z6541,Z1805,Z1805⟩,⟨Z2699,(R Z7369 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z193 1),Z3800,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1134,(R Z5353 u102 102),Z1134,Z1134⟩,⟨Z2023,Z6892,Z2023,Z2023⟩,⟨Z2878,Z7576,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4198,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1310,(R (R (R Z5596 u32 32) u96 96) u102 102),Z1310,Z1310⟩,⟨Z2177,(R Z7034 u47 47),Z2177,Z2177⟩,⟨(R u57 Z3000 57),(R Z7760 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z4452 u32 32) u96 96),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1509,(R (R Z5691 u102 102) u112 112),Z1509,Z1509⟩,⟨Z2339,Z7204,Z2339,Z2339⟩,Z3317⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3649,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5135 u102 102) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),(R (R Z6708 u47 47) u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),Z7425,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3839,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1169,(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124),Z1169,Z1169⟩,⟨Z2046,Z6917,Z2046,Z2046⟩,⟨Z2899,Z7633,Z2899,Z2899⟩⟩,⟨⟨Z493,Z4274,Z493,Z493⟩,⟨Z1339,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1339,Z1339⟩,⟨Z2224,(R Z7079 u47 47),Z2224,Z2224⟩,⟨Z3072,Z7810,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z716 15),(R Z4469 u102 102),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u78 Z1546 78),(R Z5786 u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7246,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3716,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),(R Z6761 u47 47),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2763 53),(R Z7458 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,⟨(R Z1203 u32 32),(R (R Z5507 u91 91) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2093 57),Z6948,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2918 57),(R Z7681 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4370 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1403,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1403,Z1403⟩,⟨Z2243,(R Z7136 u64 64),Z2243,Z2243⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u65 Z849 65),(R Z4580 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z6077,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7278,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3756,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,(R Z5294 u112 112),Z1114,Z1114⟩,⟨(R Z1999 u47 47),(R Z6826 u47 47),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u53 Z2821 53),(R (R Z7487 u47 47) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4143 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1235,(R Z5535 u112 112),Z1235,Z1235⟩,⟨Z2138,(R Z6991 u64 64),Z2138,Z2138⟩,⟨(R u121 Z2940 121),(R Z7720 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4429 u32 32) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1472,(R Z5659 u102 102),Z1472,Z1472⟩,⟨(R (R Z2289 u112 112) u124 124),Z7179,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3246⟩,⟨⟨Z917,(R Z4666 u112 112),Z917,Z917⟩,⟨(R Z1735 u50 50),Z6361,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2662 u113 113),(R Z7306 u64 64),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3603,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R (R Z5118 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,Z6561,Z1815,Z1815⟩,⟨(R u53 Z2722 53),(R Z7385 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3806,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,Z5395,Z1151,Z1151⟩,⟨Z2027,(R Z6900 u64 64),Z2027,Z2027⟩,⟨(R Z2883 u64 64),Z7586,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z440,(R Z4208 u102 102),Z440,Z440⟩,⟨Z1315,(R (R Z5600 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2189,Z7042,Z2189,Z2189⟩,⟨(R u57 Z3010 57),(R Z7784 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R Z4457 u32 32) u96 96) u124 124),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5707 u102 102),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u110 (R u78 Z2393 78) 110),Z7220,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,Z3331⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3675,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1036 53),(R Z5154 u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1853 68),Z6717,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z7435,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z281,Z3858,Z281,Z281⟩,⟨Z1176,(R (R Z5452 u91 91) u102 102),Z1176,Z1176⟩,⟨Z2062,Z6927,Z2062,Z2062⟩,⟨Z2903,(R Z7642 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z523,(R (R (R Z4319 u32 32) u91 91) u96 96),Z523,Z523⟩,⟨Z1346,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1346,Z1346⟩,⟨Z2230,(R Z7094 u64 64),Z2230,Z2230⟩,⟨Z3076,(R (R Z7831 u47 47) u64 64),Z3076,Z3076⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4496 u102 102),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u15 Z1565 15),(R Z5814 u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7254 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3410⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3722,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1079,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1079,Z1079⟩,⟨(R u117 Z1917 117),(R Z6778 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7467 u64 64),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3881,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1209,(R (R Z5511 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u57 Z2102 57),Z6965,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2922 57),Z7691,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4376 u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),(R (R (R Z5637 u32 32) u96 96) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2253,(R Z7160 u47 47),Z2253,Z2253⟩,(R u110 Z3198 110)⟩,⟨⟨Z885,(R Z4596 u112 112),Z885,Z885⟩,⟨Z1659,(R Z6168 u64 64),Z1659,Z1659⟩,⟨Z2634,Z7285,Z2634,Z2634⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3761,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1120,(R (R Z5327 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2005,Z6837,Z2005,Z2005⟩,⟨(R u117 Z2835 117),(R Z7511 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4160,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),(R Z5556 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2156,(R Z7000 u64 64),Z2156,Z2156⟩,⟨(R u57 Z2947 57),Z7725,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4433 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1479,(R Z5664 u102 102),Z1479,Z1479⟩,⟨(R (R Z2293 u112 112) u124 124),Z7186,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3258⟩,⟨⟨Z940,Z4704,Z940,Z940⟩,⟨(R Z1760 u102 102),Z6453,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2671,Z7332,Z2671,Z2671⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33830 ok33830)
