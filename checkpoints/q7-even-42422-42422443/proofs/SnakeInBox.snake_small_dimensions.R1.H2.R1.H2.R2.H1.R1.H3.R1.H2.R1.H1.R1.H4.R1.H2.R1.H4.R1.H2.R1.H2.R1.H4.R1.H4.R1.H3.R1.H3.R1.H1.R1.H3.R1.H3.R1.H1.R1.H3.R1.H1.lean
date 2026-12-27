import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s36318 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3260753) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 140752723279892) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 1153030366190682132) (lf 7047159881) (lf 7047159881)) (lf 2056429)) (node (node (lf 96217938911371) (lf 94568603549726) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288719405) (lf 1044959919931719728) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967751) (lf 1153022670011826202) (lf 131405666967751) (lf 131405666967751)) (lf 2023651)) (node (node (lf 1677910037) (lf 2080894) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 7674485122781442850828) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 1153029268558086192) (lf 122610110881943) (lf 122610110881943)) (lf 1153060609606910140)) (node (node (lf 11208532131) (lf 125358016593996) (lf 11208532131) (lf 11208532131)) (node (lf 12819226783) (lf 6789140487533087719438) (lf 12819226783) (lf 12819226783)) (node (lf 1859779) (lf 1153049061915164752) (lf 1859779) (lf 1859779)) (lf 3326231))) (node (node (node (lf 598041) (lf 3195229) (lf 598041) (lf 598041)) (node (lf 97318390292645) (lf 1022408385213284378) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 8559982887014198624278) (lf 13758980291) (lf 13758980291)) (lf 892973)) (node (node (lf 5435957261) (lf 112161729380396) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 1022421581634715708) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125265038) (lf 6936768495413189017636) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023543)) (node (node (lf 1269787) (lf 98966650126366) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 7674638245168773726220) (lf 105016045559963) (lf 105016045559963)) (node (lf 1549287205854838808) (lf 7674701319752812838968) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 140204310388959)) (node (node (lf 125905692598437) (lf 9150621013826612281444) (lf 125905692598437) (lf 125905692598437)) (node (lf 4765294659) (lf 8191210130727875624974) (lf 4765294659) (lf 4765294659)) (lf 57731273252903) (lf 3375405))) (node (node (node (lf 10403029131) (lf 3506539) (lf 10403029131) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 1022418281489170468) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 8191183113528157863958) (lf 114912724082829) (lf 114912724082829)) (lf 1040495)) (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 1022438074846249028) (lf 101716973740197) (lf 101716973740197)) (node (lf 712787) (lf 6789194543922755797030) (lf 712787) (lf 712787)) (lf 2023639)) (node (node (lf 6375596059) (lf 8486529181489698734110) (lf 6375596059) (lf 6375596059)) (node (lf 33539064504365) (lf 1153030365653811212) (lf 33539064504365) (lf 33539064504365)) (node (lf 1558297154291318810) (lf 7674737350748855124028) (lf 1558297154291318810) (lf 1558297154291318810)) (lf 3416479)) (node (node (lf 15503515811) (lf 1022439170599796748) (lf 15503515811) (lf 15503515811)) (node (lf 15369543875) (lf 7674521155976508391444) (lf 15369543875) (lf 15369543875)) (lf 7047274569) (lf 3473723))) (node (node (node (lf 94567664820362) (lf 3187075) (lf 94567664820362) (lf 94567664820362)) (node (lf 97318524477583) (lf 1022425978204897318) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 1153042460952985622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7047094321)) (node (node (lf 12147925139) (lf 136353133035596) (lf 12147925139) (lf 12147925139)) (node (lf 12819308711) (lf 140754334384208) (lf 12819308711) (lf 12819308711)) (node (lf 120960776290452) (lf 1153022671488221232) (lf 120960776290452) (lf 120960776290452)) (lf 1153058410315055288)) (node (node (lf 105014031999119) (lf 112162266251316) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 5682272792713718054926) (lf 1564735) (lf 1564735)) (node (lf 69825364418591) (lf 1153030369411907652) (lf 69825364418591) (lf 69825364418591)) (lf 3211535)) (node (node (lf 12416524455) (lf 1022435872199081998) (lf 12416524455) (lf 12416524455)) (node (lf 127008023109831) (lf 8117360107336654782484) (lf 127008023109831) (lf 127008023109831)) (lf 1117020816129425608) (lf 3162439)))) (node (node (node (node (lf 1161964990027153418) (lf 3490135) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 12550758563) (lf 1022413882503069718) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 1153035863748902932) (lf 15638012103) (lf 15638012103)) (lf 2056431)) (node (node (lf 783713206245908618) (lf 112160789856286) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 97318524526761) (lf 140754334122032) (lf 97318524526761) (lf 97318524526761)) (node (lf 131405666967695) (lf 8191210137324945391642) (lf 131405666967695) (lf 131405666967695)) (lf 2056403)) (node (node (lf 204821) (lf 138553901154406) (lf 204821) (lf 204821)) (node (lf 16711622825) (lf 6051207673089068548108) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631447) (lf 8191291214212866113584) (lf 122609976631447) (lf 122609976631447)) (lf 69826975096895)) (node (node (lf 12013887651) (lf 9150621000632472748108) (lf 12013887651) (lf 12013887651)) (node (lf 1144019321196232862) (lf 7674638246268285353998) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 64328208785445) (lf 3244321))) (node (node (node (lf 1384593) (lf 3391845) (lf 1384593) (lf 1384593)) (node (lf 95119232770189) (lf 1022421579353014298) (lf 95119232770189) (lf 95119232770189)) (node (lf 927853687049044106) (lf 8560027923010472411158) (lf 927853687049044106) (lf 927853687049044106)) (lf 8389501005)) (node (node (lf 9731956877) (lf 136350985551916) (lf 9731956877) (lf 9731956877)) (node (lf 1466515) (lf 1044959920737026108) (lf 1466515) (lf 1466515)) (node (lf 5436465225) (lf 1153018272636338212) (lf 5436465225) (lf 5436465225)) (lf 8523800679)) (node (node (lf 102815008776339) (lf 9297996769550045495326) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 1153018271025725452) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384969) (lf 7674728341350577111096) (lf 14564384969) (lf 14564384969)) (lf 9445881521099734106302)) (node (node (lf 1026919682362613922) (lf 1022401787203895308) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 14161584323) (lf 8117504219226196017166) (lf 14161584323) (lf 14161584323)) (lf 128108608413863) (lf 3359023))) (node (node (node (lf 11476787339) (lf 3441009) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 1022425978070679588) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 8191201127926667378710) (lf 121510062301381) (lf 121510062301381)) (lf 7449927759)) (node (node (lf 10403111059) (lf 113262180548666) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 140754334285892) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 8560118003799113007142) (lf 14430134467) (lf 14430134467)) (lf 13872496543863466164280)) (node (node (lf 4228112399) (lf 6862999537914772619308) (lf 4228112399) (lf 4228112399)) (node (lf 8389107765) (lf 1153042460281896972) (lf 8389107765) (lf 8389107765)) (node (lf 191323345494092) (lf 1153035866433257532) (lf 191323345494092) (lf 191323345494092)) (lf 3178761)) (node (node (lf 2751782949) (lf 1022398488803180558) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 8191048004439824875540) (lf 1630279) (lf 1630279)) (lf 7047258185) (lf 3375425))) (node (node (node (lf 112161729937549) (lf 3416479) (lf 112161729937549) (lf 112161729937549)) (node (lf 96218744414351) (lf 1022439172344627238) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523139599) (lf 8191093043734633545754) (lf 44535523139599) (lf 44535523139599)) (lf 1657385142991847472)) (node (node (lf 1252017190694215698) (lf 1687630) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 16577405079) (lf 140752723837016) (lf 16577405079) (lf 16577405079)) (node (lf 52232775721031) (lf 8191201142220318539824) (lf 52232775721031) (lf 52232775721031)) (lf 2056379)) (node (node (lf 855771350710796430) (lf 9298122882434240004148) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 7674521152677973508110) (lf 4228243487) (lf 4228243487)) (node (lf 140202699579551) (lf 1153042464039993412) (lf 140202699579551) (lf 140202699579551)) (lf 3326223)) (node (node (lf 15637749925) (lf 1022407285298987028) (lf 15637749925) (lf 15637749925)) (node (lf 1035945575865450695) (lf 6936804515414115024916) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1117020816129196200) (lf 3342663)))) (node (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 33538124898317) (lf 1022431474689376278) (lf 33538124898317) (lf 33538124898317)) (node (lf 14564335817) (lf 1153049057888632852) (lf 14564335817) (lf 14564335817)) (lf 1859755)) (node (node (lf 927837191354310794) (lf 125354929586206) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 797232803100295312) (lf 1022425979412856888) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 131406606491847) (lf 8191291202118238208026) (lf 131406606491847) (lf 131406606491847)) (lf 1728691)) (node (node (lf 729113) (lf 7895981169550786134046) (lf 729113) (lf 729113)) (node (lf 34638710399003) (lf 1153003977374351372) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061571270) (lf 8560280138883256778800) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1720444884026638398)) (node (node (lf 10773132750418941878306) (lf 139651802185806) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 4228325425) (lf 7674674275065304383502) (lf 4228325425) (lf 4228325425)) (lf 130307766132901) (lf 3195173))) (node (node (node (lf 1646761) (lf 3408231) (lf 1646761) (lf 1646761)) (node (lf 130304007577765) (lf 1022435873004388378) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140421) (lf 6936768487716607623190) (lf 51132727140421) (lf 51132727140421)) (lf 15906676941)) (node (node (lf 14026940557) (lf 136351119769646) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286629) (lf 1022435875420307518) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858316945) (lf 7010609514903689986084) (lf 114912858316945) (lf 114912858316945)) (lf 16712130791)) (node (node (lf 102265185853586) (lf 8486430102297896402974) (lf 102265185853586) (lf 102265185853586)) (node (lf 9224227824150620029082) (lf 8191183108030599725068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136903762043033) (lf 1153035866164822072) (lf 136903762043033) (lf 136903762043033)) (lf 141304359002361)) (node (node (lf 1324083581899038754) (lf 1022418279878557708) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 8338874188302428700867) (lf 8560289127390813863950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8781695141208057757862) (lf 3424565))) (node (node (node (lf 7453250302387237781643) (lf 3359091) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 1022439172210409508) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 8560145016600784257046) (lf 121510062301325) (lf 121510062301325)) (lf 7449731119)) (node (node (lf 14161240211) (lf 136351925076026) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 1022439174492110918) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564352149) (lf 8560226090190170095654) (lf 14564352149) (lf 14564352149)) (lf 136905775456441)) (node (node (lf 34636696838159) (lf 138550008840236) (lf 34636696838159) (lf 34636696838159)) (node (lf 139100906021045) (lf 5682263785514463297550) (lf 139100906021045) (lf 139100906021045)) (node (lf 6376054863) (lf 1153049060572987452) (lf 6376054863) (lf 6376054863)) (lf 3293449)) (node (node (lf 3288670245) (lf 1022408384407977998) (lf 3288670245) (lf 3288670245)) (node (lf 12027664488512367419458) (lf 7674584206371291693076) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 8121032745) (lf 3522881))) (node (node (node (lf 9961593097067841052682) (lf 3539325) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 7010555477762724118670) (lf 855780692867924016) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104534031) (lf 7231916395095520575514) (lf 52232104534031) (lf 52232104534031)) (lf 958515)) (node (node (lf 1252047977422446610) (lf 1753174) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12819161239) (lf 140754334482524) (lf 12819161239) (lf 12819161239)) (node (lf 103367511432038939215151174) (lf 7969849220534656024624) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1711436585662906428)) (node (node (lf 999903581552427150) (lf 9298194940028278063156) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216705583) (lf 1153003977508569102) (lf 69823216705583) (lf 69823216705583)) (node (lf 139652943757470) (lf 1153035867104346182) (lf 139652943757470) (lf 139652943757470)) (lf 3277077)) (node (node (lf 8560118009301034123428) (lf 1022420479438716948) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436416071) (lf 1153022669609173012) (lf 5436416071) (lf 5436416071)) (lf 892971) (lf 3359055)))) (node (node (node (node (lf 204817) (lf 3440987) (lf 204817) (lf 204817)) (node (lf 33538124849165) (lf 1044959918186889238) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 7010456384819777716246) (lf 5302231115) (lf 5302231115)) (lf 9224444023323630321834)) (node (node (lf 3288473615) (lf 139648580960286) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 1022439173552586808) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 8560289133987883630618) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121131061)) (node (node (lf 14563877015) (lf 7527055295275178770462) (lf 14563877015) (lf 14563877015)) (node (lf 11584825526706189451290) (lf 1153011673955860492) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9076798002144061472918) (lf 7674692312553558081592) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304358953151)) (node (node (lf 99517413499043) (lf 9150611998930776129622) (lf 99517413499043) (lf 99517413499043)) (node (lf 499769) (lf 7674692289463813898254) (lf 499769) (lf 499769)) (lf 8707908163813707907236) (lf 3211559))) (node (node (node (lf 1812045835) (lf 3342697) (lf 1812045835) (lf 1812045835)) (node (lf 103915460010125) (lf 140752723329050) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947140) (lf 8191147084731138834454) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906480301)) (node (node (lf 1543675923) (lf 113261777895476) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 140754334236734) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912791199888) (lf 8560226089090658467876) (lf 114912791199888) (lf 114912791199888)) (lf 17114783959)) (node (node (lf 1302559) (lf 8412679154799943008286) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 7674692288364302270476) (lf 1548349) (lf 1548349)) (node (lf 6376103963) (lf 7231979464182001549372) (lf 6376103963) (lf 6376103963)) (lf 17249059064)) (node (node (lf 11342766243) (lf 1022425976460066828) (lf 11342766243) (lf 11342766243)) (node (lf 1459221259681833026) (lf 6051207677487115059220) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 7047274597) (lf 3309881))) (node (node (node (lf 1207006484530069517) (lf 3408249) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 91277957943850287122169870) (lf 1022418281623388198) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629901) (lf 8117504223624242528278) (lf 130306960629901) (lf 130306960629901)) (lf 17114718415)) (node (node (lf 1243022086067363858) (lf 117661435084876) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 846776247694688404) (lf 1022438075651555408) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14832836757) (lf 7674674293757002055728) (lf 14832836757) (lf 14832836757)) (lf 141303956054201)) (node (node (lf 122606218076311) (lf 113261375242286) (lf 122606218076311) (lf 122606218076311)) (node (lf 1135011022429913260) (lf 7674512145478718750734) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6375989279) (lf 8560289153779092930622) (lf 6375989279) (lf 6375989279)) (lf 3244301)) (node (node (lf 7046832169) (lf 1022421578547707918) (lf 7046832169) (lf 7046832169)) (node (lf 118211393167559) (lf 7010555462912068419604) (lf 118211393167559) (lf 118211393167559)) (lf 136904835915977) (lf 3227973))) (node (node (node (lf 96216999387275) (lf 3441023) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 1022431476434206768) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300615) (lf 8560081968405024210970) (lf 114912858300615) (lf 114912858300615)) (lf 811059)) (node (node (lf 14429642899) (lf 1867876) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974287270038) (lf 140754334498910) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 119311441748167) (lf 1153025970023153712) (lf 119311441748167) (lf 119311441748167)) (lf 141304224653501)) (node (node (lf 1335331) (lf 9298122885732774887482) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 8117261024846317568014) (lf 17114325179) (lf 17114325179)) (node (lf 827491) (lf 8191345275000580702288) (lf 827491) (lf 827491)) (lf 3211543)) (node (node (lf 3959808043) (lf 1022431474555158548) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 1153024868632461332) (lf 5973286981) (lf 5973286981)) (lf 614443) (lf 3490127))))) (node (node (node (node (node (lf 286731) (lf 3342673) (lf 286731) (lf 286731)) (node (lf 11745452195) (lf 1022401787874983958) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 8117504222524730900500) (lf 13490512069) (lf 13490512069)) (lf 1941707)) (node (node (lf 113810124955787) (lf 95668115193886) (lf 113810124955787) (lf 113810124955787)) (node (lf 401455) (lf 1130531061630828592) (lf 401455) (lf 401455)) (node (lf 114912858267791) (lf 7010609509406131847194) (lf 114912858267791) (lf 114912858267791)) (lf 2023635)) (node (node (lf 204823) (lf 126459138850916) (lf 204823) (lf 204823)) (node (lf 8120639541) (lf 1152999579327774732) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 7674737344151785357360) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609606779068)) (node (node (lf 11476967587) (lf 139651667968076) (lf 11476967587) (lf 11476967587)) (node (lf 17114325167) (lf 8560027918612425900046) (lf 17114325167) (lf 17114325167)) (node (lf 1859747) (lf 1153043565162250332) (lf 1859747) (lf 1859747)) (lf 3162395))) (node (node (node (lf 598057) (lf 3318163) (lf 598057) (lf 598057)) (node (lf 103915728511147) (lf 1022413882771505178) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980235) (lf 1153006177068728342) (lf 13758980235) (lf 13758980235)) (lf 8389501029)) (node (node (lf 401425) (lf 1409068) (lf 401425) (lf 401425)) (node (lf 12148170899) (lf 1022424880169648188) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092016033906830) (lf 7674638258362913259556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523817079)) (node (node (lf 3959676955) (lf 8412526032412612132894) (lf 3959676955) (lf 3959676955)) (node (lf 103916399648939) (lf 8117360102938608271372) (lf 103916399648939) (lf 103916399648939)) (node (lf 1549304248486510616) (lf 8191210153817619808312) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 140204310257855)) (node (node (lf 125906229502117) (lf 1022395190134030348) (lf 125906229502117) (lf 125906229502117)) (node (lf 5033730115) (lf 1153025967741452302) (lf 5033730115) (lf 5033730115)) (lf 108203214782563847118798918) (lf 3391789))) (node (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 1022420480512458788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849541) (lf 8560117995003019984918) (lf 121509793849541) (lf 121509793849541)) (lf 909391)) (node (node (lf 10403094675) (lf 136351522422836) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 1022439174357893188) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761491) (lf 8117360117232259432486) (lf 1761491) (lf 1761491)) (lf 2039929)) (node (node (lf 2080563215) (lf 9150611968144450551838) (lf 2080563215) (lf 2080563215)) (node (lf 68723570860085) (lf 8117504218126684389388) (lf 68723570860085) (lf 68723570860085)) (node (lf 1558297153620230170) (lf 1153030368875036732) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3514795)) (node (node (lf 15503581351) (lf 1044959917515800588) (lf 15503581351) (lf 15503581351)) (node (lf 13758963909) (lf 1153003977911222292) (lf 13758963909) (lf 13758963909)) (lf 7047274537) (lf 3506491))) (node (node (node (lf 112159850864778) (lf 3219847) (lf 112159850864778) (lf 112159850864778)) (node (lf 105015240155279) (lf 1022431475763118118) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854107422429315212) (lf 8560289131788860375062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1657385143260479568)) (node (node (lf 12147957909) (lf 138552156323916) (lf 12147957909) (lf 12147957909)) (node (lf 12819308695) (lf 1022438076188426328) (lf 12819308695) (lf 12819308695)) (node (lf 118761350267028) (lf 7010609521500759752752) (lf 118761350267028) (lf 118761350267028)) (lf 1121531562716496056)) (node (node (lf 122606218043535) (lf 113261777895476) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341807) (lf 6789077437138304417806) (lf 4228341807) (lf 4228341807)) (node (lf 69825364353055) (lf 8191291225207982391364) (lf 69825364353055) (lf 69825364353055)) (lf 3244303)) (node (node (lf 15637749927) (lf 1044959917650018318) (lf 15637749927) (lf 15637749927)) (node (lf 963883583378350274) (lf 8191147083631627206676) (lf 963883583378350274) (lf 963883583378350274)) (lf 1117020816129425576) (lf 3211591)))) (node (node (node (node (lf 1204363) (lf 3178841) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 1022418280549646358) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 1153042460818767892) (lf 14027399365) (lf 14027399365)) (lf 1958091)) (node (node (lf 927828394321764490) (lf 113260301500446) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 97318524526737) (lf 1022420481854636088) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609439695047) (lf 8560145018799807512602) (lf 122609439695047) (lf 122609439695047)) (lf 2056371)) (node (node (lf 3825410069) (lf 138555109113976) (lf 3825410069) (lf 3825410069)) (node (lf 16711622809) (lf 6493929530858903093260) (lf 16711622809) (lf 16711622809)) (node (lf 118211661586583) (lf 8560226095687728234544) (lf 118211661586583) (lf 118211661586583)) (lf 1720444884563640414)) (node (node (lf 8338730055520019054755) (lf 117661569302606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228358201) (lf 8117360104038119899150) (lf 4228358201) (lf 4228358201)) (lf 107598678076773038304280644) (lf 3277089))) (node (node (node (lf 1646737) (lf 3424613) (lf 1646737) (lf 1646737)) (node (lf 103915460059277) (lf 1022424877887946778) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 1153011674626949142) (lf 1679437) (lf 1679437)) (lf 8389500973)) (node (node (lf 11879456911) (lf 138550008840236) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 140752723607612) (lf 12550824099) (lf 12550824099)) (node (lf 5436448841) (lf 6936804524210208047140) (lf 5436448841) (lf 5436448841)) (lf 8523800663)) (node (node (lf 102815008776331) (lf 112160789856286) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015911211163) (lf 6936804511016068513804) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885015) (lf 8117504242315940200504) (lf 16711885015) (lf 16711885015)) (lf 9445881521099733975230)) (node (node (lf 1026919682631049378) (lf 1022407284762116108) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13624729795) (lf 8191291195521168441358) (lf 13624729795) (lf 13624729795)) (lf 131407143297191) (lf 3457327))) (node (node (node (lf 13624270987) (lf 3457393) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 1022431475628900388) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 1153024868766679062) (lf 130306155323589) (lf 130306155323589)) (lf 7449927727)) (node (node (lf 12013723795) (lf 1523770) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 1022431477910601798) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 1153022670817132582) (lf 14430134419) (lf 14430134419)) (lf 13872496543863466033208)) (node (node (lf 6375596047) (lf 98967589650476) (lf 6375596047) (lf 6375596047)) (node (lf 8389107757) (lf 1153043559793541132) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1153040264479834172) (lf 16980353229) (lf 16980353229)) (lf 3211529)) (node (node (lf 3288670247) (lf 1022399588314824718) (lf 3288670247) (lf 3288670247)) (node (lf 47834058006599) (lf 1153006176934510612) (lf 47834058006599) (lf 47834058006599)) (lf 7047258153) (lf 3408193))) (node (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 105015105904783) (lf 1044959919260631078) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232238784583) (lf 6789194537325686030362) (lf 52232238784583) (lf 52232238784583)) (lf 1657384043480219696)) (node (node (lf 10256777031044749778962) (lf 126457662455886) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12819259559) (lf 1022439175968505948) (lf 12819259559) (lf 12819259559)) (node (lf 52232775720983) (lf 8560136023695180660784) (lf 52232775720983) (lf 52232775720983)) (lf 2072701)) (node (node (lf 999886538786652302) (lf 126455917625396) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341871) (lf 8117243010447808053262) (lf 8523341871) (lf 8523341871)) (node (lf 140202699514015) (lf 1153043563551637572) (lf 140202699514015) (lf 140202699514015)) (lf 3178773)) (node (node (lf 12416589993) (lf 1022408384810631188) (lf 12416589993) (lf 12416589993)) (node (lf 1035945575865442498) (lf 7010591491709087449108) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1117020815994978472) (lf 3375437)))) (node (node (node (node (lf 1597587) (lf 3342681) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 1022435872735952918) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638077641) (lf 6493947550754970746902) (lf 15638077641) (lf 15638077641)) (lf 2056395)) (node (node (lf 1187857) (lf 126454441230366) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 1022431476971077688) (lf 97318457409680) (lf 97318457409680)) (node (lf 122609439662223) (lf 8560226083593100328986) (lf 122609439662223) (lf 122609439662223)) (lf 1126035161941164210)) (node (node (lf 5973155865) (lf 94568603549726) (lf 5973155865) (lf 5973155865)) (node (lf 11584834534455804051498) (lf 6493947545257412608012) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8191327264458147414166) (lf 1153042462697816112) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14093884494345342271550)) (node (node (lf 10773348923201055662114) (lf 9150611994532729618510) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 516153) (lf 8191183109130111352846) (lf 516153) (lf 516153)) (lf 128108474179749) (lf 3260709))) (node (node (node (lf 109962438312080) (lf 3424615) (lf 109962438312080) (lf 109962438312080)) (node (lf 103915728511117) (lf 1022438072027676698) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 7010555464011580047382) (lf 44535388872717) (lf 44535388872717)) (lf 15906676909)) (node (node (lf 14027202705) (lf 139649654702126) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286613) (lf 1022439173955239998) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912791199944) (lf 7674692301558441803812) (lf 114912791199944) (lf 114912791199944)) (lf 16712130775)) (node (node (lf 102265185853578) (lf 9150512888952648220702) (lf 102265185853578) (lf 102265185853578)) (node (lf 9224227824150619963546) (lf 8560117989505461846028) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885001) (lf 1153042463234687032) (lf 16711885001) (lf 16711885001)) (lf 141304291885304)) (node (node (lf 10847144907794660253730) (lf 1022420478901846028) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1613893) (lf 1153043559927758862) (lf 1613893) (lf 1613893)) (lf 9076843046387410583718) (lf 3473717))) (node (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 34637904994319) (lf 1044959919126413348) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323533) (lf 1153025968278323222) (lf 130306155323533) (lf 130306155323533)) (lf 17114718439)) (node (node (lf 7748434236364146507923) (lf 138550948364346) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846777897163571364) (lf 1044959921408114758) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14832787605) (lf 1153035864956862502) (lf 14832787605) (lf 14832787605)) (lf 136905775325369)) (node (node (lf 52228882882575) (lf 139649520484396) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021037) (lf 6789068429939049660430) (lf 139100906021037) (lf 139100906021037)) (node (lf 8523604055) (lf 8191291221909447508030) (lf 8523604055) (lf 8523604055)) (lf 3326217)) (node (node (lf 3825541157) (lf 1022413881966198798) (lf 3825541157) (lf 3825541157)) (node (lf 12027736546106405347394) (lf 8560027921910960783380) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 108807751456828358694338600) (lf 3547567))) (node (node (node (lf 9961593105863934074890) (lf 3359103) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8781505959783715651750) (lf 1022421580829409328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104501263) (lf 7674638252865355120666) (lf 52232104501263) (lf 52232104501263)) (lf 974947)) (node (node (lf 14429659287) (lf 125358687682646) (lf 14429659287) (lf 14429659287)) (node (lf 16577454231) (lf 1044959923018727518) (lf 16577454231) (lf 16577454231)) (node (lf 103367511432038939215151126) (lf 8117423173124600873008) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1711436585126035516)) (node (node (lf 253977) (lf 112162668904506) (lf 253977) (lf 253977)) (node (lf 69823216705567) (lf 6493947546356924235790) (lf 69823216705567) (lf 69823216705567)) (node (lf 139652943691934) (lf 1153042464174211142) (lf 139652943691934) (lf 139652943691934)) (lf 3293461)) (node (node (lf 1400875) (lf 1022421578950361108) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 7674692292762348781588) (lf 5973286983) (lf 5973286983)) (lf 909387) (lf 3408207)))) (node (node (node (node (lf 335889) (lf 3473755) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651620) (lf 140752723296278) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 630859) (lf 7674539171474529533974) (lf 630859) (lf 630859)) (lf 893029)) (node (node (lf 5435957263) (lf 95669054717996) (lf 5435957263) (lf 5435957263)) (node (lf 3959857203) (lf 1044959920468590648) (lf 3959857203) (lf 3959857203)) (node (lf 8191291231262545068174) (lf 1153043560733065242) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8389566565)) (node (node (lf 12416393365) (lf 7600842271570151194654) (lf 12416393365) (lf 12416393365)) (node (lf 11584834533905444192282) (lf 6789194529629104635916) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9076798001593970114710) (lf 8191201146618365050936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304358887647)) (node (node (lf 125905692565667) (lf 126459138850916) (lf 125905692565667) (lf 125905692565667)) (node (lf 499761) (lf 8191201123528620867598) (lf 499761) (lf 499761)) (lf 1044961022799544484) (lf 3227943))) (node (node (node (lf 5033271307) (lf 3359083) (lf 5033271307) (lf 5033271307)) (node (lf 130304812884133) (lf 140754333941786) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 1153018271696814102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1135037413527748780)) (node (node (lf 1812111379) (lf 117659824472116) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 1022425980218163268) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912791167120) (lf 1153035864822644772) (lf 114912791167120) (lf 114912791167120)) (lf 2089207)) (node (node (lf 2080595991) (lf 125354929586206) (lf 2080595991) (lf 2080595991)) (node (lf 4094124085) (lf 1153024868095590412) (lf 4094124085) (lf 4094124085)) (node (lf 6376022043) (lf 7674701321951836094524) (lf 6376022043) (lf 6376022043)) (lf 17249042680)) (node (node (lf 11745435815) (lf 1022431474018287628) (lf 11745435815) (lf 11745435815)) (node (lf 1459221259950293061) (lf 6493929535256949604372) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 66527500755045) (lf 3359035))) (node (node (node (lf 95117487743115) (lf 3424633) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015240155307) (lf 1022420480646676518) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854109071898132676) (lf 8191291199919214952470) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114718383)) (node (node (lf 151736094466066) (lf 1671244) (lf 151736094466066) (lf 151736094466066)) (node (lf 846777897163456660) (lf 1022439175163199568) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14564237461) (lf 8117396151526836600880) (lf 14564237461) (lf 14564237461)) (lf 136904835801273)) (node (node (lf 105014032031887) (lf 126455514972206) (lf 105014032031887) (lf 105014032031887)) (node (lf 138551150198964) (lf 8191020979543525720078) (lf 138551150198964) (lf 138551150198964)) (node (lf 8523603999) (lf 1153043563148984382) (lf 8523603999) (lf 8523603999)) (lf 3260685)) (node (node (lf 7046897705) (lf 1022424877082640398) (lf 7046897705) (lf 7046897705)) (node (lf 118211393151171) (lf 7231916391796985692180) (lf 118211393151171) (lf 118211393151171)) (lf 136904835915945) (lf 3260741))) (node (node (node (lf 113809185431691) (lf 3473791) (lf 113809185431691) (lf 113809185431691)) (node (lf 8781505959233624260750) (lf 1022435874480783408) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609573945547) (lf 1153018271965249562) (lf 122609573945547) (lf 122609573945547)) (lf 679987)) (node (node (lf 14429708439) (lf 1884262) (lf 14429708439) (lf 14429708439)) (node (lf 1107986675349635222) (lf 140753059471464) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 119311441748119) (lf 7674728336952530599984) (lf 119311441748119) (lf 119311441748119)) (lf 141304224522429)) (node (node (lf 2617548835) (lf 8486529196882861523002) (lf 2617548835) (lf 2617548835)) (node (lf 105015911243935) (lf 8191048001141289992206) (lf 105015911243935) (lf 105015911243935)) (node (lf 843875) (lf 1153042464845299792) (lf 843875) (lf 843875)) (lf 3227927)) (node (node (lf 11745468587) (lf 1022435872601735188) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 7674701299961603538964) (lf 7047028805) (lf 7047028805)) (lf 13355938164704931299370) (lf 3539279))))) (node (node (node (node (node (lf 548875) (lf 3424599) (lf 548875) (lf 548875)) (node (lf 12550791339) (lf 1022407285433204758) (lf 12550791339) (lf 12550791339)) (node (lf 14027399367) (lf 8191291198819703324692) (lf 14027399367) (lf 14027399367)) (lf 1941675)) (node (node (lf 113811198697611) (lf 98966650126366) (lf 113811198697611) (lf 113811198697611)) (node (lf 401453) (lf 140749300326448) (lf 401453) (lf 401453)) (node (lf 131406606508239) (lf 8191201130125690634266) (lf 131406606508239) (lf 131406606508239)) (lf 2023603)) (node (node (lf 3825410071) (lf 136354743648356) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289616048152) (lf 6493920523659648335884) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441649815) (lf 1153030368069730352) (lf 119311441649815) (lf 119311441649815)) (lf 1139548160517701820)) (node (node (lf 12013838499) (lf 9150611993433217990732) (lf 12013838499) (lf 12013838499)) (node (lf 17114325151) (lf 8117315068041846112270) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 1153049062720471132) (lf 1876069) (lf 1876069)) (lf 3178785))) (node (node (node (lf 1188989886728962064) (lf 3514795) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 97318390292621) (lf 1022418280818081818) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198019) (lf 6789140491931134230550) (lf 13893198019) (lf 13893198019)) (lf 7315693645)) (node (node (lf 663569) (lf 125355869110316) (lf 663569) (lf 663569)) (node (lf 1532083) (lf 1022431477239513148) (lf 1532083) (lf 1532083)) (node (lf 1712209) (lf 8117360116132747804708) (lf 1712209) (lf 1712209)) (lf 8121147495)) (node (node (lf 3959644171) (lf 7527109338470707314718) (lf 3959644171) (lf 3959644171)) (node (lf 103916399648923) (lf 8191147079233580695564) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900403601495359512) (lf 8560145035292481929272) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 140203773386943)) (node (node (lf 810742502202319010) (lf 1022398488668962828) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13356277955) (lf 1153029266276384782) (lf 13356277955) (lf 13356277955)) (lf 108203214782563847118798886) (lf 3440941))) (node (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 1022421580024102948) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 1153022669743390742) (lf 112713566560397) (lf 112713566560397)) (lf 909359)) (node (node (lf 12013707411) (lf 138550545711156) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995749) (lf 1044959921273897028) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728707) (lf 8560081975002093977638) (lf 1728707) (lf 1728707)) (lf 66527500640313)) (node (node (lf 4228112407) (lf 9150620975343705309214) (lf 4228112407) (lf 4228112407)) (node (lf 68723570860077) (lf 8560226075896518934540) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 8191291220809935880252) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 1035923583082487970) (lf 140752723214348) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 15369609413) (lf 6493947549655459119124) (lf 15369609413) (lf 15369609413)) (lf 66527500755017) (lf 3522875))) (node (node (node (lf 918828891648401546) (lf 3375485) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 131404458762415) (lf 1022435873809694758) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898083468) (lf 1153043560464629782) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1657385143260479536)) (node (node (lf 98966248267922) (lf 139651667968076) (lf 98966248267922) (lf 98966248267922)) (node (lf 16577454265) (lf 1022439175700070488) (lf 16577454265) (lf 16577454265)) (node (lf 120960373522580) (lf 7674692308155511570480) (lf 120960373522580) (lf 120960373522580)) (lf 2072827)) (node (node (lf 122608365592727) (lf 8486430114392524308532) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228341791) (lf 6936651389728249266190) (lf 4228341791) (lf 4228341791)) (node (lf 140202699579599) (lf 8560226106682844512324) (lf 140202699579599) (lf 140202699579599)) (lf 3260687)) (node (node (lf 11879653541) (lf 140752723230734) (lf 11879653541) (lf 11879653541)) (node (lf 1035941177416278210) (lf 8560081965106489327636) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1049465172316979368) (lf 3260743)))) (node (node (node (node (lf 1335435) (lf 3211609) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 1022424877619511318) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270277) (lf 8560289130689348747284) (lf 14564270277) (lf 14564270277)) (lf 1958059)) (node (node (lf 927837190414786698) (lf 117658348077086) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 797232803100295312) (lf 1022421581366280248) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 113813078204559) (lf 1153030366593335322) (lf 113813078204559) (lf 113813078204559)) (lf 1859795)) (node (node (lf 5972893717) (lf 6862963501421172195358) (lf 5972893717) (lf 5972893717)) (node (lf 136901614280873) (lf 6789077436038792790028) (lf 136901614280873) (lf 136901614280873)) (node (lf 122609976533143) (lf 1153035865627951152) (lf 122609976533143) (lf 122609976533143)) (lf 1720444884563640382)) (node (node (lf 1351717) (lf 125358150811726) (lf 1351717) (lf 1351717)) (node (lf 4228358193) (lf 8560081961807954444302) (lf 4228358193) (lf 4228358193)) (lf 107598678076773038304280612) (lf 3326241))) (node (node (node (lf 1384601) (lf 3457381) (lf 1384601) (lf 1384601)) (node (lf 103915728511141) (lf 1022425977399590938) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921925) (lf 1153012774138593302) (lf 44535388921925) (lf 44535388921925)) (lf 7315497005)) (node (node (lf 14026940559) (lf 1425454) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 1022424880303865918) (lf 12550824083) (lf 12550824083)) (node (lf 5436448785) (lf 7674674287159932289060) (lf 5436448785) (lf 5436448785)) (lf 7986798679)) (node (node (lf 837756402512576650) (lf 9298077834343338311710) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 102816351084699) (lf 7010591487311040937996) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384921) (lf 8191291218610912624696) (lf 14564384921) (lf 14564384921)) (lf 9445881521099197104318)) (node (node (lf 1026919682631073957) (lf 1022408384273760268) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14161600707) (lf 1153035863346249742) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266394310) (lf 3522863))) (node (node (node (lf 11476885643) (lf 3482023) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 1022435873675477028) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 7674701301061115166742) (lf 114912724033677) (lf 114912724033677)) (lf 8523735119)) (node (node (lf 14161207443) (lf 125356808634426) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 1022435875957178438) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832836819) (lf 8117423167627042734118) (lf 14832836819) (lf 14832836819)) (lf 141303956299993)) (node (node (lf 6375858207) (lf 9297996777246626889772) (lf 6375858207) (lf 6375858207)) (node (lf 68723570810925) (lf 1153049057351761932) (lf 68723570810925) (lf 68723570810925)) (node (lf 16913244364) (lf 1153042463503122492) (lf 16913244364) (lf 16913244364)) (lf 3227913)) (node (node (lf 3825541159) (lf 1022401787338113038) (lf 3825541159) (lf 3825541159)) (node (lf 56630687899719) (lf 6789140490831622602772) (lf 56630687899719) (lf 56630687899719)) (lf 66527500738633) (lf 3440961))) (node (node (node (lf 43433863667727) (lf 3473789) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105872015) (lf 1022418282294476848) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523106831) (lf 6936768489915630878746) (lf 44535523106831) (lf 44535523106831)) (lf 974965)) (node (node (lf 1252047977019793426) (lf 136353267253326) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12819259543) (lf 1044959922884509788) (lf 12819259543) (lf 12819259543)) (node (lf 48934106488855) (lf 1153024870511509552) (lf 48934106488855) (lf 48934106488855)) (lf 1711436585663037532)) (node (node (lf 999903581552459926) (lf 138550545711156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341855) (lf 8191029986742780477454) (lf 8523341855) (lf 8523341855)) (node (lf 139652943757518) (lf 1153049061109858372) (lf 139652943757518) (lf 139652943757518)) (lf 3195157)) (node (node (lf 15637815465) (lf 1022413882368851988) (lf 15637815465) (lf 15637815465)) (node (lf 1646665) (lf 7674674278363839266836) (lf 1646665) (lf 1646665)) (lf 909421) (lf 3457357)))) (node (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 1022438071759241238) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 6789095455934860443670) (lf 15638143177) (lf 15638143177)) (lf 2056363)) (node (node (lf 1140973581) (lf 136350046027806) (lf 1140973581) (lf 1140973581)) (node (lf 97318457376912) (lf 1022435875017654328) (lf 97318457376912) (lf 97318457376912)) (node (lf 131405532684431) (lf 1153035864151556122) (lf 131405532684431) (lf 131405532684431)) (lf 8389599349)) (node (node (lf 10268893333) (lf 8486276979910565527582) (lf 10268893333) (lf 10268893333)) (node (lf 11584834534455804051482) (lf 1153006176397639692) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9076798002144061571222) (lf 1153043562209460272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304358953199)) (node (node (lf 10773348927599102173218) (lf 138552827412566) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 516145) (lf 8560117990604973473806) (lf 516145) (lf 516145)) (lf 1062977070778040516) (lf 3309861))) (node (node (node (lf 1138699) (lf 3457383) (lf 1138699) (lf 1138699)) (node (lf 130304812916909) (lf 1022439171539320858) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132727140365) (lf 7231916392896497319958) (lf 51132727140365) (lf 51132727140365)) (lf 16980484301)) (node (node (lf 936845489248256140) (lf 102266661453876) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339638464533) (lf 1044959920871243838) (lf 31339638464533) (lf 31339638464533)) (node (lf 941365585509941392) (lf 8560136017098110894116) (lf 941365585509941392) (lf 941365585509941392)) (lf 2040055)) (node (node (lf 102264984453258) (lf 9298086841542593069086) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224218816401005428890) (lf 1153022669072302092) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711884953) (lf 1153043562746331192) (lf 16711884953) (lf 16711884953)) (lf 141304291885304)) (node (node (lf 1324114368224616482) (lf 1022421578413490188) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1459208065542299714) (lf 1153049057485979662) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 9076870067985174806694) (lf 3178809))) (node (node (node (lf 1206988890464952330) (lf 3252619) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 34637770711055) (lf 140752723410980) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 1153029266813255702) (lf 121509793800333) (lf 121509793800333)) (lf 16040911055)) (node (node (lf 1220629) (lf 139650460008506) (lf 1220629) (lf 1220629)) (node (lf 846777897163571348) (lf 140752723689542) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14161584277) (lf 6936804530807277813808) (lf 14161584277) (lf 14161584277)) (lf 141303956185305)) (node (node (lf 87421577519247) (lf 9298194935630231552044) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971885) (lf 6936642382528994508814) (lf 139100905971885) (lf 139100905971885)) (node (lf 6376054815) (lf 8560226103384309628990) (lf 6376054815) (lf 6376054815)) (lf 3178765)) (node (node (lf 7046766629) (lf 1022418280012775438) (lf 7046766629) (lf 7046766629)) (node (lf 12027736550504451858498) (lf 6789194534027151147028) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 136904835916005) (lf 3178821))) (node (node (node (lf 9961593105864873607183) (lf 3383707) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 8781442908838841073806) (lf 1022424879364341808) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465414) (lf 8117360110635189665818) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 974931)) (node (node (lf 10671546515) (lf 126458199326806) (lf 10671546515) (lf 10671546515)) (node (lf 855785096216887446) (lf 140752387334238) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103367511432038389123694614) (lf 8191210149419573297200) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 14020088509751603462204)) (node (node (lf 253969) (lf 113262180548666) (lf 253969) (lf 253969)) (node (lf 12819325103) (lf 7010456380421731205134) (lf 12819325103) (lf 12819325103)) (node (lf 1144036915261587614) (lf 1153043563685855302) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3326229)) (node (node (lf 3154485291) (lf 1022424877485293588) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 8117414150532183326740) (lf 7047028807) (lf 7047028807)) (lf 909355) (lf 3440975)))) (node (node (node (node (lf 598033) (lf 3490139) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651596) (lf 140754333909014) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 647243) (lf 8117261029244364079126) (lf 647243) (lf 647243)) (lf 1024109)) (node (node (lf 139277) (lf 98967589650476) (lf 139277) (lf 139277)) (node (lf 1482931) (lf 140752723574840) (lf 1482931) (lf 1482931)) (node (lf 8781587041621250719886) (lf 1153049058291286042) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8389566517)) (node (node (lf 14563877013) (lf 95668115193886) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559987) (lf 7010555458514021908492) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777753) (lf 8560136028093227171896) (lf 1777753) (lf 1777753)) (lf 141304358887615)) (node (node (lf 125906229436579) (lf 138553901154406) (lf 125906229436579) (lf 125906229436579)) (node (lf 466993) (lf 1153024868229808142) (lf 466993) (lf 466993)) (lf 1062975421309026468) (lf 3260711))) (node (node (node (lf 1812062219) (lf 3391851) (lf 1812062219) (lf 1812062219)) (node (lf 130303739076749) (lf 1022408385884373028) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 7674674279463350894614) (lf 114912724082885) (lf 114912724082885)) (lf 1957999)) (node (node (lf 5570207763) (lf 1474612) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025196665124454420) (lf 1022431477776384068) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912656949392) (lf 1153042461892509732) (lf 114912656949392) (lf 114912656949392)) (lf 16577781975)) (node (node (lf 2080595983) (lf 138549069316126) (lf 2080595983) (lf 2080595983)) (node (lf 4094124077) (lf 1153025967607234572) (lf 4094124077) (lf 4094124077)) (node (lf 1558297154291384394) (lf 8560145037491505184828) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3195139)) (node (node (lf 11745419427) (lf 1022435872064864268) (lf 11745419427) (lf 11745419427)) (node (lf 13758931139) (lf 6789077440436839301140) (lf 13758931139) (lf 13758931139)) (lf 57731273498665) (lf 3391803))) (node (node (node (lf 112711552835723) (lf 3449251) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510351) (lf 1022421580158320678) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 8560226081394077073430) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040714415)) (node (node (lf 151736094490645) (lf 125358016593996) (lf 151736094490645) (lf 151736094490645)) (node (lf 12819308723) (lf 1044959922079203408) (lf 12819308723) (lf 12819308723)) (node (lf 14832672917) (lf 8191183127821809025072) (lf 14832672917) (lf 14832672917)) (lf 1153058410315186392)) (node (node (lf 122606218076303) (lf 8486529190285791756334) (lf 122606218076303) (lf 122606218076303)) (node (lf 138551150198956) (lf 8559955861018387841038) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364418639) (lf 1153049060707205182) (lf 69825364418639) (lf 69825364418639)) (lf 3293453)) (node (node (lf 11342766245) (lf 1022425976594284558) (lf 11342766245) (lf 11342766245)) (node (lf 127007486173379) (lf 7305703368091958116372) (lf 127007486173379) (lf 127007486173379)) (lf 136904835899593) (lf 3293509))) (node (node (node (lf 96217938927759) (lf 3506559) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450033) (lf 1022438073504071728) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 6936804518712649908250) (lf 114912858300559) (lf 114912858300559)) (lf 13651122103079349665842)) (node (node (lf 963857191877664914) (lf 2031736) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1107989974287171734) (lf 140754334580840) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610110881991) (lf 8117450194722365145136) (lf 122610110881991) (lf 122610110881991)) (lf 139104127525053)) (node (node (lf 2885984291) (lf 9298185936127558189114) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866543) (lf 8559982882616152113166) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876195) (lf 8560289163674697580624) (lf 1876195) (lf 1876195)) (lf 3277079)) (node (node (lf 11611234467) (lf 1022439171136667668) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 8560145015501272629268) (lf 5973352521) (lf 5973352521)) (lf 1958125) (lf 3178833))))) (node (node (node (node (node (lf 286739) (lf 3473751) (lf 286739) (lf 286739)) (node (lf 11745452171) (lf 1022408384944848918) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 8560226080294565445652) (lf 14564270279) (lf 14564270279)) (lf 1958115)) (node (node (lf 113811198828687) (lf 102265185058846) (lf 113811198828687) (lf 113811198828687)) (node (lf 401449) (lf 140752723509296) (lf 401449) (lf 401449)) (node (lf 122609573945487) (lf 1153024869035114522) (lf 122609573945487) (lf 122609573945487)) (lf 2056419)) (node (node (lf 5972893719) (lf 136354877866086) (lf 5972893719) (lf 5972893719)) (node (lf 16711622837) (lf 1153002877862707212) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415255) (lf 8117504237917893689392) (lf 135804250415255) (lf 135804250415255)) (lf 2089087)) (node (node (lf 12013854883) (lf 9298185946023162839116) (lf 12013854883) (lf 12013854883)) (node (lf 140200551768223) (lf 6936768483318561112078) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731139018789) (lf 1153049062854688862) (lf 57731139018789) (lf 57731139018789)) (lf 3211553))) (node (node (node (lf 1253521) (lf 3375461) (lf 1253521) (lf 1253521)) (node (lf 103915460059301) (lf 1022420479841370138) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 8117306065240637866006) (lf 13893197963) (lf 13893197963)) (lf 7315693613)) (node (node (lf 5436219409) (lf 126455380754476) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 1022435875286089788) (lf 1466531) (lf 1466531)) (node (lf 5436465229) (lf 8560081973902582349860) (lf 5436465229) (lf 5436465229)) (lf 8121147479)) (node (node (lf 10404224882845061103626) (lf 102265185058846) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 103916399583387) (lf 8560081960708442816524) (lf 103916399583387) (lf 103916399583387)) (node (lf 1549304248486395928) (lf 1153025970560024632) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 9445881521099734106334)) (node (node (lf 1026915284316102818) (lf 1022399588180606988) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13624713411) (lf 1153030365788028942) (lf 13624713411) (lf 13624713411)) (lf 108203214782563297027211302) (lf 3457325))) (node (node (node (lf 10403045515) (lf 3408241) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 1022424878559035428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849485) (lf 7674692293861860409366) (lf 121509793849485) (lf 121509793849485)) (lf 8523735143)) (node (node (lf 14161191059) (lf 139650057355316) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995733) (lf 140752723673156) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728659) (lf 1153018272770555942) (lf 1728659) (lf 1728659)) (lf 13872496543863466164312)) (node (node (lf 6375596055) (lf 95669054717996) (lf 6375596055) (lf 6375596055)) (node (lf 4094074925) (lf 1153035863212032012) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 8560226102284798001212) (lf 8389369933) (lf 8389369933)) (lf 3383707)) (node (node (lf 1384489) (lf 140754333827084) (lf 1384489) (lf 1384489)) (node (lf 1026932878649893058) (lf 7674539170375017906196) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 8121032805) (lf 3350935))) (node (node (node (lf 112161729912970) (lf 3391869) (lf 112161729912970) (lf 112161729912970)) (node (lf 131403519221903) (lf 1022438072832983078) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 1153049058022850582) (lf 1695823) (lf 1695823)) (lf 1657385143260282928)) (node (node (lf 1237015) (lf 117661569302606) (lf 1237015) (lf 1237015)) (node (lf 12416508055) (lf 1044959922616074328) (lf 12416508055) (lf 12416508055)) (node (lf 1761367) (lf 8117414165925346115632) (lf 1761367) (lf 1761367)) (lf 2089211)) (node (node (lf 122608365592719) (lf 9298086853637220974644) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 7010438366023221690382) (lf 8523341883) (lf 8523341883)) (node (lf 122609976598687) (lf 1153035866970128452) (lf 122609976598687) (lf 122609976598687)) (lf 3293455)) (node (node (lf 12416524453) (lf 1022401787740766228) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575462789314) (lf 1153018271562596372) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 9150634525732254580904) (lf 3293511)))) (node (node (node (node (lf 1597579) (lf 3227993) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 1022425977131155478) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 1153043560330412052) (lf 15638012101) (lf 15638012101)) (lf 1859787)) (node (node (lf 927837191354318991) (lf 1294366) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 97318457409704) (lf 1022424879901212728) (lf 97318457409704) (lf 97318457409704)) (node (lf 122609439694991) (lf 8117504225823265783834) (lf 122609439694991) (lf 122609439694991)) (lf 1859763)) (node (node (lf 466969) (lf 7600833264370896437278) (lf 466969) (lf 466969)) (node (lf 1116994424494424216) (lf 8559964867118130970636) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 135804116066455) (lf 1153040263674527792) (lf 135804116066455) (lf 135804116066455)) (lf 1720444884563509310)) (node (node (lf 55528894341157) (lf 138552290541646) (lf 55528894341157) (lf 55528894341157)) (node (lf 516157) (lf 1153018271159943182) (lf 516157) (lf 516157)) (lf 107598678076771388835266596) (lf 3178789))) (node (node (node (lf 1646745) (lf 3359079) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 1022431474957811738) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 6789194535126662774806) (lf 44535388921869) (lf 44535388921869)) (lf 16980484325)) (node (node (lf 11879456909) (lf 125356003328046) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 1022431477373730878) (lf 1482805) (lf 1482805)) (node (lf 12396576851988690042896) (lf 8560118002699601379364) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17114800375)) (node (node (lf 86871821664394) (lf 113260301500446) (lf 86871821664394) (lf 86871821664394)) (node (lf 9224227824150620029098) (lf 7674674273965792755724) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043081) (lf 8560226100085774745656) (lf 136903762043081) (lf 136903762043081)) (lf 9408965512754617893054)) (node (node (lf 1368103) (lf 1022413881831981068) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 1153042460416114702) (lf 14161633475) (lf 14161633475)) (lf 9076870068535266394278) (lf 3375413))) (node (node (node (lf 13624369291) (lf 3506545) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994343) (lf 1022438072698765348) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960662733) (lf 8191210135125922136086) (lf 130306960662733) (lf 130306960662733)) (lf 8523735087)) (node (node (lf 12013756563) (lf 126456320278586) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 1022438074980466758) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564352197) (lf 8117504232420335550502) (lf 14564352197) (lf 14564352197)) (lf 136905775456473)) (node (node (lf 17044242358287) (lf 117659287601196) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399665325) (lf 5534689832924518449166) (lf 103916399665325) (lf 103916399665325)) (node (lf 1826911) (lf 1153043563014766652) (lf 1826911) (lf 1826911)) (lf 3260681)) (node (node (lf 7046766631) (lf 1022407284896333838) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 6936714443421567451156) (lf 56630687948871) (lf 56630687948871)) (lf 8121032777) (lf 3473729))) (node (node (node (lf 9961448981879765196810) (lf 3506557) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 131403384938639) (lf 1022420481317765168) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232238784527) (lf 7010555466210603302938) (lf 52232238784527) (lf 52232238784527)) (lf 958547)) (node (node (lf 1252047977422454807) (lf 138552290541646) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12013854871) (lf 140752723869788) (lf 12013854871) (lf 12013854871)) (node (lf 52232641372183) (lf 7674701315354766327856) (lf 52232641372183) (lf 52232641372183)) (lf 1711436585663037500)) (node (node (lf 999903581552459918) (lf 9298185932829023305780) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 34638576082975) (lf 8559964868217642598414) (lf 34638576082975) (lf 34638576082975)) (node (lf 122609909481630) (lf 8560226107782356140102) (lf 122609909481630) (lf 122609909481630)) (lf 3227925)) (node (node (lf 15637881001) (lf 1022418280415428628) (lf 15637881001) (lf 15637881001)) (node (lf 4899528773) (lf 8560117993903508357140) (lf 4899528773) (lf 4899528773)) (lf 893003) (lf 3490125)))) (node (node (node (node (lf 106663500726410) (lf 3391835) (lf 106663500726410) (lf 106663500726410)) (node (lf 33538393350157) (lf 1022439171270885398) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 6936669408524805292054) (lf 1663051) (lf 1663051)) (lf 1663147)) (node (node (lf 139279) (lf 138549069316126) (lf 139279) (lf 139279)) (node (lf 97318323159184) (lf 1022438074040942648) (lf 97318323159184) (lf 97318323159184)) (node (lf 131406606491791) (lf 1153042461221421082) (lf 131406606491791) (lf 131406606491791)) (lf 8121131109)) (node (node (lf 12416393367) (lf 9297933719155262193694) (lf 12416393367) (lf 12416393367)) (node (lf 11584834534455803985946) (lf 8560027917512914272268) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9076770979996205891734) (lf 1153049059767681072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304358953183)) (node (node (lf 95119098552483) (lf 139652339056726) (lf 95119098552483) (lf 95119098552483)) (node (lf 4094107697) (lf 1153022669206519822) (lf 4094107697) (lf 4094107697)) (lf 1062977070778040484) (lf 3162407))) (node (node (node (lf 1006739467) (lf 3211625) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 1044959918455324698) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458639373) (lf 7674638250666331865110) (lf 51132458639373) (lf 51132458639373)) (lf 16980484269)) (node (node (lf 1204243) (lf 112162266251316) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 140752723623998) (lf 33538661720085) (lf 33538661720085)) (node (lf 941365585509941392) (lf 1153024869706203172) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114783975)) (node (node (lf 837756402512576650) (lf 117658348077086) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227823600260169882) (lf 7010609501709550452748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117012018962432152) (lf 1153049060304551992) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 17249059068)) (node (node (lf 1324114368627277863) (lf 1022424876948422668) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 11953940561512800755778) (lf 5682272796012252938260) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 1908841) (lf 3277113))) (node (node (node (lf 1207006482650996746) (lf 3375481) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 91277957943850287122169894) (lf 1022413883576811558) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 1153030366324899862) (lf 130305886822541) (lf 130305886822541)) (lf 16040911023)) (node (node (lf 151734215417874) (lf 113263388508236) (lf 151734215417874) (lf 151734215417874)) (node (lf 828761849185206420) (lf 1022435876628267088) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14832836805) (lf 7231952435987167510576) (lf 14832836805) (lf 14832836805)) (lf 141303956185273)) (node (node (lf 105014032031895) (lf 112161863598126) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916332548268) (lf 7231790287708884205582) (lf 103916332548268) (lf 103916332548268)) (node (lf 8523604047) (lf 1153042463637340222) (lf 8523604047) (lf 8523604047)) (lf 3195149)) (node (node (lf 3825606697) (lf 1022420479036063758) (lf 3825606697) (lf 3825606697)) (node (lf 12027736550504854519879) (lf 6936768486617095995412) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 128108608659625) (lf 3195205))) (node (node (node (lf 87420906365067) (lf 3408255) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959783715651726) (lf 1022425978875985968) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465358) (lf 8191147086930162090010) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 974899)) (node (node (lf 118208171532435) (lf 136353804124246) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107989974287270054) (lf 140752723886174) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610110882003) (lf 8560145030894435418160) (lf 122610110882003) (lf 122610110882003)) (lf 141304224653533)) (node (node (lf 158331687862288) (lf 9298086856935755857978) (lf 158331687862288) (lf 158331687862288)) (node (lf 12819325087) (lf 7674539167076483022862) (lf 12819325087) (lf 12819325087)) (node (lf 1859683) (lf 1153049061244076102) (lf 1859683) (lf 1859683)) (lf 3162391)) (node (node (lf 3959791659) (lf 1022425976996937748) (lf 3959791659) (lf 3959791659)) (node (lf 5436416069) (lf 8560136008302017871892) (lf 5436416069) (lf 5436416069)) (lf 811051) (lf 3457359)))) (node (node (node (node (lf 335897) (lf 3539291) (lf 335897) (lf 335897)) (node (lf 90673421238057828838834188) (lf 1022407285701640218) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893214411) (lf 8191048005539336503318) (lf 13893214411) (lf 13893214411)) (lf 893005)) (node (node (lf 3288473613) (lf 102266124582956) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 140754334187576) (lf 12550840499) (lf 12550840499)) (node (lf 8781650092566125297806) (lf 6789194542823244169252) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7852564533)) (node (node (lf 14564139161) (lf 7527082316872943042590) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559979) (lf 7231916387398939181068) (lf 105016045559979) (lf 105016045559979)) (node (lf 1549304248486510664) (lf 1153024871048380472) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 141304358756543)) (node (node (lf 99517413531813) (lf 139654889193596) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441185969646010416) (lf 8117423154432903200782) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 1892455) (lf 3309863))) (node (node (node (lf 9597722763) (lf 3457387) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884109) (lf 1022413883442593828) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301387) (lf 8117396137233185439766) (lf 121510062301387) (lf 121510062301387)) (lf 909415)) (node (node (lf 1812127763) (lf 125356405981236) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447603) (lf 1022435875822960708) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728595) (lf 1153043561404153892) (lf 1728595) (lf 1728595)) (lf 2023655)) (node (node (lf 4228112411) (lf 139648580960286) (lf 4228112411) (lf 4228112411)) (node (lf 8389107771) (lf 1153029266142167052) (lf 8389107771) (lf 8389107771)) (node (lf 1558297154291384346) (lf 1153025970828460092) (lf 1558297154291384346) (lf 1558297154291384346)) (lf 3326211)) (node (node (lf 127005338427555) (lf 1022438071088152588) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907840311491) (lf 6936651393026784149524) (lf 125907840311491) (lf 125907840311491)) (lf 8121032807) (lf 3440955))) (node (node (node (lf 112711552868493) (lf 3473785) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015240155303) (lf 1022424878693253158) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 1153035863883120662) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1144045712428351662)) (node (node (lf 10268876947) (lf 126457528238156) (lf 10268876947) (lf 10268876947)) (node (lf 12416606359) (lf 140752723771472) (lf 12416606359) (lf 12416606359)) (node (lf 120960776290500) (lf 8560118009296671146032) (lf 120960776290500) (lf 120960776290500)) (lf 1153058410315186360)) (node (node (lf 122608365592731) (lf 8412553066105004310580) (lf 122608365592731) (lf 122608365592731)) (node (lf 138551150149804) (lf 1153002877996924942) (lf 138551150149804) (lf 138551150149804)) (node (lf 52232641437727) (lf 8560181070686570725444) (lf 52232641437727) (lf 52232641437727)) (lf 3162383)) (node (node (lf 11879653543) (lf 1022431474152505358) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044291) (lf 7674638249566820237332) (lf 127008023044291) (lf 127008023044291)) (lf 136904835899561) (lf 3342661))) (node (node (node (lf 113811198713999) (lf 3539327) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288719405) (lf 1022439173015715888) (lf 3288719405) (lf 3288719405)) (node (lf 122609573945543) (lf 8191183115727181119514) (lf 122609573945543) (lf 122609573945543)) (lf 2056439)) (node (node (lf 1253401) (lf 2064508) (lf 1253401) (lf 1253401)) (node (lf 1107989973884518550) (lf 6493893502061884063756) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804653084887) (lf 8560172052492199690288) (lf 135804653084887) (lf 135804653084887)) (lf 1153060609606910172)) (node (node (lf 3422855203) (lf 113263388508236) (lf 3422855203) (lf 3422855203)) (node (lf 140200551866527) (lf 1153006176531857422) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 1153043564356943952) (lf 1892579) (lf 1892579)) (lf 3293463)) (node (node (lf 12550774955) (lf 1044959918052671508) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 1153029266679037972) (lf 7047094345) (lf 7047094345)) (lf 1941731) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p36318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21343d34bf9996e2fe415a8d1e9b4707e46d14e118446186269ec4c10aa614fa3ddc6ef1c221eea69ccd391a791fde42687f69a73161c69c4f0d8aa61c2a785c8710fa20e7a72ece5d0ddd13e627c8692905b21fc72d47b3857220b442687b28f4b20ac42e87a49e131eac3e04f07853a3c1a3d4c8750f513c1e18382d69e0b07245354ee39dc60092781c25d04c60cda780c0251dc6016277fc60d04893bf66dd87c8906720cc42e87f49df70a9417b4ef98a56144277bc84d10591d7e430875f00e13bd637386e904c60e22779c6470b451d3642a874d00491e3640181770f8e1e32763c0251d8e0642778ce0905f53bbe415885d10d53bb612f81c49dd713f428281709dd3202c3bbc8610eed3b9e41a881a9d9f05dc767877a9dcb3b9406b880d0edb218c3b64ee587f2149a771cecd0e953b8605c80ea9dbf262c4c88551132d262e2a9855713153b7629a80329c07267c2a989948eaf380c3ab4edb87ce128a76cc69f10a72174429867c901f21544074ed78f0a3b56430875e9da705dc768c80f1d9f21543c44ecd90c61d5a765c4110db9257e1a4833f12bd3b2601281931d8f1e443a54ec58a4e1d3e012874f10213b0e166835a9d83203c42a87fe9d7f02b40194d8f9b1e0e7a75ec11f006504ce2958514826304cc00581309d630c5c75885429d770bfc17b8eb98192045c07e4eb7875a0e9426f4eb58c560d2c3794eb3855a0aac7234e558dce196c72a4eb18f8a1f4c40f4eaf8dce1adc32987289d033a04394480590ba20123fcc8250ff13ab605980329d571f4c3e24e858c0217f47424835909a20d2439c27f04b11eee43987bb1d531c34753c67706253a966dd88649d47199413e82729d4318042fe83851b113a7e01882968fe321d43f84e9d8d52191c3854e9b8156022a74cc3cf0b453a5e15584df1d2b0ef400b4e938b721992748c1eb061d3a3e28682fe9d1b103c019478390c21e0a745c74f00493a260f485e88f73208c3dc4e87898213ca742c6bb0e4d3a0e374837d0e593a06342832e9cff1904385483f907e17ea73ec6b90e4d219e355870e8e831d044334e7b894e199a716c41b0c5238b273cc2050c3139de72386189ceb1ba4102837d0cb61cbc34283369ce70f1422d4e7183fe385a737c69109c139b6374820506fa196c19786850e5d205643a88149cd70f846c54e698c9a1c426d0c6e91b41399e064812e9ccb082c0958e3b86ee38ea70bc6e9054a385a731c4c50527131c00b428f852600a41474e618dd20de46c445198d8203ec17f45138a321a0c2894e5f884e109400b4e5d9c42396e35486470e19169e2bd85a69cb315fc32a83e10d7a16d272bc41f1c5d39561be87289ca70e0c3944e5183c607742cb4e4f8afe160c0e2483b907a1c2a3a3c747107617ea40ec5fb10ca21d441d47438e862072726c6290a8e155c72686ed10ca1d1c40a88731b6539362ab841d0c9a19b4337870b1c9712e429e4e4990d2205a723c4230842005a25cc4b9102d3916009812e875f013c1d780d1002d390e1a986370485390612f82949c7f387c43c4e3d8b02160c00b4e3b8dd20a9419b4e398d56157438547ed909a1fb271bc6651c6b219c43488469c6736344224e318c42386c33287a910ea2112717c6391bd138b643b8741102e21cc3a388650a8e1bb4337853c9c5719043864e29850a199a713c57d0c5e165a712c20504ed388e2be86331bd1388670888728f5b1a4428d47458e8a1eb270fc85d106538760fc82569c3707d414082569c3302bc14a4e1786ee0cba70ac11f061d384e40a8e1190ea21923d5c84d0f55383e048808f0016009c07e474f90861d3a706c2a90d26033417c4e0b874a0f92704c1dd030206a2703c23300c138163b68e0390c61e1a063c0c7018a1a4a700c29f065d37fe36080fc9bfb0a7417c4dfb853a0aa40724d8b8d7e362a6fcc4f709fe1a4a6fbc11b006516ae2bf85ab0c3137d60c081a69be707ec0fe81c49be315f42c083c69bdf18c42f24ded891637ae1d583e29bd31ba40ff86189bcf19546f2c41f0c3137660fd8dd89bc707840194de1818603926efc0c31bbb046c0724ddb880a11fc25d4dd98cae09d26ebc4090065375611982969ba703440974dd18afe1b9c35b86929b9f08e40304dcd81860b3c0724dcb864204b26e4c4130dae17a23c8c8630f21371e002802507a21d243f0c8610fc137160ff824904860cd40208dc3815e018a6e0c6e50c5e1c026dfc41300651fbe3f785fb0e8621026dec65d094536ee43a87ba89731d0443b44b3896600ac25c4d9f8af21a7c3138d9e9b7305b4131816a8b2b15f42ca4db78ef621543b14db58d821a4a6d9c64d083a1c2c33a853c8fa31d143e84db182460c6a6d7c2a50d2536b60d18dab8afa0f142ce434d8d3a18ac1a686ee9b4b1ba4152832e9b3b1bec39b47bd9b4a1d1c4328d9d0f7a1d0443b870f0e2219b42f686ee9b3b0c543388d9c9b5321dc6d3c8690f7936963dd8873062a19dc3874da385360c4a6d0c2a5040a0cba6cfc18f0b1d367618b85f10ddd366e20785e89b33205440b87470e82219443b86ed0bda1c2a6cbc75f10c21ff241ec5fb10ee21a441e4d958d320c0c3654d9382460c5a6c8c27f0c9e0dac1cf870d1b1f1f246c6c87510e5362e2bf8657038616d26c4c6bb0e5d178e013802d052d17862f080310bc5) (ReplayFast.packedGroup 6 0x38de71b86eca03f397c80f505183ce069a827c6b505ed41362a388daa097050c0819043017e1d8c3bd80eaa09320843644d998aa63662823c0bf01d1411608d82cd061d410e01e8070a083072c0db503f8d7e16d281ec3fd15b940ee5668a650b422b9a81cc0ab04c63bd47974e3f8d52396c71f884aa06f07e412c4dc58806371281ac82110f140ce0bd8190a06308bc0d3502f93fe0adc529502d86760d1c44f494986960cfc1a48948a05718ac37950298c221a4a813c6e9054a36d2812c1ff0665401e1529006a04719540e085b4a0431db43bc501f8caa186280ec041025d406e023812ea03302a40345017854a0be280ac1d51d15404e34a86f09feb0a941bc8ff51fed404619883330d0a1834394500f854a0de4198500d8eb61dc2805c29b06760c52804c0270529401e1ba9005840a0cda7a6cf4d0e01400e351870e90b70df442d50018c6e0d4c3804fff83860bfa7fec0c901f93fee1838fe29ff315bc32c8ff78d760de43944ff58c1a0cda7f9c6370e013f7e35a8fde9fd3207c3a18eab10fa3fa27f8c6550d7a0f842d64fef882a17aa7f6c18f0d3e16327f5c5f906353fa61b987110e1e17d433b831a9fcf0d0c6d14fe58c9e1c427f1c29d05a9214635d865b10a13f8615381c49b630dbc0fc8db09fbf0c1c3704fdd853a0c1c1694fdb83f609da7ecc1fb0c313f5e26186929fab196c1be872e9fa7068c16c4fd1864a1a4a7e7ce210e1d3f3620f8f898caa3e227e5c6af0e553f2601f80168d631ac42da4fc78346165a7e2c20b06653f0e2db85ae8cfb19f44324fc18e9a1d8a7dfc617048d3ef620e806d0ca211da7ddc41f0add3ee62db859690b7196c102885a9f6f00ac1e34fb58bf2150a7d9c4c309c13ec601384bc9f5f0c840984fad8d721cba7d5c23b0c313ea63b687489f4f068c7d2c6330b393e8e1a887049f430cf40fb83169f3f197430c4f9d83fe0cba7cdc29f0d253e661b6870e9f2f1d0c43e870e9b331a8c34a8d989f2b188c34d86ec9f2701240484f9183fe38027c7c2091f1b082c7314f8b808601827c4c3e109313e1e35b86530e4d3e16315834b0ddd36666cc853d0bde17cc3768e210e153e0e2db83c90b593e0628e86c69eff38843774f7d830a06927bdc0ad04ed3de61d283e29eef04ec2794f7582862eba7b9c6530d6e101c20a85ac9ee3194c35b85b50b5a3dbe0f185ea9edb130c26f4079840e01e413b4f6b818e0b0c0724f69819237fa7b3c3b50f8e00927b2c62f0dfd3d8e20384090db93d86797849c9ebf209442b4f5d8c5e16527adc04701113d6629986e09eaf1d0442c4f5583de17927a9c6970b761b227a8c1ef0bd13d3e3a5879f03613d362ff86929e97011c0484f49818e0392739c6311ce53d1e0238e9a9e8b011c0454f438cb63d0635787269e7f196c73e4f3d8cb61cb279dc6290dd93ce631883c50b293cde31485471e06384c3764f35815a023a799c6591cf93cc631a854b0dfd3c7627e85369e0713042a38ef3883614f274cc14516e13a5e0f281ac9d0307b42f24e53883a14f2718c1f90635386e0f685e89bab1abc6e6c6590e4d1fd63fa880509e1372e055808e8937182c24d4dc5874a0f9a6d9c2ad1d2d21d60af812e90d31ba46e248638afa3c72430c2811c6121763568e9890b71b9c74048558aae36ca428c6e71ca521363748f02909715ec77948438c8a386a420c11b1b9920fe0208dca907301046e9482f815e37522c5c5790b15168e2bd85a28b4b15ec2d247a390d21e8a414c869105119f643a867c904b21d441747db90861f6a3cec8430f391e4e42187928eb7210c3ad476590861d92400c84310011f9642187e48fb321543ec479b90aa1e6a3bdc8550ef51dbe42a876e90132094404482b909a20fa411c84d1095208642e885a8f6321743d847df90ba20aa3e3c7c70fbd204e3e3883890071f1c40947e98f8e200a3ebc7c70fd11e7e411879e8f2b208c3ca473d90c61cf23cbc86310411d4e43187d68ea321843cb467d90a219f22fdc8410bf500963a980248e971d4401247498e96009239fc7490049002639f80088e7b1cf400448178ab60dcc09183150cf60c5c2fc86770bea1c4c43b8869102e150a2c6c5790b19163e2bc858e9e2f160478b4e838cb63a0a73ec6e71cf9381e0578e069ca315f47284e4383fe390a71cc64d1c7138063748e009beb07746fa4dc983de3722395c6e70e551ca637387288e5b1b9c39647278dce1c9a397c6e70e5d36263738d88866f1ba419b47038dca1c0a0c5c58303150ec62c083b08b6b15fc2da45978afa165a2cdc57d0b3516ce2bf85b28b6315fc2d845af8afe16ba2d6c57f0b590cbe374832e86631ba419843338dd20cca19ac6e9066916662be85988b3b15f42ce47058dca1c12380c6e50e011bfe37286fe9633085c1098b189e5f02240248f2d80961862795cbb5027a3272794c3e70b020eb43494f278d26034c79244cb8992132c00b4f258c223c92772c10d1dc93c9630780511c79347e68f839d19d93c8e009800b08513c86025808a9e3f189c0c7821a9e3b160c30881a904893c6e1ce8d34905b0c2c4164f1381e63c4a78cc6b30a561b8276dc00f084e3b6a78bc407081a0ec278ac41f093d3c4e2988512905b0c2401947d38a661b723e2c7c50fa620b2788c69b0c461bba787c6af1ca939761b68e5c8f4f)) (q (ReplayFast.packedGroup 6 0x1b647728ae711960d9c05e4ee59dca15f447c4ee58afe15de2dc88fa817b15dc2be857f11f623e445e86a91cb60a6c34f861b10f621e477b87b110a6162c15d80bd1dc92ade05890b68a7745fc29d8ab69eb3047c01981eb23212ade1b38ab68a770d5434086110afa15fc2c186371eb2464c29d918903520914740918d0dbd14ee8c98f631eb214ec383835306aa181c307857f0b0218dc1c4918f02ce159c18483e710c61274059882ca3273d8c7ac853b0e0e0d4c303860f0afe16048c98389231e059c2b383e7093a02c441651939eb218dc1aa9193070214ec3838570a327463478c4f638a761c1c2b983811ec54626308863723120a248c8c1e704893d8e2bf8f590b020f9429d870706a61a04346838902ca3d8c28b856ca31f14ec1a9870707120594340868f0afe160c8c481c505f53d8e29d87070a5615b27acc6810fa61a047ac82e31d963d8c29d87070c0e183c34686db0a2e463c24e81670ae1463e383856c9d971a042098eca9ec71a047b1518d8afa160c170830903524634145882ca31b181c308824504ea02a441647c583ce06a229dc36115ee0d5445e917f0afa1f1447c853b10f2396a3e2c57f11f514ee34f829b067215dc35488530a761f1418a518b8afa15fc7aa51898d021b7c0f69187953a0e7454351858afa15fc2f2518395a22b942768a16a303078c2f2517f86a6232a8bdc353119623f41aa86810c0e18dc45e89010e621ca439386ff06c2153c2a2917b20161f0c3a18541083645f679888daa2f7048c1c2888ea2f31a342705177818645d60208e3ca2e715f42bf9171805e00b42f2516f903e3aac18a516d882645ae05984baa2d319642b58d88a2cf1904351870c8e9f1d3c29051658bfa181413b51639c1245748b0c6330b29143e06080e48a17142c2878692a2bf2e3c1ce8b96a0e71e1c3b680d89bff37fc839515d830206928adc0af00c145660ef81ed0b65455e15286bf05f145560d48e0903d216ba8a9c2ab04120cba8a8c59d03d216528a7c6390491453608e8de090b31a5c42c514b815e02cc22f51498982150a8a3c52b0db945162bf86bd1fad450e271845509c145061a88700a27f1ad417c513d9efe1c2a42ec57b10b944ee7c28e3522353d5e3768f570d8d3b260ea8ec8a27319646c44825904a219289bc86d1046198a786c6ab1e1944d635a8daea267171c36351318c6a44be2a58704a25b130c8134de78afe379a6d7c6e91b5d20a6414858ca25720a436351298d8e3d7c2d15127851e0a1467651258e1a17d418951238d9244864108848a23f0a1410d511d8d7a16b288dc621050a199288cd0350e19445e32083670cf144561e78e390aba21ec3fb8474a22713348884efd9dfa0e7a888c6e70d764202887c1f7062544362db8f38a2171afc34951098d760bda86cc69121b23e3419a4dad8c7236b2883d0fb10f544161e286310b3a0b442725049a09221e2881c5c70b1a20a43645101898614da42cc5c70b1520a64148858a1ff18c422d84630b2a02c42eec5df0bba00ca87ec24b048e06641008016a1f7208c33250f98d061b8a87bc7371fbd37f635a83071bf943d634e83430ddd43ce719870aa1e30f142724fc78c663f1a877c38501f943b625984bd015a128a875c0cb019a1b3e3678692a1d309540d850e7856a0642872c0cd01961a4a871c03f01520184031905b0112438620f865d214d437e3eb8768a1bb02e406c46b18bfa182c22f44658bca1ac42f5445d88ca180c22e50db88b2111c30c478d814a1e3425750d98556082419a477587de0e8406b87750769435e13790a6836716840d950d58c66165a3ffc0a50f121ffc0bb84af0272119c82d4fa99f520372869c7770ea203a40d88139049a0222868c09d219f02e4866c7490eda035a865c6050c2e1182864c4130979427e20a909e89431f5c3c0449b89361282863c6530e5d431642882949d9305ec76481b30ea21e3c39f85c90325430e2f490c1805a14da85fc4cd0d2542f635d83850e5542ee05984bca173009c29b50b788a212f285ac0b1097542ce84784bca01300b480450b181d2001c0d850af90a20a3a856c6bb0e553c5632c8f14a15717f43058460a1531aec6e650a78c723f623bac7c70ee942963308d869d9317042dc8ec8a14700c401484baa14316e41db509f8db617a23afc03d0ebd38de30e8e36a13b0fd43a6509b816612ec0188294a133187434e83490ddd425e14e904e8f5b1b0407d87ad0a31425635f8657038616ba849c6030c2e090a848c6370e09423e22084530c310bf60e981051d150bd617e868505e91ee60f784150db617aa086c10d017213b4076479582f6006400d879f0f721e540da83050b760652846c4cf0d25422e241808ca113033c02083250269421e0678692a10b02e406b508381ae40847705081853a1a4a83fc185035141f616480e4a0f7164c2f5475d8042007401181910f2a1dcc3ae907981b241de0008054a0eb0ba416f8692a0e70bbc34950718176035a837c47f0a1a0f8a836c04100c541ae026812ea0d31e543b95067806e01c402b90659d9a1d82831c6330c3208a42cb506181b24084075505f8552005a039c03700e541763cf81b6a0b700fc054808a9d5336346dd8ea8a0b31a3c34082fa8cf319e441587c110f63aa233cc6730cf2415e38690559b520c4a829c1e50351) (ReplayFast.packedGroup 6 0x3c2937c6550b5d49b61668ddca0e30424838526b81a204d2934c2cd1bbd499e02180450c3149962809252a4c7164c1e3526188de497e0a58070a4bb0954037515d83ba457292dc46d00e14966016803101fa14dc35a90e487a70e842d083d2a4af056c7ad5255846a0a3a929c1191ff9494644585571131493e0548060a49b130c28d524b88fa122430c5249882212f2923c3ef07420f441da92458ea61f8a921c6590e5d480624d841f093242ac32e9200a4830cec1b18da2a47f1a54377523d8aca3f52754c36703ee3aa2799c5651e6548ee1aa9090a473123424a861884cf09741338618a46f05647fe523581760ad406c507b881e41ea768c1771da21482919c1190a0203f2918c3f50b421d2c917c79f036948b60838401202948ae08180bf02763b3c07452298a12033407e5227891e3c82912c1c902f60652911c1ef03ce165a910c4931e89487e261852b09c5485681080d6a25f012412e808c9ea705dc70280d69b7f100c2498f78966f02cc6df4b2d807a01ba595cb2b07320e4c59b4b2b96560e3c5964309951a0e4c55040bd9ea618dc05e8309001644bc070921e9b87090c6e182489ea718dc05e8309001644bc90f8f530e021a3c90a86d905a9487e308857d0b063b740318029015e06a412152158c6e02f47a9921f061244bc0058637017a3d4c34086110afa15fc031802b005202bc2f292150485487e7fd8edc931715b42be857f120248344c58af2a43b13b450c521b872a0e3c5375219813a0162546c399071e2a32184c637017a1c142a58308a42f3b7402e8e3c861318dc05e87011ea61cc430887050d02181c307868d0d1e15f42bf8581061247cc206840f0816100c01580310dc638f490b8243049221a414a803f093a486c13d82e72431486e340868d0afa15fc17192198a2e483471f52178d02485690586e2a427011c71e520d8aee23e2825c09720953b76308920c861318dc05e87011ea61c1439886110612090c90591f686131a3c76e802d061207b40f282d301ca47c4463d17b118e2a6a76ec6110d021a3c2be857f1dba092490991f5060e3f8c26c86e30b6e3a0420484130056485414a8375065d4856303860f0afe04c409a9195008e03ec24e8e3f919623ec48088f111d20d9c1e78e3e9dbb08bc05792150a663b7290ac68d09c648541838ddca42b1a0434782d30dc645cc07252138c221a3c12491f5060e3c94055829504c6098482751f1a3e2290454582b713dd484604b89dea41f0fb455b91eaa41b09248fa8246a4170c1c3e252098d1a0ecc27149658b422592903c10123db02e407449898b7226228f5d1eb158a0fdc56e4f05a3da3c145295205856e40ca8fcc111021227ea8fbd1f7073247e2901c0a9240300fc0444f53a3523d4c900918f1535480605e91a9231e47fe1cc8aa8a3fb02748fdc03900a947e61ce8a6ea3ef2a2c1cd8a6ca3eb15f42c19052a25f18dc05e912ea3e7152c1e351f1a3e227c415889e8a3e30acc15a8a429ea715f42bf85e11ea547be2288062a3db07540e78a3ca3d70ffc1fd8abc9d8f05ec76351e9813a02944dd50798eda41e28f3c8df0b7623728f2c53b156e104427151e38156098c14a51e1a31e27fa8efd18f146d477616787c4a3b31a342715121807e02327a9d1d904fa0c042be857f231e23f447d88f90d4a18fc7a9861b224219928ecc0bd23b1476e8ed8a81039629aa8edc1d9039e295a8ecd18f1502475e1cd8aa8a337101c8cd51d5a31e2b728e9c77d01d547464ff89f90cc227b28e7d18f15f547360148027061d472e12889e2a39300bc018830ea3832b643308a7ca31f15f42bf918ea363040c0848a130a1e27ea8cfc53914293ba60758ee90a41463e8d7918e8a1f04542875179813a00e409d80550eaf1d5c0bb48c78afa15fc46088bf118e0e741c9863f1cb6186c88340bd817a46b48bc47c58afa160c3e25179a382472405e83550c6e472c8bc8a9b060622f28bcc6c303d64114187802f023e45e437d919f2361472e308857d0b0609143e290b6a383472405e835306aa08cc8d68a81072a2ad48e08383050622b28d6c5bf0afa15fc8d651c9817a471e36191a8a38b2a4c54784331361470e34684dea38315f42bf88fb11f222f448088cb0d4a1a5c1b383032092396a8dfc45b0016018a8deca25143e0ad44f351bb89060f928dcce0920b11f6e3ed877ca3631b0c34684df09c61bec82291b0a36f018c8dac00b01c946ce340868d0afe160428b851508fe0f928d8cafb15d21b1454e51af8b7e46b62e38902a3571a04347857f0b0607141c182f8a35315f42bf85e0a34f1c7c39c51a58afa160c0f481a8a34707a412251a1890e416a8cfcf311be146762be857f1eaa3a048c3519b8afe160427e83e6a333112420583c6a32f057c09851958d021a3c2bf858305f20bec1c081c4a3271a04347838505f1464652989ff056a2a6a8c7c57d0afe24142dc8906a31b15ac2b49189882242e425d41bb837607c23e3c0250f8e0eea8bfc57d0afe224c2dc8890a2f715f42bf88c10b7222fa29dc40b0162113425e40bd86a60d5447e917b0a761bec05e857d0afe3b948bf827d11f623e446586a90c8e0d9c30d91070e1945fe85b86d5216e45cc346857d0afe138426f80e50182103c2f281e320b142de54d839d15013d8e54b839d14f902f619c83010dae))) (q (q (ReplayFast.packedGroup 6 0x4e76803828ea73719143324da186ea3682722c00f1c894e661bd936ca72f00943f484aea72b0f7c00b52d7868e4b5a9c9c0b125c14e466fa827304f607949bc4f4584e609c432e8f449ec3183430886171ec14e3e08c80fca71b07b414b4fff8d7e3ffa9c5d087025d4e2612392971fb54e1e0598296a70b09cc74d827aa70717a42cb5381a2a217a42ca537fa6ee00c420781a50b2d36966d2860d1b114df6310821c9b37165c6cd859ca6f718cc11685970b3a103c70d537981560a5a404c80909e94dde2ce91510349169e41a85a6a6eb0db42ad87109c973c3426085531c954dce0208066a6e3446c3a38844a6df171c30d8ef70f4e208c42c821d086619aa9b6c2051c014dae06080fca6d3080c0de818aa6bb1a8c883839726b94d9e311869b0b194bce32292f2a6cb07040c553638c72118a9b0c19903154d7e30d85c71dee208c42c84310cc54d762e39049a092459a883c6410c36459c2e39106a6b73fdc30693469d47195c84a81c30b6e3a8a9acc55b02461c4438785f50be619d4758535788120f8a749c2831d25192e32585b925e5414e31c914f20a6091a9aac00d002204ba891d1230cc94d4e81a91669eff3dfc3864fe7a1ea3a947f3510f85360d0488750b3816242ca80fc57f203d36ce3488db2a533040c94c527987de49e2918c1cf24613d4e0848f52a0c715f48315313812a4c4a979c61d25e53aa619e8ea8a55302fc954510b9c9e442a086c3f302194b7635192dc849702fc12543b5813a0ed2960c1032581485e31c9216a1a3040c86851158c9a445284fc1ef213d430e20a90c290c717fc43148618c8a218298ec401263948d60859234a4b7026c92d5261813649821e9c3fb07a54d462be9080a40b072490251b1822246c28bcc10322f10c261808308a69f042406b5067812a419a0d9c1cf0365439e0e990e6a67702bc99d4f35890e3cd2973c35125cd4b6e21192daa51b02a4946527583ce49d2947c115251d41ee0f4907aa4c7103c931523d8d7248f2819c1c92065216630d88589dbb17fc76e522182ba488284bc307212d2176324885ca0df101483750238d7e408a039c09500e540c60f290309dc30404770484b8d52212a776c1df1dd920be0f5882ea66b02a499a524f807e493a897c0ab225d44860549120a2d30e148b450c78d6e431a7bcc4031ef1382e2018e0aa69b1974043827aa697175439c483d8af620f472d4efd86760a0c77e4b938286051c5c9534986920a0c7859098a68f0de46d2530385464c0a77ec3631dfa49027dec5591f791bc675588710de14d161aa8700a687155c2a0534189823ac299fc6bb0e513a3e6c581c31d1d3af60f58ebca67b0f1c0078064a677079411782968a4707b42f5451f8a3e00842915339816201a299bc40508fe0fa226ac4d50d254cd601f905b0cba0222999c155266219747ad533182aa3d12997c6bd0b654cb6018802b05293cd60b18f34a657073c2c3817b03254ca6055808d225e3cb2137c20704de3cb2993c0ad090e4c960ae8f44a647180c24f53218cba127298fc1130e994c7608986c50a4d4c6e05792e0a63302ac7ad4d97812a00dc23792611b2e12ba98bc60d0c2e128a83bc0d7041e41da98ac0b108a241b2989c43720cd4c467b885e0a61f04f4596530d8bfa1834121530b80e24c2676a878502ed2cde0f68b36a60f013c0268618a60b013c21453038542005a980c0b309694bfe24380ad09693e6e3748f9aa5fb196c1c38728a5f70a841518e5ea5f3099c97bc0ab1e5d4bd620c8438a5e70a0c33252f18b0215fc34686810a224bbe20283e4a5db1b9c32d87270d02186285cced50eee01c400080e884f300ac85c427184f2183413852eb8c8a0962974c62f0e094b9e70092e58c0a1c12971c87f0e214b6696c845a8b1f21b477b858ea5c3010403052df8c3a43d296ec69522794b6e02e820100a14b6631c806108b94b5e0c78ca0a3db02e48f6529187ee0e842359290a10b0404842505da0ba1f9a673cc6d19ce33a296ac2a901a54b4e1f1926f07cd421e0689086a59f00dc96752d18bc236ae3188daaa59f025402b4ce78a72339a966c17b0361423e8478062a5970fdc74547578eae015a964c4070065496e01e925a84970294081813b049546860b191a0a58f3f0482152c59d161e2c0bb51ef816247ba961c6cd21c94b0609d817684973a2c3be80e884830904302824aa57f120c25d52bd89ce03b23edc4a107a904361d0810d0fb60ee2885c011038a0aa48855245a48a0ee2839d07302ed4aee08f9288a57310241f352b7882a14da95ac1a522c206a2959c45500c54ac6050843300ad4abe01c8056a55b04240a39298a5571ae42b29242a553040c09d8ecf01d548560f78032a3db040490a91eca54f180c25152a5806e4a8e04a8070a543439407e529f823e378a94ec2ed05e61a4a94dc40707c54a6605c8f52a52f00fc0548062a52b0554929529387424a4627783d0a51f03040b080fc85cb0b9416e8692a51b416c1bd9120a51707a46eb43b59d9a1d4c1da472d8cb21cb2944c1ef061d4a1e2088536876b10dc1da800500ad4a161f8846b095d49960ac9264a0f33b3483c5283886e015a880c02700564402940c101219949fe8729232a4fb0e9c1e3527b8002015a93cc3a11ecd49de2f181fb201149d616081a8a4e707bc2f35271828e) (ReplayFast.packedGroup 6 0xdb42b18e68a42b104c90a54db9766050c63254d986061a6436454d78ad63752a6ac2851cf5534e3558e7ea9a345a439c46c7a21a1b1aa67c6b50dc553362a88f36a9971a8c38554c981f6159c043838102e1531e85594c589ae1ac2a61c339226104ce2618132a983126424e80870ae152fe357872e91ab0db446a4ec783923b1a858c77b0f3642c2a5ec03700dd52ee119931aa97302ac14a52c1881a02ac75e4b2d8286025c9608ed7165952de1a990909a4f0e5469354b5815e0a5aa59c1df04f54d9e005802701c93e7e1028f9e90df1d0c4374e53898215447294eefa6ce3bbc7ca54b190461f02a57ce2722ba16ba40bc373102d51ce2be9472a95b1b9484053bb867e4eeaa55c57d1f3550e635c94389fb31b947ec540f8c22503a4c3c61d130d4d9615393649fdb189c7f65275830a49d23d9c6271fda063c3d9534ba6963ce2a54c1092199529ea1f80ab02e152962fe8e7ca947012c63e539b8d6e4e6aa50c0871b791fbe20c87eea93f0ecc2db8f5ca0c302e4830549d83f20c4a73dc61f1cf5522635e94888b5316a424d549b9dde1bb2a4cc33b1189525e1d283c69fd7369c7248feaa92b19043314f819e720f142db8f8109bd3ba60838ee881c7137c27083c301c53fae7f58542a927182c23154918c9e07e4415548f83ee188441551338d2e44ca3dfc8210f7d520e3729482a6b3103427240e381c600ca312c1fb2711163634b86250b194d1631b9344902f205c6d493588f873aac43f87c30e8613042a987130be717cc2a1548d8a2a1af4705548b8b7e2172a44c3e10a35521e35e86570b5d521611082310c31520e32e8fd8a90336ec6d1511d8cae447237ac3131d4a1bd29cad3950b6944ae2fe912aa037057480d547f8c3a1bb2895d0ab08c6102c25d4f8387b60ec2403c4190cc63e0c23a45a78b4e201a3a3c1f90e8d21662e3912b10b145061a88e010c0a4502a3ec5bf0b4551ee3518e7e9a7b34f425cc4b91e1951e63208f0ca8ef4c1c09a54759c120bd2a39c57f0bc22bea78fcdf505f51e963d28f1e9eef15847bb505786e2193c0fc9056a8e336ec41347478ca210643a3546f8d7651b6394872b0cb215baa35c60d048d0efe1df83b0a8d3154c49b46f186861bc233ec29b0cfa43d29c1c61b10554dfe0d2937f2705516ea2d8960a8cf0614349505f854e417aa32d41b1159518ea2e88caa8c30d9c3de545f817a4442a2ec33f11fd516e2538962a8b31ae434947a19d521e82892c3030d464492a2bc2c50d254dae08a936aa89b0daca26483d8c8e20f2a27d44f114521be4378f3aa8ab1ce43815453810e09c2a28d41b12ad50cea1988fea89f0d2c47f4e298c4238a2a26c64f0e19512e0ee81c4a893190430e8f7ea88f23fc7ca88f8a88b50d44655125868e36423dfc7bf10f24492a21d2510ab615644c854418c824b72a1fc17102da011c04646f18de2368a4a8d43d12da0d1c4a8543d86920d2c4a5543b83be0a32915cb9d012e48aa73cc6e70cb639e2a1cc5690e5550de1478d12a86b0cec45e533f870a4cfaa19c3491179502ea058336a86310fc30c542f86ca0c5aa16c3851b11251e1428283128d50ae0b4871f02d550a620f91691e5e128aa13c56b248550969839102a8470a941bc83531f39508619e88a28cef0c0c33b539b8ca616b27ecc637017a3f6297ac28327351fbe3f792f4a82b1ae432d9414a83f0d8c42388451b4e1ea49fa541d8c5e1672a0cc2832831506e1818efca82b15a4a0a54198c8a199a33bc3470ced505e32d9415870e1cbaa09c38501f615a40b854118d8a0e7aa07ce3b281b04ac0948e3ca81707fc1af4ea387023a8aa04c5b72805501e35a83070dc5501619b8333053e0d7aa01c3010dc54fce9f98cdaa80318c422f53ff9dc64b3a9fec20506f60cca9fdc6850dc54fe632d872ea7ef185c122479d83621e743be53f5850619149ed813d206d4ec631f93b0a7e70e4c67953f183020bea9f7c63f0b7e1a942d253ed8406062a9f5c3791f214fa60a181768eaf00e404e8756a7cf02ec06c5073817604248394e059c0a05da9f2c5bf0d4a1b229d4c2a5275136961bc8da4a7c707fc9a34809835e21822fdc6ad0af610742a883cf101217ea9f0c3ff0f19214e2bd8852a6d30a9c9b453df894e4bd29eec3811ffd4f6e1b181f9062d4f6607d816aa7af190c9e653d5809610a29e9c04102694f461708276a79f02949545103a10e04d233bc621031e171c881858d0cee1eca9e6c4a70cc54f2e1b18ce29f8719143d5882310863f0c88d48538d5a214a12bc7ab1046095c3328fc3835e3f0a9b0c2a126c14f2632986b70b5d17de40c881f10a63aac2fb831aa78f048c758536fa6de1f029e2c74d0ffd4d860fe9360a787127c9e0c6030c2e09229dfd0c70bc14ef632d83831b1110be2178666a7770cf445549878c3e186c4c353b9883e1182494d087026d245e494833d122d4ede1a78da0a76b02bc0324c7d874e10a2624c14118f931061cc8b9b1892052c5b24b9b828e050c5cd4b93972631040a58b62a76707fc14f834f06693e461a78f909cf7190c73d53b18b7e19929d7c37d275b081419953ab8cb239829d4c379066e183473053a7888a115c30c500586fa4012881c61b22054e969338062a747370c02082489ce30d4c73853a1815e01a29cfc5fd0c16116a972d2e50669)) (q (ReplayFast.packedGroup 6 0x56760508b3715791ed60878301035e4164ace87b5039a030471e80352b42569c7a7ca4702f63d3aad3c57d0b0640c44db8ee32b2156860d7868f0d020c04ad082f6ab3b07342be857f07da3a04ace8a0d004200741f68ac523d60fd40598abb0976376c23384831586276c0a9807521621d8a3dac3012afe1ed2ad2cabd2b470fc455d55a1812e02744ed89b702c2098c01f80930111567e2dd8ac4ab3b15f42bf83ed2b023a04562558187da56041fa9597aaae2aeaabfc68f2a8e0b548fa47b593ea042c0e681af148e05ec15a81b10f321d443c887b52afe0c14acb91c70e7e173456255978146565c53a559b84660a3aaccc03f22b5565e1cc8097013a2a8c4ed89b72b2b00fc7035593a3ba1f144fa82af01b55646aa2820f00a94a8e01b857f0b0249849518abd08ce11cc9778aba951b2a6c52982b115512a2e04b80a313a50c265468309151554ee340953b0dbd563e09d813d139554f6340857d0afe54f436f558d8b06160402380c3002d4e36aa8938cab17281c50c85a1141d533634d94ccab13119c705558783d6183c34685ff08c213840578df6a07b40f420083ff15ad40f681e8ae6ab0b0fd41f98ae6a33315f42c09198ab072b742d08a628b1f188c34d858f1f2956061fd8401157d55fe523922514bd55f655d8587149155ee34684e309be0b3437d835eaaf345dc19a557783d64e1aabacafb158e161c52a55738afa15fc2098f54a8e33fb4a38910eaae302bc01955458afa160caa2556f949626ac2198a46aadb26dc21a8abca287450c1e3556b93662a8c2198aa4aad3270c50c9179146d559e0d382cb048d5596511839d1449558e501956182862732aafc1d303ae28faaaec24506b9556e22683c6aab31a3427255578afe160428283e6947b28f42c38a5e9e173c2c788528b8d021a3c2bf858305f23bb482c45a58d5a1692232c1e925161054232555582c648caa71c083093d526ea4d858a8fbf211c3a088490fbe1a3434d8f950b161514a715553815200ca15cc29b06860ae2aa8c57d0afe54ce0159532a2771a6c31f913aaa0315fc2c09500aa9f18fc34d8e36aa9b1984543554b8e6e1b7aaa4c6810d1e098c13082f6aa8f15f42c1822d2a8b07940d345fb898217ea8e0d1c115d9550e55583991539550620684e0aa7f00049a7553d8dc2105474052138192484aa9dc6810afa15fc2f081e32a731b84a9bc4150bc954d62be857f2a6700a42f251cba39629aaa98c411097554be2be912caa5b104c2f34ebf88223afaa65d4cb1a2554aea07912ca9970e546ab540ba8160cc2991c2831a253cee2fe93228de70cfc3794db5a0be36d26ccc4c11b3118a631486950b7e44dc79d52a78bfa4a9a9edcbad08e635c27abc6951ead44566bf8d7508da2eca87dc659083e128a824c41922290e5e32694ca871b101c208849887171a5430e86410d464f6c1cb838b071a448a1cbd3db0d2a187432086a322ce412443d839721f54f6e30e869527b648faa94c65703860eac7ec487383ea21caa93c52b0e754c2e01b930aaa4b0e6c1ca8d3e9fff107c1de8f829d1f0a940e190071ffe3a3c17b8117246d06760cc819c9fd70d140fb83711743193c3a147c385ee055c17d471381123d6c7e245f5827a2e8218dc55309821f0c7f5831b10ee17d438955238cda1c32a90c40507cd547e14d869d0de9547635585610e25546e213808309454e0e2bc9382a9630d8c67c53718c424dc240ec5790c46207478850558162432243ed24129624bd22f3c57f0afa179a3ddc3670e871eec3a1867120a91d0e386866d0f751c3e30e86ee8b5f1d0c43e881f1d560d9c38743ab8b6a16bc1d59356aa3315f435d86e70c0a07ec1038e6322221a4c9bb83c120bd545e30e8fe6aa2b07a40d355138556082419b5511a4ce381aa87cc410e3e312c0a18b9caa1b0f0427245f39b1a205426085530be63c327dcc6f91f7219929a1c41d2685542e0f182f49f2f3e5c2a055098e0e1ce20cec19d29e337d42da94f10b5d541ea16860722213a96752949caa0b15a4a81c73b1f0d4f365cb8143188921c67c388708e8f15e43a38845279944a635383cf0c9244a29e6c6432799540620483e4a9ff34042c38ca8a87702ac130943aa9fb19541f0948902aa128aa7dd095119d4d4e3519352a9f30ce47884f7f867e0d9c7bf5353a6a644ca894c5bb22514f6e32086a310da21ac43288231042363433286c90722459a9e6c5c72799087e10f809f04354d7e2a28e529f9f1a8c19f83671f9d40d69af8e4a87b70f6c24c4fcf9f9e3c42811c63908b53f96351947b206a44ca753c36b1fc923de35588f69cd338843884e1d87c252247c4902301f2397a387c7110e1e17d47534d39814a4b12658cd391961169e2ab8e6889eb039c0d785a709e925162dc894490e317846c3482b8c821c42234c2830c8a186c2bc833f06c607e4788886d10ca21c43d58823105636ec3e88e1d206e506497a93db073e073c04d84690b92410c0878fc0a9ef15ac6e654f5870a3abaa79c0fb291153c620481e90bd5507ea0f92f29eaf1a9430e85bf1ead1bb630e93ef104a1bb2a77c64d0aae1c2aa76c86d10464bca71ace351e2153ae32c8498a9d3101c1f354e7837a080c1394e7b850639eaa72c6b30dc5538e1d984dea9c314ac2b74929a60e24a2a6fd00d2109537602381368ac7) (q (ReplayFast.packedGroup 6 0x1d45158141000e27d41f58abd014a0444769819480eb2af4561800713ea030c26c8abf0222035c0ca880b1daa1ddc03a92131c7a276c01a926080eb2afc0888ac300ea03bc50643eb89b22afa10bc219042e291caa28a74832b2af4561800713ea0ff429095ad01ae030450640d79586001c4fa86070c1e15fc2c084e72b5a13a45068abb26d60faca718e3c80eb051c0a58a0d2426276a003c00700ea2a3c06a81d703a629d4abf8a46800f035c55e8075151e042c0038a0d01721cd44db875d01b20654053928b14e91d7603a8a8f0afa160c15782b50566291c551823903551cd60038a0d0172035c55e8075151e042c2be80a1032a036415782b52372291a0cac0b9157a01d4547810b0afe16043b587710eee3a2c1f683f115764af41f3400781ae2af403a8a8f02160354347857f0eba1cd43db8771014a1d243c887b5148e0b5c15a80d9000e06544608305238e567a3dac0d7157a02943ae8075151e042c3a48ecd0e6a1dc406a857d0b061604abf8a7514be0abc06c80b7000202ec00b8a2b008226dc02a820f2a2a1ed252fc07501aa55fc53a91a50f6b1984562473581ae2af43c987b5014e026c39a8a7513b6297c819c1df04c2393a3dac0d7157a1d7403a8a8f02163a2a3aec3ed07fa0fc4acb8abe81af01d406a868f01ae0b5cabf80db94ea0e7454740d780ea2a3c06b839d14e9035e06d8a2b017601d4547810b01ae03643b8879301aa55fc52387b513b600f43ae47b58afe160c1c98aad1dda098c1478a5f041e40ca3aec0db145602ec03a8a8f0216035c06c876b1daa025c987813d049a01c4233909a879b00e404f805481af036c5158075151e035c08580d50d021a3434786870afa15fc2c18581056a0acc5238aa32afe06a48d281ab047229d40188ac5041e26dc04f91fb0eb21d3484e9581157646ec79340ed8432227206dc075151e042c06a80db0146027404b8a75136e276cabf94bb264e484c8f88ac3141a56b40a3906081b701d4547810b0afe160c1cc8393073a2a8c5568a752a8e52ec7768a47136e297c15a817b0f6a0934147820f0eba3b1a06bc57d0afe071c0ed8ac50826179203ac0d50d1a139406b8a75014604241e6807501da1db476686110bfe4c544db80db00aa41e400082af2b26291c12282b715460d7c37d8ac69e9f076484e40ff816202b44db89db01b600dc02a40d780ea55cc56283cd01aa1a3c2be858301ae26dc81894bb148e2a8c16c82b722f5035e03a80ed1d9a027406b89db006e3d3c02a40d781ae0f34076876d008e042406c80b71c79035e04e82af01da3b3482880550002035c74880ff0db22b1a8ecc26324ad03fe06a91d881af03b43b680ff01ad414603a8f4f841e55da1e6ca2b01da05463b6907080eb01d453a8abd079a2b1a06dc57d0b06083c10a9051148d01d67a789db01b626dc01b80ed0f2201d452f873502a23b340849591148e07243a6878902ee052455695ab05c6283206dcf4f13b607ac076879100ea297c39a81510afa160c81880af148e072406d823329760a34515824d007a042409e874d0ec601ba06dc5830afa40c4523807514be03b43c8876d15460adc902820f22b6010451580bb01b53d3e076879100ea297c39a876d24e6291c0848f4f007e38f405b9595154641de15b80d89e9f01d452f80ed0f221cd4939815102121db476689b720ee291c0e480ab03d60a341268f4ea4e707ac0768ecd0afa160c3e281a720620abc10789b720f247ec0808a2b2426283239acabd0afa160c053809b014229d44ed89b72b2a40c4acc8aa3148e083c902407582a22af40f08e4f00ea029c04d8a7504c2276a0a8c3ed0e6901d603a82e7141a04041708aad1d161df4939407583c2393c12682e1155a0b9c506857d0b0652e43be87652a5a29d413089db02a252f403a89b708ce11b48188abb148e54040ea8ac4aa5b15f42bf81d103b2291c562920b0bc103b63bc80ed29730b9c1708a0d155a49ce0a29206a44307bc36d952c8e6b15f42bf8abd07fa47ac55f86db24e50f362be857f0cc2568456240ed94be1e6434086070afa160c07682e3079a1cbc56395a7158a073c91081b102f6291c90581e7034e02f439a5221955a093412a824f13b629d40f594b8a08302940bb43cd82120b8c55687990afa160c1e690412b3a2b14ac095a92b4605ec52387c503ce069c1658f91154656944ed8099012a4882ad2c57f0b02484c5158311119e168455d84930a1a0faaad1d0e9036a06c44ed85a1049a058c0478493157556761e682e3155a045c3cc81ef2b46291c0bd90e90362276c126824f02c6022453a803f006626dc1f6959d0e91568e0f7857d0b06482c019952d07da2af43a480a1014e48864db903114e941060e795a715890f362be857f00560f340e78f5515890f36049802b05c62ab43cc857d0afe1d24ac08ac524e6482c36d8a47157e05ec1fe90e9157a02b44ed40ed94be1e643bc86810d1e1a1c2bf8a0d05fe040405c920701da139cad58a75039656b456192210056024cad18f290e92276c55d8251079a4102910d2210286276aad1c6810d1e1a1c2bf802b012602b479495a50e914886051813b0e9228ac9938abd2442568aad6c4e70afe160427584ef157e53a455d55ab8286276c055826324ae04ec51555a9839e1d22ad3c57d0afe2b1cad0c6d70bc1) (ReplayFast.packedGroup 6 0xf1c20783ed00621ff408885270a4220344088ecd0f2e28340528f550ffe10d474581db03aa2a5c8ee8a4e8fff15f42c1949b031a06a416887ff073226ca7aac57d0afe237c2dc88dc941b0294003857d0b0217fc3078461078e103c2bf8aed13864a8c46f88dd00b244ec2a445278222085c003857d0b0217fc06f860f08c20f1c201840f07da1ff42bf84e70a4e2bb4569914325464dac46f8139079e1e32293c5ff0c1e1184340852703b607543ff8a0d0dc62a5c21a88a911c128368ee8f05149213b41738a048fff26ac8ee89b08a4f044405283c39d1620448d68526842f001c2be85810bfe037c3078461078e100c20783ed005e1ff456b89bb15ba2b2c088809d042e1ffc3a784e709da13a41e18a1115b648dc79247ff83b6075454991dd14950f0e27384ed09d2284456d816326d5085e06180c1042e28ba06fc00715761ffc04980a50146471c53c803f1c7a037c55d8add252e2aec34083c32b0e52e206fca0d03da037c74647ff8d1a13848bb800715763d5481e91cb23ba495c8d8850f23be1b0c3ff944b146d1ffe0038abb207a460c3ff880f0a4e29340ea874c8fff1e240bb813b2b1e284494b842b0ffd512e2bf8a31143e280c0ea874f09ce13b46e28a2ca4af3d54a259257146d512e8e591dd1eaa460c92bd407231d460e0038abb207a160c2c08ae7230604440609257002e00fc4f151cb800e2aec7aa903d0d0215f42bf85830b021b8c92f91df231e030451b8017007e278c9089257049a40c4540944b2395477e8ef918f2307001c2bf8a1923064aa42738dc4a9731b8c8c74f558afa1604003840f078e10ac5068abb0afe3d5408894b91c1637148bb846709ce3b0456c8a2f2552284429c850d15b53b061fe84af1d821482a5cc007081e52e48c281ef03da2a441ce8a76a97352e47aa54e395260e7453c54b9800e103c1f981110afa15fc2f285e1038e1b0c7624f558afa001c207857f1eaa3a0454a839d14f5462e09e925a842f085c5084dc9881e462a574cae9073a2a52574c57f1b922ba2a4dc9c3137a26ac08881d50e9d4c7e051809d135d4bc698f92f0a79f5614566840115a54c7e088810314254bc674587490f163b340bb8057134e04ec4d452bd8286052450c82e315694a8e56e8435138549ce21a92cea4bf04440878a94a4af04f49088177049a1e2c745921d838e393c7825211827a4c2498751c7814a48428ddc57f0b061d2478283091dda47da8dcc6070c1e448404481670931460e51b8add14324f3c8a1cae7243a2b4a867c6fb0e753ba605f8ee8a0cb1374abf50618c1e15f42ff8581081a135c08f83c72aa61182828c1ef1bed3ede16891a49da7553457d4aeb8906382a563cadd08da2b4a562c10120c12b0e08090ce8ecf1e7c3b34ac187e64c7a3fec68d0afa1604aa083c68ebf026c03586070c1e15fc7058dc508ce127c257850d0ffa563c3af4abf95f6553456f4abd89da3ba255dc57d0b02102caad4a1595d62b3c2778a14955b0dc44804aa38d36188ca4d4a8fa3062a3c27484eb141d2a3e56684ef142529d62be8581008211547db92b294bf03248ba4a478afa15fc7404a2b8daa1782506c68d0afa1604207914293eb1bec2a649b7a0ca0152292c4072aad085e27692a881b709141af4075823a4a1a003cac7157a036c03a860f0bfe23f4398800723862b048cd87b51576118c2958a2a800f297c10b854d08a226dc04e800713ea136455f8111157a01d43408a0d158a1b8c29291dd03aa291a506c0db158e01d438f8aad0dae0e4c5474525957e001c4fa86810afe2b1437184011d16204429284e7266e2aec2768a0d060e143a10bcac7157a036c39882169457297c06d8075000e27d42bf88fb11e245dc1e78a2b11d215ac243936b2b1e223a52fcac714be036c03a860f0bfe1c7c5568ac32386153422f838f07260e545518a8f14ea08ccabd4ac3957a2b0c06d4a5f957a036c52f8ac715871cc447e4abd8afa15fc36185e10d86463c5624a5f800e27d430785ff09b22b0422d87b493b7030471e48a98afa15fc8f347b5a09a23fa3aec45b252e127210bc0bd0df62a8c00389f50c221a3c454833d042e2344abc89b681b7036c39c8ac681b72b1c39b80bd0afa15fc06d920d1589036e9c686d701b51cd606095548a3f1a0434685730ada058c28b40ff88a24ce203acac300ea2b0407f853914550f66aab84de81ff001c4fa80ff22ee26da07fc00713ea563402980ff0c1e17fc03a846313b62b045618607157a127cab6846f12fd03fe00389f52b1a276c04a8ac307b202cc53a814b25461d8476a8ecd0f0a03fc0bb810f151d0f6600389f507b2104430785ff00ea014c231958d13b6025401b8ac30c0e12d423384a32aae28340a980711daa1e141f5c10302ed0f6603a91c281af02c42288069017a153203ac0d7157e01d4561800713ea1a04346857d0b060fac273851525e2144408a848307b2276c28f80bd0a964ce44db80950e6a069c0198a47016654d40888a75158a0744ac0874e8e6b02f499c89b7012a00a40e381110e9e56048648ac48a3f035c3468681158601d41f5851125e2120c4ed800713ea14540608e3d006a119c2738abf0a9a11444db80950a3e1d8c92f451f901e147c361873b158d0fae55f8195157613a447841958afe1604a9040d7800e13644fa40759586))))) (q (q (q (ReplayFast.packedGroup 6 0xf5e57381d51499085e003803909ba085c4fd91f9000e00e48cc8ad7014a40f41858a3107ae29d44de43d7842e001c01c9199207a47e44fd8ad7014a038c1eb830b14622b9c566909d0f1243440bb8a1324260b8c4f0814915610f5e00380392332085c56b80a5207a15f42bf85811c16100c23383c709ba10ac8fc939687871d2476680570002433213fc7491d9a4aba10bc0070072466481e821704fe10ac1eb811107850f5e0039199238e4a5c8f4427f800e00e48cc851f0072001c8cc903d01c6085c13f83d70222202c406858f0e923b34957881309ba27da409d19909ba119c4fc89e708da11ac33089c913fa27b4408c0ab2649163e08880251006204c2c7480d800e466426e845513f227dc23692971391202e01c8007233240f4071821704fe0f5c0888749004a3b343b68803102613a42c7845511523b122c7c111000e46642a2857f137626e42368661134626bc05581eb052e40cc14a8521235a083c05e89ad049a0f3c76485d30b1e2672274d53f00ad0f5e088800723320f5c405939709ce04440039199159613a42768adb1422045c91b8a2f061613744fc480b800e466428fc093238e47a401f92b287af0444290880b0fc21d3c05280a3238e2b2c53c83d72066560a13fc007007246642be857f0b02100c6e283c709ce11548f481110e9d085e0888007007246642be857f0b022b7405282171c16100c6e28467078e139c2158ec0842f0444003803923322b74052903d0e9a1e240bb81390e921db407184dd0e9e27fc2739143269e045c05b80fc81c7001c01c9199207a15f42c0925f042e038c13f8ae715ba270c05284dd08aa27fc1e384030e9e1d248a1876d14be41c451b427f800e00e410b80e324be466481e857d0b02137413f8a95152626c44f780a508aa0f1c2018a910e9e1d24276876d141641c452f8a2484ff001c01c9199042e038c34086e324be40f401c800709ba466428f8ad7014a09fa28fc6c511f90c2e05d90cc84ff00e40038749004a1db4401931d13f626f48388a751461085e10b81d903b6075453690651481085e54d81d703a62a048328a5281c7027492f80070072466481e80e315ce2a6c26e8ec513fe0c0c7d440e38d0252e206fc00709ba00e63468007042e102c27080df0d021a3c2bf85830a3e09fc071830b141a027401c81e11dda077c6fb8033022a0be20f0d18f1501038e2be857f016648345404039800e085c205857d0b020f1c28f80e303c2044406f857f0616283401c8aeb102220347714039842e15f42c0800708160f1c0f0851f01c604449e780390e9a1d64408c51f03c204442be8581000e085c20583c70856037c2bf830b141a204402b8dc5006a46cc07c8e3c81c71a342be8583038e3c148ed81a90166038a408c057259e000c4f189d12462277201cc51f03c204442be8581000e085c20583c708561a3427080df0b0602b41858a0d013a00e40e38f0501c606a2185c68113a509fe28f81e1022215f42c08007042e102c1e3842b0d1a138406f86810afe028c408827f015a2bac9e7830b007228344e9c82d0dc500e6ac6874d0e7e1d6402b80350002000c01c89db1442434c501430b8a3e15fc003821704fe2bac9e7868d08161384ac6881101460784088857d0b020f1c21580df061628342be8f010e9a083c10a87591bea4abc50f427f8d1a001c10b840b09c2147c40880a303c204442be8581078e10ac06f827f0616283440689d2941b463c4e1430b8d021b8c1858526901b100440689e293a715f43a68f010eb2083c10a92cf1bea273a408c1d903a2075c52991dd153520362be8581000e102c1e3842b0afe4f3c2008e0b08fe119c4068af284ff028c13e851f03c204442be8581000e085c20583c70856037c8ed881104fe29ac4e8840127fd09fe06f82170afa1604003840b078e078428f881104fa476c05181110856274c4f184012b523c0439f8ecd04fe1d4402b80030361274e2bf92cf04a21d643aa874d1daa4f3cac4807290231844303827d04ea268c53d89ac8a3f078400382170816037c3038611148e4c7c408851f04ea274c4d689a314f626ba4e9c0070816291c088857d0b020f1c215857f141a295c4e992cf0eb23b346e4878714da05dc0e68ac1029629dc53f847f1c15147e408868d09c21a04347857f15d6372417d82f7251e14442438f350706147a506c007141a37241ce8a58941b184430380070816291c13a8a0d14f709444564a0d800e37241ce89d483c328340f04a6583de3a32506c217000e102c5238ae914f52046205857d0afe46020f0c68d000e085c20584e10afa16041e3842b01be26f404e8a971d9a204457381e1279e40ec5328a0d2b512a5e02b92cf00722784ac68a30941b26f430885ff0afe46c492f82cd23ba09245538a4d0432229a0f0c21701be26f440893cf15ce2b3404e857d0b02001c20583c708561a342708a0d13c202b4ac69033146229ec01c81d900ae4bc43ac850f03c2038a506c09d0afe160c96787590eaa3b540f081c5049a52f40a4814315620bc450941e1838e078492f909c902315f42c0800708160f1c215857f1c162bac23f846713c22b94406c14b20cd149e30386110afe160c0f081c51bc60b840598f7a842f037c30785ff08c2085c2938ae3137a1ffe21a88da8a4f085c003857d0b0217fc06f860f08c2) (ReplayFast.packedGroup 6 0x7c26d84d70ebe2aec010931f02ee04e410b87fd085615fc3b4876f007214acab28dc524a61dcc0ed839d0e920fd453b477387ae00845368a91141607641fa90d08edf463c10b4769804226bc1ce89b0842f007c010857d0afe085c3b48a2b230d1da610b8021216d085e003801f09b6135c3af8abb00424c7c1eb81090ffa10ac20686810d1a047c91089c31502085c01c83c9146e13a43c38177072a4af457d8ab513c61b6417193270a3614da274cecd0eda13a23afc021000e007c26b84db0ffa183c2ff84610ebe1dbc3b9876915ba2a0445381d715351da63b980210ed21e540ed81d914d91da63b983ff0ed11e561eb8007003e1d7c3b985ff09ae136c3fe860f08c20424010879506162b0c330880d2ac91dce2ff876f0ebe001c00f84d709b61ff430784610ee61fa4454918f114f085c1f888a69153008400f80070c0e18442bf8583038e476c83093d10389229e1eb810906162b0c51b8a5f1431203652f8a08842f0f5c003801f081a2b4c8cd9557042d1fa63b9876f23a91e56003801f09ae136c3af85ff0ffa183c23083d702120c2c5618a2f14be28423b9c01f0db22b7c00f86d900423b4c3b7c007003e10342be857f0bc21b548ce47698042538a3afc021014a028c53c43d7800e007c2be857f07ae371429585e1000e007c2bf83d71b8a14ac26d91e087af001c00f84db13ee0f5c4fc8021000e007c26d89ed0afa15fc3308a01145627fa1ebc021000e007c26d89ed07ae27fc910839d13dd163e24384ba87af001c00f84db004227b420686070c2215fc2c789ef023e149c1eb89eb015a168413a89c904a2256a2c7c021000e007c26d839d13d90f5e0108007003e136c4f68abb134a103430885ff0afe047c6f189eb0b420f5c4e48ebf1eb2079c4f48215114d0f5e003801f09b6103408f8de313d6269426b802113da1ff421592cf04a21d643cd80330366079c0bd89e88043001c00f84d709b61ff4206860f0bfe008423080b3148e0f5c4ff858f13ee1d7c0ed81cf13de4a7c4f5458f8042001c00f84db07ae26942ff84d70ffa183c230842b0afe382c575858f08ce27240a190668ebf0f5c003801f09b61d7c4f7810f0042269404e840d0bfe135c3fe860f08c2291c4ff80b3085642743ac8393259e4abc4f989c923b2279a3afc021000e007c26d840d0bfe135c3fe860f08c202cc75e43d7800e007c20685ff09ae136c3fe860f00421184523868f0afe0f5c04e80971386268c5759033258226e44d6957f05ae26c42d089ab056a25aa1ebc109000e007c20685ff09ae136c3fe860f0042118452380b307ae1d643b780dd055e47d47728ebd2321163e003801f081a291c2bf8dc52aae14ac8c78a1887af3b94003801f081a17fc26b84db0ffa183c0108461148e10ac4e18039259e28dc4f193272426085e57992ad143100e604e9071201a4aba010c039297602bc2c1857d2062001c55d801f09b61034346868f004202948e389f9149628bc01f9033258241c471e8a6315261dcc06982b5023200cc0f6879515b9008601c94bb000e2aec00f84d709b61ff4215821713f2279c1eb89c9027a163c3b48ed50fd21e140bb8021095e1d7c23689f68b1f04f4003801f09b615fc8c590432b1227da1ebc5830afa40c4003801f09b6085c4f48abb13f200e4a5d84d70ffa10ac206868d0d1e00fc81992c11c7a27ac4f780d30392043caab89f707e24f1210bc0af000e007c10b803f258238f405b8f53027255240444217807252ec05785830afa40c40038abb003e103475e821707ae147c50185830afa40c4003801f09b602bc2068ebd007252ec8de8abb145e1a3c16b86070c1e15fc08c9557006612740f681df144228b451b846d12c9147e05d813d1ea50f5e0848007003e10344ea89cd13be273c4e581d32aae27741f8830a842f039c05c8f532b1e558201cc0af000e007c2068ebd0071037e1f88e8a8073001c55d8039014a038a01cc007003e00e408485830afa40c426d91f101ba1db455d840d0afe038c74080de81c72a4c1cc8aa481bf037c1ff91ba81bf47fc54d4039800e007c26d80af081a27c475e839913dd007e01c801f0b6e15142be80df154623e206fc5810afa001c01c801f081e47cc47f401f81c6085c00f8ae70b1e0f5a00fc0df042e071c07180070072466481e86070c2215f42ff857f0b06160428f81d5003e11541e38403101a0b840e282e711521f140d3903105964e22454c9e9148a281452480b9028a2af2406c57d0b06476c8188f04803f085c28f81cf01be038c00f80df042e147c0ea80e3038e0764409801b05ce2032409c6110afa17fc2c18a3f2ace1f12406c57f0b06071412682e12066163c4f489ab148a28144e78145297a36dc903458fa416463a00fc58f003e006c0e3857d0b0627ac8ed89ad1e0a281c3e281a7055e083c83c91790f0e28840bb8143028a27444058a5c8b1f0b9c8ed82e71e0a551c52d838f05c6297228fc0df042e007c00d81c701c600e4308857d0bfe160c4ff851f0f8a069c15782cb041e2aa42c789c3048e41e43c38177071e2ad41718a192ad2050c4f1880b815647622c7c0df13fe00e407182170a3e1f141658aa90afa160c818839b1501147e00d80071e0a487452982e1049a07441738ab5150228640a29033240e278c3be8b2d0eca28dca5e8a751385)) (q (ReplayFast.packedGroup 6 0x161c00487731c7a26d409f80f51281002600c809d07ae025c4d19033135a26ac0bd800723d217344e18587134a02ec07489b90b420e8400e857d0afe00d406c89b5027e00244a087d702c60f4c1ea85511381036600385cd138626ac2c389a50d1e15f413181611e6a0b8c4e089b105ae050415a8922803726a481989ad0b9a270c308868f13660cd400d80d9136a098c0b08f3505c62704abf82d323e2050444240d98afe0c4409f88cf110e1684041873d1371006e81989ad0b9a270c2bf8773136a0c4409f88cf110e38f42d080f7032a26e200cc3d7014a024c06c91c72b2a00fc8198aa514c60064086801b0ee60e3c557410d8b0615f48188a4b22ee27e4902820f2635006e05280d907ae001c2c1857d2062292c086858715ba471c819803f1c7a024c340868d0d1e034c17f81ed007e1a04346857f0b02098c04491b902ce4ae46eb811d0a29006605280d90b060f5c2be90311496471c8198a6302f600fc71e80b72b2a006400d80930f1e1e4c3b8812521a62842092c19315490436052858307ae15f481880d91496471c8198a6302f600fc71e80b72b2a2a9400c810d0f1e1e4c3b881251422064e4ed907713f1049600c801b0126434a086c17b0036064c107915a81b3160c1eb857d2062025c00386810afe173406c89e3139e161c1ec89dd0b1e04944f085d31dda27640868a5f05ce273437189d5077204fc362899312860f3c07d8998821b27644f089dd000e1a04346857d1396145c276810d028a272449c917702d1174e04b80d9024a0f644ee800707ae17344f185830afa40c44e78587003a006c04989d10b420ee43a885d3106e1e44abb820f26551d460f586070c221b0c4f29577052a02f413d83830e650ee64f089e30d0215f42bf86e313aa1b144d0412587ae024c20881250822001c04b80d907b227741d083d70b9a278c2c1857d2062273c2c3801d0126046401981df13a216843a887dd07711d460bd801b245d163e003809701b20f644ee83a107ae17344f185830afa40c44e78587003a024c233858f0ea2104408c80330772077c3ea89d10fc20f4a3a8c0d90b060f5c2be9031012e273c1ec858f14be119c4ee80070b9a278c2c386110d1e15fc3a882e7105e27444eb833507a616843f188cf0f2248941a0932a8ea3025c06c89e1000e0f5c2e689e30b0615f481889cf0b0e1a0437189d50d8a24122c7c467012e277400383d70b9a278c2c386810d1a15f44e5858f0822278428b84ed11e5163e04b89cb000e0e841eb85cd13c6161c00e858f13c213b492283d08b1f0f5c049812487b30f5c0498195080a1cf423f8ab7000e0ecc34683d90d021a3428a81259d7a4a2a074c4830e79036606c9315000e0ecc8bb955881b300fc71e83d7206617342c1857d2062024c34780e90b1e3a6c046824d109a036439e80f5016e001c2bf8a03140a281c507958b02f60e840d988cf024a1e6239ec57f0b024bba06cc3d7007e024c2c7808d049a03a471e80b7206617342c1857d2062006400d8a1914d6294c4ed89ff0ed203643b587512599163e074803f1c7a02dc1eb85cd0b0615f48188019003a024c00386810c0e119c24384830b1e1cf45698a190742276c3b989ff0e5e24043b480d90ed61f842a983d08ed327fc2c1857d2062294c15b9191105e2aa239ec58307ae15f481885cd007e38f405b80e908ce121c241858f01261da40a0873c8ed340cc00386810c0e1844347857f1442287c5018a2d07a605ec3b985a10fce1cbc19b8a29119e1e7c480837103651cf62c183d70afa40c42e6803f1c7a02dc0748467090e120c2c790330036024c00383b30ed21dcc39e8089049a1dfc51e957d07a6168482e477f8afa24ea3b9c16104c602223b4d1ef233d1cf601f8e3d090e03d40b6412582f6049439e458f8d1e0f5c8198093000e18442be857f14d2294451a8a1715a22bcc0bd858f0742161c2d083d312821f8c0b0873d066e04944bd45cd8826291a2c7c139027e02241318ab281d303a409c813b028e416c2438a3481d30f5c01f8e3d0b0615f481880b723de17348198019003a024c0038769011a119c243848301d229a453083a109de163c07540e9816e006407483d7003a1df43f287730efe14e4568477f81ce001c1d083d107a613bc5478af30822291a3b9c007146a4a4c516476f87420f423b4c03f1c7a1da405b801901d11da61eb8263049a00fc70390330b0615f4818801b0efe1e7c3b4838f148a4b3452e476994b64b3452145cd87ae40cc00c801b0126293c5338a3302f604ec2e6808d049a1d7e3ce80e88b9b039c00c801d000e119c2438483142a2b3c07583a10b1f1df43f283d087af028c0528a8b263e29e401f83d723de29f21ebc0a3263e2a2c2a280a514f2001c1d9868d09ca137c8bb8a2307ae14e453f43d78822024c2c74217838e07640ed81d5102629b2010c57d0afe28aa00fc77d240d001e1eb81090042001c00f84d709b61ff4215875f15764c7c10b87730b9a1e1c3c484e9135e3d3c4dc45cd800e007c26d84d70ebe2aec010931f07ae1ff421585cd0eda13a484289af0ed2269c1ca82e3136917361eb8109000e007c3af8abb00424c7c3b982170b6e10342be857f0ede047c29391db0e920fd456a86d90b8b23f42e685c513351dce10b8007003e15fc6e2852b231d1dbe1eb8109000e) (q (ReplayFast.packedGroup 6 0x1c346d4900a951714ac47e4a7d859a143a53dc1eb03ce090253bc0b10452499c84745f1939a143a1a1c3430be129d620d86411e1a40d443d4a6b8e623cca534d2ab284e03f2533c57d0d251d7e7c78e3a80df1aac47a4003853a0b4a000c1cb21621d8c037800100061d7a531c0952612282a530c655207e0f74043838104f6081c101905f002e03d49ee467b899a52b218ac67b06291e860fb8641050a1e849be4a5f898603e212bc1f9067e1914141861d04ae1f04436949d0ce21c3a52ecdb72549132e68886fb19d5104e35f86551cb20f847f881c103c6297407c86890996109c7c484a3082602b40198f2f21923c4c31885ea81f33fc472c81e303820f8435f86551c3a1444a4480f90232397c75f84a294bb03eca8d84cb0a35296607280110349295e73183b094a3106c7254a4d808204b2524c27d1c6d291e7098e528feb18cc0ff834f2766068c6d693a28137000404d8fc100e10f3604f81cb1dc60f32324c6ad079e19242a8841d09821fd423a4a458dd204c23edca450fb6341c2198cfc8fb710dc3ed4a4596462c842188b1e947b2cec10a8cb6946b0c841ad4a338dce5162518c279249128be734870e945b196c32981c4945710447564a2982923a622fdc6490bf513a604e84e887d702741f54a258d7e54a2511c3432a3d0c6e355831a9443159ca7e4a1f8d2e44a2502c6151409280e30d8a02837f159c0df4a178dd23e7a50ac4132309100e0fb84028757182c1d546ed8d2a1bb2080c10121b9213e32d884e8edf0fbc3b74999853e26624b2c42712c91dce1ba8772942707249664a11812e4c3a264c4c91f0528362648ffe94170254a5e436f86de4fd243ad30710e92826305912a940f1aac7bb4a058c0a3d82501c63f1d25216634b88588de31a7437846778d3219da4fec621223d27ee34b935c93f3187c9ef4917a4c23b5c4da48f388661d343ac8057000a23ca06fc0a501bd0f46219880682a7054c08080b909de0f448e9490d922e0cfc1a5890c93e727cc6ad8149176527ce0a6814b174517c63a08da7053643d42f88312909f0a9c1c28203037a213c13d49ed86a236824f5cdfb021927a609e8b6a93cf04ec63049e1898614ac27049158bfa180c24e4911817204043ba490f922a243c1e7891093bf0bb434949dd844e08ec4ec412582f604924ecc497091e18624ebc35d06be0c9416b49d5812e1db43c389b493a7045c914907493a3372c24b92f6909f4ef435d816305fd1fe63fc884e939f383473b440b88c6118420580ad0975273614e86c11fad272e09d80ea9393025c28f49b9812e48423f2c90b0a8e23821e8c7650fca01c400283d0936f0fdc052810f0e9126d60a581769363025439f49ad8606037241fc0c902ae20fa4d5c4c30d663be24d4c6e9053e45124d3c6c10a22145c07d8572805700ac01485e890671a9c32183cf0b7e168c4198474934b0bd47f082f8837f197435e83e10b6a5284a8d81bf1cbe132c07b851a9347104485d4807813a4aba313c3f707fe357a1a0c64310461fdc253880684a7094c1288ccc86332e2c5c2824f173d0af63599146857318840fa82810435087e1a081f70536063c34f862710da21ac4328ef70f4e1ec46dd8d9f0436087c15c82bd06320fec0eb810b06151ece34f834103ee100c3d9839128e126760078013026926661a782d293270e74693497b815a422a4bac63904020174122496b808e04d24b2c207010a01424aec4a712e9256e19080c905fd24e631b8241048e060c0d4492380663af40f686de920b02cc59b8ebd0dbd23ce21983f71ecd22a62fe860d0491229e1418d0c909b53b484c483785c24f22409c61708bd203634e947e8ffb0de41ad47e98d760de477d47e799da2ca410c8ca88fc71bfc31b83568e8f186c3a340e981d2347415b8bee8fb710d467d47a58536415a074c2b101d11d0e1b881f917410d161a287428f3b181422f47999b1e1c423cac6410cc91e4e320911a8f1f0d9c887477f8836151c7254773840a401c1528e6b03861afc9a68eba8b1f163c23147698af23b623a8c69109c91cf619f94988d8b1a0c27245d383aa0fec868453fa2de14fa2c7c41f097512de04393172699101601b8095136e52f2201cfed06821e920c9c0ad03250f66201949687af101495f43b980921862188c2610529064e2028483096d049687390692469045637286e906b50436268869281d30ad45fb40d9800e0eccaac401d8b0616047e4401b800e0ecc8e14019a412001a004c01d0126001c04e809707ae00648f489a30b9a40cc4e189ad01d226e41d085a10012269c00d89a9017e04ec06c83d5094203c206cc0e9137213bc27689c1137a121ca98401b800e03a44dc83a12b1a4c9c4d289c1028e13bc3ed8ee08013027400c80971346484c00c809d07ae025c4d19033135a47a42e689c301d226e42d080070d021a34308868f0afa15fc4d48009022a006c4d98335119e0c444da826302c24a3c79a851113823afc0a081e51282161c4d5401b8012276c00c809d07ae025c4d19033135a47a42e689c301d226e42d080070afa15fcaa389ab0b0e006c0b081751281006e4d486810c0e1844347857d0afe26d419b813f119e25040b180810e5e2ab44ae4009813a00644d483d7012e268c81989ad23d217344e180e91372168404980070afa15fc00d95471356) (ReplayFast.packedGroup 6 0x2e52584cb17170630a421ac14326150f0e1e184351612310c0ea8c24961342143b88b09172a40545c04b098eda1e1c9f4443583a6076c6148ba317050f0e56183c3056a30fc5b18b0d1dc649ca1e1cac31612309c21a83c2a35f32bc1598cb4988331045c9511f82762c2a67dcb8f18f6053c61d47d98fb21d62629cb8f028630ea5dbc13b18752e8e0a191ec945328a45d1814318a51f663ec83ba969f2d3c5db4be5a35e23f25edc3e907612d9e5448a870d25268688f871f16e517460528d0c8b9717442e585c313412d76049803287a331ec59483d11a012c165ef8be5160a2f548d88bda96af342c1fd8cfa936f076c4db4b5394c62d4c5ab8b6716b92d3e09e813b169d46ce36a873aa363043c5b3c1db07f623ca128c25116ce05240a28b60a35b0b6416d8691023e2a5654a8032a33f1cdc39d86af284d46668cc8d8107ea35c28ccc3ff07e235da8c8c6d9139a14da8c2ce051ffd460e0f281eb05b5460682e939aa2f302740528b20960302740528097160133be66c839319dd45be73184e501a63a52567cc2318be2dc48c58c56955b1ad4567466988222f9c5c78b29187604040a187711f6a1d6c3348aaca28f492496490fb097533de66f839319ed2f76617839318652eee5f28be117be2c145f18bbb07fe0fac21a8103028e13bc3c68bdd08ce41728a1cbad0286317a5d5cb69255a2eaa5dec10f02062ef213ac2d70d26398c0c0818304e944ee277924696e72db45b9512b978a2f8429c8be2a2531b9c07e908b0d76383263cc097014a2e2257fc09d012e2bfa4e4cbe5171a272463c511f84a22dca335cbe718762ca47a78037171d19a621592ce8bdb19ac2f68668963b2c7467a8bd9186633bc05092aca17f2e3c5f389c918f5103e20783a507b217541f2458f8b1e12f2776c6010c2611825e0d22709263bb25accbc102862d62819d07b05ae40cc85f85e0a067195c8584b9197da2cbc5c8903318792e5e5f88c45166a40cc5cb50f5977a050c5a950e784fa0e6c68f50dd992a04ec62f419d8d06067473150d3873a34c285fc3c1260542c6342840f26060e941e08f6f0b692f1e02481831cc52ede5a88143176d25665e3813f17f5255e1038f2d04e906c64ac895682f305e40d8508f8286306a845c6e721de1c648725079980e35f49568c5ca0ef140c7eb506982ba5372832c21500b12cee10a8b3a9c0b1b6439d40dd8212381406e50618316398a82ecf7907c60eb42725051a82e023281ec08d27da398a81dc285114940d66338143176940ce01b8f4ea05b052c0a18c62a04330447da8c669aa30e6c6a8500d899e515a7ffc0d90e761cdc35786e30a6a278437392a09fdb4b0c07e4feb816212f27f0c76d136d3f2627283a526053f1635d829d05ed0c2e084830a9f83051c7dac53709ce3b847d8d02121093e7e2038505023214da7ccc5ff0c1e117a664c2c70219331611793b49983331466081d903963322660ccc51982073c66f4cc5839a076c0eb8cc49997332c0e58ce09f2704649644f899f8a005a7c1c6e9203d3dee2e394709eef106c9e34f61a05a22d419e889c96cf30640a18b7484a304fc09e813b16cd0006128800093bf13ec4ef4b6d827a04ec0a08b6c9eab09ac7c94f4fa9be0152789c2bf217d3bee0a791ec812b11cc04a4d679ace3bec5a48431167d3bee21984351ad1359e6b38b47086e35ea77cc3b120bd3bb61d893029dd3014482f4ed9971e11b4682446fa22a11bc2358ba69da700a44d24b1983a6075c6544a3d87ee23ca3f3c7e7163228f21edc6590aca0f6a6c9c5e10812382c9c045dd8d0a177436f48158586377a331c123102a36ec7da8d928873187c41187ed0872527c3314ed18afe1afc8404ec983f63aee2be86330c310d160fb8344903b1074321881c9d5b195c7ec4e998c563faa0a9c0c32039025604a81528da71b4c8464e93a77a1ce2746c1e5045a0a5a73bc183034939a61fe8ee89c6f183c303849c809b011c02682769c3b102482845f18be24daa6fbc1111da1375e1e3842b007137262c992751fad29a6056811f24290fae0528147086a0fac3c287870eee3b3493d927092b702e493842059b42401c152820507061aec32d82f705fe09cc13d895b022e02ac53493309b6f1a8c7cc44f3820604442794b7396e6050c6094da98cba53025bcc13b02862de26cfc5ff0dfd31a663f8bc9056a31a26afc02f01ca2a52693c55311e13446055803299fb223c4cbc123119524fe5cf893f0aaa265a675c53521d603f2666c5fd0b6932de0f1803297ef13ec17d4ba1830a06aa4a7c553129d2e7e2ad946892b3129c4ac4b8b91b62e1625388e896d7086459dc587114904ce359813292bb25744b94b2d98f632543308c9c964715f4591453f898214fa591cf650c5e1b9437086df099a135c3679377030a1672575c41b2681092e0ed824a95d3307c0a18b7a95cf0a7c1a892e495cb16dc9fd4ae3a12e37d47834ad18542069a567c3070dbd2b361bc90ac959752b41ab4abd85360cec1894abb8d26137c1d9800695670ab40948330885f19040fb828506ce0cf475487a10cf2211421747738cae08141ba81c3200e1dcc9c2804704f51eee1a581f70f752ac63578eaf2a721b7a556c02f1f612a9662f843316212a8e0f481ef05ad2a5e72f81bd269929860e18a60952b4d642704a9186ce)))) (q (q (ReplayFast.packedGroup 6 0x351a490c279023214dc490840d0d8a3b8c397816f0c1646fc07e4f1d8dce01048368131026a030c06480d9287e196ca0b93a70d893c5e2f08cf69dff33fc67b4efb870a04c274fc04124d537ae11593a7179916ae37393c9273637ac2d54e8d8cc234861ce83951a41237e267911091b318e423048d788ba1f6c47088df11b2237450f88d69a8f50b47508efe9a8b08046a0d30306b534ee22e8429009602d40194cf5a7520d6a66cc6e7146a1c7419082d728ae4c1c9354cd5a2220d6a650c2a7139d323e1ce839319e906ee17a915d037520a630d882892af15fc01481e30116023c32b895690531a5c414913298fb4c1463e8cd898e709dc30b8203040e295a0ddc1bb0065300e66b93be97af543400b497d85f2417c1de8750929b31cc9cd494992920cec4be92d7129925c64b88bd39942335415a8bd681d303a48d78bd296872ea46018b43191e316401e8f4e99cf0de480b4cb18cb2127424f83d90e3e1d4417c4c7389fa431a636cce3196240ea5c3cb87186231b477d8bd698d72f7c6398b891df630da623d1b105ea077c0ee824097e7180c9fb4b99a25631ac6738949056625b259ccbf31a82351c6238d4517322ce41fa80949a3310a466cc4c509c9209e34f858b2902209a4b8c66112e131ae66e8c6b0a72336a668c119239203ec29b4a5794ae005a065c0cb05ed32e6141833b279532d636a92b6996734ec690838f1a31037e06f8bd0995b4fcc3308cfe8023046495b85370062103468e92b5002243bc651c18522112fb636a8dda97b72c4c5ef830b18e525ce86386bb1b1245a417b905f0c161a4478b8bda849f35541278cd0899725cc26542b185622fb45f982b519652fae6978cb9056a301a5ecc2b11945037e08480de8217042c8664bd197d62f62158cbed05660ac45e84ca39a7634624b8c0e9196925a65ef8cd9056a328a4b3c96712e219244b449798d3a1c3a4bbc8cf12f219244bb4bed995a2fb415b8d189d1308b41474ddb882a3a226b7cf5d082a33926b2c19b1ab3398c2724b95a56a41fc5ca46278766001c3738e8d045a0794055915d034a0a3c7be82030cb6423438c827a8b8b17143138d6f07de359269dc393073234ea692c4fd04f2376a619ca310aca12ca609cc13027e04ec6194c1398de05146094b0ba856094449548f3984e2c4c58588f319b133fe1ca839d1a49335e20a85eb262200b45c04cab9ee6460264cd0a3270d2fee2f18bfa98b713441724c2f8bc230ba479cb1b184e316c4794c63815634441448089011e003c0258c4387ce53aa617cb570b962d8c66f4b1b985e30f2479ccd711e62c6a5b1cb5716c530be081810f185e19846214c5b984e2c2a626c26325164bda613c0a322f12ff620884e52202163a5fdc2791d3e14da593c39d050a2e4258bc3290d2525ce67f8b17164d258622e87db12c225cca2888fc96fb2df409d814118c52df66108147193126865b689a116fa2f763308caa977710442c74a3f8936101c65749af800e09044d78a6f15022dac51f4bab963a0e5458e8bab028a2f725d5cbbb184e2f7258ec9411639250e863859b0b3a430c2fe8fac9283028c4a086611aa62fec9568c4c928335645fe92ad18a124ae49589430b7e25025c0c4071e392d6662e81451aa9189e1f88626928b480c2b591209257171c4a2492796b231c45d581430296316a490c41101622e0425d491d9242249c48e951712791d1e47e892b124e24744978747127530f6081810f187946c635d89a4a2c712ac495511f81a638f287ac38502e12df68168b7ca0cb4ef435d8ee322d2480a489c28512253b8e054803f20a2416a655ccab0276050462d4d299cbe186268ed15d22c2382248dc2831236129c48c4b7397260e745b94b6182962d82597cb2f1a320e6c66c4ce58bd217840f4941c97732cbc6948bb919b132be32c849f093610941f340df814a05dc3c4878b0e9a037c3134cab9922051c60d4ca7a5a6126c2144c798276324a638c0a318f1099e133828e987323f449b86a711fa216449d4c359826050461c4c29827605140a38c88984f421405c876b1ea61ddc0528ee11a0613bc6844beb873a0e545f54bd597aa0e645eb4c25a5561ae48638c24977b04245de4c259c16146a5f7cfb5186d2f665ec839317a92f3e05d8f52979b0ecc0038239047e08ac2cb927d0c312efe3738719171b0c743494b81a55614da3ecc3fb0b0e1f648324b5783b207440eb8b83195d2c7e1428283080900163a68759086e4a0c0028f6680e700dc3a680730eb20a0402a4b17a6262e32589cb8116ad2c2e08787db16161d347b387890eb20014589805716412c4e08788f31626447c58b4b0b963e09fc6384b05894a2e045828ac3177e2c2a5b1cb8316c52efe56188f318692ee68fb828507361a4c4528d1d1742161c6554ba3974206ac5cac5830d252e0e0e3916319812e061fb83ff19fd2d8e0e981db194d2cbe1cc839d19c9174e61e8bed1a5e34a465685d3165d26c61c182f48f8f001c56c84370b0e0fec3e3407393623b540394b558dce186412d82f4966710c44c04b17821e4102586d1f503ca519c95a4b0983be00ca21ac43507fe03a45e94435977a029421a8b0917720ac45df4b0996120e645e74b0985620bf45aa878b27d110d687a8bef179a05dc80a878a87870f0c1ff84a916120ad45998c43086a) (ReplayFast.packedGroup 6 0x14cc77880af00660a2436c856f21361a3c8bb82d3238d426e36686e720c344447a44ef181021b64366873101c61c7c1d38d411e3a020407186d90d9a1cc438f83a71a8214d47784d418a6a1b9c1198cc90d1e22ec070873523bd1f1e5c587c68e6b499439a8f249177378452543a781c61c6c38f80810a6645ac39885350d9a1b6436a86e70a3a03646a088bb03ca521499d9061211a49f41d3907f08464c0a830c75109ca117416a84c5085200340d448bba0ba4e6c38d916b0dce22ec71dc0d9015e089411b9267161218646e184450ea241842724d4181b214cc8b5822d046a088c11986191c76423493e83a71d66108c6a04e3b8ea2139422e82d7098a4c14525d40b06b526ee9328f071c760d6a071c0810a6a1b3436c85331376292c26d909b09b645ac373907d267611745c580e2a13745ac36686d9213602bc8ec868f0c1e0b4c8da912aa3b31b34778509b9de23c762ff861104913bc63738c3d9fba3d22525c0810db214d406c8a4b21161c7429989bb0e621b3436a86e7187a02bc112823724ce2c2430c8063088a1d4417d4c3d8a6641749cd916b0a3a22ec4b3c1e51ff641fc77848bba7820b6c46c8b8b0562259c45b88bf1172533445d4a4b810252fc36a853320ba4e6c4dd85350db2292c61e80af188f2c2417a4c3d8cb6311a525d4bf0c1a036429a86d90dce3fb47fd8a4b115240f40b780411e39292e0f2907f1c12413a4ddc0810a6a1b3436c86e7213613448de928b19911f1e56e80091376292c61e87c6999333247a4509b81b24764040871d046a14cc11685350dce088c30c8233213647e614582890065426e06c871d0e621b64299909b23f211742678bbf1e0e0d6a8fcd27d0ea20b5c8f9ce6106b547a6843832128ed476604086d5046a088c2d58233045a47628f0cfff23bf37f4673835aa3b352fc32d909b21561b6436a8f07241a47565c58beb1179020604091d3a1221cea8e5c57d09b641f42ce51c781ca143c0058d0b811a50aa414c8290d4e1a9447a424f971622b41278d0a931b089411b8618930326342538980a38717fc3088246a0fb0474063907d021946fe6fd8dd0a37b143ca83936aa37705ac88051afa2621cea8c0cb8b168a027483c51798dce03f435d90e4a267224c2df8894a2574b64031503d81b21b9c94b8ee322421c543628445214d287e4498891111a222c50f889481971c5438e816f019603f280bd42d01f93efe88891cc9e3b03249a381349d1b180c7df4cff8bfa51aa5ebce6317ad0eae1bf817081031b9c1d587170102047442780e5018e30be05e873a909f48ec39d4081875609e438d871f0dce03640408233047e08ac11c92670c32018c6d593a70ade335c2d58f1d0e7648ec27284c71c8e30bca15884f128930be6a382792a6204e46688c2f01be33bc7468cfe9e3b020411f83ab01b21c6c38b8f1d0e7516ae7b985aa9e3b52dc884408181b20eac13c95310e361c5c373873b296e18dc80b9109207a3dcc82e939b1ee2020478e907b1f5940f61d587170e36036439d94b70c6e442480b86e7218640f47ae8e271e72089c30c856f2253528ca15503d87561c5c38d80d90e7652dc31b9109202e09e491d95310dce020478e840d211a14dc016907f207a50ac2b74f1d8c6e036438d86e708ba1394262856f28563c7481ec63717e609147ec8201011902061d5873b296e18dc80b822d0ade40ec38b871b01b2442413c871f28560984040903d25820bd281ec751207a1392884c6e72849405e13c923b01b254c438b871f0dce04647cf927f196a14dc668939b081a11746b78be51a5f2e2c6aa83931a5d3eb63198fab8b3a091484683c11e47080482f4f1d844e4f5430c4d47880e0fa258ec2271f552726846845c87571b9c39d80bd24760eac490c11d01ca1aec06343ab875608e411582330e7609e431b80bd296e1b9c490871d0e32499c30c8ee300c611146d584e51d3e250479189c91ee641747b849c984f244224a0c1192115248613c9531218e3c7449090c302da389c82d8b0b13920e544a043ab8e7648ec05e86e7163a1c641d58961823a3d221d5d3bd0e7602f431b82791f5a2c7491d83ab1a8e3c8ca988c27296e023c80b822722523dcc2d58f5920f6117445e896112362e4c18188fca25309e405e86372476351c791808f221354c486191009237246c59351019342223a80bd4b7017a18dc13c923b1a8e3c8c38c871d2a621b9c5f9824511b208040fe87471ee6417473185b505d61a4a3a3c279011e54c48618e2713421d1a791c71d0dce50ac1c3808d04023cb21d5cb1d0e321c747d6873b0c6e48ec05e86e7045a088c80b903b0c320e1c12f82890756366c8618be516fa223a58ecfad0e7609e4a98923b017a52dc37390c721862c7426d811d01ca143c063916108ba002c0b687151e46022c7ec82510e8d2c7639d90c721863eb413c9531247602f48808d4702da2c749de808f04a2225488485bf112544261ca89c89a8f046429b91c90022351c89451018e76431c7d68279247602f428e937b202e05b481d865b1fb21cbc79086c504a20ecc61c503ba0124cb429b5017823214dc748840d265a44a436294169f5b1cec7d68637017a52dc373871d0e324c1c843838502593eb639d923b1f5a09e4a5b93bd287e04c2763c2b51d8d3eb608c92530a6e33449de8011265a)) (q (ReplayFast.packedGroup 6 0x4a5c7f5823d212612741ec84e510720e9e128888e847b4a5c38f86591fb61b9c2b58fff01b23fac38b823d074e499c245806327363b4a118cbcd047208ac3a884e505ae20e419b835a8353016c11884db03520e4620f936283530e4402d8231035214d429987170dce268c2e98f1d1879174e83e81e52336344471b439180b615ac118936b0e621b6438b871f23bd08c60d481970e621b6436a805b0ad61c5c38f86590dce03647ff82310c72438472b89d10e7908c602d86e70cb21c7c2b585330db21cc40cb81a904621b547ff85350e2e268c1c885d30156311a2e9c2db177a2c0447f8b2b196622f43ff83c306922fd21c8c6e70cb215ac4b3823181b208b411a82230c32109c20f927d0ea2139416b8dd3149506a60cb87310db21b5402d856b0e2e1c7c32c86e7072208c412091c31ffe174c2438fdb035218e472b873da212189e12886259106225c4488469110d06a6924888f005209448439355026241ac70081a88ba73a3446c80e2874f1c5c65843918e6214d438b871f0dce0e4466485ff0d1e184448d88ba87231cc436c86d500b615ac38b871f23c108be3da8cac832f14d436c85330daa016c2b587170e3e1964373857d0c663ce48b085971fda472c267908d033606845de8197047208bc53b929720c618940198e5f012602dc067910b04a233046599163219a2f420cbc6d50c66165c0d0819b0e2e15f43739161211a14d402d856b1fda3f1c79c87310db214cc38f854f0cb2065c68894851cbe033c47f88bd04a21a744468f371111065e319859703423f1c2be856b0cb21b9c0cb8ebf08f63f6c75d8e23044e44241288883110a32e44434197a3be038e6598cad0ffe2caa040c73d12ee0d2445a405b81c6020436a805b22c2133c36a8f3909661b64149857d124d038e04086d500b63ce425991611f8e435436c86271716038c38f8cb281c7020436a805b1e723f1c8b084db21aa4cec3138b8b09660684299853516ba34447bc857d0db2083c071908b17220e6459c40e381021b5402d8f3922c243547e3862701972e2c25986d91965016e065871b0e3e038c04087310a6a1b3436c85330dce016c0cb84db074d065e25986390a661b9c06c8197072210f484683bd1c5e351430c4391896618e485a875109ca118c2638bf31c8e0604827405b8196038c04085350d9a14cc37383910ba6136c11889690bfe1844307845b04864a5c8bb94e12856143c4ed819f00b600ca4b4c6e70d9a134429a90608ba70e44065871f01c6020436686d90a6625a44dd89cf01b21c6c373856f0ba61c6c373909314f2017431c805f1c5e429c8848d0a94f34a5c1e3942b27c626722e9c229274e174a4e7c0810d9a036437389bb211a1b6407180cb0e3e0e444b486d50a661c6c29a82a705de273c0f8803300be24724e7c0d9047a08a44e785d29377020436c80e301961c7c1c889690d9a1d4416a82f71c12424c6598b8b12e7017402f92d892d33a3446c891d971632ca1c8c0cb0e3e038c04085350d9a1b64373891d09b633242ff860f08b62e2c53c8a9307222aba48ec0cb0e36020439886cd0db214cc36a86e701b2247411582391bd61d4416b856f06b626ec673491d8102036448e84cf124f1cc4888913506b52476040853301961c7c07187310a6a1b3436c87510ade477c9328163016a0bdc01981dd03730b5c52540cb81c6020429a86cd0a661b9c06584db074e06e248dc2d104890e9e25990b50c7208c4231860f199106e607180810db206e48fb80810d9a1b9c07180cb0372136c36c907d2126408c149cb8b165d08c612091c320f906e604085350196136c07187310d9a1b643738cc90bfe183c22d87b51ec5032e07180810d9a14cc37380d90372032c0cbd0a3096642d431c82411d1a091c2318183211a0ef40d482a321f9032e04086d50db2038c299905d273614d406c80cb211606e4118871d0e621b3437383a7032e0b5416d875104524e9a0cbc05f0c72017481e871d01b21b9c48d82290c324e9c019842109ca065c149491b8c721c741b080d90dce424c71790a7070a24a44d0891c874f020436a86d901c614cc82e939b0a6a0364065908b037208c438e86e70ba60b6c1d345d381b208f4114861924ce49f468c43a7917a2e2c15842319d1a309c46c8b8b241a41e20dcc08101b2032c38e86d50a661cc436686d90dce06e411f82391bd61d4416b8cd919e906e6065871d01b2038c04087310a6a1b3429986e70372089c11d86190462515c0cf8199098a131c2678d3b1c8e12ca118c71d23e50886613845d08522e2c0258927123608820dcc0810196038c7838bf3010214d406c908b0e3a1cc436c86d506b62efc71784cf09662e2c45e85d3073a25a2065c08103723fec04094bf01c606e467f903d261a036429a86d91c1251d430686d90dce4b0c065934727a508865898d0917be2e245908d03012a30da0dcc1b9010252fc39886d90442067c0cc8a2d212d08861ad8e090fd106e60408f0701020364398835b226a0204a5f85fd0c1a038c122865b0a6614d436c8691098a131c26783370082374c00b8973037200cc058805f171622b41418cee81c7020429a86cd0db214cc36a86e701c61c7c1d384d109b6350411881e520fa4cec1108b950b5603840198735051646c26a0c0810db21b3439880e30e3e0e9c6a084d10a6a) (q (ReplayFast.packedGroup 6 0x90426b8bed22c2061474683e70c72117c82987fda66e1dd61008ef887cf1534001419f8006135c26c86fb12e6067c116873b0a661b344fa83e71e0e1ff21f3d4bf248645ac358419f92e6000c37d84d7099a13643738921085618e44dd873b2366381429986cd0a6a2634a5f91110b021a3c30783e705ae117c0cf8ebf228e024c3ba83851f5d1dd6003868f1e4a3c9c05b82f123b6273c08494a90eea0fec56949cf800e27dc4f7810f24f126ee49080030c721bec26b91b31c0a0d6c0ff82451a3a1fa24d2d4bf2486428c358498d8bfa18343039457048925ce00186fb12e614cc39d49738e361c7c00186fb09ae1b9c4b9854d083e18e422f84b1131a088c75e873b0c3214d43478b09209d26364b980030df6153420f84cd09ae18e422f84b109b2263439d8e050a6a444434782d7033e00ca4c6c97300061bec2a684d70e3e1c6c31c873b236638141ad81ff1cae09143478d1d209d25ce38d87170e3e000c37d84d7099a1b9c6a38973214612ec259916b015a09e421f8fdb0db20ec44bb898d0d1e393c827498d8d262c744ba930292ef0d6c4318e2e92e71c5c00186fb09ae133437389210c72117c307842308421a4c4b4d3031d660d6a490c9f50005246e97d8960847708ec08649038b02183c621484f8c664e0241cc6e70afe1adc6e8823b858e25820d4cbd5073a0e6c5f441979b8a1b1202dc1ed1a21000e02d8659032e000c0d4823b023a01d429b8407071a126c20f9296847706a4373805b0cb209e400180d9107106a6001819700b61b9c29986cd0a6a06a426d823b083e25cc427819520ca43ea427c5350ba733247a4907d1fb908ee32c86e71fd64a5c118849f199241f43018617084e370a0d4c19700b6196400186e701b206a402e841f0c7218640fe8e6309ca11348328f148353065c02d8659297e03644a086cd0a661b5400186e71fd64a5c24f8caf0c06185c213926f00c602bc0d48dc30302397c1c29087220106a6001805b0a663fac32c8197252e127c21386d5195e185c06c86e7047237ac11d400380b619640cb81a9023a000c29b838d0c1e1b9c42789208007016c0d484db0722065c29986cd0db20474373823120fa25846648002846316042bf860f07ce259a0d4c19700b6196437380d9035209e4118841f0c7243841c684630c3214dc26783c5077a08040fe802d0bd6005c88593c91b8a50a2118c1a923a61aec0d4884f01b2065c02d86e724861cec24589410462105495b802d0bd6174c481903b070e098c47e88bd06062e4c447490381b218dc7d54829917a51944654231832e016c92181a90e7618dc4278a31120608c481d825f04c649bc51f42318cb214744148bf3048a0e344b3820103fa08c2414c18d1c1249bc5f288fd105223e2481c05b01b206a439d86590dce458471383c1211a2c74213905e8353036402d86590dce1b340d4841f0c72118c30c83bd1e4642322e4c5c90b82240a0d4c5350d9a1b6429986d501b2065c02d86590dce06a448d8969134625dc1ec875105aa3ca493781df1c1234449e14977a9d6126c9e081e51a2125a637382411d1a259c1ec875105aa3ca4704926e92cf19644b3491b8cb252fc29a86cd0a661b54373916121aa06841e0908d1236268ca428d11084e0bac653491b8d9a1b9c36a9161211a0f0432c94bf0a663a3417592d312cd06a602d80d9032e1964a5f87310a661b543739169123606a44d1822d046a088c81c8619195e109c93e823b89ca4d9473141a9832e14cc06c86d50e62016c32c94bf12361b3436c86e703520f643a884e51e52131c937823b11e70b5c3fe423b8476089c0c0901e8353065c29980d90daa1cc402d8659297e14d484586cd0db206a44798bf312cf43b4a7548f381b2246c32c86e70476089c58e91e92496109c93e84e51cc606641ad8b831faa22b414188f292373f1c8b0835b099e2efa0d4c6d52736016c0cb86d90a6a036432c94bf21161cc436685330dce128c76d8bf3035249f43a884e527e2398a3aec8971126221444885b9109906a606c8fc722c2066c5eb835b055a42320cbc05b0cb2065c0d4891b0bfe183c003919b01b20ecc03a875c923709e432c86e710731cec31b870524ce08ac6f280628e7b04fc0a28c2084a7094c18c41a9832e016c2b587170e3e1b9c39d80bd247618dc93f848b12c206a420f88d921c2118c2088d25078a14dc988939b005a2692245c11f239214da0d4c19700b615ac39d86e70e2e02f493f94b7026218dc382871f0352300c2e9848b017a3eb22e9c6370e0a02f432c86e720f62c742138d648353065c02d856b0e761b9c38b80bd24fe52dc09886370e0a1c7c0d4848b844627641d341a9832e28c402d856b0e761b9c38b80bd24fe18dc91d82790e3e06a4a3a8bf3048a520c10081fd140a08c61ec8d588353016c3738717017a18dc382871f0cb2165c0cd8b1d1c1a397a0cbc05b0ad61c5c38f86590dce1b5429986d90a6a1cc40cb81a90462107c31c848b09b64dac4b991df0ba6089418490b28ba7174c12186111879174e83e868f05f1122e06c8fff21c2395c87181310c4d08c60d481970e6214d436c85330daa016c38b871f0cb21b9c7f59297046208f46648f49021a4bec4c6822f845e32ca11ed19b1c6d08c62b5871f0cb21b9c118823d267638ea11ec6e70cb21c7c2b582311ffe) (ReplayFast.packedGroup 6 0x133426b833112e61e7416a918303511e76147871f094a15bc38d86e7161a22f48f88693131a43940b182ef26d209ec723879c86674f241f4433186660cc24e7c6e700061b6436687310e3e24e425280cb0ade1c6c06c845d2196133c846940512e60a3c4c6816305de09ea4c6c28f285650ec4d849738daa032c79c86cd0db2000c3738ffb12e32e8c7b0897111790cce759879d066506a656882da81971b3436c80030dce12cc0d493a101962e2c59794e30475032e36a80030352019c007929b2736002c0068069012600a49d0924f26e612cc39885350d9a1b64373898d019643bc0b589a117162cbc1ae835f1faa0c740e282d71982069c2be8881211a0a145ed490d86420d720d4c90d09a225cc8de84b30d9a1b6400189cf13a22e2c597828f04c60e1c0d449d180061b5436c86cd0e62243426884d912e646f425986e706ba0d7c11d8fd505a248743e349cf8dce52fc30389d092e7000c36c86cd0e62243438f89cf12e527468888960939f1b9c1ae823b0c2208a4a0249bb84aa330a486c7310a9a032c4dd898d09661cc436c85330daa000c06c905d12822e2c597828f1cda0e1c1318b3918822432065c0cb13771cc4001835d06f21cc4001835f06ba0a7c366898d0daa1b9ca5f85fd0c0e42342ca8ae2931b12cc39886cd0db21c7c4c6822912392636398854d131924e61ae89390c2250124c6c0030db21b34398871f01b224e44b9c4b3123924e61ae835f280a3e3c7cd49278d1e1a3488f48f3823243ba466cbd3056e0acc64f47fda2663bfa378c1471761192e9de91b08c4f196c38e8659287d12a65bc8c1c87bb2df45ee8200845349948ef412597c2329463a8cdb024a330a0c0c1811459080661a8147027631da0f8cbbb08b9075611a8e10830b2d8c5ab8c9f03aa337a022d4571729007e254892e8007000c00f8939003e30bc0c28003003e09e40318045040207c449084d7099a1b9c2a686f70c321c5432d865320760f9c6b7824328be2e520f8c003003e433a0ccc11922f1007e00f81990daa000c26b87310d9a1b6429984d9099a06148f2854d03e216042bf868f241e240c1f182d51dc608a48f8917b11722b1c4f1422980121a3c16a957f1706485c8e880b7295107c600181850dce133436a86cd0e62153402f85350db214cc34983dd0e3a436c114822505d607c401943dd8dce000c26686cd0d26061426b8731003e1534223805d218e490c6a38ef8803f066439885350d9a1b6429986d5030a000c26b84d90dce1c7c38d83dd24ca2ef42a6842b0c72111c02f86270d1e001c8cd920f00123e7409881390066071c93c8e8b13ee007c50746279bd250921eec71f03321b641848003030a1ff402f844703321c7c812871b0daa135c8b087310a6a1b3426686e721b61a4c8538229044a25141ee8fed0c4d0f7629a86d90a661b54a15803305de07c20ccc00309b2061436c8731045608e4373897303321c7486d868f11e506660018185099a136436c86cd0e620664a5f8607124d066611c822b0dce1c7c38d81990d1e0b5c0dc835b033f49946734199a1b627d20c2c003099a1b9c0cc857f0d6e194c6e8819f119a431c0c283290e761bdca1241858006067c49c8184848f220c44388850de2225a0c2c64b000613640cc8f73033e233486385370232047c13c84cd1ba228c439d86f7030a40246dc82630353310444741858ca615fc3738e8d0482309c1238b2f1fb206141008b8b093e53ac79783dd0272005c05b8f5303512336325800303323dcc0cf8537023e194c35b857f0dce1c7c46689bb14622634843854d0dee442493b91531f0624724c6c19f00060664466898d13771c7c7b98537023e13346e886530afe135c37386391376521422f8fa51a4a3dc24ddc6390ca61adc2bf86e70c2e32824c6c71f119a000c0cc8f73033e14dc08c86530d6e15348048fd91bda16d413082512856223a49cc54b0e75233638f864b000606647b9819f0a6e046408f82790ca61adc2bf8e8d0e761bdc2a58fd91bd2442451886e719662e2c2b5880d9e5e0e9a325c003219e067e00184cd03321adc7b984d709b21b9c36a85352792067c3258b091ff62c349e089730c72452a325c19f000613340cc8dd10daa4f240c384d722c2194c35b86e704823b448aa419f800606642bf84cd124d066600184cd0c961cec05e91110c96000c39d819f1242066426b83e722c224e49de903a8c97000c0cf84d91ff6192c39886cd0db2066400184d707ce067c26685450dce3b7458688a9278252fc1b089410ffa18e4853914b1c5e453c0f98201070a022445e88ff0c3a288c62088868c971cc40cc800309ae0f9c8b0819f09b2151437391c31d1a33fca5f83610ffa18e48538e2f048e07cc7fd88bd11fe18744068a2310da233c45688cd1046192a3aec75d11051ff64b98002833306641f3c6d5218506661f3871b0e2e067c00184d7099a1364373898d0a9638143fe82db05aa55fca4281990546391a3fec6390dce3b7458686932782453c3fe845e931b000c1f38717033e1334373898d12e61cec05e9080931b000c38d871709ae13343738b0d278225cc39d8fd9207525ce398854c87cf1c5c0cf800309ae133437391c304821a4c5f6916107ce248414e8b94924300c486043e7800613340cf91c322221cc43738003099a1c5c0cf91c30d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x235c5f283951aa90ee68618cb519ae046406c871b0e3e1b9c0b483b909ca16745e38f2d03390ee638f81690e361c5c3739129211a0ee485843c38dce32ac18fc0d9018a0ac65f28efe818b35bc8068e26802301e424580110a1e134408e80e5018a374465a84db09b201e403a845d0562002c13c808b0006248452c859b1bc21b9c18f871912c20e1e8d59058863f2c2c69742b185620044287811d1bc201e413c816d070e471a158c07914620044268811d01ca03146e884db00061b9c38b8921196a258452c859b17162f9456e4229a12a2f92008c01100f2000c15882290a9644c431a827901b20d5c0f88a09099e2efc2b78d88856301e400880030dce08a42a591310c6a09e45fd848b06ae07c4a98837f081a3de41e284610a6e4c4408c8eb301be1c5c5d5422980f21cea110cce9028e30c2065c88b094e2222008c0790916004403c8a3100062fec149401193ea036403c80cb124228c400186e70e762fec24583570df200440cc82290e3a1c6418f831d177e0df430c908d098a4a6c2148221001a4ddc7f7422981b201e40cc8921218e192a008c07904f2000c5fd873b0df20d5c24580d901961b9c1bf90c707ce4ea41938325025631f473c8619287e1c54008908d12862f944a38cf6819701e451880030e762fec24580cb0df60a4a065c07909161c7c518891d00060d5c38b80790e760364373871f0e361be406584cf1b5d032e06c875109ca131406581abaa263e3419b40cb864e4c1430c40798dce14cc3668535019601e426d84d9035642d42e981f38bfe183c22d41ab80f2136426d80cb0a6a1b3437381890ba5067e5b68b9b182d06262ff860f08c501e6001818903564c6c02086d90d9a1cc40658079033e1b9c6d2813523ee421a0d5c0030db21b3439880cb00f206240cf86d51e7208a485181ab035306a416a41ab80061b5436c86cd0a6a1cc4065842b1e7201e40c4819f03e608a48518ebf2a62024c1e184d70262505c147899d25364e6c37381ab030a0ac21e1c131282e0a3c4ce929b27361b9c06c9087026a00340e28cc1056343d40ab8b2b1dfe2f4427485c902121d22114c079019606240f981310452135c358942c845304c4855942c83e7032c03c818900061b6436687311b4a067e29986e706ba0d7c48689d7064a52fc2fe860b0c0e515c84684cd08c642d422d418983123fec0f98003249e062403c86d501963ce429a86cd0db214cc3738229099a111c22c8ba3033e0ac41e18fed1ec20cc21e1c38502dd0ac63738003174642d41589571051e077c32d8b5505df47c445e42b18dce2e8c45e8971056108a60018079065a01e400181f3249e0bbc29990b50312067c11442ef81b21cc436a894102de4612114c6d50e621b640b589a112262e620f9c1891ff6000c36a86d90d9a1cc406580790312067c114871d06c23ce429a86e705de133426b8ba31ec20cc44a0832d03e50cc68f8917b155107ce4b88f610a8a2ee48518ebf089e10fc79388bd05321a3c47f86190c3a1a740f986f511950bbe00186d50db21b3406580790312067c11485350dce03644a082ef065b4ef414742ef9ec23ce417790a31d7e06b40b588bd1882244c5e942ef9e7211741778b2e845352fc8638d470c0e182c30685350dce08a426684d70d2626941d886b11d7e3ba2114c6070c1618342fe846308160ef4774908c833f062403c8da4831301e4398800327520d7203cc0cb0e621b3436c853300061b9c38f871b00f24994114818925c200a40cf832d026211648ca9108865b3a7c06c84e508ae44220cfc04122a6398c0cf856f281a436c1968692833f036482e90870665062636a800301961b6436687310e3e1c6c03c82291fc608a40cf81890a6608a40cf92650dce0cc41e18cb3089e47dc88443c38dce036482e908722124e6c4b591651966428c8d841ab83562e8c006926a8663454c19880d920ba421c199812b0add0cce7238e9514ad0cc6266833120520cba198c68f065a32cc2279430833f49945de8f39094a067c14788111d2e09345808ce7117a3d845958331026204e45318b5323da2d92198c4a516022ef426b83c30869067e2528f390dce067c177845d099a25c2177c4cf12e1037e06c89c880f31c7c39886cd0db2000c49c80df00f214cc85a8cb280f3037c00186d90d9a1cc438f89391fc601e40c4cc99196501e603c84d7099a1b9c00186d50db21b34398871f1272037c065871b1e722e8c0c28cb32a62113c21f8093201e3d840c48693000e2aa44f88a2707f60c2a0c4cf6117461a3c30c81f318da0624199407980061b5436c86cd0e621c7c49c80cb1e7201e43a8845d05aa502c85181ad1ec231b445e8189872a2f4a03cc6d501b21b9c00186d90d9a1cc438f893901be032c79c84cf211a0ef414e871f0ade0bbc38d80030dce2e8c7b08cb32a6210f422580ad0c3250ac0f9818921ca005c03c83310667231445c881d117d0cc64a38bd285df454c5598f8881bf032c2b781390e361c7c39885350d9a1b6429986d500060cc4927942b01be456cab8828f0087010ca5940df8dce24e479c853301be133426b82ef0d1e0b54a05897085df116422386e721b64394349926703120bbc1998a5681bf14cc373905d1ff6403c4b88691099e0bdc8ae818501bd0cc638f80cb094a000c36a86d90d9a1cc449c8f39139e) (ReplayFast.packedGroup 6 0x46cc2e980031ffe0614067819f015a120c25e939b1e724ef41ae8ffb1ec21d744a38220833f0f7444741858e7646cc70285d31ffe010c00180cf06ba3fec1ae8f61170e067c48940cf8022010c32c873b06f252fa021c0430e2e00442e980030dce04c4067847b030a1cc413c8c3325c244c431a854b08c60c9406c908c819f010c00885d302621c5c38f86590dce061439881bb0df61bdc103812f019e421c308832e840f011c11e9306837704c492992e70916339a0c2c5d3008604c492987171c0a339a03cc73d191604ec62840438022174c0018043090e01e40c2873b0a9630ca0c2c7170e3e1b9c36c87311272223c128830924fd01e602184110022121c23f847b0ba61c7c32c80030dce036403c873b04f22fec61985370c6a046408f86191f162ff40c283c519ad0616128939b0ff901e606c80430022121c2e9871f0dce14d47f683a68087000c021873b04f2248403c84cd09ae433c37b854b00d2061466b90c3035b16746e8829d1ef906160018bfb0ba6309c490873b0e2e1c7c7ae8435091606b40c28cb323ee3bfc0cc8661177a2c1203cc01100861cec490800317f609e438b871f0ba6196437380d9033201e4245811f23220a74a568cb517023dcc20682ff098e3d746fa82d906721be40dd81bd18e609bc73141bb8e763d7438f865908ce1b9c79781c504a22c2c0068061128e132a03cc01100861cec2e980d90332000c5fd82790e2e1c7c32c86e700f2335c861862f101a06ec24989d904d216d20eec41f1ce501e600880430e76174c06c819900062fec13c87170e3e196437380790376124c9cd81dd25d20ac20eec48f01b22fec39d86f9142e0c7c1ab41bb81b209dc8b28e250c2e081c101870506ae4c847318fc904e901e639d871f0cb21b9c1d384931e5e4e6c317894717ca3c5a021c0110ba61c5c38f80030dce1b5429985350db21cc449c81dd0376151426684d70a9a3ce403c8043249e34441308f9924b20bd2021d3af0cb21b9c11e804303321a4c1d5825105324e444488881112e221c16d88bd1f2a087c3d94079a75e00442e987170e3e196400186e708ae0214927807f1f320eac3499391178201e222bd3af0e3e000c1388df505b601e20ddc6e700061c5c38f86d90e621b5400885d303ba14d4299865901b23ffc0dd845712ca26c40de8e0d04c225f472f8bd71961115e8718043a2b6010cab841bb8e621b5436c80110ba63ffc06c86e700061c5c38f893903ba14d429989b103863fec0de82f91c1a06ec72f875100fe371499041dd8dce1c5c38f86d90e621b5449c81dd09ae153479c845724fe3e64901823c88af0a3c6738ffb05f22e8403cc8bd00f22f620eec28f0e2e1c7c36c87310daa24e47ff862719ce3fec17c82f5110222f40ee8f7d050a115a0eec1dd0c4a36ac1174627851e251c60945d3a2d200422e4d24f0cb2127c78a842700cd13a620f863508c10676272819d0b39115e4668bd4887b40b43788b6e878731646958ccf17520006082800080cb010403243ab8c0a204a106cf07053a3c7a0c1c20d03063c1a074d05102d501e61ac80790cc203a2127cd2119dd023e211805080f325245e9401180060044927824f09a2023c8de80790082030c09783ab026901e6127811d09a246fc12784d1011e46f40018011249e01e4a15851d0786097c79c83e797ca2df450f43c38006004403c827900d10ee60f989ea84bf2fb4968424f811e004403c9189000609e403491af000609e403480610846002c970924f049e433c73989211fde0364001819917f646ea127c16b11e605ba047c0790022000c13c806923121c7c2b791af04f20184034842325c2493c0b481190a6e1034867845b0c6a1cea008c079231200441dc824f0786023a127c25f011e1344008883905a2093c9b5807900061cec5fd84e884bf023c268801110720b34168824f26d6136403c8a310dce1c5c49083e7047646ac78287c6811f023c21e8f7300f228c4001853717f6047c149408f887a194c35b8f73049e01e4047856f219e431c82e82e10b69023e21e86530d6e3dcc1278079000615bc86390cf20ba023c2da825f051d023e21e801100f2093c5188c270ade15fc0cc82790e760d449de808f02622e2c5938c6a887b01e400880031242115c21e84cd0b921cec6b786bb0869172621e8079219d13a61a893bd02621d1a21ec24f08ae15bc06c819907ce01e4518873b1ade10f222bc011099e10346f89110849f093c008807904f254c41dcc3b908ba3e6488943b980220ecc00388de849f093c1dc83c2887f136c2be907d0b350f0e03c801109b2134439d87050bfe44421dcc011049e1344a838011049e0b3416380e109a21b9c38b86930e6a464a127c24f077201e4008873b07863a8438243c3899a541a127c3b900f2004413c8a3100061cec5fd83c3023e0b2c65a8537277a0e147138f73287e0b9c12743c3870a0f0a21ecbe523010f0e03c80110e760ee449082790d761bec397862702322a543488fc503020b5a1dcc3b90e361c5c38f80790022248451880030dce1cec1e184cd26a210d6a56829d0b06069c16c43c397f6248413c870525d2181466b91ad272237d4a78824f97ca093a1dcc9f501b21c6c38b871f00f2004451880030dce147439d8bfb0df20d4488483b917160f0c08f82bf059646448468e271ee6)) (q (ReplayFast.packedGroup 6 0x308a186d4ff1a2d033691980cd1fea3352137c26f16590c262bf857d2a6e2afa13bc003023206640198415157d09d600190c4843f0e749e6420d971635ea0cec13d02762dc2028c5350a661abc001819d00a2060e055892280ff04944474051833a087c2438533000601448ce8abe80a3087c0ce86af00a2000ca36807f0dce0834266854d0dfa1a4c4ec831d04d601240c18356841b066400186af1fea0d741ab8f650419067602886e700061abc299821f28da0674123c68f0d1a08f425e8feb2aa21b7c1718f26833b1abc028800328da01fc3738247099a1a4c18e819c848f000c0288199048e3d94357807f041a3fd41ab420d860e08320ddc35f06ba52ac7cd829f0afe06ea137c13b18b909b662f8c091e9e2d1a134c39d17e1099e5db8c7a84a7094c3354261905a417c36f8cb705f504964f38c9680ff014403f8199017a153406c407f843e1abc00186e700fe02f431b86ff099a135c3498125091e124c3ba89d8824b1b9c00186af0a6601440c28725043e01fc05e86370dfe133426b82610d26049405e869305ca4b5417582a70dbe397c58e8fa5111e437425e847f0b6a54ca130c2230c321094213905f0d25049644780bd041e0b9496a82a7024a029467d8253873a2e5a092c637017a08ac694407f843e01440c287250dce153406c824713ba0614001854d01b2094c3da820f0a6a14cc35782611caa01fc136835b00660c34092839d1a65098600188ad0a9a4c8a129c2352071091e2a68231911e1ed42548b7913d108be47f884d1179087e028856e83772afc55185e483630c7466a41858d5e000ca364077836225740fc821e80a30e1403b85350a6601440c286db0d5e000ca6b81ba844306c41298319137633ca0ddc0031d5e351c39486070c1618342fe8cb700d21b9c10586ff099a135c34983b11dd2058c17a4185870a000ca6b85350a661abc03484b325fa1ca42fe860d0066248c0e38c2704161bfc26b81ba80ef014435780030dce06140b3816300ee1ca475789270bfa183411086db2a66082c59186ff099a135ca2b859c84431abc36f87290bfa1b9c7fa835d06ae3c4c37f418580a2000c0c286db2aa20e1401486af15623fd41ae83570cf63d92105d40506b90146357800325fa535c29a853300a244840b381630e5217f4306820b0066248c7ac824503d21b7a105c00329ae3abc6a386af0e52182c30685fd25fa448401480ab00ee09140c0820b0db646c2105c6df05fe0aa493a82a720be0f0452b405180a206141c2820a843f06c44ae945b1302527430d87c1104e4e0c1fb842d07463d9a105c5350a661b6c00194d709661abc4918b8b049d06ee5c588ad05062f6a028c1852aa21b6c0018029070a535c35786e70e523abc558860d0c16351c7fa81ad06b63d9426684d70d260ec47d2905f047201420d6c1a31e0d061600180e3870a037e35786df0dce1ca40b485fd0c0e3fd4556907506b6133437f40cf81be133426b8f990d25010e2e3889480230b147be40038ba6010c9b580cf00ea1b3436c800319ce04c2001c6e70086033c03a86cd023a104400884d90ba6134426d936b0cb2000c0718185096206b40dd8453249e3e2c0308de71db506ee26c84d109b6062488841ad81ca3d24005806103110616373823120c1038e38f8487074d033e02180cf0022134408e85d30cb2030c6f0813126aa3914097829f1cbe011c6e894e90939033e3738011019e1964021811d01c614dc1c6860f0c06174c13c89212592126c9de8f2e81c7010c00880cf023a134436685331bf60612067c043023a32d426c85d326d6000c373871f0e2e033c39d827912422fec0d687050bfe04344b082c3226201a407141ad8dce08ec8228386832b08f424e891b0219033e3738043023a1c5c26c84db0772000c39886e70086134438f8717019e0d7436c811d196a10fc008863b032a123c0d6830904cd06b600186e70086136438f8717023a32d439884d1019e0d7436c822e832b047411e89ea819f50143088f9b12c1010e2e980cf0086004432c8e610261061637386931ba2240a067c0110cb2000c37380cf0e6209e40c28411146214dc20f91310c6a152c08c80d90c323e2c23184cf032a06768888356832b0c8c105820922dd061600180cf0e62248413c85d3008600440ca87190376061420a90c3256e179c2f5811f0c5e067426684d70359067631785c90cb21b9c97493ab06ae087c4b290330339087e797829d0b520bea0ddc65903323e7c3078498830b065438c83610006010c067873117f624842e98185043e133426b86fb1eba10d40dd421f8006004402185c9019e13a406c81950e32000c00880430b92033c3988bfb0dce087c9e493bd05d6251c84687db11b5087e06c80110086033c39882790ba64ef410f41bb87ba06ea10fc6590dce28fc79780890c06003c1c694e912cd033e0218003065a033a0ddc887112a22044428f7b1121065600880432271061600880432755033e02185d30022196439d8535030a15340dd84b1019e405c0cc800b032a4ef404490fa819f174c00180cf030a1cec0dd8011008613342a684b1089e46cc79c85450cb252fc3668e050dce4ef41ae83611ff63d841238ba306623cbc62041bb800646cc0c280110086153426b86590e7652fc2e985c91f3225040cf41858022010c39d85331c0a) (q (ReplayFast.packedGroup 6 0xc79886e710a2251411e849d0bce176c36d82e505c2131496945db8dbe16dc1e1c885112e213444141b983623fec02480df0ade107c17586e70cd61c8c067868f033206c429a85330006214414781b885d718e446c84d708bd06e639182dd0dbe0bac15382a910a2196479881b909260ccc81f807b0bba0f0c3ae41b9816a067401985dd0bb61d720d8c66b0e46012406f856f0cb2000c79886e70362033c33d8ff5060e06e41ae467b883e19641ad835f1e1e18e46f48945047906c63478691036119ae06f800328dd192e9cf86c50e5119266a88d1681bf1aec06f45b5969a304401c8c9c814f34dc68b8d811aee35b46338105014e49e206fc38501bd1686a628a0881bf012406f80031d5e430c79c872925fa4634490903b0b4216d408c811f04ed16d63038537081a444c9cf45a1a186248470a82b08997319c61d866118bd0b6e66385a11a09038e2fe949281bf1abc299856b00921b9c07184bb01be136c26c84d103e61a4c14e896081bf037c07185350a660e1400186af0e524044491803309961b6c0f482db261a16d2265c6af105a1b7a06fc5330ad6038c25d85350d5e012437380df09b613640f98cc881bf15ac071800300920e1406f41b9847208ac16b868f21b64e9c3a840df8d5e4bf429a85331e621b9c75787291a8e248c019860d0c0e037c36d81e90372082c4ba808d02d243ac153833281bf1abc394860d0a6a14cc019892325fa3cc436f81e701be082c4ba808c81c714cc357856b0092000c37380290c92038c32586db2aa2132c0b290eb1d5e1ca45588def1a8e36ac8e5818119463fec0d292db066502067988d1f1fc60202325c6af0092000c37386df0996059439485fd0c16181c83a84cd099e116c058846281c700a4357800300923cc407186db099605943948ab11fea36ac0c08fc506b5132e00180490c92132a071c0e30c9300a429a86af1d7e059c0548627a98e1ca204cccb705e900066868cd31a62317c5d6809900011896312813d211d18965bb813b16d1179e001823d03320672160c2e50dbd084e5c58d491a1a35c465d8213121d053e5ce8c4b029e321a118cbad192a053c62f407f97ca3caa024c07f04620b045188049000615344478dc10e023fcc66b85ff17f6066425445d39f8e40d49e48be48b93098c6e545a98732543a274d0e71a3e0e6467043a38d1e036416980e48583000c024870304621ed46a68c97111e04fc09d83991aae31841718d32846301fc2b58a310092000c1d184e880ff012400182310db60b040f6807f09b2133435786e70a9a37043808637051e06a47878ba31ec22fe445e42c1858208c403f86db0092000c2a687010bfe06642d445b59ec2347a2d4c88f0787439c133407f80060b04024870307864dac03f43c38582000c024870301b2066403f42c18d5e012400194d709660f0c16084e98e0609ba149c4b30525132e1c281688787000ca6b82310db612cc0248292848f0f0c68342318d5e000c36f8231106e3aba118c0030d5e1b7c02486e7048e08c426682c10a9a1c04a3685ff05c90b0697e854d1fe60a3a118c24700061abc36f8049058251b4171823088af3d24161810c846314d438185330dbe07ac6888230887f02bc49142c18092000c3818533048e42eca6b826e848f000c35786df0a660124373843f09b213341d182c125fe12cca36824705c90b060018049087e13341d184d70d5e1b7c3738abf03321a4c16092750a9a1c042b786370952115c94b8067122a003ca7444a9965a04ec86e82670cc2319a22bc7e711010b068b0859b0582079c7be43a38a9a0e8c380443f80061abc36f853300921c0c028946d05c610fc97f8230887f1c0c1964051a9ae12cc196404980920144066442d882a20e42f481e90dce08ec41c87230bc245447d2860504150e9e5948b4d0cc22d1a024c04900060144518892106121b9c35d823a84ef21448d842758d0251b2024c05100920336490827904e90126066805109ae133449082791462000c3738309074e1bf421682770ade196421f89d9244e124c797804904060ec4135801728da1a14069443f80a209e40018921146210b413b8435833a223a216c0cd074e01440018a3109ae15ac21a8f5d085a059c7578406886b53d4861442d8ad603340288a31099a000c49083090dce2e2c1c2816920ea093a203cb8b07732f946c0438d871a2f9a1d3c54d019b0144490827904ea03321d1c5fd267d09be3da820c819b014400180cd1eca09e44908cd704de1a0c35b8723152a047c158426f819a000c37f85fd0e52014431b8f6501b228c466b8b2d065e0e8c2b783a703323dcc20389152032223c5f2813b161e1ffc13743a7800603340288a310dfe18dc2fe87291eca335c1d18b2d04f2147429b811900d2223c09d88fd11e2236c47c86a7154a21621d1d2fd02ce251c85f40cd8d7603321c6cc110cc23022065c88b019622343248892819b014413c8003071a0e8c06c8003019a01fe3da807e87471c9492480d90dce53dc0b2816706fe0d7410783a300c608fc93343a3984e2e2c3da8b42871b09e492480031d5e430c196c7b5065d014602884d906590e1e496891f124a3f9c48c4331963a3df2196c0510d5e000c373832c865f35ec68986611b090cb608e8cc9064717fc37f831f8f6a2bba18cc233274106760ce8b7f0286) (ReplayFast.packedGroup 6 0x69e024822f008e4c9c0ae824700a2000c37381a70ade04c49aa82791242196424984d701124e6c7cc83ab06fa07140dc8272834f01241179327048e000c028815d08ba3ce4206804704f224847dd85371e620224175811f02624d5442d81a713ad071642881c4845f01440018049048e0bbc7dd83090262391419584110a6e047c932888f14520c841be903b045d0cae32c86e7093a53a475786b70652033a184c56f05df091c028918d000615ac13c85a1267d0b6e20a9310848f01241238131000601240288a31048e0b6c2b5899d260a0bbc42888ad1716229a177d03b0cb63f645fd42db8a9a0b6c09842c1963234da13bcc3b028a33e2123c24700063fe2123c0510092000c2b5815f048e28c42459141041b1ed42a6820c848f000c024815f1d5e4994028892104ed026681a8c530cc2450a028c0490132000c0288411216a535c35786590e523fac22886e701b23fac22990b3065624a204cc09900060b040244185878a54ca04cc1850db602640288411094a1abc02480030dce14742b5815f096612ec8b690a31d5e1ca45589551266e182c1e28dab210e038c26686cf077e3df41239457010109b61538c3a830b012413682ef03090a9e8f68be6830b0614136c05100061abc36f80992aee012437381390ad6057c97e84b31d5e1ca47988f39266e181c8438309054e09b493a833302561f9c452889f115611a444d426d864a09b2184c6070da6060634984cd01c50266001804900a2104404c86db03020b0635782ef28d9060635786e70ad6057c25984bb22da428c757872915623cc4aa88cff266e36ac6d6819b210e0ccc095835a8133000c35786df0a6a01442088099016607ac01941379e1e04da04cc00300921abc028841124ca0264a3681811f5e470a0c0c00300921abc028841124ca0264a3686e7210e06047f982c1099e1334392804900061b9c2b7847f27360e4443a87b50c6648346c2418180a2104402480030d5e499404c8faf28d9026635786df0ad6057c259916b21461ca479c86390c1a09140c0927505fd0146262809900a21abc02486e70612010480e80612aa2421a184c0490132131400185d31f5e176c02086af0dce40742668309026215bc843805f1e1e466c8dc823c8bb71abc02486e701b2421c04c84c52039174e357946c898b000c024815f00a21b6c262422f9a3e0e6c62940998ba6026435780490dce08bc06782d5865204c2117c5d30132014436d86af0092000c37381311e1e0ca419082d5045e1c0c2668308845f16dc11788ac8ba7014436d8003009213169328eaf2a1609da123c12b0556005a04cc6af00a20124001815f1d5e4bf436d9265013207b48d84099809201440af853502ba1b6c20a9265016a0262110c7b5160202d465b8221048d0f0e4a88d1e86b30104192812c842728a4109426d857e0d62028c26d00a20bbc0244309826215341948f4c85df0de4098426d830a0146028804902be09b400180410d5e1ca430386e705de421c3258135099a36ba177c0410d5e1ca430386e7211a421c844935b026909b602880490006057c357862680a3012413680410d5e000c0af87290c0e1b9c028908726e61534800813480a31abc0af87290bfa1bfc3e98535087e0142136c04902ba1abc001815f0e52181c2fe856b24ca1b9c17784cd0d261b7c2a68701064a0afc1ab820f16022e2c5d68b47006e09b2177c6af000601240af87290bfa1bfc16dc56b04dd0ace79c8a1e84c310542f481e925a1087e9dd889f0696234a0fecb4d1822375c64e41b18c7208ac30c419585b6345a0a7c39319c1043603a80df89b61172024c04901be15bc32c86e70cd61c8c086814f023a01d426d84d9170206540f990e308b9053e08682790092037c2b7841f0cb21b9c0d884111a4a14dc08c814f08a214ec22980d90ea207f426380d2829f04340d884110a6e046402480df0ade121c33587230dce09840dc81b10822012406f856f090e0434373866b0e4614dc08c8261029e0abc692811f000619a4159821f12250ace29b8119124215bc20f865900061b9c31c8dad0c32335c7b8888f1be6174a130c68f0d1a3c9a0a7c10d0092037c2b786e7037204340d884110a6e047c08c804901be15bc2438921083e19640018f3104c20bbc5a7814f279a0acc45e42ef910a225c1a48d1e84c325dc1af41b1821a248433580df000606c413082a98dce438c4a2826306110986086892104f2012406f856f083e196424e8f93000610d20dcd03b21c22fea0d8c0df021a248413c866b0e4601242b7841f00061b9c06782eb0d1e0a5c0cc81b119ae0f14a0041b18952223a086c66b0e46012406f856f083e196400186e70a6606c426d84d126d606e423f848709620ec4086845304c2038415481f122fe467457d42a989b614cc0fed0b324ce3e2c0fe8a5684c34dac29a853300060394005826083e3563cab1410d89b2136c29a81f1031218147a480c7021a023c1508a568373134426c84db0a6a1b9c0f99060836314d4299804901be15bc00181b1096206e40198aad03d23c1a0dcc0df009215bc0d8848708fe19ac39184b10a6620b40018f311fea0d6c42885350a661b9c36f85b7196e0f0c0dc8ceb234a0bba0dccf311fea0d6c17d82a9054e0ccc96d8f61029d06c60d88ffb037214cc33587230092037c2b7841f0cb2)))) (q (q (ReplayFast.packedGroup 6 0x115c2328dcd0786119402480031b9a1a0432c845708220204177827900a23e1c37390e3070d119622b82ef2311115e001804901020bbc19580511f0e1b9c86180d921c602620cbc197078711343624197832e48021dfc45114610a5e11882968747376c7d285e0870f3b6c03142b39f0e0aca195c051111d0ca6118892e8613114425942ef8092000c7a086071baa02043578ee300a21b9c21a804127150b967c382cf0e5908c623793db222902861188000812b0d741ad823905ad0206024800301020144050408181020254028800300923e1c1308f391f0e223c5f28c67028e21c216ac5cf0b82241a167ca3f04c60a3c996900918c50b2620893008553172479e8dca819b27cc4954095812a02040664095810228c404a42759ada361421b8b4c8333000c02490a8812b01440248003012a066442886bb1b9a383a0ccc051012a020400180491f0e09e48618199095209d20ccc8511eb50256028800300920254050c6bb0e4e181c0cc4095812a000c0248f870102028420a85e90bc2135c7429150852f24d44998f571261028600180491f0e28fc028851d0132032a04ac00300923e1c51f8d4700a2020486180d903322e2c04a409f813e028468642919586042c6224275984e0e345e78b2c84e720a447e4249856a516a120c7e306b502568cc8c5f168e30246b88d7f012a2eb2117cd6d08662d32112c0a315fd088608481031785084e1fd83f51ac1081e5b681819846051c64d41379e1240da097c1810d22182c30685fd026e135c22f83b11d7e04ba09bc60b0c1a17f4231840b077a04be04793028103000c0248f41025e1b9c35781371f9602040c2c3291df5020600180491e8204bc37386af026e1a443038fcb05ca000c7fa8080830300a4103408183020124097853300063d0430585fd1baa1abc7c3851d0dbe061426b845f094a45ac04041858c1617f423181851411060637386af0092000c7a0812f026e14cc6ea8f8703020afc16286df1b561794a998207a14616820c0c04900063f2c37386af1e8204bc09b831d1e620d6a09bc607211a0602097c049000604dc02886af1e82181c3738fcb025e133416a8692826f0144373804900063d0430386af026e13343498fcb0a9a17f4380831d1baa12cc67e8b8b192907168d18032826f0124001812f9e8217f437f8dd5021b12cc13740518092000c85e404980061b9c0248051023a030c26c8137021a039426d84d1025e136c08e80c301ca010426c827900ea44ac9709177273e180c1128f9128ed04be02086af0a66071485a94d7025d07160f9939f1f361ca40af8a4c821b04dc02884d9021a1b9c001804900a21abc09b84d909b613440c480e30d261ca41949196834f22942dc8954826f012409b81a704f241b20d3c1371462012402880c3023a069c5c0901b0ad6196406186e7122a081c09741a78092000c0d386070d021ca40af856e834f1aec02884d10dce1a4c11d805109a2136c09b8049023a000c3738279124214dc95b856f1ee6057c97e87290bfa18342ca81a704920a440d4c94717ca345a0d3c2c9172904de02480510186047437386af026e0104072917526e6115c83e8999026904de357804900a2030c00186e709a2069cac68693026e1964394832920d104de0248051034e011c0ae8003018604dc7a541a7834e1b9c001804900a21abc11081a90c76084c39280c3038a15fc43a422189b21bfc38185ff047507160288049042607140d485330bca07a439286db034e1364061811d0dce18ec11083a310e908860248213034e24320d4c05109a21abc37393510351084e0e286db034e14cc02884d109b61abc02484d9023a499400186e71d5e1ca42fe86070cb2196c37f8693047612cc6a382411d0208bc10984b302720882120c5df0b3a0b247be41c580062ab40d4c051229a01220d3c051023a012400181a70db606a439281c5048217fc30895512a7a54ec23282448483000c0248051034e06a40e2815f0db614cc26884db0d5e136408e92650dce1a4c194822f04761c0c1208987217607b4019828b1fba0d846b383870b524f32117c2c903d241fa0e2c7250092014406186e70afa18cc43a41a9834e1b6c29986af0dce3abc39485fd0c1a472c5588e812345069e26884db0d5e1b9c8b086df24d2069c3948c5b23ba3c720d3ca7b0c0e22a434982cf20fd014602480030dce01440d381a902ba4c9c49090e3055209d20d4c049034e01040288003035207142b7827920da04c403091a90cb2395a112c63910e907160af8eaf218506a602481a7008201449328003035247bc13c92b3099a41b497091610856111c22c822f038a0894139422f8cb215ac11e822e84e701240d3805104f24b848b09265000616ac6a38be518ce35dc60889111ad9091e98182d8838b2afc04c81c5111e057c7578be50c910716373908903621c8434941b998e20e3404c9299099506a60dc81a7009203641238fbb0352104485a8659045e4e4a0d4c1c50e4a06e41238fbb00a23ce40018f3101b2248413c80490ade3ebc24e8b81023e08bc14b81a9078508be31c8de90261071602882471e72000c0dc804924ca147432583b3145230e20dcc0510092000c0af918d048e192c79c80510006103429b811f1d5e2f9469b83931ab9069e02880490006091c117815d034e09843298ff70261) (ReplayFast.packedGroup 6 0x1bfc11f9372809f001402090890a5a013c2b380950186378409a84690dd2126c2ed9076812b013c2b380050a5614a42f3809520da3fac196849b07c200aa04ac5670bce14ac26190f1083e28842f08095093614140dc4095898643c420f8a210bc2159c058853b04c21b14240924d02ae0ac2027c005008214a429690b5009e030c26d8de1026a0c841a780670b9e09d2027c529000a42d42f3804f012908262b588bd181e0ad469a4095a1124dcc3da8239181634cc65e8d7b05ae0922027c529000a42d402784c30082422429685e7012a055c06485070a0a0ccc3958135041206ec11c805f031615ac21e4095a11205c41908094809f001402090890a5214b426185e724ca13fc27e81bb012a08e4115805f0252062c0dc40058bce013c3728f311eca1bfc2fe85ff0c060c7c002856709450c7e261850307b208ec2724005844a179c02786ff0bfe3d9479886e50a5614a429684b3016a0c7c26d823b0d721af427f85030a0e1784019832f074e17140e38b1b0ffe00142b58d62863f14a42f3804f1eca3cc426184e5078e12cc37f86370bfa18ec4ce83211c4a251a027c5e70cd2147c2968de109860c7c11284db0186159c233813902e20c8409a8035084e013c3da8af115de31845d78d331a2635a411d810300e2075c28187630e9a0fbc6b9404f89b6013c07185030945147e2f3866901f6119c09c8bbd04a6147a334c5290bce19a435c856928723e1c1908157249a26741f2431f8a0e16a4027831f08ad19a633485e70cf715ac335cf1b1a2919a629684c30bce13fc3348de1230e115a334d2650272094c136464b9692302c5d78c6114ba3b82324c9470c772e2c686414f9326053c67c462798762b145f345e78bca05740ad8155008e179c30ac52b0e71181605695308bcf1ae4a139417218e3b4c04644f98936176c27c45e58a56177ea0987388bbb1ae435987388bb7183c303849e8ba7159c24d45cf89fe141c0b845b98a561ce439d86e70d721c7437c91e88b571ba47e845a98dd20c94a0686928b4303ec0b8456b9202155e2ab88e88a6f35fc60492ad18bd147e1128b2926162e3a267d0671769133601e90430ec20a141ce8ecd00aa2cd2262d15f073a419c59a448b9a1a31ec5f380bb014a3d4a237c41f273e1262234c04127260d3c09a4465950e2a2411d867f24ce06c2129c225050a094a22dcb2d18e20e3428f915e856b0ad465f445785a208ec7cd86010c2a55720d8c6810cfe01860d88060887b35fc8528d14880f1a2c347823a84c3036429d826109ca1a240d8418b996e062c19943ed929e254a027c0c309b6062409a823b009e180423143e78daa3fba1e1c09d14790efe6478cdd072a348a1d1cadb14fe1984579430f8afa1b9408f92e90c5e488c187829d0596167484686bf1b3501968f38064870f38ac719879486571be43729297249e111412f822b1d5a379c89043099fde17a42ce86011da10bbe05280a31a110bb6458935311650b9631c845d219641ec12242cf91ca190447188e511c2187496e42c98592220a0e2c0b503890b2644a88852836221a160c16f05da05aa159cd2712010aa65f18c0d0cc2301214bc10f020630fa149c8971132225430e944084eb07cc11d86010c26116a135c0c3229a0a7c09a426181b2114c226806109ca1a2493341a18ebe36ba0c3c187066506660d090d4830343cc33340cb830204ec0a08c64814f17845f28b7d04ea2222001c199000501964c4898480a335ec6308d831ae635a4235913a80930b04053400380060124742806500a24dac26d80cb000601247c3851d046e16541f38acd026108de20a93810bc1032e0328003019608dc357811d0a6610fa11bc06509b2000c024806500a2032c9b58f871a8e3d0c9968f410552136c071916b06522e2c8a140cb80ca012400180cb00a24dac7c38d471e821b9c35786071dc614cc06390b5065240740ce40cb80ca136402480031e8217f437f806509b6038c259832d0db601240018f410c0e1abc032811d0dce332414940819d9a0f42032c00310a20194065903a80cb019408c80cb250e032c03281190102000c0248f87065604e49c790ad20ca0b8c17880b718e2430c29b838d19820fb4a5440cb80ca046400180490dce1abc7e58f4121de181c87240658102000c024826b00ca032c22c844705660bbc81d40cb84d6014400180491f0e032c6ea872d14620b3a065c08104d602bc83680510006012415482070195065e20a8e1a81970204028826b00ca032c184800300920aa47c38d470a8a14745fd8297046e08cc38040cb8092000c7a085fd0102019413583190e021532032c08104d602bc028800300923e1c03280cb032e3732065c0cb05de000c0248f8700ca0984028826b055210f479c8be480cb032c177808104d60144001804905ca02bc00180491f0e0aa416490c300ca081a065c08104d602bc028800300923e1c0658dcd032e09ac02480030196014417782e594620b92159cf3d04b64bb2065c0cb00a20bbc00180491f0e098428e82b280cb01040328cc521aa101a065c0510092000c7c3851d019509e60a5814716e109ae028808105de0cac13c83bf000601247c386e7070e416c99a80a924063734396826b0d02436c83690190952135c1d14387800601247c3819d01320104130802b00c509e604080490006)) (q (ReplayFast.packedGroup 6 0xf72135c55b1201097e5c58c91027e354a113d0e51bfd0316062852b04be130c39c86e70d7208ec113856501f1097e208802b04be12f2113d0a3096643c41f340c58986177c002852b0e721cec37386b9047628cc07486f909ca179495585650cb22efc4ef8ff1249a2df423c8be50c32389c062826b044e3df22f2c53b0e721ae437384c32a6218142598fbf077a179412885010e5e36d4306808e8bcb1ae4373871f13be2dca2efc005111d177604b89b48b53029448b451f8c8228ba101c2032a31133e0ef8e40899b0274954442f8c3e10ba264c103139513161ba8e8e847b08f42ed44258db64aea1edc42507b5122e21284c888fb104448244658ace53ca13fc09d04fd116e31187de888318fc31444138d7a4e521acc991094e260a15fca3b02822be2130cd830282325a024cc611eea01220fec693210e0d62074c5ab0261037e27c92fb093d0376019930315450186933806080a30d9446a4005800a01441668413059a3774005852b0a1e49a42ee8739239a15a48b480e880a3001402881fd01be14ac29484c3023e04e420980dd0126309c2728de3007e493c94b8a6526c20ef41c680170146029407b8bee83fb037c30284c3015a49248788a691fe22834244847d0a5614a408f813909ca09845f2902102aa07f206fc0d90a56130c39c84e50ad228cc15f82dd19a23092028c05118e214ac2ef80dd8a5614a426180050272104c15782bf01ba3d443dc91451eca43c43da8af081bb03741c64051800a130c06f80e300a1104ea95824081bf0364295852909863d443dc90f10966159c0df841280a314ac2ef80510272037c3da804881bf0014261852b01b2177c09c842b21e2101c295852901be04ba203c4671fe22f940d8c4cf169904be26184bb239a3efc4e6856b15f1037e2958529023e04e42b384ff09fa140425d9021239a2f944e686090b5901462618f311eca1bfc25984e50bfa180c2b383d9094501265a48d13163e2eba002c12f09b60144295852901be00140d884070d7a140c2838209007e02a492792971b9e08fc427842b046e2f940244407825e136c06f827506561ed45788aef04750cae3728d9f0475082627f850702d506c629484c301623fac22090b508a6159c104803f0912120c0d884650a3605844c942098ace05ac2838505080e0e4425186071fad04be06f816f000a037c097852b0a5214b409c820909160c7e09c899304d205847da82b5873a3112104c00501be04bc29585290a3a082409c848b08b6130c3da90f10bc217aca8286bd03c606ec6ec82b4841304bc29585290986037c02880051e623d9437f84e5047e4cf40148fef08b507866bb92471ad904be02884c301c714ec27240dfaa4e014437284c30a5214ac39c86b90ad2505c06f84db047620e405e8ce5128e078206fc52b0e7215a435c852909861b9427280d90bca3b8c927832b0cb237aa028c0e30412037c26d84c5025e359c3da8af115de08ec27f85030a0e0142097c0e30412037c26284db0a5614a437286ff1eca367c2fe8603063e08ec35e84ff0a06339424c812e898b14ac39d86e50a56136c29485dd047615fc67291c1231e11a656e87ff1385037e10480df01c5082607180050412492425980ad0ace05ac28380c10a0a3c9411d83918c12184c25142ed810636d2104c0e309b60824295873b0856139c17686050906119c0438391128e34049238d0485db14ac00280e30412136c39d818909860bb4283845788ae143a176c2ed02d613fc11d42ed953e0e7454442c18c02184c23142098dca14ac26d8f31031208ec35c8738825f2f942b58b8b1af9038e0718005041214ac29484c3025e0bb437f85fd063e0b042b382d0863f15a473e42ed8f6a05ba168cf650dfe139493e85fd07b21262160c0050a5214ac10480e3025e15ac5c582c1049e059c78d8d0885830014294852b0412038c097810d0dfe18dc372804f05820dec32442c181b206e64e68240825f130c215845d1e6243c41de803921a619840fe82e50bc21af40dd40e3800a082406c852d03721b9c35c856928723e1ca7b8e7d06fe12cc0718241211a382c09741b9800a082429484c302720b4425984bd08ce159c04980ad02d6141c16087b503710b0606c86e505821a4a168c52b098604e428e842b21e200e41588467098a021c15ac99305060d8417688ae856300e4302856b04a6140478d403996522f9c01c8c7a841314aca6882088493159c24d850502d50826124800517160824127852b070a1ce2135c199018a0d5a124c005041211741de84c321e214ac06c85e521561ce439d86b90ad2505c397837f14661be42308423011a4c0c014835720fe2fca104c5290412159c12484bd015a4f62124c52b0492120c39c85670d72509c0b0924c8493159c0b5850521f61ce2104c52b0c0a177a0dccc97175e1334689416f9a660e74689404f82d214040b740058272179c002815d02b60554a1c804f249e42240dc811d018637847c8896a83734a5c927822b047e08e416b81150a5a14a42958dab0412379c2f081a997ca4082027c0050bce011c0aa815d009e047406184db1bc209ac09a82d1098614a4295832706a20d3c4d485a90a0602540568605091211f487680871b56062c0d4409588ba359c3da8050809f00140aa85e702b604e44c9826c800b179c002804f1e62) (q (ReplayFast.packedGroup 6 0x9d626584e725522cb201cc2610071097e611822104bd093e5888b29162a02fc264877d0eca0a1c1418b07169a2b0c50883f51606093c5a04039817e13243bc8ecd100e10ac92484b3015a119c01c426f850e0a0c1428c9d17962b0c20283f516fe093c6464261817e13243bc8ecd050a47f212fc8070eaa3b543ac8c671876076484e828318ae282c5b8824f89061812113c0bf09910076775849a800b001400e852b03c3463ca3941dd882a14b41d141b995f22bc44e38a1d07d62b820b7cb8b0a6d0496135888e8087140429490b51fd63fc479c80e500860afc871807e821b2f9457e40439256361c64e85391b0900ce13c94da8027121c30240058a560074002801309f6141c28081191f3e00cc021810d02de049494b849b04dd04963728f650dfe4394092416f806600740098501000a04340219297016220fc4f9888e824b37fc66685e0821b049429580130a52141c002810d026229144e68321064a54bc2128f6f05ed04360028125008614ac0098501003a043404c8f6502a71ed4130888e821b004c09280430a5600cc00e8005021a14047cf85070dca3d9416d89df0ad6097c4474125808600cc00e80050a5202c446d81311c8a359ca9783c6808714ac0098501006600740028043024a054c0ee809882a7416c7cf823111d1049600e800501620396064901c8163031444740438a0e1174776908d054a06e2019c52b00263e7c08c85010a0e13ec0028033096649240568391008600ac1138e58808714ac0098f9f0a0200cc2599249015a007402180051fe21ed46c28baf1b06052c899404993be27ca019c52b003a004c7cf811908220124058853b216a00cc071812f03d236aa071c4670856139c79c8ff117ca0782024c42b003a004c280852b1f3e010c28384fb000a115c05390f1025e0122053c50709f603a2024c5b517ca3fc47c380e480873cc4259824f249100e68258b8e8027007400280390026010c02484db014e29148a6823b09fe140c09883211f224dcc04a40a78026001400e852b0072010c024832d09b6134419c888f019606742a7842d252e359c1674049802600e4002852b003a1b9429484db04761bfc35c84ff0a061af42fe86030932339421e84cb028e4942021c0130072001400e84db08ba09d433f84ff0a06438c118846f02a6067444540138086004c002801d111e01243da81310642532a024c7b50249004e02180390a5600747b2852909861bfc27285fd0c6e0f1c1ec800f002600540338c2700920cbc1c684cb23320e9c3ff80b9295234340ec8d8080933fbc2f081e30825010e26190f10a5a14a4295801d000a00e40248099071a132c7f88fb517ca010c0a281310642357204ccfef01c61782024c4c321e214b4294852b003a001401c842b00922914098832101321ee48ab85e081330e3426590851f6a1dc404c814504ee0a143ad90e324322cf2024c01d000a3cc402185e10d7a06ec172905b0869010e254804280730014295801d014e00e4024924900521ed4822816e809300e429584d1000a00740248a4526aa3914098914d1f5e030c11d8017069e44144d484ff008e04bc4f980cd1226345a024c0390a56104408e84db000a007402484b10562114c18583a3846e32dc72c430b88ce139c2ca8ff117ca2bf46338c9d21c60b068258bb48563136c160823b09fe09ce065888e809300e4295841109b6007485a90a30582411411d86b909fe19ea01cc52b0986007400280a7009243c409782730a5a104401c8131056228a402142b1864e104430280ad09123d6c72b8f452722378c4eb40439122010c810404988223fac92480ad0f6a0122139c52b098643c40978005003a3ebc01c412f8bc23fbc85180e383c6396201cc4c301c6130c878842b082200e42da8be51fe212ec30280e51f7e094a072c4110ae604bc15840a78dca029c0728f31047612cc92484ff0a06093e37f80ad254d03967b284110a5a3cc42599249005202b42f58a291fe244cc81040a79eca1b9420880e51e6208ec26d8feb09fe1af47d780a681cb3d9420884c30a5a3cc4259924909ca00a405683c70bd639147f88be51e564082062cb2d09520504280843c803b001406286810c0e14ac39c873b017a036407292ab0e5e140400e914d06a204c200ec0d90afe15f42f0860f0c221a3c2ff833706ae03841278251003a18142058b8b17ca2d62072c0c501b214a4295873b017a1ce4002857f0afa1784303860f0e3e3ebc127827300f6126428283dc80f71c7c06c852d0a5203940708e3d061649247f5807b1e490c2e00383b3031200740f8852521f5039634083570a1e03941be924d03e2002c4bd42738d021a342bf857d0bc218442c083e50a36276c13982d5074509ce30290b5011e12ca127c57f0afa178449589131501080e35c86e713bd031630a86b90dce031429584c3047609cc10192ab180643c45c5873b061e093a101c2730c2a1b9c35c823b098614a42ef80050a561c7c38e85b90e76277c37c924d061652247a885e100562dcc91c82031e5d0c2e27283a505aa364c1858b6d15d10c2e7aa89570c320f9c02590f108510b562ac88e884e7185400280c50bbe11e44a684c30d721b9c295823b146603a416a8501054a0a749de827285ab304c03c80a303b2198416a895915860c2c60d44798d721b9c38f85b913be) (ReplayFast.packedGroup 6 0x280456a80a3042e084c08480248057001400084d70bfe15fc29582368003001429590cf000214ac02280050056135c02580410d7a00e2020c005008a14ac000802b09ae012c2618415156e139c05881390081012e8369373005208fc11c859d1fdd01062d584d7008210ac844813522062d9c05b80c9143a2b8456480a301e2040c1fb87790efa1d4c74583bb038e16147f7402b800a0004022852b09b2135c015841519ca427c2f08ddb109e275a015c005008a14ac29684c30002105435e85ab0056153437286fd210e509409a860d0caa011c25981c5159500ae00284d709b2152c025835b06ba3e9c097401f8c02184c22f400180e60014022852b0056000426b84c3082a2adc00f805f0dca1bf4672859d0d7a097c349405f8a9a001200fc7b90132081a000c00509ae14b42618045082a00ac55b80010a561364273854b08b200e435e80710376083c11c805f00ba36ac65b83a3011617ac3dc80a118e206740e38bbd003e098439f8777049e3b841344077a4a22be2038c5011f3e3f3482d8049065100ae2958045082a0014261852d09ae094c00280450a560004015841509b2012c26b84c309ce01fc0388ce50bc2213c04080cb09fe06ea038c07f000a0114295802b082a1364025852d098601c404c8e590caa52242eb8cb7016a123c03b4081977a309c0ec9163010101c6273807080ff0014022852b0056105426c804b09ae130c283807f19ca178442781ba80ff140426180f9040d012e26b852d098610542a583ab00721af40dd82eb0c720714309804b084225a406740719716076201cc5e10c6208da015c4c30a56011420a8005025e01c401c84bd096600a40158655291211ec03bc54d09ae1b9437e8df900ee167201cc12f0a5a139c6d5803905964a22038c52b008a130c0028001082a140403884bd096603e401540718a0e01fc09784d70a5a1364215863104ea01c425881dc80ef0b141984001808a1054002852b09b216dc19c813903fa2adc26184d701f6034c94b854d02d231c410482490dca1bf467283610d260a6412f831d0b3a17ac01481c703c601a49d28dd9268a18f416e8001177a01da069c4d70a5a130c20a854b08b2111c11b86bd0376017c02e83a3045613f41d8818b01ba034c156835a84571af40b6816b249a4a341ef80dd06b503ae1108ed50eee2b3c0758ee1017e2f2a0c5c4d7082a152c22381bb076208e402f822b00ba062c06e833305560d6a0fec00509ae14b426180fb0a56011420a81fd04a707bc94482cb061107f6296841509b2139c0fe831f04a509d626b812f089e454475f426f815a4922130cbc3188a31546158c2d07ee3b1a12fc1e90472004201cc25f18762ca401c8c7a84bf0ad41ce8b3500723202127cee101d602fc5e2408182ee4b143c38287010108963c287870eee3b3411292cf05622dc2112cb071dc22c420fec1fd1875081e5c590d31a1907f659484cd18f507665a38c5f1a1a098464a40718a0a140403840c596da2ba40a38b6081630104522938a80e301249288d6b1aea0fbc038407f8a020892038cc0f1a2a2d2c16d8c9a808b001429580b100e601fc02284b308ce492405680930272135c20884d9156e139c0628f9f00e1031600280b100e601fc022854d0dfa1b94259856708ce492405680930272135c20884d9156e139c13c817106420314038404580fe04e400284d70a5a130c039852b0162104426c8ab709ce10ac79c81fd0976428c04982070d7a03ec0ec8b1118ce30ec62a8a1d0fb2011461541d988222adc0ec42078162001429580730a5a01fc79c813901f6104426c81a883fb10ac09c8411156e3fc4203842b0272104426c8ab7059e05540d441d984be09ba03fc4c3000a01cc29580b108222adc0fe92490966024c05684671fe2081c0ec807f01d23ebc27f89f283b3001426b852d09b224ac27381d90a0a4082103c4d71eba15320fec00509ae130c039852b0162104426c8ab708563ce40fe8275040e03a435c84ff0a0e1af4019892b24a2361a103c0050a5602c403984d703fa081c024888e844b080c39540498a02141c15f8048840f02c420880050a562adc26c8073098610ac79c84d703fa09d411284e7049e081c27e85731ee20b3e5f285b484eb119c7f88be5036216d481a850701d107f6302848301c503162818481284902c605880fb016204e400284d90a5a14a42958073071a3ed426540b1898609d42838073018a02c452281fc818b01cc00284d9071a09d428384c3184e03a459680c5179d09d616784ff09ee01cc0748274859f01cc2958005087a132c294852d09b23f041c640738a56433c00240258e9200943a987d7059d01c60ec8073165234146808071171d07665a68d771ada01c45da40738426076403982e502122c1c5ff8b5f00e31dbc01b90df00e10b963a68dc70e7e1d8c3f080710ede2e92039cc0116822e9c084807285b70424143827e859f0e8485083d484df040c5f38b291a2e3404770809d07f61df4313901515860abc65481cf1c12331a12fc0a308562adc1378b4d18223b843bc8ecd04bd09be0ec80a302062adc215844904de2c1c5ff83fb050a3c02137c1d901463b84561877907f63b3459f825f850a0162127c24f04be00e41378c7a85631e143c387771d9a49ec0754279a49212cc056856702d509d613a80a30ba1))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac26186fd00223d742a586fb000a09f400f88fd06b2260432086a30b8e441c34b83930c36448a00fc56b1afd00460f681970a461af42ce8693045a004200ec001003e14a429584c30a5a1cec01c8033003a13fc24b848f004a47e41af8f9b06b90076000852d0a5200cc68881e501563af4295873b0986007400280412976011c98c8e670129010600f80010a5a14a4019805b015600e4295873b003a0014020848d092a009412e807e808314ac39d80412402054a020c52b0e76135c071854c806700e400f852b0e763ccc00e83390066153c2808a29052500e600f852b0e763ccc2618001003a00e41319027071100e600f852b0e763ccc00e83390066153c2808faf033a0a4a019c01f0a561cec799801d000a0ce424d850500660494149402581564cb4147804103a9007600f80050002159c012801d233e02ac0438083052a0a3c70381df03da396401c8199008615343da8be51b09010e20f82ea804b000400f8139000a011401280ab010e05848f184cf20124cb4147925503da396429581990e7606a426c84db2772359c46d4039815600e2012c001008a007c2b3800509ce174c12485050a0628d401280a7139a15340dc40258e6e1c7437380de803f0004294852d003e012c00f80490a0214ac39d80251452223a012c01f1f5e007c02485010a561cec21a401f809213f427f80010a561cec29685290ad2007c055912f02ce2044688820b0512456411a80ca803f012409c84fd09fe1404000852b0e760014273801f0086013c040854d0f6a2bc411d80248103130ca6380a31f360d7411a82eb0c26509200fc0010a561cec0028045003e0832022c2332b360dec1ae401f885601240af813909fa13fc28080010a561cec00284e7298e007c776823b0089007e580842b098614ac29484e709b2135c11080eb003e0eac34980a1011e0b1415082a3030e36ac20985230b8a16d42e5873e809314b42948001011a0124025c5c9225e3d1c0404049811a14ac39d833900923ebc0254049811a14ac39d83390092012e00989f324a20a4a024c08d0a561cec024854d02a5012604680010a561cec2968529000a139c05880af0466456ca5a959b1612003c0f68f3f290e0f940248231009502c6a638e7d2886223c5d9813d19350236000852b0e7614b42618529000a02d40558d111d7a079404694bb10164cc4a538095a3f20d7c1ae89d71f36136426d850301290236000852d0a5202d468881e5038e02ac75e8b0900b644bc295873b000a02c418c808d287205b410585070a0a08d48fc85b30197010432f9328811b02ac1318161051e023486a800f078e1ed42a68b491af635a414b83c2816344bc05580b1041608cc17591f908460232058c0ab04c60a3cacd80b1011902d62d080050a561cec00093d92976029c58084e702ae02d40b781b909b608ec6b38503046225fa05ac00127b200142a680a7a976130c05180a70b9e05c42d580f706ba04d4058c42305d5029ea5d890d05d6184c4e640a38a5a04541ad8de1146a0c942e780ce814304545c6835a8103372c03fd1f9041501de2e48faf00e101ce32d959b215501c638f820301890126283857313be012403b4045833a2c04110822502ed010ea5d804e807314bc3598531124500965d78d731af611b432540138d721caa002c001082245ac85d841f000a004c31a8025255600ae30a8f30804b1b9405984cf004a0a5414781eb04460d4c01581d509020e2492584850d82146c34887c302d5009612d82650c31004e0028001082245ac19c802525561cdc01c80430a9e004c514852b0525010e01c8001082245ac01292ab0e6e001485d841f01660ce402184830912011402f8197249a19fc97c844b01c5010e208916b25561cdc85d841f094a09f451480430a56065c79c80cd127617b471a88fe80bf1acc298847c808b1af472c91590621010e1f08655094500e6000841122d6009400290bb083e159c0b884830912021c02140258002104485d916b083e009439b87190aca00ac1478fd506b90096000841122d602cc2678e59000a119c85d84e70072009429581971e723ebc5f2804480973ce4019892b1f5e011663382c1193900e6000841122d602cc2678e59000a42ec20f85670072098c241848900870a3c926867f03a900e6000852b032e3ce42b38139085605aca5d8406804b098c77a848924aa4bda002c001082242ec8b5841f016613ec28385010232141475e8a2b03ca0014372802525561a4c07d82a5295a08ec0748125117a33f46344025804a0a3c1a9802b01f60e22002c001023228ac0f285070a0a456459b8411217610ac8b5803925561cdc022804b000a14ac0218dab014e0b3a025c001082245ac9558737023214140598b371d7a42ec22480e30a0e1b7a022c001082245ac01c92ab0e6e046451581e50a0e14148ac8b370a0242ec20f8467085602cc09c94a1051e08d411182330082492c0d88dab2419010675e8a9f07262ae201cc5050a02141c0008411217645ac20f8025051e00ac07d83890dd2277a015c6e71e661c740ea402584c636f2002c507047614ac79c810c80030014000852b219d0006002800100562afc20884d9156e001c0128afb138a085c1fd8a1b21a22802012c00100562afc0028411156e001c26b86070c1e139c280852509b243b42158a8715f6) (ReplayFast.packedGroup 6 0x5ac065842b22623ce447c84f30c3603ac4c5823b019903ae09c8467010e22b4a0c93e125e9033630282ef25320aa2065c8db04de4a5c20d80cb0a7a1ffc06640cf8e6e240447882b311fe534c33580cf1a2a21dc36d839b0e823ce4074cf1111f101f603e80e38dd6240447886ab0242147409c864105661c2c26085f31a7a21e443b8845100a392474384f10a860f242f78417083a106c474854929421e5c45687872832040c820407d9202048447f87370566345403e83950736356c3de83211195037e3da8d1281bb0a9489f40d386ce232a067c54d0f6a360a042c0851a360e7467440cd9a5a0e7468440cb964a0e7459840b5827a419a058d0390c6e0a3a057c1cd03ae331a053d135054a06aa051c00707663e62050c68f0d1a2aea04cc68f2a8a0b6204ac1ed0dc5023e9d68712811b1a04371408587360e6466e4083810604fc2fa4083991205245bd407b80f630a460f814d18310206368869280ff5494676838f19f101f66a7839b1a2901ee09f813b189d01e647888f914ea236a03bced7208501ce8ae8e77269901c60e182f4804b006c480802500e2515403990d9226901ce0129131024223c432084c11e1a154c43b8e490a86106c46d4071a262424402e405f8c8212e42a1405d9196240446d842f1145016e573815f25cd013e3208d3c80970a741838fdd0d6a3c7a024c62b0f75009601280490e6e3534027804b1b0615c46a6895107364e64a1b404f8e6e07fc0278e170ae1013e0ff804f1b05012e1f6834b1c05012602480250f6a1cdc02588a31b42449a025c1ff0096353c027ce17127d012e31c81ff1a96044421586e90ae215b44ec84671cae2e742428491012e35248558d431d8201742768db31896056419a4049804a1ed447f834b0692228c48088bd11e20acc9d987f50982534c09088f910f621dc4118e490a86105c20e8e2f11d2197432a88ad140623ea022d3b302be3e42012c02521ee0112012c73728c6232c6a58111009226544b6899f004a1aac14d855306ce1e946a78d3f0636059c4dc8b9c80930acc6a785711202353c1b38d3f0f7a05940b3922b18950116a3188ff119623f4159869512020d9c28f4043867e232a020c0fb07020bd201cc6a306ce0a6c3df8d948067047c7484025804a24f2015c00707f60fbc5694025902e267a00fceab25c500761b38d5a80270e0c6fe401180fa3f6a002c3632939000600080050afe001c1d980110a56065c009801d003e1bec0f98319000e0ecc0f9857d0afe2f942348aec803f02f4857401d8e760782009c73903c100460028007076615f42ff857f0002104405985cd22d6004479992ab002602f453586fb051e163c91e9415297601ec4958cfd146d004e000841122d60044a938f328023000420890bb000a00ac39b805f03c100160008005003a1b9400985290a56130c2968011003e3d9437f8033013217f430186370a0213fc27e85671fe21274147823b01d22f940d4826300f1007e00980110002007429684c30a5614a437280050df21ce435c83db0cb24aac519823b2a2216e43a893b9078e0c3c00f8203189a01c4447401fa82a0924744805b1c4d0046000801d098614ac29480130dca001437e86fb0a96136426b831900223d747f8801f09fe159c0748024803f007400286e50986135c009848b0072007c0428db4803f126c281801e8073004c000801d0dca14a429584c30dfa135c0088ff11eba152c18c86fb09b200141478353007204c401240398a5614b4000801d00261b9429484c30dfa135c00886fb1eba122c26c800505da04e47f8849b0a0a06a2019cf31098614a437f82d10bfa180c1958503093100962958be50b6a08bc1dc401f8cba13e424f8691084e36d2009c01d0dca0014000801309ee140427f801f0ad20094294852b0a5a08ec2728df901d200cc5c580390df21c6c447862501563c8497c403997163d941e3888f001e3a6c31240338dca0ef431a8f3100e61c7ca88846108463acc9818e9b06ae09448fc82c8804b004c00f856909fa13fc28084f7003a1b9400280010dfa03a4294852b0a96135c0088f5d27362e2c5f2888f18f2317200fc01309fa13fc2a7801d000a000428e80250a5214ac39c8f650dfe3cc429185fd003e16b41dc4025802613f427f850109ee153c00e86e5000a000428e86fd0df608ec294852b0a5a152c26b831900223d7400f802506aa08b47488cbb1a6246646048b4718be074c86840258a3a004c2a7852b003a152c00086e50a5213dc37e84d700223d7400f86fb09fa0014147911d0771007e47e83591fca2602009c03900660004012801d0dca007c35c823b0026130c51987510a5a14ac0028355045a3a4486a83d927362f948ea4039803e1ae4000828f00724fe2019c01d0986007c51980010a56065c863831d002600cc37286b90a5a14a402d8025000a16e45c5803906aa47e44ef94130c4a0b2201cc0010026007400f8033051e505403b888e8067529437f4025803a1b9400f86b90476004c2618a330ea2000400283bd0c6a01cca8884610846417a00fc01d0a56001439c8f311716007a009c01d0a5a130c29585290dca001400086fd0a961bec26c84d7063200447ae80251e7e004c5198e89051e0d5474881851f0e2e2c5f28d7d168a2fac6498c0705aa02748394025803a135c00086e50a52)) (q (ReplayFast.packedGroup 6 0x1e407588fb019a23f4a4585bf1066387c5c588490a96446ca5b88a280f323a42a8841d098223fc03c88fb014e23f4a458695106239243a080ce814f0f3c47f86430aa210741bf84c1281e029c07a8121117a150c709909880f30dfc75780790e75033e2a1870f0242033a03cc57f054a01e489a40e391d223c402d80450c86038c47d86ad070a03a406688fd291616fc4188e1f106a3924424885f2236536445188bd26be48ea066c7310d5e1ca436e85fd0b6e1bfc42e8545019903a647f861d01c623ec46588e911e2517407488fd2916209491f40e980b61abc47f861d11d223c447d83cf0d5a15ec321804501d2505c2a784c101f222f407ac6ad212e13d46fe40e991fe187445681f902c222f46fe80e70bf5038e02d838500b61adc32988e90c86232c47880451d5e431c2a7841d01d21cc447e80e3026a22b40fc828328360d8c45e923b11460a3ca108fc314e233c43e7941126e1038e2a2854b1ca6038c46d40e980b61adc32988cb11d223c402288ff0c3a03d445680e9148e1bca07ac36304ad03ae15286b70afe01e46d740e382a6206a066cee71ca501e6732837f0d6e01e203ec63102d501e603c8e63218e07040ac82fe80b701f4071890111e21aac022864101d60d449cc88ad05661c2c0b7887b11461eac41186210502199c1b5887300d612941a88641019a44c47d1805b1e762e2a075c0e300fa23c402288bd0566240432086ab0e1621ec4118e711146446c2db834710ee392426080cd01d623f439c810c81d73994a07837701d644d435a94cf0242398c36e83010a86454c6c88417083a1be44568a1711d103a62a2813480fb232c07188f1120204e407482b3098203d403e88a281eb1904066923a81d3232c45e829b1202190407186e511e21aac159870b098221e443b87691b4e23e42be878f2482228c45680cd025e03a479c934b21c216dc71f40e99196038c4808641117a23c426086ab05661c2c43c80e910ee0d9c6d39241115a1e3c4518a91024250d414d876911f215f43728045022a1ad447d816d025203d426380c725a905b646d88e917164122074c0e3120223c435588cb05361da447c804511fa1a64066885325d223ec19c81350f4a22b2071c0e902da23fc48088f1008a190415994d30efe21ec43b88db10461d040b788a3289e446c78880e282e33ce447c416fa7660d3c0908d3d0a8a0092074c8ff01d2228c31588cb12020d9c1a28e990c8e193445688fb14c223a2074c8cb02da23fc4788901056651741b385af10ce3c0c43b88db0e8236b4074416d91e20acc47f88bd0d3a240435586410c3a50cc89e416b878a4dda0b0cefd281221f20a9c61f068104ee7d384dd1fa504d66c5909514c2102475b83e2825f09043814129870207ec54b9482822b0e0408a8a611a7e28941ab4115870242546c581c30dae413c53080710d223de408a40a18d02028208ac50f09c503e634e867c808b000c02240e3a21a23e203cc6bb281e0682022c04511fa038c48088f10c82033403c80f906a60d4439c88a3117a04367b2867711f103e602288fd01c6240403c88f10c82033439c82411e6248ec02e407991e21904066913125d201e2071c04511fa147448088f111fe1a8c32086950c3a038c07c80cf02420acc7f28d990be6413447c88570d8d03e615992dc81c723fc30e804511fa1a5448086410d463dfc46540cfa8664ecca2740458006011203ec6ab0c821c2c43b8da710f220140fb8367284210bc3d0831709e61d5a022c8f101c601f42a7851d008a033c075c377281e029a067c9010c821aac385887b1046228c31082850cce446c1ff88771b4e232c0fb836728420c5c3cc824b01d5011648088f1008a190406686ab00fa153c38588771b4e14cc29a94b7212248ec4658339117a0d9c6d188ad019e15b2066c5450a96294446d404580fa14d4022810d11fe2404478854f29a603e443b87410ada1ed420f80cd11f2513c788410d808a23c403e854f0a8a03e645188ff1202534c43b87411d69011603e88ff11e224042a794d310ee1d0407c8045213222f207cc54f120223c447f94d310ee1d0430e86410d56232c96f88bd0efe236c6d688f90d363dfa07bc353204903ae355870b10f2201474340cf8702021c06740e391e201f40af80eb025204aca06856d0982240432086ab0242153c28e85350e1634f42f9887910ee151443288051c9213c42a183c9082e106c46d80cd01c60ccc47c88ff29f2454a075c8cb1202190447886ab00fa49940af8121152237f445e40e38dca3cc4898854b0c6a107c3668325064e18648468485273d033e32e91f91fb503361e290fe80fb000c03e88f10566033428e80cf12021aac13e86411e1a21ec43c87ab100a3a1c073816d02d636e41b0806b051e22b481b92eb119617e4a5b85451c95033e48088ff09821aac13e81390c821874a69887b10f2208c40286671d0e13c405283f101ce040c0b6816b258a071c8f140cd824223c426089010d560acc03e827d0a3a04e407188ff0c821874a6985f30efe21e443b8845100a392433386651d0e150c1ff8103083a1e3203ec0cf00fa3cc448088f10566236c320841b1a2a392c14285451146032e31b86fe80fb01f406786e50a6a147409c86d9196a1b3448088f10566190435584c11e1a21ec43c8877104620147248e8701ce) (q (ReplayFast.packedGroup 6 0x6a4945402b8afe160401a852b29d20284aa3805d000e183c18c80d70db21b544d1802b01c2043405e8731051e36a476f856d15b6270454c8af3076a26da086c03500ba028406b954706321b544d187b501c3001c2be8ad9149e2bb44df85870866237206bc05d0645028601a80a10daa1b6477290b6811b036402ec03509b200d4340805d011a14ac06b85cd0dbe1bec06dc0030e6d035e05080350a56000c2a2852b0df60acc06b80031201035e2be80d70afe3a7447d40d790ee1d04a2340a180ba461a04ac1090129023601a852b00061a0402e808d1b3a1b7a04ac10f13dd023601a86810c0e1b5406b80a1011a3d040d08728811b00d420a86d501ae028404694bb0a561a0429a8183047a15b404a40d78afa15fc0ef40a180ba00d436a800715be29545008a39153a074c7f09234812b001c56f8af713ca27141fb84331b2d023602e80350daa461a02ec0350db6082436c8007076615f4aba88f8806b1a1c02e808d006a006406b80db142a025405040db8d1e00b40eb4095803200d402e808d01ae076404a40d78d0e028402e808d01ae173400c8611142a078c34086e1039a17fc7db82450df60d743f4873681af1a0402e86e10df6006401a8095800e0ecc30785ff22ee06aa01ac687006a0282033c2d30a1e4a2a01ac06700ba02349c6805d006a1844347833500ce025404685450b6e15f405e8f1d031a23e477788fe812b023413e85b70d1e15f42bf8583206223e447d88cb05a6186c31f88bd0cca100c22d88a3017a23fa033c03500ba47da01ac0190a8a017404685b70d021b8430885ff0afe0ce47db86fb006a12942e681cd048a23fc45188fb0c5640ac31f9136806b1a0402e86e10df60064046860f006a4e3404a810c806b1a0402e86e10df600640468fb724be00240e0806706be035c07081fb006a38f206bc68100ba1b8400c86fb00ce02347db81c1001215142db925f000e15f447f88f91dde162445188ff0c5615fc47d81e90672184496281391cba082c0ee871f1201019e00c805d011a3edc0e0800903d218442ff8245041e1a0402e86e10df600640468fb7067215142db925f0afa23fc47c86230d363bbc74587490f161e4403382af13320644465817f02fa1bd41b2817680cf017492f857d11f223fc34d86230afe23ec28783390d1e4b1409c81f11cba0d6c90190051201017600c811b00ce1a1c050805d003247742be80d701b63c7409486d72aee26bc1cd82068253006408d805d1d96149c8ee86810dba173406b80db025217fc3808f1d0c221a3c0fe40db81ae046c34782cd02de1bec06d88bb016607ac39b8383052905be08d86810dba554490a4129800e2a9c51381d11366290c5378a5b07f208541e6405d8032075402e4067860e378202ec687014204a400383b30c1e17fc033845f00324774308868f031e0cd478e816f0e6201720b7c067003204a40c786110d1e0cd40b7418f82360c04347857d06720b3437d88bb11f223fc06d836104fa3c2a094c0670252184434783350bfe1c0400c816fa3ba3c7400383b30c1e17fc22f88db043e55aa094c0070766183c2ff806708be00648ee857d059a22f446d88f92ade063c45180bd0371019e34380a102de1b5c00c86110d1e04a419a819f017a019a0cfc00903d21b0c2be857f11f223eca318aa703a22aa42de8ec4825300640b786d70d0249b41668a7d0df6002c0dd8e07025201140cf416f80321a1c05086810dba16dc8ee86110d1e15f42bf854502de23fc47c88fb0d3618fc0e18335149218442ff82430389070e34086dd2aa205bc70e868d14fa145c478804503862a3a104c00707661a0434686870afa079c1658b94840f001c2be89b314862cec5544203a4360e6c55040db8c2217fc3e280da83fb0cd410f41fb83d21b0c00387491d8a3b3456b92b1137907b678e80070766183c2ff845f0afa55ac52188dd116e063c45041d182222a9a0e0c1c12abe074452041e9800e0fdc1fc8ad683bf07a4a9b41dd8d021a340ee89db26d600fc28885db2a01077634086070c1e1a342bf85810a2a4ae424c8a8f20b6031449b41d783d2075a0ecc68f0afa160c05e951522e6075e1698de083ab0c1c6ef41cd88a24152033c30700cd06ee08d868f059a22ec38f8d9c83731a0436e81ef059a06ec76190070371071610f8aaa82df17fc05e816f059a1c020e1c6810dba046c34782cd1d8622ec80383790386480c70e8e370ae5070e34095510db90706aaf8a6c8377218c1af41b9aaa20a520d8c0070766183c2ff81ab88be15320d4c16526d506860af8fae821b153431c810c80cf44c403340af815e332a0a2c145027e30520cec4c314650666014802d236d065e000800283171a8c88c86ca830f103c4d34185814a4b2a0b7cf3100cd00ce36c80328253130c094416d898613920b5c50f02650256119882f012a52d2056c0ad07ad058607d8132826b17542ca412f87b2145a094c50f09b2145208ac3fd0e9d043626e845e803f0dc400f949c81f3193c0fa883a81eb1ce4380405f8982017a033c06726ce01a2075c6bf098903a6310828103ea0872071c621050a1e4c9d885b729f5033e7af93e4819b134c16c40a78c7e16fc9f785a3035e0f2425b4079872e3884809405b8386425a008c6570021011602d916911e2016c02280e311d2154420e837f0c86) (ReplayFast.packedGroup 6 0x48e6dd812306ca0c5433140198ace075c03c854f0032074647c864106ce20ac43b8da71c9221ec2bc81d10dd6076433786710d3e074ca47853d0a8a228c91d88bc83b31bac372861b0af20d9c41588771b4e21ec41187f71dee190447e8a8b03960a640e9948f292223a437281cb0c36190435988ad114607545c5854b13c23db491d80c707663774572858a83ab186c23a9495079216dc88e857683a30d9c41588770e82074447f833f0e1d074634d88fe8033069c00c864111d210741b3882b10f61b9447e86b309862a2c08a81d509c20b1c97440198c8223fc0248019114636b446d41a7834e22f40e8864106ce20ac43d88771b4e2af42fc86e511fa1acc54581cb03aa42444f08f6d038a031c6ee83c5081e4fea0eac5450a96236c5c5843883a30d9c4158877068623fa0d3c641034e258c4a5841d06ce0cf40fb86210cf1069e1b3882b10ee369c3c788a28317188414287a71046069a03cc569120201e42b381d5027223a40e188bd083a139c2a78367072e21e4410887b0fee1934351830303a2062a0ebc569120101e62b489010ace23a426181d50a9e0e5c43c88210d4623fc19f80791f9e41342a28f8111f1075634a88ff0d32070c45e41d38bf2106c20e831312fe530c4c741b9830622f20c5c18b03721b220e8c097014a11da00dc6410c420cf40fb801b050a3e844fe839f0cce074c1ff810f04fd01ce039915d03ca514a0e6c6950d4651220e5c6b30229071626186b30a56278406b8517058e143a0e1c6e50305033614e80cc838318ac37741bb883a00ca0d3c9fd031a3ee2083c10716b604f45e44107829605045a840b9820e02e4841407b8d6a069c6fe407580f6053403a41b9880237da0d8c33f0e8506ae6c79166833b54ac4644007800e0672058c007016106a6003908080c3001c03041a7800e4a820cfc007284906460038fec831f001c2f84189800e37220c1c007139905fe0038a3282fb001c26a416f800e3e6a094c007210d046e003850a822b001c7eb4113800e4392086c0071bfd03fe00390e281db001c86b40e1800e429a06dc007222103660039038818f001c06340d7800e1a4a067d52b008902f6003912c816710644fc84a70fd61fc423b406f8e163a7403740a3a00e22b2050c55b1125026600386e70e322c5a04ac69528fe21ac410886d104618747ab86ed08824ec49f281cb095a0252041c0cf0d4a020a04ac11302290206003811b1ed60202046ce551159020e31f947c80eb01ec0a08c291831019e35188f680cb01940a6808280cb020c0a0814b16e901460288367110d017e003929c8073001c89a4035800e274a019c55300bd007e327801e80230a2c008402b867e5182010c33b0071006e19e87a08033151c7168e7f0cda106c33a886f0a79002608489ac800f00ac8c78019000e0ecc0108189003600cc0f9803522ee00ac03a80d709ce002451b92a90a7228642808af2806b006406c40219dca00cc0328021000e00d44e1843711b500d601a93388043006c00c80330042367c3da40658066001c06b8add0862236a01ac0bd0f6900ce06b80191dca2bb200dc01b0033006401980e1017a04a40158e93051d00ce06b802b231e2a0406d91d68033036c06b808d00561a3c00c80e1017a551407f957705a6463c5548a53151a03b44e140198032036c046868f01c202f4aa2806701b617fc0708701011a02f406b81eb006a00ca02ec8a3067a232a019d5450056463c9bc828f234e017452989c3156a278c12682190292101200cc0db01ae02340158033003202f4aa2809901fe55dc8f8918f113a2aa4529821913850066015873b0066023406d80b30032104475e95428067023406d80d70056001c1d9857d0afe00cc05e954501320284051810d23e2025446188bf118222dc2dd91c52ade074c032410daa8a00ac0f591cd051a368408640a1817a00d689893a08067023406d80d70afa160c0199031036100ce00383b323d600ac347857d0afe0b6401991f1118622fc46085bb001202544ff8a5301422a6a019c03500660062094c02b03c1023607080d7025217fc380802b234e0232094c02b0df6473a086cf6103d9038606b803500561cea06dc0d7006a00ac86740d7805646a2046d21b040629ca032c00715ba0f0c4e1405d814600ac00383b30afa15fcab58065155100d68e7802b805600d42ff805d0e0a035c29580da80bb00d426c80d901ae017401a808d2afe00ac8f8868f05ae1b540708731118d0386046805d2afe00ac2a291f10d1e0b5c13e857d0afe22fc46088c522f6553a06bc05d011a54f2050c1d31f51023601a86db0db202348ee802b023e01743408533087e3c74050408d860e0232050c0070afa2aac57d89c516d62952046c05d006a1b6436d811f011a035c34091f5005611f42ff87010afa15fc0f688bd068e40bca1e81a6811b00d4046805d0db61b6401580a0811b017401585ff000e0ecc307808d08be3b74abb408d80ba00d48fa802b0db207ac36d8e191b42023206bc1eb296902868fa85ff0d1e21a4046c5ff0e02001c1d9857d1556280452a957512be0adc4b7405d805647dc01a86d900561a04346868f15560e6c5b3402b806a001c1d986070c1e18442ff857f0b0214aca74805d0142023408e802b03e606248a5841104662c24ab8924f03d654c414784a304f6)))) (q (q (ReplayFast.packedGroup 6 0x566898015010500ee01f8d131a0a009c63d8083027200d4180842b187604140138c7b00762e3c0b3814e807730ec04b92a9187602fc0e384ed1a1e49e4680803b09b61dac5f38ed505220f2c821403f807e2ca42158d05006a071c087809d0112343422492791a01022604e8d0507e209fc63d93971a0a3b6423580ae807f10ac682803508a211546868d01021e02940e39278806b071c0168029006204e46708de303ce07bc6638ca91a2e05ec0448091007e34340498d05006a10ac05c84551a020c341d083b70fba1f543cf87e103660f4c126846722423b6205cc1951a1a029496281110212343c5f384db061a4e7c2cd85b1133500d668680a503de02440f381c7006a344c96281110212343c5f384db1a020c342cd8b32806b071c014906d18f600d408881090117022c6874035814a1cfc76a918b0069024e09c8ce1007e343404981c703de02240488d38812700a40188103022230ec687882d1f3d00fe67081ef011214ec0f38031005212f42298599007d024668b83ff07f6343429d8d0081133384594809d03de345c0e381390172343c04483fb1a02136c5f38091179e31ea048c4d7004d022609c81c719c22ca404e8089258a040c1718c3a81132ca404e81e7195200a4018802d1bc6331c0bd81ef1a2e071c09c8cf901222e3c0498c3b02c6055405c8d0f0182077c0848be709b2022468940c187fe0fec1fa8d0d1a02341424183a50a0a4a6a05cc11108024b12049c139038e00a4018802d1bc607bc0f38ca9198e05ec5948cf901222e3c04e8d170206024c687922d0efa02de077904709d631ec057c15d1a29024e08180e7165202740f78d17005200c40168de3198e079c0e3826d1952136c68083fb1d161d243be8791208e4cac63d92690fcd024604e8cc7006e49743b1879b21d1022e26c8be6811331ec041c5391a2901de04b80770bb901660048176808f1d8c40785208077136c8428be6806b4a5c5c7402f806a1e1a013c03b005e009c0068009151222f402284e7008e2f9c5628c3b09f6141c0d440479512210440a914509b6427c2cd803f861a23e2017c00d060200245448d0f005e30ec01d803f1a2a13ac02280b90a262f9c1e49269102a04cc8a2870311fa23ec47f8695010500fe01d802f1876343c0888027001a00240af815d171e025c0bb87870eda04045f3926900fd00ee004888e805f343c013800d00122a2401d84e7117a0a7408d8d0507e6223c687800902aa2e3c04b8df6804f0abc0068009004e33e40178c3b007e011c1739295198e2e3c13882551159011e212850505ce065499782df0a32224a01fc00d005e30ec6ef8009007639bc1738519111d00ee0228eb8805f00346ef802e804f00341578ddf17ce0b8c61d8fb1004d00d63b69084804f0024157800d05c630ec6ef8026805f2f9c00491ec804f481c5f3400d829e13a47d7800b829e3384087800902b6055c0af8b8f1876345404b85dd0f0a42f43bb8d15217203bc23384e71dbd0026006800918a630ec0a38d1504ce4c9c686800b0272011c0498277150a039459481a12036391467680b701862f9c01d802f1a2e4d3c3b88035085610cc6809263004d00ee004826718a630ec0a38d152036030c5f380b702724c9c686800b008e024c94040279952072401340358eb6200402c84af00ae0844321803b26e100be0e7802785c2331a006c0091876051c68a826709d2068413b400b87fa0fc41fb8d0f1a0a340424984fd1ef1002609c80091a2a052c0a0814d171e31ec67c80c905c6011c096832109d1002609c800b1a1e0024273850d1a0a00541f980ff001a1d3a00ac0a5013a025c6868b2923422e3a006c139001214240488a89001a02bc079810c801b04e45448034801304e40068d0d0012121c0f98f348013002c687800d1a1a005409c936b012203f408b8be7171e025c0a48cf905e202bc004401587f20fcc6808d05074a41ba004cce1027203fc745877100123b12006c139012203f408b800b001a003c00a8027171e04f40a48c7b007e33e2013c0a5022e009c07f92270112022c32e8493005e0bc40a7402f9b16093468783fd005a00bc5448cc7015e1d2c3cf81b71426065465491710bd2164c2c88ec91fbe4dda006c139012203f4013800d19f204fc0a48c7b171e011c9998f5b29ce005a006c00b1a1e0ff40528139012203f408b8ce126d6009c01680ff05e2331c057874b0e9a3a2c3cf87590ee200345c7813d18f600fe0d084e8801b2f9c07f80c1001a00fc0238b2918f647ec91a93e7041e32a415781a48183022400b824d02f102460648c7b027e33e41798a890225002e09c81eb03da046467c8ce124ca48cc2808c7b001602dc06082f1027a2f9c0578b8f012607c404881f390a215d20f8c4870926343468283f10215024e04980a50116121c686411983d633e408c8139151234540a08c7b1ffa13ec02f41ed83d60b8c67c41eb827e053463d92651a2903fe5448111021e040c0848d0f19c230ec5f3936b05d20b7c27d80d681cb04e454480e501fe2e3a072c13900d604f462980e518f507a621580292191079607986c10a5a14520f1c347287a23120f0c52b29c9077e04e92c483bb197432b8e0a83b306a414e8bf683af0cfc387886d10ca1eac6dd836e826f074c85e400586c604dc00241d38ad2011200dc42f0035) (ReplayFast.packedGroup 6 0x3ebc19288a3050a1e4c3cc85b70d6a0c040f081290dc64e3c17c4035a6aa04c4090888f11fa1ce401b803506a20d4c19288bd1146001c34c83030cee188414288f111f21a9c03e88db0836452440d881910462084a6a93b10d9223a447d85b70d761964a574037807a155404c84c311e100d689888db0e7223f409880352846228a01ac41b0262048401a85410a8645242a284bf11e24ba40bf88f9053e00fa01ac2850c3e04c4372881b10464ec447d86b7025241ac9a34025911e1b0c0128701006e00ec06280f50e3a03641818201073600d201dc6e5111e063c01288fd01ea3f8c45e8303006a0d1ca1a88a32846232a01acc491a35009647e86e50c5e18dc012818f008d009601286f704e5009601b86e5111e009447e8705212217f402a80d5031e00d4451803b050a080202ad2e9008f3f8c47c88a3007f19dc45e40258dca223c3818731007e03140c789e1004a010629a8190807f00dc38287030e6217f4447826b010a00ee13180b0806f00fc4478037007633f413580f7273a0efa01fc03b111e33f407b803f007a39d414783be807f223c032803b19fa23f4480826b06da0efc69180ab0606023c1a888bc8077223c01d803d19120e4c63f403d85aa155495588f08077223c480836d024a322201bc7311f9500d6062818f020d00c600382c71f6500be16e82df00e900a6643871f1905009e295800280473a94377401b8cb63a0c1be94bf0e75005632083670036446a007c38300b500361bc946e8017011444740098012223c00a8b8f001e3434056800b1a1e00d461d8015171e008c63d815d1a2a13ac0068b29013a04e468283f31bed008e00a8b8f001e34340068b29005e3b340058d0f006a30ec403842b0326341427684cc801f00340178ecd0016343c01a8c3b002a2e3c09c802318f60f44734800f09ce13b468a8dbf1a09008e0058d0f07fa0034594809d006a30ec00a8b8f0272057468a84eb1bed00360148015171e4a5c00687811006002c68780351876040c09c802318f639a4686853b1a020fe42904023801a1e04401877d0016343c01a8c3b0206009c01f80230a4100be3bc800d8016343c01a8c3b020600545c78139016d002e01a8c3b002a2e3c0068139005e343475f811d023e2f9c9038be70ef21db4005907118f500be01a8c3b00622f9c0528103005e0162018c0a5006a30ec00a8b8f006234540ae8c7b00524aa2018c03118f613640134031823a00d461d8103027200c459487570866136c6804031806a30ec00a8b8f001a02a4aa992c9081a341468084ef252212841134015808a139c00a8c7b0062009c26c8be70212025c09c803518763b3c770403581f60112018c01518f600c468a815f00fe005463d80311a2a057c0ac8c3b0272053c93482a68063343c08885dd0f12203c01a83fd006100d668781110bba1e2440787871d9a1e1476a801518f6009c2a2809702722a146869315165200dc02b805514c64a9431681f50ca21fbc1fc80318a4200a62738044802b04e40148c3b0206025c0bb8029187604e400a40298052059468a8035006214e468940319512134c02f4029805204840358cf902d209540188cc6806b00a401e813917ce042405d8035187600ec3b589d50f0634540938165296100ee8388be6802b1e143bb8014806b2f9c01a81510ef100d609c8014805304e450887630ef600a400a8c3a805300a4178802900630b9c0a7402980d622b41c08270802b040c823400f89d639a2006c00f18f600d4180800c801f00ec0078031089a34040148b8f012e00d40878015038e04e402292c509ce0fe49548d0f0a0a30ea018c029171e00d408780151a1a01142738097007a16a49548d150a1a30ea014c035021e00ec00780150602071c01481391512493c31c80ad1a1a01040189121092a01842744041814a111468083f7258900c60438015006a0c040188a8901c203b432b804107d100fe22884551a1a0614680403b9652003c21580350272043c3ab400f802a00d40148031027200ec5c7810f001e12d4233847f00ee3452007c097021e071c01480311a1a00fc023800f08ce4b1a023c1df1651003e686810f007a01a4031800f07c6139c0418c3b0a1a141468a8d0f008e4982041c097017e03c43be839905fa33b411c8ca8807f0fdc1fe8d011a1e0f6426b8f6501bd00ee00a8035038e04e494b810f03262ca404f8d0d0eae12ac96240158272071c01a8d05007e2ca400a8083013a043c9624015807e2ca404e803b006a043c63d80151a0a071c01480310272344c0448b8f0116343425a8467016a410c3b1909d03d2345a044c03b18f600d429c83931a2a059c67c403f802a00fc044408ba0823b5c92d40899a2600a403480cb0f6900fe01a810f002a34140e3803102722adc94b854d1a1a2e3c01f83f11db2026a01fc0151a0a00d40e38029006201a455b9297268a3434638819907e2042c5f3403b804e00ec00a8d05005241b401f408387e60fbc68784d71a0100fe59480831a2a057c01f4083813a30ec01a81c7027213bc01f815b171e11cc95287630ef62b044ad808a807f00d4180814e807700d41808082802b341401a8301007e00ec00a8c7b0107055c0a74015806a043c21581c7002a04e43ab817716521e143c58ed51002020c680853b1a1a496c9428b8f02c63452041c3ef2589)) (q (ReplayFast.packedGroup 6 0x1a8c424882129b20e1c1b6888f1c3e0d843728047116a0a7401888cf1096029c9f783c9119206bc2ae87ad11e1011e31082850d460e1c1b6888f0f2a21146c6947b007f54ac69340319da242546c5803114c20eb49ab403d8b6e16fc84a88f4800f001c2878fb2805b0a9480383750ee64d549bf802d1ca2488c17a8f6905ed00ee8038008806f0d4439c8dc080130a14004403586ce233a019d1671cb6241a010c641004100c607d93dc805f532445640258c820602010cea9108a1e4a006c06d0019007e14e8114801b39ec3fc86430832129c23b40078a26130ca468f6c800b39ac0504001801a001c465801f117a0a6ca1a800100160d9402288f1000a090467e85450aaa14fa006c0051fe6003200fc005268a003600388cb114607dc02e800100160d9402288f1000a3cc467e88db0aaa2baa003c001008a0014003800d120100261478008800f00148be8001000a0114383857108364004451862d11e2002c2aa836d1ab61aac57a80f9004900060028021111e001c480836d1e62236c0008545024a106c00f88fd0d463e5c05e8cfc803f008400381250986223c00286e50d663c6415e83010102487c0c4802f06723fcc00f402f92020db43208799102e09f414288cb1c86228a000c0051e620084447800712020db437287030dfe3d9431b88f9114600041428f6d220e0f640e288fc804b0dd44564007800a3ccc798800705321ae401088e9111e00145c584b30c860094046813119fa3252012c00506d201b47de87f30ff6369c3a28db110e6232c80088a28043001409b802511fa240401784c30dca03ec05e81830d82145446588bd0a3a0082017c079006900960028f3109861b94359852b1e320af4040921f02c2159c0c3401f914601741a3816f1179001600286e5004a01140188901005e00cc14c8037115a232c2b5801f053a50d2002c025008a00c4480802f006e22b446581f906e2001489888db0986106c23288fb0c3e20f201bc025008a00c44808005006e23ec32386a9007623a401e93fd024215ac20e94ef10f621dc3fb88231c924d0c898854517164ba40ea88f8807b00c4480803711f61aa4465803d06ce38ac43d87f7004a011400c803b11d2191c00291311356236c5c5856b0792106c23a403d80621ce201dc0252992011201bc025008a00c448080371d5a228c01d88db085e00d201dc005226100de0188739004a01140df856b120223a432686570d7a001430186170e0a151401b882302a6236c221813511f2186c7514037903621ec42a40318e62009447e8045006200d6a9588ca80630114a0a88ad0dca506c0dc40058df60094022802f11960014a0a8731115a23f4a0d8001006222f2002c901005e232c0028025008a1be437d83390dca00cc01a89e100320b1c0b54035808a00cc34282990986232c47e80790d4603ec0d481e520ae49346f0819f115a07740b6403389861b0406b402f819e0092002c025008a54ac0128045000a070c1ab40059196009437d8045247600143058019285a011400c873902d62782002c8cb0df648ec45e829b004a011419c8019005e22b4141864527b201ac002402f808a520ca0a856b12021ce436181a703a10096372888f006e009437d8197005e153c01e85550e3223c42618fb3031e1452017c03311fa00dc44780250df61be401788bd06061a640cb8339006a1b9401d82990d0a39bc06a818f018e0aec6ee87af0f62051409187cd11960e7c1a98285114500ee01988fd006e223c01286fb0df200bc45e8303067200d401d8cfd06a6401445188ad128e07d433b83690c8a0e7c47c818b0f9d00ee00388f111fa00ec1a99005051e22b44a38c7706d2469c637403b89821a9c45e869911960d5c1b2829b283617dc45691490cb6105c7ec402f86721b94447835506a2228c67e88cb03ee0a141b2942f0f8236ec35d81a903060a743d387c9097e23c49be89fd073e1554029818d06023ac47bb82d7082e236c0be8462804b00dc447803311fa00d4372803f19fa00ec2a7855511e2001c0c188fd111e22f40178024807f00dc01a900e807744c446d861f08361b944658365007615142a0881b103e3bdc3f688231d56402c7d088bd114600fc47c813b03463f1c7d382990b6e0ecc26e83c11c624f5c21d8247115a23a40298964807f171c2c6818d0d7603340d4403b91964ba484888f9114601747d081f7050a4dba01bc88f006623f401a86e5120209ac01b913111b6106c01d8cfd11963fa41b991490a82400c478854510ee060c8488da7117a443c451403b911e00cc01a826b006e44c446d890111fa36dca2a88770a8a392477984c1007302f44784037920223f419c86fb102e232c5738353117a228c89280a2806700d44478731120209ac1b68641105621ec43c8823100a00cc19c881711960d4c45182850f261e642db830103c2401c01c94cf0ae223c414784bf0a3a281c63b4033a262223c1358901006633f486c80388067223c1b688db083620ac43b8e490dca00cc2a1854111e212fc2a286b313c214ac26f92e9031e04ba01ac6e5111e04840988e45006a1cc4480826b06da20ac43b8e49006e00cc47886b3025244c446d841b0a86150425f85450a56137c0b792e91abe0f1a019c033009e106c2a288db0c6a1c1201bc88f06da20ac43d88230c8204c4372833906a6) (q (ReplayFast.packedGroup 6 0x1e00288cb000e22b445e829b006e1a74a22861d06c6008a003c005288a22f446580370012001c4bc88651b760d944cb900a801300dc45e80211201001e447941500150016003800d000a228c000873b001100160088007000a228a008c025000e228c00688ad050200041bc828f289e0da4671819706be501c84b85b71011003600388a3001a00160028900801b368419c80071146000401b93bd040a074c07581af11f6003447e869527de20940e0400d840a06f49de865b0d760dd48038da10dd20d7c06d8013025248a472280170bc60132003c2a50dd207fc00889010d760de419b8007115a196c10281bd001a299c1d78ec8801b00040088901000e22b400d80eb11f618fc10281af006e4fac45e909910da20d490685a50071001e01b801112024fac45e909910da208c15281ff06f20cdc9f181970d76000497985b7000e1cec006920d218e074c447836928064d22006d09910da208c97985b70dd218cc2ca8a670b2e0ea406890f90336005c180812b26920da44474007806e004448093eb117a4264436882325e616dc1bc8ff71d5e19642bb80070019004600080370c3a1c1c01080110e6e22f443d8877276e3e443fa88230e8222b41b088f925ea3c444fd85b7155a23f2012c88f2a56002a006c17111b5001e0038901006e3934474400780022e140128007085612cc2a687b51af20b540054007801a009421580010a9a001a012c00d170a23a4000842b096600940e9856e804b153c01386e70c8610ac2618569111e15343da84e109be063c1d98c59028602ca006c8fd004a003445680370cb6074c34a854f000223a45c2842b0f6a15bc220947f0d7223ec0a9886c801b009400681d3111d0036012854f001a23a2012c0012a06009400088fd09ce10ac01b88fb0f6a0252012c00111d210645c288fd2a0623c4012855f0015009641988fa800f1b9c01381cb13563db44f08007081e0b0ca724021a13238840084015824a53242b54011802a0044a3c88f08023190400880250e2200842a78a5e804b1c1c1b5802f00a1008672d88fa8023004401080251cb6169c475402586ce1c24a7788c8804320ac74e803480230014320859f26ea223c2ab947b1d4e20ac456836106ce011c44f88d10bb2004407d882d00e1005632080cf26ea223a002c02100160db40028049006d001601088f106da1904a8e8005006200541b686412a3a21dc3a08621050a1aac2b0802507fe0d2c84c839f02e605d40ed83051d161eda00ac8771b4e21ec41187ab0f4e00041b68139004200142db8031050a242c00a803311a600b4a6786e9041e0104929803a805b0a9435a82fb01ba06bc1ba88431159008601b8641007a223c1b6803f1cb621ec4118e2910fe1f4443b8741000a17042e1802d0b6e00c414287070dd60d2c75a839f02e605d41809397004210ac3f2403f800a16dc01f8ff111f5012632087cb0f921d046c695231f0900fe01f802d017a232201fc0050b6e00b43208049000200fa01ec03d115a00b4a6488e8807b083c383824d007a002201fc8ef1fe22422016c02d041e0024383803d80021cda016c001041e00f4447952b070200b407d8dfd1ec200142db82850e0e0084180803f0c821f2c3e487411d52234c1a688b4807f54ac069839e807b00b400285b7050a1c1c1b6856310fe1f4400080210067083c180830703c60e7a016c0050b6e4254018864117ca00b448580492a5e2342016c033005a223a019c0310c4254ac468833d03ee107488b402d800a16dc84a8be50c5e00c410781390ac621ec43b887f0f4e208c6d387d1002a23444f6802c80431accaa540058c420a143ca8847108a363401980050ac6223c01e8741004200c4a9580fb070223446fe88b521320004469403d9c7223c2002c0330c420a143ca88451b1a0084002836d111e00f401f947911cd00fe1b6888f0c822984693806e800b00cc31082850f2a21146c68021070e20ac72d86ab11e2001446488eb033a1dca002d4c9000900f6a64819c806f000447f40338c420a143ca88451b1a1ea442387a30c8222b41b5944d03ea3a9c43082591cb619cc9b8847100660ae4074814b02f607249528767036900ce1078621050a1e5401e8031108a3634456836b289a21840d787a90c8207d412c8ea70ce64dc423880330d420a3c0108339068e00fc01b8e590baa22e45419407060e076201fce5b0e0e233ca958124807b21146c688ad289a1aac47840379cb2232445c8ffb2a561ba40c7804a806700cc0338e5911d900c631082850d4600dc010838706d600c445640378d86083c2db803f006e0ce40278dc10452002201bc6c3041e1c1c01b8739001100de2db86c3045200fc2df85b70d46188414286411c4e063401b80470e1a21ec3d38823043607dc0714037807e16dc71385bf0d860a141078707006e0dd480390950242230418181ab06da223ca958073007a06ec475404f8d86542201fc03f041e1c1c3618733001216fc2db821f008e073484a8908808f425401a403f841e013c02381e3007d013e10787070d861ccc1ba8008808f083c38386c30e6600249b68339007f083c38386c30e6600242df85b70c42190484a8909039a4b741b6888f2a560aca018c6a30c420a143ca8387071621141b68d8d111e51ec018803f11a500c631082850f2a21146c6947b0a9e) (ReplayFast.packedGroup 3 0x2400086b90dce007c0034001801a0014000835d06720024001800b008a001c46580370022501c2db800f283e22b2007c6e70706004c007807b26d606b48b840118002002c0048005119600dc47e873b0d2a21440eb88ac801b002c0228009000a232c01b800d0262004402183650051004600588f10aaa00140228131001a00dc0218c84801b001467e4009801a00244568901000a232c01b8011002a00aa008c00d120200144658037008a2e7c015400d801222b40008901000a232c4cb8cfd00160e0400a873700320072004c901000a232c01b861d0361)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36318 : (runProg 6 (evenMask 217) (s36318,get4 s36318 0) p36318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h48 h64 h78 h91 h96 h106 h109 h112 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4021 u14 14) u48 48) u78 78) u112 112)
  have u66 := (R (R (R (R Z4022 u14 14) u48 48) u78 78) u112 112)
  have u3 := (R (R (R (R Z4023 u14 14) u48 48) u78 78) u112 112)
  have u67 := (R (R (R (R Z4024 u14 14) u48 48) u78 78) u112 112)
  have u32 := (R (R (R (R (R Z4831 u14 14) u48 48) u78 78) u96 96) u112 112)
  have u45 := (R (R (R (R (R Z4876 u14 14) u48 48) u78 78) u109 109) u112 112)
  have u56 := (R (R (R (R (R Z4885 u14 14) u48 48) u78 78) u112 112) u120 120)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s36318 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3692,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1059 117),(R Z6166 u64 64),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),(R Z7157 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2739 117)⟩,⟨⟨Z321,(R (R Z4733 u14 14) u78 78),Z321,Z321⟩,⟨(R u56 Z1186 56),Z6486,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2009,(R Z7352 u64 64),Z2009,Z2009⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z4888 u14 14) u48 48) u78 78) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,Z6725,Z1394,Z1394⟩,⟨Z2222,(R Z7666 u64 64),Z2222,Z2222⟩,(R Z3206 u122 122)⟩,⟨⟨(R u65 Z840 65),(R (R Z5687 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1596 91),Z6948,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7842 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3743,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1103,Z6242,Z1103,Z1103⟩,⟨(R u117 Z1903 117),Z7186,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u56 (R u53 Z2757 53) 56)⟩,⟨⟨(R u4 Z347 4),(R (R Z4756 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z6534,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2028,Z7502,Z2028,Z2028⟩,Z2999⟩,⟨⟨Z599,(R (R Z4945 u48 48) u112 112),Z599,Z599⟩,⟨Z1476,Z6823,Z1476,Z1476⟩,⟨(R (R Z2264 u42 42) u48 48),Z7699,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3254⟩,⟨⟨Z903,Z5854,Z903,Z903⟩,⟨(R u1 Z1663 1),Z7006,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2623,Z3527⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3808,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1123,Z6358,Z1123,Z1123⟩,⟨Z1954,Z7245,Z1954,Z1954⟩,(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨(R u65 Z415 65),(R (R Z4794 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,Z6614,Z1316,Z1316⟩,⟨(R u57 (R u45 Z2095 45) 57),Z7567,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u16 Z709 16),Z5042,(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1505,(R Z6868 u64 64),Z1505,Z1505⟩,⟨(R (R u45 Z2319 45) u61 61),Z7748,(R (R u45 Z2319 45) u61 61),(R (R u45 Z2319 45) u61 61)⟩,Z3331⟩,⟨⟨(R u91 Z958 91),Z6018,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u106 Z1746 106),Z7047,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u56 Z2672 56),Z3594⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z3866,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1161,Z6422,Z1161,Z1161⟩,⟨Z1974,(R Z7289 u64 64),Z1974,Z1974⟩,(R u56 Z2878 56)⟩,⟨⟨(R u106 Z476 106),(R (R Z4846 u14 14) u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1372 91),(R Z6672 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z7642 u64 64),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R Z3101 u122 122)⟩,⟨⟨Z748,(R (R Z5356 u48 48) u112 112),Z748,Z748⟩,⟨Z1553,Z6901,Z1553,Z1553⟩,⟨Z2420,(R Z7802 u64 64),Z2420,Z2420⟩,Z3384⟩,⟨⟨(R u68 Z1004 68),Z6082,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1808,Z7114,Z1808,Z1808⟩,(R Z2713 u120 120),Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3722,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u117 Z1067 117),Z6186,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),(R Z7162 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2743 117)⟩,⟨⟨(R Z328 u67 67),(R (R Z4739 u14 14) u78 78),(R Z328 u67 67),(R Z328 u67 67)⟩,⟨Z1209,(R Z6492 u64 64),Z1209,Z1209⟩,⟨Z2013,Z7367,Z2013,Z2013⟩,(R u121 Z2940 121)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4896 u14 14) u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u91 Z1429 91),Z6750,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2228,Z7675,Z2228,Z2228⟩,Z3230⟩,⟨⟨(R u65 Z854 65),Z5699,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1603 u96 96),Z6976,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2580,Z3471⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3776,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1108,Z6258,Z1108,Z1108⟩,⟨(R Z1919 u109 109),Z7213,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u68 Z361 68),(R (R Z4765 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6562,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u56 Z2036 56),(R Z7511 u64 64),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u57 Z3010 57)⟩,⟨⟨Z637,Z4977,Z637,Z637⟩,⟨Z1485,(R Z6828 u64 64),Z1485,Z1485⟩,⟨(R u106 Z2270 106),Z7706,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3259⟩,⟨⟨(R Z914 u66 66),Z5966,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u65 Z1694 65),Z7023,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2649,Z3536⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3828,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1127,Z6374,Z1127,Z1127⟩,⟨Z1961,Z7254,Z1961,Z1961⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z424 65),(R (R Z4815 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,(R Z6628 u64 64),Z1322,Z1322⟩,⟨(R u121 Z2123 121),Z7586,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u16 Z713 16),Z5074,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u32 Z1513 32),(R Z6880 u64 64),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z7758 u64 64),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,Z3351⟩,⟨⟨(R u4 Z973 4),Z6030,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,Z7065,Z1765,Z1765⟩,(R u56 Z2678 56),Z3614⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z3875,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1167,Z6438,Z1167,Z1167⟩,⟨Z1981,Z7317,Z1981,Z1981⟩,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R (R (R Z4852 u14 14) u48 48) u78 78) u112 112),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R u91 Z1377 91),(R Z6686 u64 64),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2194,Z7649,Z2194,Z2194⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z752 u80 80),Z5388,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u32 Z1561 32),Z6911,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2446,(R Z7814 u64 64),Z2446,Z2446⟩,Z3390⟩,⟨⟨(R u68 Z1012 68),Z6114,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1816 u67 67),Z7118,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R Z2717 u120 120),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1084,Z6210,Z1084,Z1084⟩,⟨(R u68 Z1862 68),(R Z7172 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2748 117)⟩,⟨⟨(R Z333 u67 67),(R (R Z4745 u14 14) u78 78),(R Z333 u67 67),(R Z333 u67 67)⟩,⟨(R Z1231 u120 120),Z6506,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2020,Z7385,Z2020,Z2020⟩,(R u121 Z2944 121)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4912,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1450,(R Z6763 u64 64),Z1450,Z1450⟩,⟨Z2236,Z7683,Z2236,Z2236⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z885 u2 2),(R (R Z5737 u48 48) u112 112),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u32 Z1611 32),Z6986,(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2599,Z3489⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3786,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1115,Z6274,Z1115,Z1115⟩,⟨Z1935,Z7228,Z1935,Z1935⟩,(R u117 Z2785 117)⟩,⟨⟨(R u68 Z373 68),(R (R Z4781 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1299,Z6582,Z1299,Z1299⟩,⟨Z2060,Z7522,Z2060,Z2060⟩,(R u121 Z3027 121)⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z5007,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1496,Z6836,Z1496,Z1496⟩,⟨Z2278,(R Z7722 u64 64),Z2278,Z2278⟩,Z3291⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z5986,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1706,Z7034,Z1706,Z1706⟩,Z2662,Z3566⟩⟩,⟨⟨⟨Z225,Z3833,Z225,Z225⟩,⟨Z1135,Z6390,Z1135,Z1135⟩,⟨Z1965,Z7263,Z1965,Z1965⟩,(R u53 Z2822 53)⟩,⟨⟨(R u65 Z431 65),(R (R Z4823 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1331,Z6642,Z1331,Z1331⟩,⟨(R u106 Z2166 106),Z7621,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3087⟩,⟨⟨Z722,(R (R Z5176 u48 48) u112 112),Z722,Z722⟩,⟨Z1533,Z6885,Z1533,Z1533⟩,⟨(R u45 Z2412 45),(R Z7768 u64 64),(R u45 Z2412 45),(R u45 Z2412 45)⟩,Z3357⟩,⟨⟨(R u4 Z982 4),Z6050,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1787 u3 3),Z7089,(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u56 Z2684 56),Z3619⟩⟩,⟨⟨⟨(R Z303 u3 3),Z3879,(R Z303 u3 3),(R Z303 u3 3)⟩,⟨Z1176,Z6457,Z1176,Z1176⟩,⟨Z1992,Z7335,Z1992,Z1992⟩,(R u57 Z2918 57)⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R (R (R (R Z4869 u14 14) u48 48) u78 78) u112 112),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R u91 Z1384 91),(R Z6700 u64 64),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2210,Z7655,Z2210,Z2210⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z756 u80 80),Z5410,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1568,(R Z6916 u64 64),Z1568,Z1568⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z7822 u64 64),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3417⟩,⟨⟨Z1018,Z6130,Z1018,Z1018⟩,⟨(R u4 Z1825 4),(R Z7127 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2725 53),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3737,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1093,Z6226,Z1093,Z1093⟩,⟨(R u53 Z1874 53),Z7179,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2752 117)⟩,⟨⟨(R u4 Z340 4),(R (R Z4750 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,Z6522,Z1235,Z1235⟩,⟨Z2024,Z7395,Z2024,Z2024⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z581 68),Z4925,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1472 u61 61),(R Z6805 u64 64),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2240,Z7691,Z2240,Z2240⟩,Z3244⟩,⟨⟨Z895,Z5804,Z895,Z895⟩,⟨(R u32 (R u16 Z1618 16) 32),Z6995,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,Z2609,Z3500⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3800,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1119,(R Z6290 u64 64),Z1119,Z1119⟩,⟨Z1945,Z7235,Z1945,Z1945⟩,(R u117 Z2789 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z4788 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1310,(R Z6600 u64 64),Z1310,Z1310⟩,⟨(R (R Z2080 u112 112) u120 120),Z7555,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u121 Z3037 121)⟩,⟨⟨Z705,Z5023,Z705,Z705⟩,⟨Z1500,Z6842,Z1500,Z1500⟩,⟨(R u45 Z2299 45),Z7733,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u91 Z945 91),Z6002,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R (R Z1736 u2 2) u42 42),Z7039,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,(R u56 Z2667 56),Z3586⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z3859,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1153,Z6406,Z1153,Z1153⟩,⟨Z1970,Z7279,Z1970,Z1970⟩,(R u117 Z2846 117)⟩,⟨⟨(R (R Z464 u2 2) u42 42),(R (R Z4840 u14 14) u78 78),(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨(R Z1339 u122 122),Z6658,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u106 Z2175 106),Z7637,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3097⟩,⟨⟨Z744,(R (R Z5261 u48 48) u112 112),Z744,Z744⟩,⟨(R Z1548 u96 96),Z6895,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u45 Z2416 45),Z7794,(R u45 Z2416 45),(R u45 Z2416 45)⟩,Z3375⟩,⟨⟨(R u4 Z989 4),Z6066,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1796,Z7109,Z1796,Z1796⟩,Z2700,Z3635⟩⟩,⟨⟨⟨Z310,Z3883,Z310,Z310⟩,⟨Z1180,Z6470,Z1180,Z1180⟩,⟨Z2004,Z7341,Z2004,Z2004⟩,(R u57 Z2927 57)⟩,⟨⟨(R u91 Z535 91),(R (R (R (R Z4883 u14 14) u48 48) u78 78) u112 112),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1390 91),(R Z6708 u64 64),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2217,(R Z7659 u64 64),Z2217,Z2217⟩,Z3199⟩,⟨⟨Z811,Z5557,Z811,Z811⟩,⟨(R u91 Z1592 91),Z6928,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7837,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3424⟩,⟨⟨(R u53 Z1038 53),Z6146,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),(R Z7136 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2735 53),Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1062 117),Z6170,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),Z7159,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2740 117)⟩,⟨⟨Z322,(R (R Z4734 u14 14) u78 78),Z322,Z322⟩,⟨(R u56 (R u32 Z1191 32) 56),Z6488,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z2010,Z7353,Z2010,Z2010⟩,(R u121 Z2937 121)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4889 u14 14) u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u32 Z1407 32),(R Z6730 u64 64),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2223,Z7667,Z2223,Z2223⟩,(R Z3207 u122 122)⟩,⟨⟨(R u65 Z843 65),(R (R Z5692 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1597 91),Z6957,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7850 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3756,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1104,Z6246,Z1104,Z1104⟩,⟨(R u117 Z1907 117),(R Z7187 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2758 53)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R (R (R Z4761 u14 14) u48 48) u78 78) u112 112),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u121 Z1271 121),Z6538,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2029,Z7506,Z2029,Z2029⟩,(R u57 Z3000 57)⟩,⟨⟨(R u45 Z615 45),Z4946,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1478,Z6825,Z1478,Z1478⟩,⟨(R (R Z2265 u42 42) u48 48),Z7702,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,Z3256⟩,⟨⟨Z908,Z5954,Z908,Z908⟩,⟨(R u1 Z1666 1),(R Z7008 u64 64),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2634,Z3528⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3823,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1124,Z6362,Z1124,Z1124⟩,⟨Z1955,Z7246,Z1955,Z1955⟩,(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨(R u65 Z418 65),(R (R Z4796 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,Z6618,Z1317,Z1317⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7574,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3052⟩,⟨⟨(R u16 Z710 16),Z5044,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1507,Z6870,Z1507,Z1507⟩,⟨(R (R u45 Z2321 45) u61 61),(R Z7753 u64 64),(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,Z3337⟩,⟨⟨(R u91 Z961 91),Z6022,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u106 Z1749 106),(R Z7052 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u56 Z2673 56),Z3595⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z3868,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1163,Z6426,Z1163,Z1163⟩,⟨Z1975,Z7290,Z1975,Z1975⟩,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u106 Z482 106),(R (R Z4847 u14 14) u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1373 91),Z6674,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R u106 Z2186 106) u122 122),Z7643,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R Z3102 u122 122)⟩,⟨⟨Z749,(R (R Z5366 u48 48) u112 112),Z749,Z749⟩,⟨(R u32 Z1555 32),Z6906,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2421,Z7805,Z2421,Z2421⟩,Z3385⟩,⟨⟨(R u68 Z1006 68),Z6094,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1813 u67 67),Z7115,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R Z2714 u120 120),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3725,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),Z6190,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),(R Z7169 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2744 117)⟩,⟨⟨(R Z329 u67 67),(R (R Z4740 u14 14) u78 78),(R Z329 u67 67),(R Z329 u67 67)⟩,⟨Z1211,Z6494,Z1211,Z1211⟩,⟨Z2014,Z7368,Z2014,Z2014⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z560 4),(R (R Z4901 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1430 91),Z6752,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2230,Z7676,Z2230,Z2230⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z859,(R (R Z5718 u48 48) u112 112),Z859,Z859⟩,⟨(R u32 Z1607 32),Z6978,(R u32 Z1607 32),(R u32 Z1607 32)⟩,Z2581,Z3472⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3778,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1110,Z6262,Z1110,Z1110⟩,⟨Z1924,(R Z7214 u64 64),Z1924,Z1924⟩,(R u53 Z2762 53)⟩,⟨⟨(R u68 Z366 68),(R (R Z4766 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R Z6566 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u56 Z2042 56),Z7512,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u57 Z3011 57)⟩,⟨⟨Z639,(R (R Z4995 u48 48) u112 112),Z639,Z639⟩,⟨Z1487,Z6829,Z1487,Z1487⟩,⟨(R u106 Z2271 106),Z7719,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3260⟩,⟨⟨(R Z915 u66 66),Z5974,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u65 Z1698 65),Z7024,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2658,Z3540⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3829,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1128,Z6378,Z1128,Z1128⟩,⟨Z1962,(R Z7256 u64 64),Z1962,Z1962⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4819 u14 14) u48 48) u78 78) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1325,Z6630,Z1325,Z1325⟩,⟨(R u121 Z2125 121),(R Z7587 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u16 Z714 16),(R (R Z5081 u48 48) u112 112),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R u32 Z1515 32),(R Z6882 u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u106 Z2391 106),(R Z7762 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3352⟩,⟨⟨(R u4 Z976 4),Z6034,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1770,(R Z7067 u64 64),Z1770,Z1770⟩,(R u56 Z2679 56),Z3615⟩⟩,⟨⟨⟨Z281,Z3876,Z281,Z281⟩,⟨Z1169,Z6442,Z1169,Z1169⟩,⟨Z1982,Z7332,Z1982,Z1982⟩,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z515 u3 3),(R (R Z4854 u14 14) u78 78),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u91 Z1378 91),Z6690,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2196,Z7650,Z2196,Z2196⟩,Z3158⟩,⟨⟨(R Z753 u80 80),(R (R Z5398 u48 48) u112 112),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u32 Z1562 32),Z6913,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2447,(R Z7816 u64 64),Z2447,Z2447⟩,Z3412⟩,⟨⟨(R u68 Z1013 68),Z6118,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1817 u67 67),Z7119,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z2718 u120 120),Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,Z6214,Z1087,Z1087⟩,⟨(R u68 Z1863 68),Z7176,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2749 117)⟩,⟨⟨Z334,(R (R Z4746 u14 14) u78 78),Z334,Z334⟩,⟨(R (R Z1232 u96 96) u120 120),Z6510,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2021,Z7386,Z2021,Z2021⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u4 Z566 4),(R (R Z4914 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1469 u61 61),Z6767,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2237,(R Z7684 u64 64),Z2237,Z2237⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z887 u2 2),Z5740,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6989,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,Z2602,Z3493⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z3787,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1116,Z6278,Z1116,Z1116⟩,⟨Z1937,Z7229,Z1937,Z1937⟩,(R u117 Z2786 117)⟩,⟨⟨(R u68 Z379 68),(R (R Z4783 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1300,Z6590,Z1300,Z1300⟩,⟨(R (R Z2077 u112 112) u120 120),Z7525,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R u121 Z3028 121)⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5009,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1497,Z6837,Z1497,Z1497⟩,⟨(R u106 Z2282 106),(R Z7729 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R Z940 u3 3),Z5990,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1712,(R Z7035 u64 64),Z1712,Z1712⟩,Z2663,Z3568⟩⟩,⟨⟨⟨Z228,Z3837,Z228,Z228⟩,⟨Z1137,Z6394,Z1137,Z1137⟩,⟨Z1966,(R Z7264 u64 64),Z1966,Z1966⟩,(R u117 Z2843 117)⟩,⟨⟨Z436,(R (R Z4824 u14 14) u78 78),Z436,Z436⟩,⟨(R Z1336 u122 122),Z6646,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u106 Z2169 106),(R Z7622 u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3088⟩,⟨⟨Z723,(R (R Z5177 u48 48) u112 112),Z723,Z723⟩,⟨Z1535,Z6890,Z1535,Z1535⟩,⟨(R u45 Z2413 45),Z7784,(R u45 Z2413 45),(R u45 Z2413 45)⟩,Z3359⟩,⟨⟨(R u4 Z984 4),Z6054,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1788 u3 3),Z7093,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2690,Z3620⟩⟩,⟨⟨⟨(R Z304 u3 3),Z3880,(R Z304 u3 3),(R Z304 u3 3)⟩,⟨Z1177,Z6458,Z1177,Z1177⟩,⟨Z1995,Z7337,Z1995,Z1995⟩,(R u57 Z2920 57)⟩,⟨⟨(R u91 Z529 91),(R (R Z4870 u14 14) u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1386 91),Z6702,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2212,Z7656,Z2212,Z2212⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R (R Z5525 u48 48) u112 112),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨Z1569,Z6920,Z1569,Z1569⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z7829 u64 64),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3418⟩,⟨⟨Z1023,Z6134,Z1023,Z1023⟩,⟨(R u4 Z1827 4),Z7131,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2728 53),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3738,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1098,(R Z6230 u64 64),Z1098,Z1098⟩,⟨(R u53 (R u45 Z1879 45) 53),Z7182,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R u56 (R u53 Z2754 53) 56)⟩,⟨⟨(R u4 Z341 4),(R (R Z4751 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),Z6526,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2025,(R Z7396 u64 64),Z2025,Z2025⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z586 68),Z4926,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1473 u61 61),Z6818,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2241,Z7694,Z2241,Z2241⟩,Z3245⟩,⟨⟨Z897,(R (R Z5838 u48 48) u112 112),Z897,Z897⟩,⟨(R u32 (R u16 Z1620 16) 32),Z6998,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,(R Z2610 u122 122),Z3501⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3801,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1120,(R Z6292 u64 64),Z1120,Z1120⟩,⟨Z1949,(R Z7237 u64 64),Z1949,Z1949⟩,(R Z2805 u120 120)⟩,⟨⟨(R u1 Z392 1),(R (R Z4790 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1311,Z6602,Z1311,Z1311⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7556 u64 64),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u16 Z706 16),(R (R Z5036 u48 48) u112 112),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u32 Z1501 32),(R Z6847 u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u45 Z2308 45),Z7735,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u91 Z948 91),Z6006,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R Z1738 u2 2) u42 42),Z7041,(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,Z2668,Z3589⟩⟩,⟨⟨⟨Z257,Z3860,Z257,Z257⟩,⟨Z1157,Z6410,Z1157,Z1157⟩,⟨Z1971,Z7280,Z1971,Z1971⟩,(R u117 Z2847 117)⟩,⟨⟨(R (R (R Z465 u2 2) u14 14) u42 42),(R (R (R (R Z4842 u14 14) u48 48) u78 78) u112 112),(R (R (R Z465 u2 2) u14 14) u42 42),(R (R (R Z465 u2 2) u14 14) u42 42)⟩,⟨(R Z1340 u122 122),Z6662,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u106 Z2177 106),Z7639,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3098⟩,⟨⟨Z745,(R (R Z5293 u48 48) u112 112),Z745,Z745⟩,⟨(R (R Z1549 u78 78) u96 96),Z6898,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u45 Z2417 45),(R Z7795 u64 64),(R u45 Z2417 45),(R u45 Z2417 45)⟩,Z3376⟩,⟨⟨(R u4 Z990 4),Z6070,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1802,Z7110,Z1802,Z1802⟩,Z2701,Z3637⟩⟩,⟨⟨⟨Z311,Z3884,Z311,Z311⟩,⟨Z1181,Z6474,Z1181,Z1181⟩,⟨Z2005,(R Z7342 u64 64),Z2005,Z2005⟩,(R u57 Z2928 57)⟩,⟨⟨(R u91 Z538 91),(R (R (R (R Z4884 u14 14) u48 48) u78 78) u112 112),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1391 91),(R Z6710 u64 64),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2219,Z7661,Z2219,Z2219⟩,Z3200⟩,⟨⟨(R u1 Z814 1),Z5572,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1593,Z6929,Z1593,Z1593⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7839 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3425⟩,⟨⟨(R u117 Z1053 117),Z6150,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),Z7139,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R (R u53 Z2736 53) u61 61),Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3719,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1064 117),Z6178,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1851 68),Z7160,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2741 117)⟩,⟨⟨Z323,(R (R Z4735 u14 14) u78 78),Z323,Z323⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z6489 u64 64),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨Z2011,Z7359,Z2011,Z2011⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z554 4),(R (R Z4891 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1418 u27 27),Z6736,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2224,(R Z7672 u64 64),Z2224,Z2224⟩,(R Z3209 u122 122)⟩,⟨⟨(R u65 Z845 65),Z5695,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1598 91),Z6967,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2560,(R Z7851 u64 64),Z2560,Z2560⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3763,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1105,Z6250,Z1105,Z1105⟩,⟨(R u117 Z1909 117),Z7204,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2759 53)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z4762 u14 14) u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6546,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2030,Z7508,Z2030,Z2030⟩,(R u57 Z3001 57)⟩,⟨⟨(R u45 Z619 45),Z4967,(R u45 Z619 45),(R u45 Z619 45)⟩,⟨Z1479,Z6826,Z1479,Z1479⟩,⟨(R Z2266 u42 42),Z7703,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3257⟩,⟨⟨(R Z911 u66 66),Z5958,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u65 Z1689 65),(R Z7015 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2635,Z3530⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3826,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1125,Z6366,Z1125,Z1125⟩,⟨Z1957,(R Z7247 u64 64),Z1957,Z1957⟩,(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨(R u65 Z421 65),(R (R Z4797 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1319,Z6622,Z1319,Z1319⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7576,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3072⟩,⟨⟨(R u16 Z711 16),Z5048,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1509,Z6872,Z1509,Z1509⟩,⟨Z2348,Z7756,Z2348,Z2348⟩,Z3339⟩,⟨⟨(R Z966 u67 67),(R Z6026 u64 64),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u106 Z1755 106),Z7056,(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2674,Z3596⟩⟩,⟨⟨⟨(R Z277 u66 66),Z3873,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1164,Z6430,Z1164,Z1164⟩,⟨Z1976,(R Z7291 u64 64),Z1976,Z1976⟩,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R (R Z4848 u14 14) u78 78),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨(R u91 Z1374 91),Z6678,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R u106 Z2187 106) u122 122),Z7646,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z750,Z5368,Z750,Z750⟩,⟨(R u32 Z1556 32),Z6907,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2444,Z7806,Z2444,Z2444⟩,Z3386⟩,⟨⟨(R u68 Z1008 68),(R Z6098 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1814 u67 67),Z7116,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R Z2715 u120 120),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1070,Z6202,Z1070,Z1070⟩,⟨(R u68 Z1859 68),Z7170,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2745 117)⟩,⟨⟨(R Z330 u67 67),(R (R Z4742 u14 14) u78 78),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R Z1229 u96 96),Z6498,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2016,(R Z7382 u64 64),Z2016,Z2016⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z561 4),Z4907,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1435,Z6753,Z1435,Z1435⟩,⟨Z2233,(R Z7677 u64 64),Z2233,Z2233⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z864,(R (R Z5732 u48 48) u112 112),Z864,Z864⟩,⟨(R u32 Z1608 32),Z6980,(R u32 Z1608 32),(R u32 Z1608 32)⟩,Z2582,Z3475⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3780,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1113,Z6266,Z1113,Z1113⟩,⟨Z1925,(R Z7226 u64 64),Z1925,Z1925⟩,(R u53 Z2763 53)⟩,⟨⟨(R u68 Z367 68),(R (R (R (R Z4777 u14 14) u48 48) u78 78) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),Z6570,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u56 Z2046 56),Z7516,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z646 u78 78),Z5000,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1490,Z6830,Z1490,Z1490⟩,⟨(R u106 Z2272 106),Z7720,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3261⟩,⟨⟨(R Z916 u66 66),Z5978,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u65 Z1700 65),(R Z7026 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2660,Z3543⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3830,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1129,Z6382,Z1129,Z1129⟩,⟨Z1963,Z7259,Z1963,Z1963⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z428 65),(R (R Z4820 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1326,Z6634,Z1326,Z1326⟩,⟨(R u106 Z2163 106),Z7601,(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3084⟩,⟨⟨(R u16 Z715 16),Z5113,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1518,(R Z6883 u64 64),Z1518,Z1518⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z7765 u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3353⟩,⟨⟨(R u4 Z978 4),Z6038,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1773,Z7084,Z1773,Z1773⟩,Z2680,Z3616⟩⟩,⟨⟨⟨Z301,Z3877,Z301,Z301⟩,⟨Z1172,Z6450,Z1172,Z1172⟩,⟨Z1984,Z7333,Z1984,Z1984⟩,(R u57 Z2914 57)⟩,⟨⟨(R (R Z517 u3 3) u27 27),(R (R Z4856 u14 14) u78 78),(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,⟨(R u91 Z1379 91),Z6694,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2198,(R Z7651 u64 64),Z2198,Z2198⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R Z754 u80 80),(R (R Z5401 u48 48) u112 112),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u32 Z1563 32),Z6914,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7817 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3413⟩,⟨⟨(R u68 Z1015 68),Z6122,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1818,Z7122,Z1818,Z1818⟩,(R u53 Z2721 53),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z6218,Z1088,Z1088⟩,⟨(R u68 Z1864 68),Z7177,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2750 117)⟩,⟨⟨(R u4 Z335 4),(R (R Z4748 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6514,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2022,(R Z7387 u64 64),Z2022,Z2022⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z574 68),Z4916,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1470 u61 61),(R Z6778 u64 64),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2238,(R Z7686 u64 64),Z2238,Z2238⟩,Z3242⟩,⟨⟨(R Z888 u2 2),(R (R Z5800 u48 48) u112 112),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6990,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,(R Z2607 u122 122),Z3495⟩⟩,⟨⟨⟨Z175,Z3789,Z175,Z175⟩,⟨Z1117,Z6282,Z1117,Z1117⟩,⟨Z1939,Z7230,Z1939,Z1939⟩,(R u117 Z2787 117)⟩,⟨⟨(R Z384 u80 80),(R (R Z4785 u14 14) u78 78),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1302,Z6594,Z1302,Z1302⟩,⟨(R Z2078 u112 112),Z7529,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5010,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1498,(R Z6838 u64 64),Z1498,Z1498⟩,⟨(R u106 Z2284 106),(R Z7731 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R (R Z941 u3 3) u27 27),Z5994,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨(R (R Z1734 u2 2) u42 42),(R Z7036 u64 64),(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,Z2665,Z3581⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z3854,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1146,(R Z6398 u64 64),Z1146,Z1146⟩,⟨Z1968,(R Z7271 u64 64),Z1968,Z1968⟩,(R u117 Z2844 117)⟩,⟨⟨Z440,(R (R Z4825 u14 14) u78 78),Z440,Z440⟩,⟨(R Z1337 u122 122),(R Z6650 u64 64),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u106 Z2171 106),Z7633,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3095⟩,⟨⟨Z742,Z5185,Z742,Z742⟩,⟨Z1544,Z6891,Z1544,Z1544⟩,⟨(R u45 Z2414 45),Z7785,(R u45 Z2414 45),(R u45 Z2414 45)⟩,Z3372⟩,⟨⟨(R u4 Z986 4),Z6058,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1789 u3 3),Z7107,(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2694,Z3632⟩⟩,⟨⟨⟨(R Z306 u3 3),Z3881,(R Z306 u3 3),(R Z306 u3 3)⟩,⟨Z1178,Z6462,Z1178,Z1178⟩,⟨Z1998,Z7339,Z1998,Z1998⟩,(R u57 Z2921 57)⟩,⟨⟨(R u91 Z531 91),(R (R Z4871 u14 14) u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1388 91),(R Z6705 u64 64),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2215,Z7657,Z2215,Z2215⟩,(R Z3183 u61 61)⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R (R Z5535 u48 48) u112 112),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R u91 Z1590 91),Z6923,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2452 u112 112),(R Z7831 u64 64),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3420⟩,⟨⟨(R u53 Z1027 53),Z6138,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1828 4),Z7133,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2729 53),Z3683⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3739,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1100,(R Z6232 u64 64),Z1100,Z1100⟩,⟨(R u53 (R u45 Z1885 45) 53),Z7184,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z4752 u14 14) u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6530 u64 64),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2026,(R Z7397 u64 64),Z2026,Z2026⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z587 68),(R (R Z4930 u48 48) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1474,Z6820,Z1474,Z1474⟩,⟨Z2242,Z7695,Z2242,Z2242⟩,Z3246⟩,⟨⟨Z899,(R (R Z5845 u48 48) u112 112),Z899,Z899⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z7000 u64 64),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,(R Z2611 u122 122),Z3503⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3803,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1121,Z6350,Z1121,Z1121⟩,⟨Z1951,Z7242,Z1951,Z1951⟩,Z2806⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z4792 u14 14) u48 48) u78 78) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1313,Z6606,Z1313,Z1313⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7563 u64 64),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u16 Z707 16),(R (R Z5040 u48 48) u112 112),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u32 Z1502 32),(R Z6855 u64 64),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R u45 Z2316 45) u61 61),Z7739,(R (R u45 Z2316 45) u61 61),(R (R u45 Z2316 45) u61 61)⟩,Z3319⟩,⟨⟨(R u91 Z954 91),Z6010,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u106 Z1743 106),Z7042,(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z2670,Z3591⟩⟩,⟨⟨⟨Z264,Z3861,Z264,Z264⟩,⟨Z1158,Z6414,Z1158,Z1158⟩,⟨Z1972,Z7281,Z1972,Z1972⟩,(R u117 Z2848 117)⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),(R (R Z4843 u14 14) u78 78),(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨(R u91 Z1368 91),Z6666,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2180 106),Z7640,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R Z3099 u122 122)⟩,⟨⟨Z746,Z5298,Z746,Z746⟩,⟨(R (R Z1550 u78 78) u96 96),Z6899,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2418,(R Z7796 u64 64),Z2418,Z2418⟩,Z3378⟩,⟨⟨(R u68 Z999 68),Z6074,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1803,Z7111,Z1803,Z1803⟩,Z2706,Z3639⟩⟩,⟨⟨⟨Z315,Z3885,Z315,Z315⟩,⟨Z1182,Z6478,Z1182,Z1182⟩,⟨Z2007,Z7343,Z2007,Z2007⟩,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨(R Z541 u67 67),(R (R (R (R Z4886 u14 14) u48 48) u78 78) u112 112),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u91 Z1392 91),(R Z6712 u64 64),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2220,Z7663,Z2220,Z2220⟩,Z3204⟩,⟨⟨(R u1 Z817 1),Z5575,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1594,Z6930,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7840,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3427⟩,⟨⟨(R u117 Z1056 117),Z6158,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),Z7143,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2737 117),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3721,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1065 117),Z6182,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),Z7161,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2742 117)⟩,⟨⟨Z327,(R (R Z4737 u14 14) u78 78),Z327,Z327⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z6490 u64 64),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨Z2012,(R Z7361 u64 64),Z2012,Z2012⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z555 4),(R (R Z4895 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1424 91),(R Z6747 u64 64),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2225,Z7674,Z2225,Z2225⟩,Z3211⟩,⟨⟨(R u65 Z851 65),Z5696,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1599,Z6972,Z1599,Z1599⟩,⟨Z2576,(R Z7852 u64 64),Z2576,Z2576⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3775,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1107,Z6254,Z1107,Z1107⟩,⟨(R u117 Z1913 117),Z7211,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2760 53)⟩,⟨⟨(R u4 Z353 4),(R (R Z4763 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6550,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u56 Z2033 56),Z7510,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z620 u14 14),(R (R Z4972 u48 48) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1481,Z6827,Z1481,Z1481⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7704 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3258⟩,⟨⟨(R Z913 u66 66),Z5962,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u65 Z1692 65),(R Z7021 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2639,Z3531⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3827,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1126,Z6370,Z1126,Z1126⟩,⟨Z1959,Z7251,Z1959,Z1959⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z422 65),(R (R Z4798 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1320,(R Z6626 u64 64),Z1320,Z1320⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7577 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u16 Z712 16),(R (R Z5066 u48 48) u112 112),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R u32 Z1511 32),(R Z6873 u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u45 Z2356 45),Z7757,(R u45 Z2356 45),(R u45 Z2356 45)⟩,Z3341⟩,⟨⟨Z970,(R Z6028 u64 64),Z970,Z970⟩,⟨(R Z1761 u66 66),Z7062,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u56 Z2677 56),Z3613⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z3874,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1165,Z6434,Z1165,Z1165⟩,⟨Z1977,(R Z7292 u64 64),Z1977,Z1977⟩,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z493,(R (R Z4850 u14 14) u78 78),Z493,Z493⟩,⟨(R u91 Z1375 91),Z6682,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2189,Z7648,Z2189,Z2189⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z751,Z5371,Z751,Z751⟩,⟨(R u32 Z1557 32),Z6908,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2445,(R Z7807 u64 64),Z2445,Z2445⟩,Z3388⟩,⟨⟨(R u68 Z1010 68),Z6106,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1815 u67 67),(R Z7117 u64 64),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2716,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3727,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z6206,Z1076,Z1076⟩,⟨(R u68 Z1860 68),(R Z7171 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2747 117)⟩,⟨⟨(R Z332 u67 67),(R (R (R (R Z4744 u14 14) u48 48) u78 78) u112 112),(R Z332 u67 67),(R Z332 u67 67)⟩,⟨(R (R Z1230 u96 96) u120 120),Z6502,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2018,Z7384,Z2018,Z2018⟩,(R u121 Z2943 121)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4910,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R Z1446 u96 96),Z6762,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2235,(R Z7681 u64 64),Z2235,Z2235⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z882,(R (R Z5736 u48 48) u112 112),Z882,Z882⟩,⟨(R u32 (R u16 Z1609 16) 32),(R Z6981 u64 64),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,Z2585,Z3488⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3784,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,Z6270,Z1114,Z1114⟩,⟨Z1928,Z7227,Z1928,Z1928⟩,(R u117 Z2784 117)⟩,⟨⟨(R u68 Z372 68),(R (R Z4778 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1288,Z6578,Z1288,Z1288⟩,⟨(R Z2052 u48 48),Z7520,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z3026 121)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5005 u48 48) u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1495,Z6833,Z1495,Z1495⟩,⟨Z2276,Z7721,Z2276,Z2276⟩,Z3263⟩,⟨⟨Z917,Z5982,Z917,Z917⟩,⟨(R u65 Z1703 65),(R Z7033 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2661,Z3563⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3831,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1134,Z6386,Z1134,Z1134⟩,⟨Z1964,Z7262,Z1964,Z1964⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z430 65),(R (R Z4821 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,Z6638,Z1328,Z1328⟩,⟨(R u106 Z2164 106),Z7619,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3086⟩,⟨⟨Z716,(R (R Z5158 u48 48) u112 112),Z716,Z716⟩,⟨Z1531,Z6884,Z1531,Z1531⟩,⟨Z2401,(R Z7767 u64 64),Z2401,Z2401⟩,Z3355⟩,⟨⟨(R u4 Z980 4),Z6046,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1782,Z7085,Z1782,Z1782⟩,(R u56 Z2683 56),Z3617⟩⟩,⟨⟨⟨(R Z302 u3 3),Z3878,(R Z302 u3 3),(R Z302 u3 3)⟩,⟨Z1174,Z6454,Z1174,Z1174⟩,⟨Z1986,Z7334,Z1986,Z1986⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R (R Z4857 u14 14) u78 78),(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨(R u91 Z1381 91),(R Z6698 u64 64),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2207,Z7654,Z2207,Z2207⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z755 u80 80),Z5406,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1567,Z6915,Z1567,Z1567⟩,⟨(R (R Z2449 u109 109) u112 112),Z7821,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3415⟩,⟨⟨(R u68 Z1016 68),Z6126,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),Z7126,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2724 53),Z3677⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3735,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1090,Z6222,Z1090,Z1090⟩,⟨Z1871,Z7178,Z1871,Z1871⟩,(R u117 Z2751 117)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4749 u14 14) u78 78),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R (R Z1234 u96 96) u120 120),Z6518,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2023,(R Z7394 u64 64),Z2023,Z2023⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z580 68),Z4919,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1471 u61 61),Z6804,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2239,(R Z7687 u64 64),Z2239,Z2239⟩,Z3243⟩,⟨⟨Z891,(R (R Z5801 u48 48) u112 112),Z891,Z891⟩,⟨(R u32 Z1617 32),(R Z6991 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R Z2608 u122 122),Z3498⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3794,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1118,Z6286,Z1118,Z1118⟩,⟨Z1942,Z7232,Z1942,Z1942⟩,(R u117 Z2788 117)⟩,⟨⟨Z387,(R (R Z4787 u14 14) u78 78),Z387,Z387⟩,⟨Z1305,(R Z6598 u64 64),Z1305,Z1305⟩,⟨(R Z2079 u120 120),(R Z7530 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z651 u109 109),(R (R Z5022 u48 48) u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1499,Z6839,Z1499,Z1499⟩,⟨(R Z2293 u112 112),(R Z7732 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R (R Z942 u3 3) u27 27),Z5998,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R Z1735 u2 2),Z7037,(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2666,Z3585⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z3858,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1151,Z6402,Z1151,Z1151⟩,⟨Z1969,(R Z7277 u64 64),Z1969,Z1969⟩,(R u117 Z2845 117)⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R (R Z4838 u14 14) u78 78),(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨(R Z1338 u122 122),Z6654,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u106 Z2173 106),Z7635,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3096⟩,⟨⟨Z743,(R (R Z5251 u48 48) u112 112),Z743,Z743⟩,⟨(R (R Z1547 u78 78) u96 96),Z6893,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u45 Z2415 45),(R Z7793 u64 64),(R u45 Z2415 45),(R u45 Z2415 45)⟩,Z3373⟩,⟨⟨(R u4 Z987 4),Z6062,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1790 u3 3),Z7108,(R Z1790 u3 3),(R Z1790 u3 3)⟩,Z2696,Z3633⟩⟩,⟨⟨⟨Z309,Z3882,Z309,Z309⟩,⟨Z1179,Z6466,Z1179,Z1179⟩,⟨Z2001,Z7340,Z2001,Z2001⟩,(R u57 Z2922 57)⟩,⟨⟨Z532,(R (R Z4873 u14 14) u78 78),Z532,Z532⟩,⟨(R u91 Z1389 91),(R Z6706 u64 64),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2216,Z7658,Z2216,Z2216⟩,Z3198⟩,⟨⟨(R (R u16 (R Z780 u14 14) 16) u48 48),Z5540,(R (R u16 (R Z780 u14 14) 16) u48 48),(R (R u16 (R Z780 u14 14) 16) u48 48)⟩,⟨(R u91 Z1591 91),Z6926,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2507,(R Z7832 u64 64),Z2507,Z2507⟩,Z3422⟩,⟨⟨(R u53 Z1032 53),Z6142,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1831 4),Z7135,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2732 53),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z3741,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1101,Z6238,Z1101,Z1101⟩,⟨(R u117 Z1900 117),Z7185,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨(R u4 Z346 4),(R (R Z4754 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R Z6532 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2027,Z7501,Z2027,Z2027⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z592 68),Z4940,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1475,Z6821,Z1475,Z1475⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z7696 u64 64),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,Z3247⟩,⟨⟨Z901,(R (R Z5852 u48 48) u112 112),Z901,Z901⟩,⟨(R (R u32 Z1628 32) u64 64),Z7005,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,Z2613,Z3505⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3806,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1122,Z6354,Z1122,Z1122⟩,⟨Z1952,Z7244,Z1952,Z1952⟩,(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨(R u1 Z398 1),(R (R Z4793 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1315,Z6610,Z1315,Z1315⟩,⟨Z2083,(R Z7565 u64 64),Z2083,Z2083⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u16 Z708 16),(R (R Z5041 u48 48) u112 112),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u32 Z1504 32),(R Z6862 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R u45 Z2318 45) u61 61),(R Z7740 u64 64),(R (R u45 Z2318 45) u61 61),(R (R u45 Z2318 45) u61 61)⟩,Z3327⟩,⟨⟨Z956,Z6014,Z956,Z956⟩,⟨Z1744,Z7043,Z1744,Z1744⟩,(R u56 Z2671 56),Z3593⟩⟩,⟨⟨⟨Z270,Z3862,Z270,Z270⟩,⟨Z1160,Z6418,Z1160,Z1160⟩,⟨Z1973,(R Z7282 u64 64),Z1973,Z1973⟩,(R Z2857 u120 120)⟩,⟨⟨(R u106 Z470 106),(R (R Z4844 u14 14) u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1370 91),(R Z6670 u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R u106 Z2183 106) u122 122),Z7641,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R Z3100 u122 122)⟩,⟨⟨Z747,Z5334,Z747,Z747⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6900 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2419,Z7801,Z2419,Z2419⟩,Z3382⟩,⟨⟨(R u68 Z1002 68),Z6078,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1805,Z7112,Z1805,Z1805⟩,Z2707,Z3641⟩⟩,⟨⟨⟨Z317,Z3886,Z317,Z317⟩,⟨(R u32 Z1184 32),Z6482,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2008,Z7350,Z2008,Z2008⟩,(R u121 Z2935 121)⟩,⟨⟨Z546,(R (R (R (R Z4887 u14 14) u48 48) u78 78) u112 112),Z546,Z546⟩,⟨(R u91 Z1393 91),Z6719,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2221,Z7665,Z2221,Z2221⟩,(R Z3205 u122 122)⟩,⟨⟨(R u1 Z819 1),(R (R Z5656 u48 48) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1595,(R Z6931 u64 64),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7841 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3428⟩,⟨⟨(R u117 Z1058 117),Z6162,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),(R Z7151 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2738 117),Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36318 ok36318)
