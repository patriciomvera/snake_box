import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s39988 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 6936696425724523053070) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1026919680013271092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548349) (lf 8486511174787770613804) (lf 1548349) (lf 1548349)) (node (lf 17114603735) (lf 8486529217773582450784) (lf 17114603735) (lf 17114603735))) (node (node (lf 7379454317793767374980) (lf 3359031) (lf 7231979442191768993812) (lf 7379454317793767374980)) (node (lf 6862972516324592599178) (lf 1026932874152804428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 125908377247941) (lf 7600977391653600460852) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789404901) (lf 1130494776001740822) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812127763) (lf 3514795) (lf 7305757414586021543962) (lf 1812127763)) (node (lf 62125695672361) (lf 1080966172666970140) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 139650460008506) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 1022420481317765168) (lf 16980484269) (lf 16980484269))) (node (node (lf 120409073868947) (lf 113258757996572) (lf 118759067680816) (lf 120409073868947)) (node (lf 31339772698647) (lf 12482723870) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 126458199326806) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 7010456379322219577356) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597575) (lf 3293455) (lf 6936804512115580141582) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1135009369739460666) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 103916332548268) (lf 9297996778346138517550) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101272225) (lf 1022399588180606988) (lf 15101272225) (lf 15101272225))) (node (node (lf 42333143932939) (lf 3277117) (lf 6493974572352735019030) (lf 42333143932939)) (node (lf 95119232770189) (lf 1026938371710943318) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486466157489772093574) (lf 7600896327959819272246) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150666052578913616040) (lf 1022418280818081818) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 83418980840614172431630340) (lf 3441003) (lf 96767761055776) (lf 83418980840614172431630340)) (node (lf 1080961229026295952) (lf 963882476215304220) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 13893165199) (lf 8265123232001670463546) (lf 13893165199) (lf 13893165199)) (node (lf 16175194287) (lf 1022425979681292348) (lf 16175194287) (lf 16175194287))) (node (node (lf 33537319477261) (lf 95666571690014) (lf 107764890763326) (lf 33537319477261)) (node (lf 100617327796375) (lf 16643981342) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134471) (lf 138553498501216) (lf 14430134471) (lf 14430134471)) (node (lf 136904835801273) (lf 91268860657676) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1613957) (lf 3522847) (lf 82473304375316) (lf 1613957)) (node (lf 3288670245) (lf 14630821978) (lf 3288670245) (lf 3288670245)) (node (lf 69823216607263) (lf 8043708253324154880046) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076771388835266596) (lf 1022401787338113038) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 25840603766799) (lf 3539277) (lf 96767089967126) (lf 25840603766799)) (node (lf 8707709974640019669132) (lf 1135033558995271782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777865) (lf 138550679928886) (lf 1777865) (lf 1777865)) (node (lf 2056429) (lf 1022424878290599968) (lf 2056429) (lf 2056429))) (node (node (lf 963853893275631750) (lf 3219847) (lf 118757993938976) (lf 963853893275631750)) (node (lf 12550824099) (lf 1026943867054456860) (lf 12550824099) (lf 12550824099)) (node (lf 1008919579920498832) (lf 116561923440716) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16175145137) (lf 1022435875957178438) (lf 16175145137) (lf 16175145137))) (node (node (lf 10551816850933027127310) (lf 126452897726494) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 101717107974297) (lf 1080983764853276702) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509781) (lf 139654889193596) (lf 123709622509781) (lf 123709622509781)) (node (lf 2072701) (lf 118756651761676) (lf 2072701) (lf 2072701)))) (node (node (node (lf 79791760605869320014184452) (lf 3506477) (lf 87970862596116) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 16643981317) (lf 1400875) (lf 1400875)) (node (lf 13624729795) (lf 9371765743541136310324) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 1022405086275698708) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473615) (lf 3490135) (lf 6493974574551758274586) (lf 3288473615)) (node (lf 105015240155279) (lf 1080962874132037660) (lf 105015240155279) (lf 105015240155279)) (node (lf 8043708269824413548682) (lf 9298167919530025418806) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194637) (lf 16845668388) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805780631) (lf 1105925) (lf 7231916401692590342182) (lf 10805780631)) (node (lf 103915996995749) (lf 837765192095219742) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698602707) (lf 131955220676686) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 5903624713299868942348) (lf 1859795) (lf 1859795))) (node (node (lf 15033704592) (lf 11678048302) (lf 15033704592) (lf 15033704592)) (node (lf 94905178124558541550600218) (lf 102266124582956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187708924056) (lf 9298239993616737894484) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8523849825) (lf 7231799294908138962958) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 155655) (lf 3227913) (lf 7969714093854136991758) (lf 155655)) (node (lf 125905692565667) (lf 12214919222) (lf 125905692565667) (lf 125905692565667)) (node (lf 33539064438813) (lf 8043591159733843034158) (lf 33539064438813) (lf 33539064438813)) (node (lf 17114554575) (lf 9372081019704308629600) (lf 17114554575) (lf 17114554575))) (node (node (lf 1812062219) (lf 3522871) (lf 108861583835156) (lf 1812062219)) (node (lf 26941055082509) (lf 1144026464464650316) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172895966150788) (lf 8043708256622689763380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803301) (lf 1022420479572934678) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161191059) (lf 3457381) (lf 104463939911706) (lf 14161191059)) (node (lf 11216124826914795094032) (lf 13690830876) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12322920480632667160590) (lf 8855364999165921312826) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523751535) (lf 16845766704) (lf 8523751535) (lf 8523751535))) (node (node (lf 119859250946194) (lf 117656804573212) (lf 7969849224932702535736) (lf 119859250946194)) (node (lf 93696104730989123407855654) (lf 1116994970222805022) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112082825364) (lf 139652339056726) (lf 117112082825364) (lf 117112082825364)) (node (lf 8523800631) (lf 6125039685380314759180) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335443) (lf 3162391) (lf 7010609502809062080526) (lf 1335443)) (node (lf 100617059360931) (lf 13690830855) (lf 100617059360931) (lf 100617059360931)) (node (lf 1135011022429913260) (lf 116559910174766) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 843875) (lf 1022408384273760268) (lf 843875) (lf 843875))) (node (node (lf 80999653353768227677749252) (lf 3547567) (lf 7231844335302459260950) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 1026940570734198874) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973286983) (lf 9297996782744185028662) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 1022425977399590938) (lf 893003) (lf 893003))) (node (node (lf 810731505810817156) (lf 3285391) (lf 101165807632416) (lf 810731505810817156)) (node (lf 3959857203) (lf 1008919572671741980) (lf 3959857203) (lf 3959857203)) (node (lf 16174932169) (lf 9371927876426256826426) (lf 16174932169) (lf 16174932169)) (node (lf 17114718415) (lf 16845865020) (lf 17114718415) (lf 17114718415))) (node (node (lf 10478020865789331144716) (lf 102263641554974) (lf 108864805060676) (lf 10478020865789331144716)) (node (lf 828762948696850582) (lf 1008918473160097822) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 972895731106496662) (lf 136354743648356) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136904768684216) (lf 7010591487311040937996) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 319495) (lf 3293473) (lf 7010456383720266088468) (lf 319495)) (node (lf 7046832169) (lf 15033171975) (lf 7046832169) (lf 7046832169)) (node (lf 140200551866543) (lf 8043744282121173909550) (lf 140200551866543) (lf 140200551866543)) (node (lf 1062977070778040484) (lf 1130494775464869902) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 81605370723237347941498886) (lf 3490127) (lf 7969822184643240591382) (lf 81605370723237347941498886)) (node (lf 26941189316623) (lf 245788) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 8043708257722201391158) (lf 5302231115) (lf 5302231115)) (node (lf 2056431) (lf 15235022880) (lf 2056431) (lf 2056431))) (node (node (lf 1253401) (lf 3441021) (lf 7010510435711887654948) (lf 1253401)) (node (lf 33538661834789) (lf 1135030259721961500) (lf 33538661834789) (lf 33538661834789)) (node (lf 1080987069563076752) (lf 125358016593996) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 958547) (lf 14496325720) (lf 958547) (lf 958547))) (node (node (lf 18144022470681) (lf 810742499852582956) (lf 18144022470681) (lf 18144022470681)) (node (lf 136901614280873) (lf 1026943867054456862) (lf 136901614280873) (lf 136901614280873)) (node (lf 136903762043033) (lf 8486511192379956658252) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980590828) (lf 5682263785514463297550) (lf 16980590828) (lf 16980590828)))) (node (node (node (lf 1384583) (lf 3457327) (lf 7010501419716539875348) (lf 1384583)) (node (lf 3959775267) (lf 16912523388) (lf 3959775267) (lf 3959775267)) (node (lf 1613893) (lf 112162266251316) (lf 1613893) (lf 1613893)) (node (lf 1044962122311188646) (lf 1022420479438716948) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 9731956877) (lf 3227993) (lf 7231844337501482516506) (lf 9731956877)) (node (lf 105015105872015) (lf 12214255644) (lf 105015105872015) (lf 105015105872015)) (node (lf 1495237412451287052) (lf 9372080996614564446262) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7315693613) (lf 1022418281623388198) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393365) (lf 94566925828124) (lf 101166210285606) (lf 12416393365)) (node (lf 103916265447573) (lf 1026916379263352862) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569875) (lf 117661971955796) (lf 14698569875) (lf 14698569875)) (node (lf 8389599349) (lf 7231790286609372577804) (lf 8389599349) (lf 8389599349))) (node (node (lf 2617548835) (lf 981880385338818606) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559979) (lf 116559775957036) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558312547386998810) (lf 8412697199984778100822) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 8389599345) (lf 6493947546356924235790) (lf 8389599345) (lf 8389599345))))) (node (node (node (node (lf 548883) (lf 3178765) (lf 6936714440123032567822) (lf 548883)) (node (lf 6641602578041397330052) (lf 12482723845) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570810925) (lf 8264961095818015064110) (lf 68723570810925) (lf 68723570810925)) (node (lf 139653010899158) (lf 9298240002412830916708) (lf 139653010899158) (lf 139653010899158))) (node (node (lf 13624254603) (lf 3277113) (lf 6493947550754970746902) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 1008922873824018516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98530627489893313900199942) (lf 8043744285419708792884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899561) (lf 15234940950) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12013756563) (lf 3408231) (lf 127553684439066) (lf 12013756563)) (node (lf 132503030849709) (lf 14630469660) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695943) (lf 7896161328929044070458) (lf 1695943) (lf 1695943)) (node (lf 7449927759) (lf 972878681226281016) (lf 7449927759) (lf 7449927759))) (node (node (lf 18143888236565) (lf 126450682527751) (lf 118759604551736) (lf 18143888236565)) (node (lf 93696104730988573316399126) (lf 13825064990) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106488855) (lf 131956025983066) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 7231844329804901122060) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1089541) (lf 3326231) (lf 7969876223440722624526) (lf 1089541)) (node (lf 8486322021408760414342) (lf 13825531982) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638576148511) (lf 125356003328046) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859779) (lf 1022421578413490188) (lf 1859779) (lf 1859779))) (node (node (lf 112711552835723) (lf 3162439) (lf 8560009908611962896406) (lf 112711552835723)) (node (lf 103915460010125) (lf 1035951068658057312) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047159881) (lf 116560447045686) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 16845586458) (lf 909387) (lf 909387))) (node (node (lf 1237015) (lf 3424627) (lf 103364830920736) (lf 1237015)) (node (lf 3691405331) (lf 1035944469373550620) (lf 3691405331) (lf 3691405331)) (node (lf 15101173961) (lf 9150611983537613340730) (lf 15101173961) (lf 15101173961)) (node (lf 7584210993) (lf 1022435875420307518) (lf 7584210993) (lf 7584210993))) (node (node (lf 18144022421519) (lf 1105950) (lf 18144022421519) (lf 18144022421519)) (node (lf 31339772813353) (lf 1080977167783411742) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882133) (lf 136354877866086) (lf 66526426882133) (lf 66526426882133)) (node (lf 1024123) (lf 7231970430594467725324) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1368199) (lf 3162407) (lf 8559982885914686996500) (lf 1368199)) (node (lf 12416524455) (lf 15301927012) (lf 12416524455) (lf 12416524455)) (node (lf 139650796044470) (lf 9371954891426951331886) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892455) (lf 1022421578547707918) (lf 1892455) (lf 1892455))) (node (node (lf 783705509597364358) (lf 3424597) (lf 104463671476246) (lf 783705509597364358)) (node (lf 91277957943850287122169870) (lf 139646432690204) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980291) (lf 9298113876334496874550) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 1022413883442593828) (lf 1859755) (lf 1859755))) (node (node (lf 5972893719) (lf 3359103) (lf 96768029491236) (lf 5972893719)) (node (lf 33538661720085) (lf 1135039055815114780) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704933443) (lf 138552156323916) (lf 5704933443) (lf 5704933443)) (node (lf 974899) (lf 5682236762817187397644) (lf 974899) (lf 974899))) (node (node (lf 53328528777233) (lf 918828890909671468) (lf 53328528777233) (lf 53328528777233)) (node (lf 1116994424628740248) (lf 1135039055815114782) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 136903762026697) (lf 8855419053356566134862) (lf 136903762026697) (lf 136903762026697)) (node (lf 2089087) (lf 7010429358823966933006) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384581) (lf 3244337) (lf 6936768486617095995412) (lf 1384581)) (node (lf 11611234467) (lf 17046683655) (lf 11611234467) (lf 11611234467)) (node (lf 55531042054213) (lf 119858847760436) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 1022435872601735188) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715085) (lf 3359067) (lf 90170288537626) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 1135007169977434140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1495254455082844172) (lf 117660227125306) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16175177957) (lf 1130507971215212582) (lf 16175177957) (lf 16175177957))) (node (node (lf 14564139161) (lf 102263507337244) (lf 7231979452087373643814) (lf 14564139161)) (node (lf 846777897163571348) (lf 12080021534) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 64327135043605) (lf 126458065109076) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566565) (lf 5682272791614206427148) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013838499) (lf 1144009971924451374) (lf 12013838499) (lf 12013838499)) (node (lf 105015911276715) (lf 125355869110316) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698569883) (lf 9298239994716249522262) (lf 14698569883) (lf 14698569883)) (node (lf 1729451534196801632) (lf 7231817309306648477710) (lf 1729451534196801632) (lf 1729451534196801632))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 6936768483318561112078) (lf 1335429)) (node (lf 8412526040113757855876) (lf 954865384510095418) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103916399665325) (lf 8043618181331607306286) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843297) (lf 9298276032309361573990) (lf 1843297) (lf 1843297))) (node (node (lf 11476885643) (lf 3440955) (lf 7231817313704694988822) (lf 11476885643)) (node (lf 97318390292645) (lf 1144030862511161428) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023109831) (lf 9371972909123995729972) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063144) (lf 1130491477735243802) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 29139004465171) (lf 3539303) (lf 90170691190816) (lf 29139004465171)) (node (lf 132503030833297) (lf 16107044892) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040714383) (lf 8855401027962940342330) (lf 16040714383) (lf 16040714383)) (node (lf 7449731119) (lf 15235219512) (lf 7449731119) (lf 7449731119))) (node (node (lf 33537051025429) (lf 136347495137287) (lf 108864268189756) (lf 33537051025429)) (node (lf 105015777091735) (lf 15033171998) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384979) (lf 125359358771296) (lf 14564384979) (lf 14564384979)) (node (lf 8121032761) (lf 6936714439023520940044) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 565253) (lf 3522845) (lf 5682272796012252938260) (lf 565253)) (node (lf 2751782949) (lf 14362001413) (lf 2751782949) (lf 2751782949)) (node (lf 69823216705567) (lf 138550143057966) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731139018789) (lf 15234859020) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046280383705464964) (lf 3391821) (lf 91269531746326) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 1117018060839911524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012103) (lf 125356540198966) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 1022413883174158368) (lf 614443) (lf 614443))) (node (node (lf 84023517546404981246148614) (lf 3252619) (lf 8560145022098342395936) (lf 84023517546404981246148614)) (node (lf 12148170899) (lf 1080981565829988380) (lf 12148170899) (lf 12148170899)) (node (lf 16174915729) (lf 9298276008120105762874) (lf 16174915729) (lf 16174915729)) (node (lf 16175194289) (lf 1022425980218163268) (lf 16175194289) (lf 16175194289))) (node (node (lf 34636696870935) (lf 117656804573214) (lf 34636696870935) (lf 34636696870935)) (node (lf 94300641405253634983526424) (lf 1144030862041055262) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103971162662587912732344344) (lf 138554572243056) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072827) (lf 104463000387596) (lf 2072827) (lf 2072827)))) (node (node (node (lf 335889) (lf 3309867) (lf 6936696429023057936404) (lf 335889)) (node (lf 15637749925) (lf 16107044869) (lf 15637749925) (lf 15637749925)) (node (lf 4765294659) (lf 9372080992216517935150) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 15234875406) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 927837190347636870) (lf 3359063) (lf 8560181045397803286550) (lf 927837190347636870)) (node (lf 97318524510351) (lf 11677319196) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698537163) (lf 9371909859828724056118) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023323630321834) (lf 1130511269615927332) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3825475609) (lf 3473791) (lf 103365099356196) (lf 3825475609)) (node (lf 93091568025198314593222676) (lf 1144052852273938460) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430150867) (lf 119860592590926) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 6493893502061884063756) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10625756950164750401552) (lf 1116987274514333740) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 34638710399003) (lf 95669054717996) (lf 34638710399003) (lf 34638710399003)) (node (lf 9150593986187843240136) (lf 9371909876321398472788) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 17114718399) (lf 6493929531958414721038) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1646737) (lf 3391797) (lf 8560117993903508357140) (lf 1646737)) (node (lf 12550791339) (lf 981896877879017548) (lf 12550791339) (lf 12550791339)) (node (lf 97926681115943860034904068) (lf 131953475846196) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642341) (lf 1022401787874983958) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1319057) (lf 3490139) (lf 7010591495007622332442) (lf 1319057)) (node (lf 8781505959233624260750) (lf 963872580610506780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906480325) (lf 126456320278586) (lf 15906480325) (lf 15906480325)) (node (lf 16980484325) (lf 15235072038) (lf 16980484325) (lf 16980484325))) (node (node (lf 50029725442067) (lf 1105948) (lf 101166881374256) (lf 50029725442067)) (node (lf 1499191) (lf 12214255646) (lf 1499191) (lf 1499191)) (node (lf 12544308434414017740820) (lf 139652204838996) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852564533) (lf 82472767504396) (lf 7852564533) (lf 7852564533))) (node (node (lf 1351717) (lf 918833288956182580) (lf 1351717) (lf 1351717)) (node (lf 9224227824150620029082) (lf 138550008840236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101288663) (lf 9371954915616207143002) (lf 15101288663) (lf 15101288663)) (node (lf 3326211) (lf 6051252710184853962766) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 7010483402019495477262) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1116991672560844852) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 33539064504365) (lf 9371954890327439704108) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114603727) (lf 8855464099248444571744) (lf 17114603727) (lf 17114603727))) (node (node (lf 1138699) (lf 3408183) (lf 104463537258516) (lf 1138699)) (node (lf 1417261) (lf 1035940073407561804) (lf 1417261) (lf 1417261)) (node (lf 7822338331541218279556) (lf 8412634130898297126964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835916005) (lf 792716004433461270) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10134659219) (lf 3375461) (lf 7969840201240773361690) (lf 10134659219)) (node (lf 62125695672337) (lf 1116994970222805020) (lf 62125695672337) (lf 62125695672337)) (node (lf 1504262753983479878) (lf 8043699252721969889338) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 15906480301) (lf 1130511270421233712) (lf 15906480301) (lf 15906480301))) (node (node (lf 120409073868939) (lf 116557158711324) (lf 7969840217733447778360) (lf 120409073868939)) (node (lf 34638307680295) (lf 981886979388424222) (lf 34638307680295) (lf 34638307680295)) (node (lf 118761551708356) (lf 131955757547606) (lf 118761551708356) (lf 118761551708356)) (node (lf 8121147447) (lf 7969687071156861091852) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1204363) (lf 3195157) (lf 7010591488410552565774) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1144016568994218042) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1135011022429913260) (lf 9371783754641110941742) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1843361) (lf 1022401787203895308) (lf 1843361) (lf 1843361))) (node (node (lf 24740957921293) (lf 3309885) (lf 6789122477532624715798) (lf 24740957921293)) (node (lf 103915460059277) (lf 1035945571099918422) (lf 103915460059277) (lf 103915460059277)) (node (lf 8486466157489704943750) (lf 7896044233139708969014) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909421) (lf 1022420479841370138) (lf 909421) (lf 909421))) (node (node (lf 99516071190675) (lf 3457387) (lf 8560081971703559094304) (lf 99516071190675)) (node (lf 1080961228892078224) (lf 1080976068271767580) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101190349) (lf 8412697184591615311930) (lf 15101190349) (lf 15101190349)) (node (lf 17114718439) (lf 1130512370738184252) (lf 17114718439) (lf 17114718439))) (node (node (lf 33537050976269) (lf 98965106622494) (lf 118760007204926) (lf 33537050976269)) (node (lf 105015642742935) (lf 16912449566) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134423) (lf 139653010145376) (lf 14430134423) (lf 14430134423)) (node (lf 16712007896) (lf 6936768482219049484300) (lf 16712007896) (lf 16712007896)))) (node (node (node (lf 1105927) (lf 3211553) (lf 5903651739295679725588) (lf 1105927)) (node (lf 3825541157) (lf 14630838362) (lf 3825541157) (lf 3825541157)) (node (lf 11732696719070564040734) (lf 8265069182209072152622) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 130307766132933) (lf 1022405085873045518) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 43433863667727) (lf 3408207) (lf 8560081966206000955414) (lf 43433863667727)) (node (lf 8707709976289488437388) (lf 1144040758250029158) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1908937) (lf 139650191573046) (lf 1908937) (lf 1908937)) (node (lf 1941707) (lf 1022425977802244128) (lf 1941707) (lf 1941707))) (node (node (lf 7896026202252887867526) (lf 3375485) (lf 127554087092256) (lf 7896026202252887867526)) (node (lf 12550824083) (lf 1035951066443415580) (lf 12550824083) (lf 12550824083)) (node (lf 1080977173958426768) (lf 117661435084876) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 1085498367919587504) (lf 15235334214) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10551816850933027094542) (lf 136348502523934) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 136901614297269) (lf 1117012562409111582) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043093) (lf 9371900864724097204300) (lf 136903762043093) (lf 136903762043093)) (node (lf 8389566525) (lf 8560262104693537964044) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1106053) (lf 3522861) (lf 8560009907512451268628) (lf 1106053)) (node (lf 3154485291) (lf 16644087928) (lf 3154485291) (lf 3154485291)) (node (lf 14161600707) (lf 102266661453876) (lf 14161600707) (lf 14161600707)) (node (lf 1071984270166999238) (lf 1022407285298987028) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 2214731789) (lf 3539287) (lf 6789122479731647971354) (lf 2214731789)) (node (lf 131404458762415) (lf 1116991671687872540) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679437) (lf 9371954895824997842998) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 1044959919126413348) (lf 7584194605) (lf 7584194605))) (node (node (lf 12416393367) (lf 1089543) (lf 96768163708966) (lf 12416393367)) (node (lf 103915996995733) (lf 11677319198) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134467) (lf 136353267253326) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 6493920523659648335884) (lf 1859763) (lf 1859763))) (node (node (lf 123156108083344) (lf 954858787440328750) (lf 123156108083344) (lf 123156108083344)) (node (lf 94905178115550791936065562) (lf 7822257251347178405932) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1794139) (lf 9298276022413756923988) (lf 1794139) (lf 1794139)) (node (lf 8523817073) (lf 7305586271203111387150) (lf 8523817073) (lf 8523817073))))) (node (node (node (node (lf 155659) (lf 3260681) (lf 87970459942926) (lf 155659)) (node (lf 99517413531813) (lf 1008906381149601846) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860077) (lf 8412526041208705155118) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114521807) (lf 8855473108646722584676) (lf 17114521807) (lf 17114521807))) (node (node (lf 9597722763) (lf 3178809) (lf 118757188632596) (lf 9597722763)) (node (lf 33538393350157) (lf 1008919575289135182) (lf 33538393350157) (lf 33538393350157)) (node (lf 8412670172896167501956) (lf 8412670159695316156468) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 132506789388489) (lf 1022425977131155478) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403111059) (lf 3506533) (lf 107762474844186) (lf 10403111059)) (node (lf 11216124826914660876304) (lf 13825064988) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 13893198023) (lf 9150512904345811009594) (lf 13893198023) (lf 13893198023)) (node (lf 7584211023) (lf 1044959919931719728) (lf 7584211023) (lf 7584211023))) (node (node (lf 119859250946186) (lf 125353251864604) (lf 104465953177656) (lf 119859250946186)) (node (lf 93696104730989123407855638) (lf 1135009369000722462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118761551593620) (lf 123159932829786) (lf 118761551593620) (lf 118761551593620)) (node (lf 7986798679) (lf 6493974566855176880140) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597587) (lf 3227927) (lf 103363622961166) (lf 1597587)) (node (lf 127005875364007) (lf 13691314252) (lf 127005875364007) (lf 127005875364007)) (node (lf 138551150149804) (lf 117659421818926) (lf 138551150149804) (lf 138551150149804)) (node (lf 811043) (lf 1022413881831981068) (lf 811043) (lf 811043))) (node (node (lf 81000833945388945089052676) (lf 3260741) (lf 7305631311597431685142) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 1026940570868416602) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028807) (lf 9371783759039157452854) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 972862188551864346) (lf 892971) (lf 892971))) (node (node (lf 954846693886673028) (lf 3482023) (lf 7010609512704666730528) (lf 954846693886673028)) (node (lf 3557187603) (lf 1080977167783411740) (lf 3557187603) (lf 3557187603)) (node (lf 16175079631) (lf 8855446063959214129210) (lf 16175079631) (lf 16175079631)) (node (lf 17114718383) (lf 1044959920737026108) (lf 17114718383) (lf 17114718383))) (node (node (lf 18144022454295) (lf 245765) (lf 127556503011396) (lf 18144022454295)) (node (lf 855785096552431766) (lf 1026932871938015262) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1777753) (lf 138553766936676) (lf 1777753) (lf 1777753)) (node (lf 136904768684216) (lf 7969822179145682452492) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 581639) (lf 3195173) (lf 7231817312605183361044) (lf 581639)) (node (lf 7046897705) (lf 15033491552) (lf 7046897705) (lf 7046897705)) (node (lf 140200551833775) (lf 9150548926545760272430) (lf 140200551833775) (lf 140200551833775)) (node (lf 8707908163813707907236) (lf 1022413881966198798) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81605370723245044522893318) (lf 3539279) (lf 101165136543766) (lf 81605370723245044522893318)) (node (lf 34637904994319) (lf 123151745007644) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107537483) (lf 9150512902146787754038) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 16845635616) (lf 1958091) (lf 1958091))) (node (node (lf 1677910037) (lf 3473789) (lf 7231871364596804927524) (lf 1677910037)) (node (lf 33538930286629) (lf 1080989262411497500) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 126457528238156) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 15235481688) (lf 958515) (lf 958515))) (node (node (lf 18144022470673) (lf 11543085061) (lf 18144022470673) (lf 18144022470673)) (node (lf 136901614280857) (lf 1080987063388209182) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709622493385) (lf 9371954907919625748556) (lf 123709622493385) (lf 123709622493385)) (node (lf 139105000063164) (lf 5903624714399380570126) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1646727) (lf 3506479) (lf 90169885884436) (lf 1646727)) (node (lf 3959775243) (lf 16912539772) (lf 3959775243) (lf 3959775243)) (node (lf 46734412128323) (lf 113261777895476) (lf 46734412128323) (lf 46734412128323)) (node (lf 1071983720075411622) (lf 1022421578950361108) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10805715087) (lf 3277145) (lf 7305631313796454940698) (lf 10805715087)) (node (lf 131403384938639) (lf 1008906378532012060) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124496039062568972) (lf 112162668904506) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501005) (lf 1130504672680280102) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563877013) (lf 98964972404764) (lf 8560118003799113007142) (lf 14563877013)) (node (lf 101716973625493) (lf 1080959575597105182) (lf 101716973625493) (lf 101716973625493)) (node (lf 8043744303020015894674) (lf 119860995244116) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131109) (lf 7969660049559096819724) (lf 8121131109) (lf 8121131109))) (node (node (lf 2885984291) (lf 1008901983103090734) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559963) (lf 117659287601196) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388194831515674) (lf 9150611998930776129622) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8389599329) (lf 6789095451536813932558) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 7305649321597894688782) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 12483338298) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570810909) (lf 9297978763947629002798) (lf 68723570810909) (lf 68723570810909)) (node (lf 139653010899150) (lf 9298276031209849946212) (lf 139653010899150) (lf 139653010899150))) (node (node (lf 10403045515) (lf 3309881) (lf 6789095455934860443670) (lf 10403045515)) (node (lf 90673421238059478307651596) (lf 1026937272199315540) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 9371909858729212428340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803273) (lf 16845553686) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161240211) (lf 3424615) (lf 6936714450018637217824) (lf 14161240211)) (node (lf 132503030849705) (lf 15033171996) (lf 132503030849705) (lf 132503030849705)) (node (lf 13893165199) (lf 9150539925943575281722) (lf 13893165199) (lf 13893165199)) (node (lf 7449927727) (lf 1022435875017654328) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143888236557) (lf 126452897726492) (lf 127555697705016) (lf 18143888236557)) (node (lf 105015777091763) (lf 14227767326) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104419557713788998) (lf 136354072559706) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66528440164409) (lf 7969714092754625363980) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 106501) (lf 3375389) (lf 108861181181966) (lf 106501)) (node (lf 8486322024707362447494) (lf 14227767301) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 69823216705591) (lf 126455514972206) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859747) (lf 1130511268005314572) (lf 1859747) (lf 1859747))) (node (node (lf 112711552868493) (lf 3260743) (lf 6936714444521079078934) (lf 112711552868493)) (node (lf 130304812884133) (lf 1144037459715145824) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512069) (lf 117659958689846) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 1044959918455324698) (lf 909355) (lf 909355))) (node (node (lf 47832447049751) (lf 3473779) (lf 7231979448788838760480) (lf 47832447049751)) (node (lf 12282405043) (lf 1080980466318344220) (lf 12282405043) (lf 12282405043)) (node (lf 16174915785) (lf 9371972912422530613306) (lf 16174915785) (lf 16174915785)) (node (lf 7584161841) (lf 12751495230) (lf 7584161841) (lf 7584161841))) (node (node (lf 34636831121431) (lf 112159246352414) (lf 34636831121431) (lf 34636831121431)) (node (lf 31339772813337) (lf 1008922871206674462) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769431) (lf 138553901154406) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040507) (lf 7969840193544191967244) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1630343) (lf 3227943) (lf 6125039689778361270292) (lf 1630343)) (node (lf 15637749927) (lf 15435874309) (lf 15637749927) (lf 15637749927)) (node (lf 139650796044462) (lf 9298239972726016966702) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731273252903) (lf 1022425976594284558) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 927820697673220230) (lf 3473749) (lf 8560145016600784257046) (lf 927820697673220230)) (node (lf 91277957943849737030778894) (lf 11543085084) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698520779) (lf 9371900852629469298742) (lf 14698520779) (lf 14698520779)) (node (lf 2056395) (lf 1022418281489170468) (lf 2056395) (lf 2056395))) (node (node (lf 2214797333) (lf 3383707) (lf 6936804524210208047140) (lf 2214797333)) (node (lf 93091568025198314593337380) (lf 1144046255204073500) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933395) (lf 139651667968076) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 5903597691702104670220) (lf 811091) (lf 811091))) (node (node (lf 10625473221738958618640) (lf 954857687928700972) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1116994424628641944) (lf 1144046255204073502) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 136903762026649) (lf 9371954909019137376334) (lf 136903762026649) (lf 136903762026649)) (node (lf 8523800687) (lf 81373390077966) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1646725) (lf 3260721) (lf 96766955749396) (lf 1646725)) (node (lf 12550774955) (lf 17046757502) (lf 12550774955) (lf 12550774955)) (node (lf 55531042086981) (lf 123157382692916) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 15234924564) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456909) (lf 3391835) (lf 91269800181786) (lf 11879456909)) (node (lf 8781442908838841073806) (lf 1144014369366392860) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980293) (lf 119859250413626) (lf 13758980293) (lf 13758980293)) (node (lf 16980517101) (lf 1022424878693253158) (lf 16980517101) (lf 16980517101))) (node (node (lf 1269787) (lf 229381) (lf 104464745218086) (lf 1269787)) (node (lf 828761849185206420) (lf 981883680853491742) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12544308436063486623812) (lf 131955623329876) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566549) (lf 5903633720499123699724) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476983971) (lf 12080021509) (lf 11476983971) (lf 11476983971)) (node (lf 105015911276699) (lf 126455380754476) (lf 105015911276699) (lf 105015911276699)) (node (lf 14698504347) (lf 9372026971011221946454) (lf 14698504347) (lf 14698504347)) (node (lf 3162371) (lf 7305604285601620901902) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 7010555459613533536270) (lf 1597573)) (node (lf 1368103) (lf 981886982408585274) (lf 1368103) (lf 1368103)) (node (lf 139100906021045) (lf 8264979110216524578862) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510288929) (lf 9298276037806919712880) (lf 6510288929) (lf 6510288929))) (node (node (lf 13624369291) (lf 3473723) (lf 7305604289999667413014) (lf 13624369291)) (node (lf 103915728511147) (lf 1144030862041055239) (lf 103915728511147) (lf 103915728511147)) (node (lf 7896134315035445444742) (lf 9298239976024551850036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855486620552901755048) (lf 1022407285701640218) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 29139004497941) (lf 3309929) (lf 91270202834976) (lf 29139004497941)) (node (lf 797232803100295312) (lf 16643981340) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 13893198023) (lf 9150548933142830039098) (lf 13893198023) (lf 13893198023)) (node (lf 16175194343) (lf 12349038648) (lf 16175194343) (lf 16175194343))) (node (node (lf 33537051025421) (lf 139646903238684) (lf 118759872987196) (lf 33537051025421)) (node (lf 101717107859607) (lf 15301640222) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 126458870415456) (lf 119311441748119) (lf 119311441748119)) (node (lf 8120901689) (lf 7010501415318493364236) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1155205) (lf 3359007) (lf 5903633724897170210836) (lf 1155205)) (node (lf 3288670247) (lf 14362386518) (lf 3288670247) (lf 3288670247)) (node (lf 34638307647519) (lf 139649654702126) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076773038304280644) (lf 16845471756) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 918828891447050372) (lf 3440973) (lf 6936768487716607623190) (lf 918828891447050372)) (node (lf 8707709976289488486564) (lf 1144039658604183652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646789) (lf 126456051843126) (lf 1646789) (lf 1646789)) (node (lf 109412288176133264657432618) (lf 1022418281220735008) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 118209782161559) (lf 3424633) (lf 7969876233336327274528) (lf 118209782161559)) (node (lf 12550856883) (lf 1008926169741606940) (lf 12550856883) (lf 12550856883)) (node (lf 16175079625) (lf 9372062984415078187066) (lf 16175079625) (lf 16175079625)) (node (lf 16175177961) (lf 15235317828) (lf 16175177961) (lf 16175177961))) (node (node (lf 34636696870927) (lf 119855827861534) (lf 34636696870927) (lf 34636696870927)) (node (lf 11511308765289750265880) (lf 1026938369496236062) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048106303450790821912) (lf 139654083887216) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2089211) (lf 8560145011103226118156) (lf 2089211) (lf 2089211)))) (node (node (node (lf 598033) (lf 3375405) (lf 7010483405318030360596) (lf 598033)) (node (lf 12416589993) (lf 16107217008) (lf 12416589993) (lf 12416589993)) (node (lf 13356277955) (lf 100067638165556) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 1044959917650018318) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187857) (lf 3408215) (lf 118757322850326) (lf 1187857)) (node (lf 105015240155303) (lf 1080959575597105180) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893197963) (lf 8486484158687564480566) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 1022425978070679588) (lf 1941613) (lf 1941613))) (node (node (lf 5972959257) (lf 3506559) (lf 107763145932836) (lf 5972959257)) (node (lf 103916265447603) (lf 11543085086) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698586323) (lf 123159127523406) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 7010402336126691033100) (lf 2056419) (lf 2056419))) (node (node (lf 10805772432) (lf 1135001673023848492) (lf 10805772432) (lf 10805772432)) (node (lf 32439015923739) (lf 98967589650476) (lf 32439015923739) (lf 32439015923739)) (node (lf 8265118743802991411352) (lf 8412724220483030745172) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 140204511707326) (lf 6789077437138304417806) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1384601) (lf 3424565) (lf 7231970434992514236436) (lf 1384601)) (node (lf 11745452171) (lf 981896878013235276) (lf 11745452171) (lf 11745452171)) (node (lf 117111747289283) (lf 136351522422836) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454227529) (lf 1022405086409916438) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1450129) (lf 3539291) (lf 7969822186842263846938) (lf 1450129)) (node (lf 1450033) (lf 981886979388424220) (lf 1450033) (lf 1450033)) (node (lf 13758931085) (lf 131953878499386) (lf 13758931085) (lf 13758931085)) (node (lf 15906676941) (lf 16845684774) (lf 15906676941) (lf 15906676941))) (node (node (lf 50029725442059) (lf 112159112134684) (lf 103365904662576) (lf 50029725442059)) (node (lf 31339772796951) (lf 1116992771199516702) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308436063486509076) (lf 119861129461846) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7852433461) (lf 5903651734897633214476) (lf 7852433461) (lf 7852433461))) (node (node (lf 55528894275619) (lf 954862085975212084) (lf 55528894275619) (lf 55528894275619)) (node (lf 9224227824150619963546) (lf 139649520484396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101288655) (lf 9298239996915272777818) (lf 15101288655) (lf 15101288655)) (node (lf 3416479) (lf 6125039686479826386958) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3178761) (lf 7231844330904412749838) (lf 286725)) (node (lf 88255274414894044227608580) (lf 1144013270325116980) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 33539064504349) (lf 98967723868206) (lf 33539064504349) (lf 33539064504349)) (node (lf 14698602703) (lf 9371972933313251541088) (lf 14698602703) (lf 14698602703))) (node (node (lf 1006739467) (lf 3424567) (lf 8560145015501272629268) (lf 1006739467)) (node (lf 33538124898341) (lf 1117004866700378188) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412634141899923931268) (lf 9298077846437966217268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 792716006044074006) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403094675) (lf 3391845) (lf 103364428267546) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 1135009369000722460) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1504262753983479822) (lf 8412634134196832010298) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 9298240007367613317292) (lf 1022435874480783408) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 102264984453258) (lf 116557292929052) (lf 103366441533496) (lf 102264984453258)) (node (lf 30239992635415) (lf 1008908577555300382) (lf 30239992635415) (lf 30239992635415)) (node (lf 118761551708308) (lf 136353804124246) (lf 118761551708308) (lf 118761551708308)) (node (lf 8523800679) (lf 84671790792716) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335435) (lf 3227925) (lf 7969822180245194080270) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 13690830853) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138551150198964) (lf 112161863598126) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101272225) (lf 1022405085738827788) (lf 15101272225) (lf 15101272225))) (node (node (lf 42333143965709) (lf 3162431) (lf 6936696430122569564182) (lf 42333143965709)) (node (lf 103915728511141) (lf 1144031962157006934) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646665) (lf 8264979114614571089974) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 1022421579353014298) (lf 893027) (lf 893027))) (node (node (lf 117110136283283) (lf 3506539) (lf 6936804522011184791584) (lf 117110136283283)) (node (lf 1466419) (lf 1144026463994478620) (lf 1466419) (lf 1466419)) (node (lf 16174932173) (lf 8855419042361449857082) (lf 16174932173) (lf 16174932173)) (node (lf 16040911055) (lf 1022435875286089788) (lf 16040911055) (lf 16040911055))) (node (node (lf 10478020867438799962132) (lf 100064618266654) (lf 8560262132181328658494) (lf 10478020867438799962132)) (node (lf 855785096552530086) (lf 17046683678) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 118211661586583) (lf 126459138850916) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712007864) (lf 7231916387398939181068) (lf 16712007864) (lf 16712007864)))) (node (node (node (lf 122887) (lf 3244321) (lf 6493947549655459119124) (lf 122887)) (node (lf 7046766629) (lf 15033171973) (lf 7046766629) (lf 7046766629)) (node (lf 105015911309487) (lf 9298086850338686091310) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307766132901) (lf 1022407284896333838) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81604190059559036492267526) (lf 3440975) (lf 6936804516513626652694) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 1144052852743716988) (lf 1433647) (lf 1433647)) (node (lf 15638143177) (lf 8265060179407863906358) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 972865487086747680) (lf 1941675) (lf 1941675))) (node (node (lf 963870386017198214) (lf 3391869) (lf 6789149506826970382372) (lf 963870386017198214)) (node (lf 6863008549520194945170) (lf 1080987063388209180) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1080987069697327248) (lf 119860458373196) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 974965) (lf 16845946950) (lf 974965) (lf 974965))) (node (node (lf 10551816850382935736334) (lf 138547391594526) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 136901614297257) (lf 1135026961187029022) (lf 136901614297257) (lf 136901614297257)) (node (lf 136904298930391) (lf 8412697194487219961932) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389500989) (lf 127552744914956) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1187975) (lf 3408175) (lf 6493992585651732906004) (lf 1187975)) (node (lf 3959791659) (lf 16644104312) (lf 3959791659) (lf 3959791659)) (node (lf 14161633475) (lf 8855274923874838855732) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166999206) (lf 1022408384810631188) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288473613) (lf 3178841) (lf 6936696432321592819738) (lf 3288473613)) (node (lf 105015105904807) (lf 1144013269854748700) (lf 105015105904807) (lf 105015105904807)) (node (lf 42336231399437) (lf 8486529194683838267446) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 1022413883576811558) (lf 8389501029) (lf 8389501029))) (node (node (lf 14563877015) (lf 8925724700) (lf 7010591501604692099110) (lf 14563877015)) (node (lf 99517816152213) (lf 954858784151683102) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 138552290541646) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 6936642381429482881036) (lf 1728691) (lf 1728691))) (node (node (lf 123156108083344) (lf 963865986695086126) (lf 123156108083344) (lf 123156108083344)) (node (lf 94905178124557991190806554) (lf 112161729380396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1558312547387064394) (lf 9372062998708729348180) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 8523817057) (lf 82472901722126) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 286731) (lf 3293449) (lf 8560009904213916385294) (lf 286731)) (node (lf 125905692598437) (lf 1135007170716205110) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570860061) (lf 6863008546213539004462) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144037465285902542) (lf 9150621013826612281444) (lf 1144037465285902542) (lf 1144037465285902542))) (node (node (lf 10403029131) (lf 3211577) (lf 127553281785876) (lf 10403029131)) (node (lf 33538124849165) (lf 1144027564110495822) (lf 33538124849165) (lf 33538124849165)) (node (lf 1630279) (lf 9298113875234985246772) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 972859989528608790) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12013723795) (lf 3539301) (lf 108861986488346) (lf 12013723795)) (node (lf 97318524526761) (lf 14227767324) (lf 97318524526761) (lf 97318524526761)) (node (lf 1695947) (lf 9298086856935755857978) (lf 1695947) (lf 1695947)) (node (lf 7584210991) (lf 1022420481854636088) (lf 7584210991) (lf 7584210991))) (node (node (lf 981886983751221386) (lf 125351036682247) (lf 8560145035292481929272) (lf 981886983751221386)) (node (lf 93696104703966975552176150) (lf 1144016568389681182) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 125358956118106) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 6936696424625011425292) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597603) (lf 3277079) (lf 7969849201842958352398) (lf 1597603)) (node (lf 6715398561535624495238) (lf 13825064965) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564735) (lf 119858445107246) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 1022418279878557708) (lf 1876195) (lf 1876195))) (node (node (lf 81000834017446539126980612) (lf 3293509) (lf 7969714098252183502870) (lf 81000834017446539126980612)) (node (lf 130304812916909) (lf 1135026961791287386) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973286981) (lf 112162400469046) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 1022435873004388378) (lf 909411) (lf 909411))) (node (node (lf 954862087049461892) (lf 3359091) (lf 7231970441589584003104) (lf 954862087049461892)) (node (lf 3959873587) (lf 963886874261880860) (lf 3959873587) (lf 3959873587)) (node (lf 15101190289) (lf 9298167921729048674362) (lf 15101190289) (lf 15101190289)) (node (lf 16040714415) (lf 1130531062436134972) (lf 16040714415) (lf 16040714415))) (node (node (lf 18144022454287) (lf 1089566) (lf 118760544075846) (lf 18144022454287)) (node (lf 855784546461073558) (lf 1080976068271767582) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348821) (lf 139653278580836) (lf 53332287348821) (lf 53332287348821)) (node (lf 136904768684216) (lf 101164465455116) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1171591) (lf 3227941) (lf 7969687075554907602964) (lf 1171591)) (node (lf 11342766245) (lf 15301640197) (lf 11342766245) (lf 11342766245)) (node (lf 105015844192430) (lf 8412697177994545545262) (lf 105015844192430) (lf 105015844192430)) (node (lf 1044961022799544484) (lf 828740403405979662) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 96216999387275) (lf 3375445) (lf 7010609507207108591638) (lf 96216999387275)) (node (lf 34637770711055) (lf 126450682544156) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107553867) (lf 9298086854736732602422) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 1044959918857977888) (lf 1958059) (lf 1958059))) (node (node (lf 2214797335) (lf 3506557) (lf 6936768495413189017636) (lf 2214797335)) (node (lf 33538930286613) (lf 1144039658134208540) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839167571) (lf 131955086458956) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 1044959922616074328) (lf 974947) (lf 974947))) (node (node (lf 53328528793629) (lf 11543814188) (lf 53328528793629) (lf 53328528793629)) (node (lf 833265998702641304) (lf 1117018059967332382) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 136904298930389) (lf 9371972922318135263308) (lf 136904298930389) (lf 136904298930389)) (node (lf 16980590780) (lf 6493920524759159963662) (lf 16980590780) (lf 16980590780)))) (node (node (node (lf 1187973) (lf 3522863) (lf 7010510426915794632724) (lf 1187973)) (node (lf 90067113590792198824411146) (lf 17046683653) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 55530505150531) (lf 116560312827956) (lf 55530505150531) (lf 55530505150531)) (node (lf 1908841) (lf 1130511268542185492) (lf 1908841) (lf 1908841))) (node (node (lf 11879456911) (lf 3293529) (lf 7969714100451206758426) (lf 11879456911)) (node (lf 131404458745999) (lf 1080963973643681820) (lf 131404458745999) (lf 131404458745999)) (node (lf 1495254455082893324) (lf 113262180548666) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8389500973) (lf 1130506871703568422) (lf 8389500973) (lf 8389500973))) (node (node (lf 12416458905) (lf 98965106622492) (lf 7010609516003201613862) (lf 12416458905)) (node (lf 103915996881045) (lf 1116988373152940062) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 123159530176596) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 81373255860236) (lf 8121131093) (lf 8121131093))) (node (node (lf 11208532131) (lf 1116988374025961518) (lf 11208532131) (lf 11208532131)) (node (lf 103916399648923) (lf 119858310889516) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388194831515674) (lf 9150621006130030886998) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8389533793) (lf 6936669404126758780942) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 8560027918612425900046) (lf 1138821)) (node (lf 8412526037914533249156) (lf 12483354682) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570745373) (lf 102266258800686) (lf 68723570745373) (lf 68723570745373)) (node (lf 139653010866382) (lf 9372063007504822370404) (lf 139653010866382) (lf 139653010866382))) (node (node (lf 11476787339) (lf 3359035) (lf 6936669408524805292054) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 1035944471454072916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118211393151171) (lf 8486484157588052852788) (lf 118211393151171) (lf 118211393151171)) (node (lf 136905372803241) (lf 1044959918186889238) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7748434236364146507923) (lf 3457383) (lf 7010501426313609642016) (lf 7748434236364146507923)) (node (lf 132503030849681) (lf 15301640220) (lf 132503030849681) (lf 132503030849681)) (node (lf 1958095) (lf 9371900854828492554298) (lf 1958095) (lf 1958095)) (node (lf 8523735119) (lf 972878682836893752) (lf 8523735119) (lf 8523735119))) (node (node (lf 33537319477275) (lf 131948911755271) (lf 104466221613116) (lf 33537319477275)) (node (lf 101717107957911) (lf 14362001438) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104419557713788950) (lf 138553095848026) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131097) (lf 87970325725196) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 172037) (lf 3473693) (lf 118756785979406) (lf 172037)) (node (lf 8486322024707295297670) (lf 14228168788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 34638576082975) (lf 131953073193006) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876069) (lf 1022425976460066828) (lf 1876069) (lf 1876069))) (node (node (lf 774698310208405636) (lf 3342663) (lf 90170020102166) (lf 774698310208405636)) (node (lf 130303739076749) (lf 1035953267547095140) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646791) (lf 119858981978166) (lf 1646791) (lf 1646791)) (node (lf 811083) (lf 1022407286104293408) (lf 811083) (lf 811083))) (node (node (lf 84022336846697872777953286) (lf 3506547) (lf 7969849211738563002400) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 1144030862041055260) (lf 12550840499) (lf 12550840499)) (node (lf 16175079629) (lf 9298239979323086733370) (lf 16175079629) (lf 16175079629)) (node (lf 16175194345) (lf 16845881406) (lf 16175194345) (lf 16175194345))) (node (node (lf 34636831121423) (lf 113258757996574) (lf 34636831121423) (lf 34636831121423)) (node (lf 66524279136309) (lf 1117009263874179102) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769429) (lf 139653412798566) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007707) (lf 103363488743436) (lf 1007707) (lf 1007707)))) (node (node (node (lf 204805) (lf 3260711) (lf 6493974571253223391252) (lf 204805)) (node (lf 11879653541) (lf 15436128358) (lf 11879653541) (lf 11879653541)) (node (lf 139650796011694) (lf 9372026949020989390894) (lf 139650796011694) (lf 139650796011694)) (node (lf 108203214782563847118798918) (lf 1022435872199081998) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7600842263877932630150) (lf 3490133) (lf 7969876227838769135638) (lf 7600842263877932630150)) (node (lf 97318524510375) (lf 954857684640038940) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980235) (lf 9150548930943806783542) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 1022420480512458788) (lf 2056363) (lf 2056363))) (node (node (lf 3825410069) (lf 3408255) (lf 101166076067876) (lf 3825410069)) (node (lf 93091568025198314593337364) (lf 1135043453861691420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107619411) (lf 116562057658446) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 6051171644292049518604) (lf 811059) (lf 811059))) (node (node (lf 87046200935750735069642768) (lf 1008900883457245228) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1116994424494424216) (lf 1135043453861691422) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930377) (lf 9298239990318203011150) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523800639) (lf 5682272792713718054926) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1253521) (lf 3309873) (lf 7010591491709087449108) (lf 1253521)) (node (lf 11611234443) (lf 927853682350473292) (lf 11611234443) (lf 11611234443)) (node (lf 97926090784102505085681668) (lf 125356405981236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498665) (lf 16845537300) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187981) (lf 3440987) (lf 6936768489915630878746) (lf 1187981)) (node (lf 8781505959783715651726) (lf 12482723868) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980237) (lf 123157785346106) (lf 13758980237) (lf 13758980237)) (node (lf 16175177933) (lf 1022425978204897318) (lf 16175177933) (lf 16175177933))) (node (node (lf 32437673631771) (lf 1089564) (lf 127554489745446) (lf 32437673631771)) (node (lf 846776247694688404) (lf 1080962874132037662) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12544182333624451366932) (lf 136353669906516) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8389566517) (lf 6124994649384040972300) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013854883) (lf 12080685108) (lf 12013854883) (lf 12013854883)) (node (lf 105015911211163) (lf 131952938975276) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 9298276023513268551766) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 7969687072256372719630) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 96766553096206) (lf 1138823)) (node (lf 56628540153895) (lf 1008908580172857402) (lf 56628540153895) (lf 56628540153895)) (node (lf 139100906021037) (lf 8412553062806469427246) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556769312) (lf 9372081032898448162936) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 7453250302387237781643) (lf 3506491) (lf 84672461881366) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 981902375571374166) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486430125394151096454) (lf 9372080995515052818484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150634525732254580904) (lf 1022408385213284378) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46732801187861) (lf 3359083) (lf 6936768493214165762080) (lf 46732801187861)) (node (lf 1080961229026328744) (lf 16912449564) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 13893197967) (lf 9298122885732774887482) (lf 13893197967) (lf 13893197967)) (node (lf 17114734831) (lf 16845832248) (lf 17114734831) (lf 17114734831))) (node (node (lf 18143888187405) (lf 139647037456412) (lf 8560262131081817030716) (lf 18143888187405)) (node (lf 105015642841255) (lf 15435874334) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564384967) (lf 131956428636256) (lf 14564384967) (lf 14564384967)) (node (lf 66527500640313) (lf 90169349013516) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1220741) (lf 3408159) (lf 6789077440436839301140) (lf 1220741)) (node (lf 3825541159) (lf 14362402902) (lf 3825541159) (lf 3825541159)) (node (lf 69823216672815) (lf 8043699246124900122670) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280612) (lf 1044959917515800588) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 918828891648401540) (lf 3457357) (lf 7010555464011580047382) (lf 918828891648401540)) (node (lf 8707655931444491223180) (lf 1144039658738401380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270277) (lf 131953610063926) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 1022420480244023328) (lf 1958125) (lf 1958125))) (node (node (lf 118209782145171) (lf 3449251) (lf 107762877497376) (lf 118209782145171)) (node (lf 12282388643) (lf 1080983764853276700) (lf 12282388643) (lf 12282388643)) (node (lf 16175079569) (lf 9372080998813587701818) (lf 16175079569) (lf 16175079569)) (node (lf 132507057856689) (lf 16845930564) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 34636696838159) (lf 123154362794014) (lf 34636696838159) (lf 34636696838159)) (node (lf 11511308765289616048152) (lf 1080981565829988382) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297584074776) (lf 138555109113976) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056411) (lf 107761535320076) (lf 2056411) (lf 2056411)))) (node (node (node (lf 335897) (lf 3440941) (lf 7231844334202947633172) (lf 335897)) (node (lf 15637815465) (lf 16107044871) (lf 15637815465) (lf 15637815465)) (node (lf 13624713411) (lf 8043600170231632674868) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 1022399588717477908) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1140973581) (lf 3424599) (lf 127553416003606) (lf 1140973581)) (node (lf 97318524477583) (lf 12080021532) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698504387) (lf 9150566945342316298294) (lf 14698504387) (lf 14698504387)) (node (lf 7584194661) (lf 1022435873675477028) (lf 7584194661) (lf 7584194661))) (node (node (lf 5973155865) (lf 3539327) (lf 108862657576996) (lf 5973155865)) (node (lf 101716973740197) (lf 1080958476085461022) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916739) (lf 125358150811726) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 78074720927756) (lf 2056403) (lf 2056403))) (node (node (lf 123156108083344) (lf 810743599364210734) (lf 123156108083344) (lf 123156108083344)) (node (lf 94905178124558541550665770) (lf 100067101294636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150593986187843240088) (lf 8486511196778003169364) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 8523849849) (lf 6936651389728249266190) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1646745) (lf 3473717) (lf 103364025614356) (lf 1646745)) (node (lf 12550758563) (lf 1008918475643289676) (lf 12550758563) (lf 12550758563)) (node (lf 125908377182403) (lf 138550545711156) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227497) (lf 1022407285433204758) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1543675923) (lf 3318163) (lf 101165404979226) (lf 1543675923)) (node (lf 62125695688749) (lf 1008908577555300380) (lf 62125695688749) (lf 62125695688749)) (node (lf 15906480269) (lf 136351925076026) (lf 15906480269) (lf 15906480269)) (node (lf 15906676909) (lf 1044959919260631078) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738724379) (lf 112159246352412) (lf 104465416306736) (lf 50031738724379)) (node (lf 34638441930791) (lf 1135007169977434142) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307530437) (lf 123159664394326) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523817079) (lf 6493947545257412608012) (lf 8523817079) (lf 8523817079))) (node (node (lf 55528894341157) (lf 963869285229969460) (lf 55528894341157) (lf 55528894341157)) (node (lf 9224218816401005428890) (lf 8265060173910305767468) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114603739) (lf 9372026973210245202010) (lf 17114603739) (lf 17114603739)) (node (lf 3449251) (lf 6493974567954688507918) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3211529) (lf 7305631307199385174030) (lf 548869)) (node (lf 99517413499043) (lf 12214902838) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570860085) (lf 7527082325669036064814) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114554583) (lf 8855473106447699329120) (lf 17114554583) (lf 17114554583))) (node (node (lf 1812045835) (lf 3473719) (lf 107762072190996) (lf 1812045835)) (node (lf 33538393350181) (lf 1135019265209892940) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412670170696942895236) (lf 9371864822732938641460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404841) (lf 1022418280549646358) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013707411) (lf 3424613) (lf 7969849208440028119066) (lf 12013707411)) (node (lf 11216124826914795126824) (lf 1144016568389681180) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1504262753983447054) (lf 8043708259921224646714) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 1957999) (lf 15235153968) (lf 1957999) (lf 1957999))) (node (node (lf 119857170497674) (lf 117656670355484) (lf 8560136028093227171896) (lf 119857170497674)) (node (lf 34638307581975) (lf 1080966172666970142) (lf 34638307581975) (lf 34638307581975)) (node (lf 972894631594852500) (lf 138552827412566) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800663) (lf 6051252709085342334988) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597579) (lf 3277077) (lf 101164599672846) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 13691297868) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 138551150198956) (lf 113261375242286) (lf 138551150198956) (lf 138551150198956)) (node (lf 827491) (lf 1022407284762116108) (lf 827491) (lf 827491))) (node (node (lf 42334217805837) (lf 3350935) (lf 7010483406417541988374) (lf 42334217805837)) (node (lf 97318390243469) (lf 1008926172358901850) (lf 97318390243469) (lf 97318390243469)) (node (lf 4899528773) (lf 9150422830154240180278) (lf 4899528773) (lf 4899528773)) (node (lf 1007725) (lf 1130507970409906202) (lf 1007725) (lf 1007725))) (node (node (lf 117110136316053) (lf 3539307) (lf 7010591498306157215776) (lf 117110136316053)) (node (lf 3691421747) (lf 954876376337989660) (lf 3691421747) (lf 3691421747)) (node (lf 13893214353) (lf 9150566947541339553850) (lf 13893214353) (lf 13893214353)) (node (lf 16040911023) (lf 15235252284) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478020867438799962124) (lf 102263507337246) (lf 127556100358206) (lf 10478020867438799962124)) (node (lf 855785096552530070) (lf 927853678659469342) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14430036119) (lf 131956697071716) (lf 14430036119) (lf 14430036119)) (node (lf 16711876792) (lf 96766418878476) (lf 16711876792) (lf 16711876792)))) (node (node (node (lf 188423) (lf 3277089) (lf 6936669407425293664276) (lf 188423)) (node (lf 3825606697) (lf 15033475168) (lf 3825606697) (lf 3825606697)) (node (lf 140200551866551) (lf 8412670156396781273134) (lf 140200551866551) (lf 140200551866551)) (node (lf 1062977070778040516) (lf 1022408384407977998) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 81605370651179753903570950) (lf 3457359) (lf 7010591492808599076886) (lf 81605370651179753903570950)) (node (lf 34637904994343) (lf 1144052852877934716) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 9298077847537477845046) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 1022435873407041568) (lf 1958115) (lf 1958115))) (node (node (lf 963870385950048390) (lf 3416479) (lf 6936723459416915230756) (lf 963870385950048390)) (node (lf 1482805) (lf 1117015860944044060) (lf 1482805) (lf 1482805)) (node (lf 1080987069697294480) (lf 123158993305676) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 958563) (lf 1044959921408114758) (lf 958563) (lf 958563))) (node (node (lf 1318945) (lf 783720902088310828) (lf 1318945) (lf 1318945)) (node (lf 136901614297241) (lf 1144034160575987742) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903762043081) (lf 8412724216084984234060) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020088513050675347516) (lf 5534689832924518449166) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1253511) (lf 3440943) (lf 6936714443421567451156) (lf 1253511)) (node (lf 3959808043) (lf 16912449541) (lf 3959808043) (lf 3959808043)) (node (lf 8338874188302428700867) (lf 9371783757939645825076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8781695141208057757862) (lf 1022418280415428628) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288604689) (lf 3211609) (lf 7010483408616565243930) (lf 3288604689)) (node (lf 105015105904783) (lf 837769590141796380) (lf 105015105904783) (lf 105015105904783)) (node (lf 1495254455082893380) (lf 9372062982216054931510) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7315693645) (lf 1130500274633703462) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805780629) (lf 9059942428) (lf 7231952430489609371686) (lf 10805780629)) (node (lf 103916265447589) (lf 963865983540641822) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569923) (lf 139651802185806) (lf 14698569923) (lf 14698569923)) (node (lf 137454121795762) (lf 7010429357724455305228) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 1335331) (lf 981880385204600878) (lf 1335331) (lf 1335331)) (node (lf 105016045559987) (lf 113261241024556) (lf 105016045559987) (lf 105016045559987)) (node (lf 1558312547387064346) (lf 9372081013107238862932) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 8523751521) (lf 5903651735997144842254) (lf 8523751521) (lf 8523751521))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 6125057700878335901710) (lf 286739)) (node (lf 125906229502117) (lf 1144014369970962486) (lf 125906229502117) (lf 125906229502117)) (node (lf 33538661785629) (lf 100067235512366) (lf 33538661785629) (lf 33538661785629)) (node (lf 123159933796558) (lf 9298194966416557129828) (lf 123159933796558) (lf 123159933796558))) (node (node (lf 11476770955) (lf 3227961) (lf 5903651740395191353366) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 981901275925528660) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 56630687948871) (lf 9371900851529957670964) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899593) (lf 1022435872735952918) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161207443) (lf 3359079) (lf 118757591285786) (lf 14161207443)) (node (lf 97318524526737) (lf 14362001436) (lf 97318524526737) (lf 97318524526737)) (node (lf 13893197967) (lf 9371873833230728282170) (lf 13893197967) (lf 13893197967)) (node (lf 8523735143) (lf 1022421581366280248) (lf 8523735143) (lf 8523735143))) (node (node (lf 981886983751221386) (lf 125353386082332) (lf 107764488110136) (lf 981886983751221386)) (node (lf 93696104730989123407757334) (lf 13690830878) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 126458467762266) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 7010483400919983849484) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7158066364012550996100) (lf 3293463) (lf 104463134605326) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 13825515598) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 34638576148527) (lf 123156980039726) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892579) (lf 1022420478901846028) (lf 1892579) (lf 1892579))) (node (node (lf 81000834017453136398098436) (lf 3342661) (lf 87970996813846) (lf 81000834017453136398098436)) (node (lf 130304007577741) (lf 1144034161180262490) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028805) (lf 113261912113206) (lf 7047028805) (lf 7047028805)) (node (lf 1007727) (lf 15234973722) (lf 1007727) (lf 1007727))) (node (node (lf 954862087250813060) (lf 3391859) (lf 7969840204539308245024) (lf 954862087250813060)) (node (lf 3691405347) (lf 1026937269984591900) (lf 3691405347) (lf 3691405347)) (node (lf 16174932113) (lf 9371954898024021098554) (lf 16174932113) (lf 16174932113)) (node (lf 1974385) (lf 972881979761164350) (lf 1974385) (lf 1974385))) (node (node (lf 34636831121435) (lf 245767) (lf 127557845188696) (lf 34636831121435)) (node (lf 1515577) (lf 1117004865827602462) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 131956831289446) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056315) (lf 8560117989505461846028) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1237127) (lf 3309861) (lf 84672327663636) (lf 1237127)) (node (lf 11879653543) (lf 15301910628) (lf 11879653543) (lf 11879653543)) (node (lf 1144019321196298414) (lf 8855419035764380090414) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1062975421309026468) (lf 1022418280012775438) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 113811198697611) (lf 3391829) (lf 103364159832086) (lf 113811198697611)) (node (lf 91277957943850287122169894) (lf 131948911771676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893214411) (lf 8265096208204882935862) (lf 13893214411) (lf 13893214411)) (node (lf 1859787) (lf 1022408385884373028) (lf 1859787) (lf 1859787))) (node (node (lf 3825410071) (lf 3539325) (lf 7231916400593078714404) (lf 3825410071)) (node (lf 31339638464533) (lf 1080990361923141660) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107603027) (lf 136353133035596) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 15571116136) (lf 974931) (lf 974931))) (node (node (lf 53328528777241) (lf 11543830572) (lf 53328528777241) (lf 53328528777241)) (node (lf 1116994424628740264) (lf 1080990361923141662) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 123709622493337) (lf 8043744299713359953998) (lf 123709622493337) (lf 123709622493337)) (node (lf 139105000063164) (lf 6789068429939049660430) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1253509) (lf 3211569) (lf 91269397528596) (lf 1253509)) (node (lf 11745468587) (lf 17046741118) (lf 11745468587) (lf 11745468587)) (node (lf 55530505183301) (lf 117659824472116) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 1022425976996937748) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187983) (lf 3342681) (lf 87971265249306) (lf 1187983)) (node (lf 7010555477762724118670) (lf 1116992771199516700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124496039062568972) (lf 116560715481146) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315497005) (lf 1022421580158320678) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563942553) (lf 100064484048924) (lf 103365233573926) (lf 14563942553)) (node (lf 846777897163571364) (lf 1135002771930857502) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48933972254741) (lf 125358553464916) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131061) (lf 8559955859918876213260) (lf 8121131061) (lf 8121131061))) (node (node (lf 11476967587) (lf 1135002772669693998) (lf 11476967587) (lf 11476967587)) (node (lf 103916399583387) (lf 123156845821996) (lf 103916399583387) (lf 103916399583387)) (node (lf 14698569931) (lf 9150666042126304673878) (lf 14698569931) (lf 14698569931)) (node (lf 8121098337) (lf 7010456380421731205134) (lf 8121098337) (lf 8121098337))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 91268994875406) (lf 1204357)) (node (lf 8412526040113556504708) (lf 918836587491065914) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11658617006051033448476) (lf 7600896323561772761134) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 139652608213198) (lf 9298240003512342544486) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 13624270987) (lf 3391803) (lf 7010456384819777716246) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 1117009264746889300) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127008023044291) (lf 9298185932829023305780) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052579048063176) (lf 1022405086678351898) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1220629) (lf 3506535) (lf 7231862355198526914592) (lf 1220629)) (node (lf 132503030833321) (lf 15435874332) (lf 132503030833321) (lf 132503030833321)) (node (lf 1695887) (lf 8043744288718243676218) (lf 1695887) (lf 1695887)) (node (lf 8523735087) (lf 12348842040) (lf 8523735087) (lf 8523735087))) (node (node (lf 15944730714125) (lf 136348368306204) (lf 107764756545596) (lf 15944730714125)) (node (lf 105015777091751) (lf 14630469662) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419007622332438) (lf 139652607492186) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121032793) (lf 6493992581253686394892) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 303109) (lf 3490077) (lf 127552879132686) (lf 303109)) (node (lf 1384489) (lf 14228185172) (lf 1384489) (lf 1384489)) (node (lf 69823216705583) (lf 136351119769646) (lf 69823216705583) (lf 69823216705583)) (node (lf 59930430971941) (lf 1022435872064864268) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 918813498284261508) (lf 3375437) (lf 7305658333195195957270) (lf 918813498284261508)) (node (lf 130304812884109) (lf 1035953267681312868) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564270279) (lf 123157516910646) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 1022408385615937568) (lf 811051) (lf 811051))) (node (node (lf 84023517438318590189256710) (lf 3539315) (lf 104464342564896) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 1026938369496236060) (lf 12148170915) (lf 12148170915)) (node (lf 15101173905) (lf 9372026955618059157562) (lf 15101173905) (lf 15101173905)) (node (lf 132507192074417) (lf 1044959920871243838) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 17044242358287) (lf 116557292929054) (lf 17044242358287) (lf 17044242358287)) (node (lf 11511025036863824265240) (lf 1135023662652096542) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426865737) (lf 136355548954736) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007675) (lf 7231979437793722482700) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598021) (lf 3309863) (lf 6789122476433113088020) (lf 598021)) (node (lf 12416524453) (lf 15436144742) (lf 12416524453) (lf 12416524453)) (node (lf 1144019321196298414) (lf 9298276001523035996206) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 108203214782563847118798886) (lf 9530269710) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 927837190414786694) (lf 3539285) (lf 107762206408726) (lf 927837190414786694)) (node (lf 105015240155307) (lf 1144008871808172060) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893198019) (lf 9298122883533751631926) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 1022421580024102948) (lf 1663147) (lf 1663147))) (node (node (lf 5972893717) (lf 3441023) (lf 7010609514903689986084) (lf 5972893717)) (node (lf 93091568025196665124454420) (lf 1144050653250650140) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107586627) (lf 117661569302606) (lf 6107586627) (lf 6107586627)) (node (lf 679987) (lf 6124958620587021942796) (lf 679987) (lf 679987))) (node (node (lf 10625756950164884619280) (lf 1026915281966759980) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1531963) (lf 1144050653250650142) (lf 1531963) (lf 1531963)) (node (lf 136904298930329) (lf 9298122900026426048596) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544902529086) (lf 5903633721598635327502) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1384593) (lf 3375413) (lf 101165002326036) (lf 1384593)) (node (lf 11745452195) (lf 954875280114745420) (lf 11745452195) (lf 11745452195)) (node (lf 97926681115941660810297348) (lf 126455917625396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 1044959918052671508) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879587985) (lf 3473755) (lf 96767358402586) (lf 11879587985)) (node (lf 8781505959783715618958) (lf 954865381221548060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 125356808634426) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177901) (lf 1022435873809694758) (lf 16175177901) (lf 16175177901))) (node (node (lf 50029859676187) (lf 229383) (lf 7969822198936891752496) (lf 50029859676187)) (node (lf 846777897163456660) (lf 837769590141796382) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12544308436063486623764) (lf 138552693194836) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852564565) (lf 7010438364923710062604) (lf 7852564565) (lf 7852564565))) (node (node (lf 8338730055520019054755) (lf 12080701492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9224227824150620029098) (lf 136350985551916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126020317460381850) (lf 9372062999808240975958) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227907) (lf 84671925010446) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 8560081961807954444302) (lf 1204359)) (node (lf 56628540203047) (lf 1135009369605242938) (lf 56628540203047) (lf 56628540203047)) (node (lf 139100905971885) (lf 8855274920576303972398) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843417) (lf 1022395190134030348) (lf 1843417) (lf 1843417))) (node (node (lf 1155085) (lf 3522875) (lf 6125039690877872898070) (lf 1155085)) (node (lf 103915460059301) (lf 1008923973335646294) (lf 103915460059301) (lf 103915460059301)) (node (lf 8486466154191170060422) (lf 102266795671606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579047833768) (lf 1022413882771505178) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 83418980732527781374738436) (lf 3391851) (lf 7010555469509138186272) (lf 83418980732527781374738436)) (node (lf 1080961229026328720) (lf 17046683676) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16040714439) (lf 9371909862027747311674) (lf 16040714439) (lf 16040714439)) (node (lf 16175194319) (lf 1044959920468590648) (lf 16175194319) (lf 16175194319))) (node (node (lf 33537319477269) (lf 94567060045854) (lf 127555966140476) (lf 33537319477269)) (node (lf 105015642841239) (lf 16107044894) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384919) (lf 136354475212896) (lf 14564384919) (lf 14564384919)) (node (lf 113643491687329514818043960) (lf 7231871351402665394188) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1351813) (lf 3490079) (lf 7969669061156398088212) (lf 1351813)) (node (lf 7046766631) (lf 14630469637) (lf 7046766631) (lf 7046766631)) (node (lf 69823216672799) (lf 7896134300734210031662) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598382910851810972958756) (lf 1022399588314824718) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1171471) (lf 3490125) (lf 7969786155846221561878) (lf 1171471)) (node (lf 8707709976289488486540) (lf 1135033558861054054) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012101) (lf 136351656640566) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 1022421579755667488) (lf 1941731) (lf 1941731))) (node (node (lf 819738705199775878) (lf 3187075) (lf 108862389141536) (lf 819738705199775878)) (node (lf 12282388627) (lf 1144034160575987740) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069697327304) (lf 113263388508236) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16175177905) (lf 1044959921273897028) (lf 16175177905) (lf 16175177905))) (node (node (lf 10551816850933027127318) (lf 125353386082334) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 101717107974313) (lf 1008926169741606942) (lf 101717107974313) (lf 101717107974313)) (node (lf 103972048137830297449857048) (lf 139654620758136) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056379) (lf 108861046964236) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598057) (lf 3457325) (lf 7969714097152671875092) (lf 598057)) (node (lf 15637881001) (lf 16107233392) (lf 15637881001) (lf 15637881001)) (node (lf 14161584323) (lf 8412535051706494795828) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 1022401787740766228) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731791) (lf 3473751) (lf 6125039693076896153626) (lf 2214731791)) (node (lf 131403519221927) (lf 954862082686615580) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698504331) (lf 9371927874227233570870) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 15235055652) (lf 8389533805) (lf 8389533805))) (node (node (lf 10268893333) (lf 3309953) (lf 127554355527716) (lf 10268893333)) (node (lf 101716973740181) (lf 819750793317302302) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916691) (lf 126457662455886) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 5682263784414951669772) (lf 2056371) (lf 2056371))) (node (node (lf 15033704600) (lf 11678031918) (lf 15033704600) (lf 15033704600)) (node (lf 94905178124558541550665754) (lf 8043600165833586163756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150593986187843141784) (lf 9371954912317672259668) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8523849841) (lf 7010438366023221690382) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1646761) (lf 3522869) (lf 8560136008302017871892) (lf 1646761)) (node (lf 12550758539) (lf 1008918473160097799) (lf 12550758539) (lf 12550758539)) (node (lf 117111747322053) (lf 139650057355316) (lf 117111747322053) (lf 117111747322053)) (node (lf 108807751456828358694338600) (lf 1022408384944848918) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1812111379) (lf 3490145) (lf 7010609509406131847194) (lf 1812111379)) (node (lf 62125695688721) (lf 1026922976333217820) (lf 62125695688721) (lf 62125695688721)) (node (lf 1062962225558880396) (lf 138550948364346) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980484301) (lf 1022418282294476848) (lf 16980484301) (lf 16980484301))) (node (node (lf 50031738740763) (lf 113258623778844) (lf 107763951239216) (lf 50031738740763)) (node (lf 34638441930775) (lf 1144014369366392862) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311307530389) (lf 125358687682646) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147495) (lf 6936669403027247153164) (lf 8121147495) (lf 8121147495))) (node (node (lf 88253503491431971867082756) (lf 981883683739484212) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9224227823600260169882) (lf 8043744281021662281772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101255887) (lf 9372063002007264231514) (lf 15101255887) (lf 15101255887)) (node (lf 3514795) (lf 6789122473134578204686) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p39988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c99187bf26514c9e3dd87bf089e4c9a994c3cb08494c9e1198ef0a64736b43f08d99149e14f49915325a396220a991ca5101014c862df880b80c2202c475531f8632020298dd3191b561eec36487430f46096c07d84c102e24c6c55d4abd8daa1b2491b8081009a0be2426c81f1272213255dcabb157a020298dc7e11b32293c528931aa6331d6c36487bf0d124c643a18649054a108a98ec0ef01014c6e12d87410a7614f43d188f982e202020c5c7870aaa179c47c8901113a256c1f086b30fad06260c5802303114c663ad86890f4a0d9c324531784ca102c1f0531586224c4e39082f48bdb0f8498385eca6230eb41d2810b02c60502987d2e50bee1b642b4856704ea09c4017530d81f2078c03e8546a6170d0c1a092a0a5731eec39592b8a6131ed4196817f23a6179c983c89f115223ea982c7bb0e461f6a971c78f25c51f263de87c8a6071ee43e448dd927a23722a2c545123d4c0635d92d30a054bfe48088c8a5fb05c412d80fb010147e63db817d23f14bee454889ea5f3221c97bc92b122949f635d927d113549ee3db843324f54bd63db832d08620f72979c4990cc54bc68f18942a5df1edc0bf85e8a5db03ec2a4807f06454bae3df87caa5d34a5c36c52818c524a02973c0ed01a54b9636787610bed4b8e0998390a5c3123c32a52df8682160c23d802ea5bb1bcc3e552db814e11cc27752b1a106067c89b491f91e6247c95852a389a6156c2fb51b78f7e46cc1fe91b706820d0c95152d9908e4b5e4058060a3671efc36b827d04fe46ca96ac939111d4b4e48f89471185224e47e8892a5a315542ca48039006216a967c9230d754b3637b894589b24afa3fdc7fb12894b2e13c86d8a57b4af446e52c992a623c2963c7bf04fe060c1fe52c580f201f40ee52c38932078247fc71f24751ffe3ff88fea4c3018493083bca583042c0a345dd8b5a16522ecc5d900fa177218fc55d0abe00ba18ec31f00ee0c7295fc71f0db14af649e895689af136c26b802e8cb318a432c52bb899e4a3a95cc4490fb54ade22587daa56b094c1268648a56718bc319822e923b23c448e92b18bca1d4c35d52af9006247435d48658d760b3c48f894710c94ab63e392ab8d76250c4a9891ca5531ffc47c52a7928e23ca951c4df25454a9604d81812547137401752a189aa1344017529f8a8a23ca94ec02b030d4a6e04d8465022600ba94cd28512ad4a5e3188633005d4a564a588bd925622f2949c6e32523132405384eca51f1c0c91d528d84f20bd2945c62d0dfa48ea944d26912a121b631486bb123e1fec4aa87d690032004436528790ce4a1649e8912a507099c1675281891e196293fc2c101e60c8293ec92b124549ee19683dca4f3099c19683e4a4ef15342c952758d8e1af432452738bca49c6276926da4da23c2937c95124db254c45b526b91e249a64a9894290d324ac4345267845a1c9c118526580a208b43939206a4c70eec03092619122202e494880aa4bf116c24e525d807e09340f68214a4b70e641e6525981ee079292bc051049e0b6c116525581c6074a929c109020e1d9a928c33507ed493e19983a6a49b00f4199833f0251492e2cc8766a493044c2be85f10ad5491e01e81690101198631786610db149160f68212a487014c23084cf09354906286861f0a8148fe31686310909146e37d86f50d350b9628d846109350a0617283f503e60a0291ec4b50a22128291dc7bf04e61b6291cc725099e1b6291bc05104a2020291ac105025148ce12383b6a46306140c383f5245f17cc36c522d820a05a4094522b8f7a02d405b922984de1c0c913c4d30db148962d08766a44705b40ed5221896a14442a3521f80a612e4040521d85560c8a90dc55b030d48663dd8766a42f0ac405a521586ea0f32909c10506d604a2908c0b5016e1c0c15d520f87d60612906c0f103b502d601d80b4a417251c488484b9282212a902c0512409481e1269206a41305b40f1520780a207b4118520584620064040520380a2093c11948b1927e22c2298c531010120f644b8947107948063d891fd0bd20f7c478874b23ff200c4a187c6a3fb1ec444a889d10061ffc4a188f90bce17a43a486a90f8d47ee21a80c3038147de3db84cb02fa47dc401889511e247e61f187570bd547de45b84ec8ffb07f420787fca3eb1ee437c87caa3e71ecc3c4843f0fad47c62618080a3df47b43e389431006225449683dd0d6e1d628f6c6a50d561d641ee91eb926224f444c51e9820604b28f3c7b30872475c45dd1cd0fad1ff62398777014e189c32089070ffa217445d91c90d7213ba8f2c0750bb5249645f86bb0ffe24928f1c953112915163fd89548a7f14fc03c8544a3c3132427651c98dde47228e2c6270ef21ba48e251df866a0dd28eec62d0c8d476e4158939103d47663de84d30bed1f3e3dc86ff0f9d475e3d9843902ea102413283e0a3ab12f43d151d382fe0f928e8c20f239f18b4240864ea39b25548e5c947112d47260538294a38f0ca41ee51c583fa19021e8c6bb12aa251c48f43cf87a201ec1e751c3865a0f8a8e0c33b068208c28dfc7b50a9e17928dec7b502fe0f828ddc95312a146e63ff895aa36f17dc3b283fca36b029c0d351b38bee159c2b4802e83c318bc393822b0cd5077e0ef807503c146c6264848f0a051a6603a807b06451a5e34b807f0d31) (q (ReplayFast.packedGroup 6 0x1f1c200828d06a20dd44e44a8b8b9a161a511c43f193d202649c880900c128860da8a1d96c610dc5c049ef8f7a1eec308495f920e24f44a4492f82c60202472c2db045d223e4728829927e20a23f8c5d701011b2697b88f68a8b05b47764471928e24bc3ac437b9e5a151445d86850d2a4ccc36a86c90e820dec3d384710fe228743d3875d248e1612424c84917c2101c5ed48498816104463141d583aa4cec41547f186f61d0434286950fe21e9c36a86c9143a1e9c040816d1d951fc61bd87a70e821dc437286850d2a19b431a86270f7a1ebc3df872f0f22223c30c853509162884040924702920f2c0b183c70fe221246c78cf91ae231dc65d854f0652101c219878923dd21263b886270f7a1ebc3ae87bf0f0a21246b58cef18da32c4194840708664cbc8f785551ad121263c287710f7a1ebc3df8f3d08e631a46568d4513de33aa3f8c7bb0fe235e463f8d5312be11cc47e8f031cda2124073811d03b126f64de811f11cf239c411c9411045288636a86c9143b013402882f31de2295a447c7bd0f761ebc36a86c90f7e28740268051111e0bcc7784a1d81020f2c1e38a1d0fc236d46618d7918fe365c680878d065a101c2a787590f8e49a44964a1d9ada368c6cd8cf51b1631cc65b878513df153c4f74a0b88e6351a4f7c329080e10cc8f749eba67a07624dec4ad0b7d247e409880690db21140ec437b86f611c629e852f0f7a1eec309437b8f421d0434286950cda187c3b886270f761ebc3af86d50d9211c42e185d30102013c0268051123e0bcc1d489eb10da223c389878d043e195c7248eeb1dce3a04488891305960dec4a3893d125e255c3ac85550fae2a92447cac30fc22ac2436ca0b0fc2283a238c6e50c4e1cbc436863509161e444de8081029217240b7816502d61eec3af8a1d0fc23cf47498f091e3a3b2c73a8039008e091c073888f075227bc669847124c5287679e8e931e123c747658e7501ce2874023888f848e2884162830910e224e444783bb077a0de41a792071dc1288601c8233045e0de40169263093e129c7a24a1d8ebe0ea44f78cc508e6333a4f7cefb1d260e0478e49bd8f761d7c36a86c90f7e013c026805107520bcc4f58457123e27bc5598a1d1522282c4de843704ce153c98449ef809e1d7c02883a90f761f8479a8efb1e3a0df4507491f8f7a1eec48f486d8f7a1eec3d7875f0daa1b243df852513de013c026805107520bcc436891f954e1f84557486d93d6247c5598ab11516287421b87170f0a1334133886c923f1f845618a0f14462a34389821f0f1a099c26686572416247a4f5c9f10fc227aa4f7c7bd0f7602042e4860c8a8b22ec34286950cda3cb499987bd0f761ebc3af86d50d924cdc2a287a7144227bc55e9327010217242e992990a4a1832993c7a70f7a1eec29785392532170c30652998c6a122c9944f2382ca04fa563c30907762b0696a8870957b175c506c53d010127be313804f009a01445638ac105e60ea4387878513de283410f92990cad28863dd875f0f7e10b45108f23010205941d38abc9e4710b436a86c9264d1516364933711761a5499986d50a8a10b45108f23078e0204993c0ef05ea1eec3df8cff1b8210dc61c4f238f761efc55ed3351b81288621687bb0ebe1efc0278051158e28841d68433141921e649e88848a8b22ec3d093370d0a1a54796933310f2151455e8067079605a40b183c7264e4ce4118802d1e4618d43ae8525090a161c9944f23a64e4ce4118802d1b661d7424e85a91b0e1efc2118cff17f2359463e848f08063c8a2a2c87911761a1479687bd0f761ebc3df852f1b82365467f8bf91b663594387878504ca1ba426685450fad4cfe3df842690f322ec99b86850d2a3cb499987bb0f5e1b543df933f10f14d063bc8931927a24c43ac4879875e29ac6e08cff1b660204387878501ea0afc15e840103f20d9c63e87d706521de44aa8353128e21e299fc6d50f7e019c1e583c7264e4ce411881ed084a0aea474c93911d1206e49f881aa67b23a499dc93910894ce63dd86d50d921efc22882f0a66f1d0445d5327a64e36cc61c821f19814cd667f843319814cbe3c2870f265e16a294cd2990fad4cbe24687d725321952996d2f71135204e4a08812a65335dc6a884731e794c660b78eed81ee020245dd3330d921d0c3d2932d04b603ec45d8a69157b29ac04048bb8f461eec45d8a6f0fc2187c52348bb81f61e9499686c90eb648dc332825b0102014c3dd87af0f7e29cc50a8a570e1e1e147788311157a273c216826508163bb421183c3141222ec93d4ef18f7629cc3c2870f0f7e28543d789e1086e099c77883c313ee101c19488bb07b93bc63dd8a730f7e28544f08437089e282410f8ef09e5b4ccc3ad86c90f7e4c64994932f0d121d0c32387a50c92096c07d8041010248dc029866514d6285452b8eed0816101c4e7820f13ed3bb67968eed0ca63c8a999c693266313043d1532fa65e4c64794532fa65e1efc67b532f9b56103458a5329a65a1a24994532d8f4605c43d25329a63236ac3dd8dad0f7e1f8499483cb18ea33dc2038f28a6531e9c2eb8d98a64736b43f08d98955711a42b94aa995562aa4040531b919a15da98cd31b0f4a1a4c34a87a7263236ac3dd93290fc236642eb9322a6571f1c94487d6a6531eec6d6531ba63236ac3dd931b04be) (ReplayFast.packedGroup 6 0x454c8598381228d225e13c8aad1561217e495885e90bb1c84342866505b6276a172c5cd0b1500c653487b100821b4c01e803f006218bc3b182e510ba293c4ef8a1314aa27d43728771151a0dd41b98a0708020ebc217832d043e1e343e3838910f2252242ec2e514d20104369837b0eea1ec452789df14261b9420387c71286254c44a8aaf085a10dc55f47ab899a46fa172c06300e200c4959862f00da00ec01f89df14aa0b944fa8a8d1dc21064503831b139a087c7728e2905123b3a172c0310c5e29544ef806300e24acc037803d007e0d1c1728a07079a087c7748e65069e3b3a172c06300e200c4959806d06f60b94662890914de277c4ba8f2d1c910b9656289ad002a01b403180d1068e29a402086d3149e00c431780710da201bc01d803f06f6217478182c10f4a1eac92d8e6d1d2a3b340d88e5a806329a402086d3007a018c00c803f00e20dec01882e50fa23bec52789df142627d4313871704ce10dc546822d140e113c53e8789065a295410f9171229218e432b8911122a251c4958897110e49ec1c48401075e0dda77dc2e50f6201043698a4f13be27d437287710e2e2a347708a0708021e2421e932a9dc300f401f91de85cb0b94770806300e20064172822d14fa1ec402086d3007a00fc52789df14de29544fa86270dca1dc438e8a1f0e260cd41ba840108320fa44e686d904c6131c9564ee7a1c241540cb8f8a85cb2a344fa403180c600640388031045a29f4172806f068e01c41e68063003208b401e803f13be281c52a843d043e3b9c8b2906d069e4522773c7d108a90b96037806d05ca188c0f142e580620dec1728ee194de113450f4aaf84ce471a172c06300e20064018822d14fa0d1c53480410da601bc00b803f06f6293c4ef8a6f140e295438e8a1f043e04fc17289cd082207f4215914685cb26b401e803b007e09cc91d82c107d625d41728a47039a437c7c4819720a50b9603180730c02180c51d82e5145e04cc24790b694fb1a144914031958a01043698031149d28664ed821b05f60b3a018ca69068e01b4038837b00620c6c4ed885d084600f401d803f139a10440fe91131f32419c0ce897490bb01b4038831b0dca189c3ba83470676242453789cd082207f44ef8a550e2e098c3c28a19085a2abc36687430cda18f4481890712a624f4487885d0cae0b1c1484a198dca1ec452a878513be1c5c0388063003208bc313806d002a03444d68a190cda18f477d890294332954031801b007e01cc3a1871f145e12740618a7c93b71a144b1c71b0e8524262238a1e806329a41bd8a19121200c44b189df086e284a4b1c6e50eea1ec4773403186f62afc1bd8a6914322424372862706f21dd43d8806d006200540318791085a258c4ef8a13080e099c19480d107ba276c44a8953120621dc320863d06a60d5c25781550496498a484c03b007e09cc16087ab157e277c4ba8f2d12112afe50f8a6e921300f401d803f157d1eae20086e50c4e1dd43d8842d088e29bc3f089df148e1c5c3e3894b1292250c495893d12a6242443d89510c7a1f5c3a8878706a628ec1d785c50cda1eaa50cca690dca1dd43d8837b1432287c53789df1dc2284c2038267065210dc76c4ee1807600fc13982bd12ea1d044ef8ee11e5b11044d64f1d8aaa179a463c92b118d3b8601e803b1dc218e48428fbb033a44e2770c03d007601048409133033a3eda50cca19085a29a437287750f62277c7818ee114253c0e01d803f04e61d0415e4efb92a625443eb4ef19dda3e340cb90e49ddb06440ce8f7e9dd70e5c3d24a19885a29a437287750f620dec7758a191dcd26f62b789bc943300ec01f833b04e6111c16083eb12ea286408e8a350f461d9c2e685c30ab6184250cc03d1432418c0c990509dd710b453486e50eea1ec47368ee79426277c770c40704ce0ca476cc3dd1d0347fc44a4e6d8c7200ec01f8273088e0b041f58a6f12ea39b408e8a350f46173448e4e6d807a010450c905d0326412a724c03d007639ac718819d1d7d38ce036803d007e0cd491183729ae30d143b34ccf8f6e099c21783dc998b0cec91183a4958b01bc03681da957f41a488a819d1f352ace1a98909125621f2558c33b088a2abe21583f6955b00ec01f831104de0af2553c2911533241c49e885c952b21a444d4a8fa3d61d62546c03d007e2a2619983c306e52a1e0fe8ed4950708e477e491f923e018216cc2d905c20ffa53ed00f202a194c80940af80c2247c0574a79862210aa53ac06d00e20c6a4edc9db007600fc7aa80e31ff1276e01d803f13b5287e38e87da943300f401d80411ede18e47b449db81be03747c349c5807e01048a2916b0c72459a491c71b0cc9244e2e287a28da718b436948bb922624f446247af86760e92369c6890c8d0dee1bd803b007e010445d8f2d0daa1b4c3a082bd09fe1eba48ec7e1148d1ebe34286270f7a1eec3d787bf123a1b9c50c8aad158a287c55f89db0996099438786bb124624ac47b84cb25de271250cc6e7007a010433686270f7a1eec3d7875d0f7e1dc454685891431285e4958908923b2a245418a17150e274453c870f04ca1b943b8840b0fc229f42958a75099a47fc48e4a199432274c53b8a99152a2a3c20582650e1e132c9564a8d8ee21b9401e803b007e010431387af0ebe11cc31d8e331cda3b64483893d1292))) (q (ReplayFast.packedGroup 6 0x48601a8120818b011406240c9808a0322063c045018d032e02280ca84470124111422580920892110c049044111e601c8478840b00dc10242278092089a08fc035023d24163db91c28927012c24944918096124232bc6290cad22e64a388b8919f251c4674901928e2412407c953101d23664a9890e9167254c46c488192a6220241dc953107522ae49488aa90ab24a442a48179252205a439c92910e522a649488b28fef24e43fb48539272214a415c9391055209649c8824911322a4444487f915221fa431c8a910c521064548840907322a441c48e19202238246ac90111a922fe48088be907f240441f4837920220da483c92b259d23f649e893a90f724f443d48d1927a2342457c93d120d229e45388ae91df229c47748b5914e22d2136c8fd04d9246e47e891a914723f4451487591fa21d242bc8fd10ad213e47e884e8feb25043fa47f3927e1fca452c93f1149214649f88508eb324dc3ac4921926a1d6242cc9330eb1203e49687588d77249c35d480d92421aea136c85904d901864078060900f20340304805900e01823fcc80500c1004e3fc80128fef1fdc00947f58fea004a8ffc4730dce1ddc277809f058207e4320489f913e22a44ae87d691e710e40bf83df0eae1ecc1f086b90ea21acc3eb8955128e23cc2f543dd8f6e0f721f2c7b707c90f7e3db83de87c71edc1f147c78f621f1a3ebc7b30fad17a63da85e88bcb1ed42f245e78f6a179a2f5c7b50bd518f6313863c8c7f189c31f46418c4e19023fec6ef0ff93eee0268fba9e47013c7914a1f8f76287a8f5c04d25cd248e317892286f71ee41bd51e984de4c528e3c7b925b947061269264a373014493351718c5a4ad28b5c05324bd459e02792c0a2cb1efc9285157849a4912140c0990501454e01e922ca29300f491a5147811a485a116c051045908be028822e84630144118423580a208d224fc053093d128e02984a2893b014c24e449b80a6126a250c05309411f6e3dd87da846701441194213807e084a8a2c05123810ffe3df83fe8bef1ef42fb47cd8f721f3205dc03b017502de01d80b683ef18cc0fb44678c62119a096c03d025904ae01e812a825300f409440d5809a035206cc04d01b119ae317866aa26700f48f44141809e05020a1c04f0285051e0278146828b013c0a240d7809a035a068c04d01a1034e02680d2817300ec05c40bd807602f209fc04f027d04be01e812e8c9318b4324464d8c5a1932334c62f0cd1199e31786668ccb18bc33246638c5e198a108c03f0421086601f8218842b00fc10a4217807e085a242c0410909120e02084828913010424444878082121a245c04109150fde3df83f687f31efc1fc43fb8f7e0fea1fec7bf07f9192e316864a8c9f18b432747cb8f721f2a802c04d200944563de92a28da71bc43694aad8dee2ab2874c7bd25c942de02892b2a153010491f5085a5a61aea840c17f23fa46f23f9c7f3002541b6068809520d3025c36c50678bfa0622831cdb918720bf45fc4f739ee640ec0cb908ea0a31d9c08a9050a0bb1b4413f827d0ece414e2b18565005d41463689050937b055c01c89bca0a31b3c04e9296a09714342a085fd09c14056015802309c1404e23284e1004615aa807c70f0cad23263d987150a0a1f5c8dc88c8a00b03bc2878fba9ff309bc07780f505e6481c15e4fbb812e034a7dbc279088a0bd27cdc04d00a20bca53ec62f045629f27ccc62d0c921e9412b8ed89f1b1a243d14f878dd207f41484f7f8e3e18bc34292f29edf18cc368821505793da626485049eab174c3d34e6d878e39b2323d1d50c8d3d1629a85f909c13cf62e187a69e6b44f431c91189e5b15642c34f039f72420c0ce91368fe305bc0f245d58baa1fc277dc191033a3e12774c16502c61e9a76cc7a30f4a05c41e64e818ab61d9a73ece330052042c11783ac9cdb0f140404e498d2a0f143d24e33809e01441d64cc5a00a42a40db90e8958b43bc85781b720152ac600e801f030d25465d18da1039a2c7248ac5d10f4523c631487130f1a087c32b489582aa498a172c03d00820b92401c803112921762cd87a68beb189c48188770c7a0d4c33683af0f49018e3178a7c806329a43d880410da60dec0188aad00c6293c4fa89cd0dca1dc45468a070bea284c132840b10ba287c5378e8124f521761968aad139a102c13280410da6293c3b886e50f6210b476c45f5951a281c02086d3149e1dc437287210f624ae47708a6f08021f1c4a1895311e2254442e891504f20cd41ff8975158a1b640b98767156217d45204ac59c66392242ed2b914de26b48f9870f10ba295255fcef1208d22163c78133127a22141c5485d8c5e2172558c6d90ece131c2a585ea80c700c4556872114d21ec402086d3007a00ec01f83470eea293c4e686e5082207f403184231426419c7cc832904ca2ac44a9889507c6065c4ba4ab18c4e240c42d863d052219b417d874280c700c40318897a57229ba031c34700622ab41bd8a69139a104402086d3149e07f444b8a0700c610ac01f9157122b10fc4d6406380de0d1c038837b006201043698a4f155a27340fe8897079a281c036801700c600fc039813f122a18bc7698e7d240a0e04767491580620dec534834700821b4c5278aad139a07f444b801700de018c09f8071079a281c208806d007e01cc42e92050856) (q (ReplayFast.packedGroup 6 0x520e380841d0f95520608581409cfb39f41178025030d51fe193838aa8fb098c168547b8786516aa3cc133071551de22387daa8eb1b341ff547384ce46f2a38c44d0fb551be20d8c78a8db106c3e5546b887233eaa34c7010f95519e19d8766a8cb16ac9c854638fc236725a2c7e516891c9639284990cc551860fe87790c79517e1938930a8bb101c49c545b86660dc2a2cd3d30f9524f6395893c8eff1dfc4985457886a099c4a9545587861e9aa29c6ab0f8d514619983c306dd513e13782bea89b09bc17a544b84de1b62a24c17f07c5511e0fe8352a88b15643b3544382ee51062a785e6a87f17343d1543d88e61902a1dc20f06e950e619a905d22c950de3fd87c6a86b133438c8508a8671c8c335543187da1d9aa17c0c31ac150b63f58db6a85705dc58c5429839a2c62a13d29f0bd1509610f92e2a847135c36c542191121d62a0fc8010d75507643892d507794f76206817d27b9506e82e83fca8331ad42f253fd8eea1bb49fe5417919e236aa0ac08b005d504e38793fb12ae47ca0c5c17d03154d6e3ba935aa8231034a07d1fd11e5503638a91f2a8171bac3e35409826616c42ca54078dd649aaa02c133091e165aa01c15f027d500619a83fca7ff083c32452f9a5f20e229fec4110f8d4fee314878d12614fe62188d36a4271c6490953f784ca102c97a42d181861c6416852d9901e250a0e9d2d903a54fd619692e2a7e701fc03d85e0a7e3030c38c8f68a7df4db42ca53ed843619aa2eec1330f1e15342ee53eba60e17a29f4c6b726ad4f9e0bf93dca7cb1b5c15f53e382661e3c96853e1899a030c38c8504a7bf0cb41ef53dda3fa0f7a9edc1650289307e21d8431183d31966328c9b080a34d2632c413081a31929ecc4cf0c1d4f5e1288232a7ab01dc03d81dca7a71af43ed53d18e561f6a974c18303020fd497453cf8ab216129e6c16d07a52b0623d858286172b0418553cb80ea15229e4c17507bd4f1e19a8370a78b0fac0c442b385661b629e1c161027d4f0610793bf8dfa193a9dec0750bc14eee19483e2a77309941f053b78e5a1b629dac54d0ae547be2ad9115030647ba9d9c27307ed4ec619a8766a75f09e422a53ad812a03629d5c27322c94ea613e93a784fe0c7a9d2c08f01694e8e10382baa7431a0c959539f8d061e8a9cec76708be120a9cdc17307fd4e663bd8930a57b4af42ca539788e61b9c47b9395942e18ea967c4cb02fe4b3a9c9c48d0b254e4633687a2a71f05dc8da538d88e61b9c9c5c7770a9a15cc46988cd142e22cc31d85930cda123433153898d0619a29c3d2a90bcd4e1608e81a4a707187c97346698cc619a435e872726ef45c49bb822ca703156c2c1537f83e208429bec11d082615e49bdc7c711aa25329bcc0ef05e94dde0f68648a6eb116c24d53738ab64b9c9598481098a177c0b58588a6e31b9c2d687770a9a11cc2b984e7117a234a9b7c7710dca23dc9548a17129a18f43e381f908020dda9b6c8e112414dae391866b0cc6094c35053698ab2160a9b3c27b019a0bd29b2c4850b054d8e129822ca6c310043e5535f82d20f329aed25306be04a29adc4130f8d229e23a88a700c14d662ad847f0b05191e3478646a6af4aa4490530f88e64c3a9aac09301a14d4e3d29351898a1e9a9a7c5d10f4d4d36081813ea4bf132492f534b82164d260b1813ea68f097c34d534584b60f3248bc4cd0aaa244448b92a725fe23842f58509036e165a9a1d2a7237d4cf617a82f704ee08c299dc5932673237447a533790ea201a99ac16902514cce13c83f6a65f49ac2f4532b8872227c479532986520f7a993c1fd0be94c5e04980d8a62b494c0944309900e21d418453118ce248d63739234a61f49149025309841e0dba935d26b0f8d4bce37687c6a5cf156c2408582a5cb11cc2d6854d0eee15ca40ec7f510394b8609c92df90521fe296ec09323d54b4e04980d2a59f09942f652c18cda16ac3d651b5839a46d295bc63b256b15cc46a890aa5671bec24091dca547099c95152ad8df24c0a951c40d0f8e4bc41f0529981de035a931c4cd24c646fa93cc8c711ed49ce37f9302a4d316742ef52678aaa499626585e4a4c723dc4638504a4bf1ec4133840d2559496e1239262a4a3097434d5249899a1792922c5732483234447a523f899617a291ec80710ea0c2a91ac4730c7548b637287c6a457099c1f2521d81da035a909c263120d484622d849ea41f0564931520b8fe61fe2902c4cb237d17d63bc85f4a3f31ecc99751ef86864b7a057c033015d47b63de930e8bdb1edc2f651d38f6a49ca8e1c7b123dd41b6026906c9ff30c3c7fc4f6f8c5a3dba7a2c50d1e8939f619f8e7c957b14ec55e51b1899647e2807ce332621062e3db818a9e3b00ec9154eed80764842353c6a723d9191e31686469d031e2c9704aaf80a648f24a9c7b723a5251e38891b0928318a4807493f8f7a3a02484c7bb121124f63dd92b685b31efc16c493b833e3bb249cc7b7155d239602888e48a8b096c2a249378f663c7249ac7b7262d24ce2179278925b1304920492b8b324922494c1692425249e046920e921f03cc90e43e18f6e0f8231dc6270c7519563148654840300dc1004203806e080a0ffc03703fd11d601c847488ef00e423b40ad806602b2054c033015102ae01980aa8273011c09c4137808e04da09ac0470269) (ReplayFast.packedGroup 6 0x37aab15c15f020604aab14c16703c9398eb148e690696398ab14c34d069e3b52a67c3cf299e0f4a72fc245047e3b3a701ce03033e065472f4e039cd206447514b479c062d1ab13c07529d1589600e8065016d588e1b58e06ac4301240228e46abd7022c06a4ee59dca3c2c11d8efc9dcb092411f8ee49cdf12dcaf54e5d8e824d1a4dece6f0b22397207fc19101fe26f2b0fc07700ea0f52b0ecefd1e160b2472d561b82c2076ab0cc167025d585e41b889cac2b04dc44785b8ac27041409656118cde36c2b07d14900ce5712b06cb09161a11cc58a560b98da31d42398c68ab97057c08181289c0f18b431995ca9c0718b43178b430ce22d02700ce031c0219e47034e038ce219dc7015609a3c621dab03cea11d360d3c72f4ec18c723b02b02c14d026d580e073923cac03012c0238e8aabff02dc0118128abfb1d8431786310b52144424e4f13abfa1e5c3cc8f12abfb3c7c3cd8f4ca85350a45cf55fb8d7217aaafcc62d0c66096410a55f784b20af2afad2410aed4ade3738473256d57ce28b94deabe3398430d8e70abdf15542f350a9a4e642a2af6c06d00ee03d407d8f6eabd718bc318859d093d25b64b5896d010157a625d8484abcf0c5caf2c25f0e85571601e95c4abc73b8c73b834f1e3d57860b4812eabbf12ec07a84fb0a9157764aa91cb07bd576e316862f00d601a434d55d99c72067473955d7ab821ea2aeacec91c7206740c98e732b4a3abaae9d3370609574692e82f0ab9f0c3c15e55cd81ea1502998c4c32661572e12b8214aa5f054c11f952eab933aec75a834f1cc1571e1888742865704641958354ab8b0414ae1c08d252d5706316862f2b7f01f403d869aab7b1c0498155bb91f64bec1ef55b9899a17a2adbc0fb0a8d202e40585b8ab6b1af436282f4ab671bf48ee48eb8b7211dc455c8ab11d516962d28766ab63094411855af83da0842ad6c0f3016956ae1a0827d07ed4d8e33593630cc556a6327825923b947be8f79114ab4f1c0c16051ef80360cd43b291ef08f61624ad2c16b2291555e3b59556ab471cfc39c86d8ab4303dc3f8559f8aaa17aaacec2570431566e3179444a80f1bcca3653eda80e499a1c7d3ed071d3a063148e80ab3306f480055978eca17c48d983feab2b058c0a25593840e556aac8c5f1236d21b6404886cab1f1bf415f52398c5e48e2ac6c22f0749562e0728305015221be409886eab1303ec18d558786760fdaac2d2af10b5560e4838858ab03285c47b557f8c76139cabec8bf1215475624584bf23a955ee25f848aaaf30c9c40755778b06162c2af93350f4d55d62ae87a32ae712fc24255718b160da43d3556f8d061ea2ab6c8c70a051d1637886890c920dac3d645958e961d143a4887911ba0e2c2ca956b875e16ac3d355698f76559e1998766aacb07e4327556384ca0f72ab0c4810da5557e0f6822ca74f1d94a9c93a707f9474638191d0aab70cd4aad555d907e06faaadd1df06de05a40955559841e1bf415d55578cf218eaaaac16f2aa703e40f155518df613fc8ee80f50d221a3c040554f85860afc1038275005d55361e1924eaa9712042c453ff8dfa4ffaa1cc7bf28715526478821f123222241c85547aa8205940a08f230b3655161cf8766aa871a540188080aa83043c0868766aa7f022c07480b5016e537c068953d899e1cb4a25412181fa0482a9dc66b0d3554e61a0827d07f954de42788acaa6b1bf4324553390a2088416280d0aa63190c27c8484aa5f038c019804701fa20144119528aa5b130c2a4952b8e761cd436c5529833a047aa93c0ff0322047a4f5c05f00ba01644f585b8906322d4418552589861304a91c07f00fa54863d183d2aa3f03ec2a4551d80ea177aa8dc0f50a8d5466a818548a92301eca485517826a003c11055158642096c12e87acaa2712e4250544b8e06512a6f6c66f1bd9544603f80770a8d543e2558808aa1b03ec2a3950b80fe0c82a84c3330749541e393822b0cc9541636186d70575540e27a84fd0db154062be8766a9ff13ec07a8027016d53f697b8858a9f704443b354f981fa047aa7bc1f1042953d61b28128a9e7494c09554f186ca1d9aa77c58d0bb553b6082812aa9d70e543b354e9811a02daa73c099030d53963ee87e51b41538e3f58dc08193021406454e18b3a126aa6fc08b01d2034aa6ec7630751536e04780f5016d536612a8214a9af095c10954d581ee4822008d2d700c220b445a813900221242a69cc7d17f2100c67f54d1865a470a044c089018d533e0b48374a99b0e640a2537d8eea4df2908c4b32421532e1538212a993102456e54c7a98e100c2028ad2a98f2f842078af4a98b104c56954c3886a099c8fd883d07c153063f08db8a97f12342cb54678f7e519aa5ec16b025d52ee2098c78a973518c6dc548f8676523aa5bc34307f952d62d6811d296715342bb54b181e202f2a57c161028952b60468186a957024c0c354a981d202f2a53c441294b1c5c3eb5003836e400aa51c41b066a1f2c36283fca94304741aa549f8bfa3642a4ec32727f5526e19d83a6a8171dcca055499882a4bcaa4bc54d28114bce3b992f2a8eb0cec223947528ed52561fd86cd0fb5524e19d844707f150f6373943c904f205c413549180ea0c82a47c445291b09e41ff548b899613baa44c11d0af1521e9648832a90b044c2b58027030d)))) (q (q (ReplayFast.packedGroup 6 0x87c1c482cf2e2b21a444353a384e24e8a0a0c10302815c4e196817f0aaa2a3c9ef57118e420c4437b8743057619b40fc970aae1f134c37a92e8ae1b09dc11481f6ae171b943b8863cae131c0c27f570789a64a3ab82d4cf06dd5c0e10381f6ae0309cc37b82bf0a6a14f4a7445318a6e14c2a0fc4cd283e0b42b7fc27305755bf6b769538adf71b9c31381fd04c6103c957885b23915be6a3b86cd2dd15bde33888f0adeb09ccac34a199432018ab79c26f0dee1b62b78c4b9093523fe37b84d911fd5bbe19d83fcaddb00940148186a65f132c997558585fa098cac28292a5d71c049754a0d8a76283297cc78d043e4be433788f0add70ca420293c8aac70ca42019562acbb1de444d8899142e21ec31e879906a539f673e8232ac8b18a4b2e400982a60022a8cc0f52a31550e3499542a8371efca0d52e98f7e4ba28fcc62923f1000e254800288eb12b423a411f82ae047a453c4a7114d55d611f96449bdb1afc6f6457d8afa55d2a04c78f2811504e3d99412a0bb1efc82e51d38996474ab6ac4b12da94ed63b993b491d706dc47556658f7e59920eac10103a959060a69640aa931e34aa454978f1e525a987c777261d3dbe35f8f6eada70cb4b7556b78e464d8a003c151000d5ab625896d2815b0394056465d84a61972b52c4dd2d5958c601d9630abcf1bdcaf3552982a654a2a60c7e72981532620194c8a98b1044a62553781e654dab2dc517253154c62619530ac9f106cb5b55ed89aa5a92af5c2572cb5076630f81d8aabf1afcaf655578dba555aa84c3c32a113a063888e808193037406454cb84aa532aa66c163299925063c2894091cb093c47249338f6e24ca495c45f125524a601e8928921f096c487408b8116593a9bac24d2abd03a607495ea8d8312cc9ba437b8d820dea8e0c1ed238145ae259916aa2af00fc8ab56eb84ca10cc1ee56e9888e561ab63c3392d8d513e188944eadcf05f42f456e5883e1f2ab71c6890da61c6cb70d67d0cc55b7e98383e2adbb4a7c3eb48f984b623e2a9bc255054e0c8a23cc16929e5080607a80bc802312bc31c80b7016a138c14184792a6e0802003c591020204e2001c04b0b2200440038003105a04e2b6dd1dd0425080611f863903d20802b6cc27b05d641a2b6bc0ef0a2e4b4ab6ac24b02ba2022b69c15d0f3a16fab68c0f32d4d5b3e9b58696ad9b1af436682ba90e703ec191484790e6211a7afc25d1ebd5b2e04d80990db1599e07a9666ad9305aca7956c7866e00bab62c51701de1502b61c71f099e5b0637a86d8ad7f060401753258dd622ae26584e687230cb41c8932507b911d64558474a7631efc9d856bd8d721accab656bb8992139a96cd35b064e4b62b5cc4b5093959560b381daaa3b1bcc98148ebacaa040447542f780f25472177c2f70d9a0bba670c6832a0d3336666860319c15ade8b286c50f955ad619d9332ad6718c43168486ad6303ac96956af821e52042fb56ad804e00ac2b381850bed5aae20283dead5303c4b53c08d01695a96058827501395a8e38d8662a9f3052ca7c56a18b4e0502b4fc163073204fab4ec6f10c915a6e042969aa39f1bec8e7569b81ba02aab4cc2a10db15a5e03d807703b55a560f48220ad27540c05b5691803e005c0b584c101015a3e25b8080ac7f12d4b1f568d8b4e5a1208fc11f11ce16eab45c51701de034ab44c62103bd5a1e07a8080a9f714e424251db8a26034a161c11329f50ae615c86c5058523ae8ed81348a3305bc28c465d8cba08bc390869e80bf008c05a405d80be017447548ab915616e2b42c4b50a22126ab41c2112b660852b40c0f1016d59fe07880b4acfb116c2598482acf713ec2a05679810e02aa0eac14d0356075409b567784be0202b3ac55b0bed59ce449882eace3183c30887290fb559be12883cc818f0374063566d8d121bc43a1566b896e126ab34c08b01d202dab33c4fb016d0e4e1c98766a43f096490f550f8096543ab32c3352495598e00b801f0101598600a801d0101597e1ae8766ac935504b24565d88e2244432c54e189821444a7048a780961164453565b86ba0852b2cc25f0d39549e0a99526acaf0da48a95651811e024436c48458b3e59420ecc4c102ca167c2ed4009806a0764421884510462024004811eab5f0934ad75655836e0222b29d541028159460b29480ac9f03a405a4519807603c4040450f8a1e146436c564d883e51a2b25c45f091102b614480ac852f01d403e85470dea1502147c28f0d560a5ab24c1650b3e0502b23c80711260edab22c0490956194c40388570449043e2d1810f0281147628e8fbaac87042c791564184860dfc1db563f8a42126a8f2c07923c9080e11c81e9040558f612f82570c9122a62ac85c30b0d001e45492d7000e12428f8c5470a821bd427f4f5f81f647c249dc93b1ebe06547b2562dac5a06840ca8e22ac770aec16080f3016d58e62c88e94920324044885637825a04ac1b5963582d61ea2b19c093252d58c6b1295c29e1b0f0c7034ec7809e0144a6e4e6799ea10cc65b4e639cc63b4c78683511ccd397e73081571d8d2a0e33b8da483ff397c5418ee2801f003c0ff4e7182b6054c738562f81d2022c068562d9d46064c7174ded8da21d8c3168633057e0aecae28deca9b34b5c3ce8891077937be316863329b137b61b882149bd718b43178def1bda) (q (ReplayFast.packedGroup 6 0x3672a83c7170e1e30bca838d9ab09f02fc17c584da3c6240ac25c17f0f6e515cbc2972cb093182c6ad97b3308723dcc1dc8c727c12aae6d087dd308660ec5558da2b08f1a043a152a38e3213249574aab885a1db449e9845173230bc13386071afa15342d88781308e31cc5898175081a4a8c1f086ed0dca22645f78d9911a22aac9e05847880e0ca48e158438fba60ecc218da3308b111c67a58438fba610c6d1583d82fe46f444e92fb2552253cc1e5843885a24f46178d8b1732099c0bf944111f64bec1f09841881a2c4abe3c4cd2f8d60ee3f487dd307560fe3ed87290c1d60f63e386a92e5d60ee6d19839943e3672c1bc54f023a1db4194817d080a1e4c2f586b90d6a2a3c1f158358d9a0afac19c6f123b960c637b82bcb05f1bdc15f46598e1e19623c9c3290eda23d447d92a911a221ec97d857706aa0f8c3c986b7124160b636e8906b057478ca245829afda0202a39c43528e5609e92e82f2af3f0cf4bcf51c186224702b88c26f2e21609605d9719012217dac00c32d292e1534c0088dab0470d843b358218f7a1584ab350bd807e00f41ba414182be050280dd11f217a06c480d56e18e365b82432c6290e26087c43256e18d025b848ee581fa5524812c0ed3070bcd606e10f8658b0334a9ca0c58018f6e472cc0057afa1d25ebc2fb58178c5a519ac0ac7bd0e4248a2c09d29f2491604639092caade71c84b79580f8f761cac965580d8306060494b550b80f2542ac05c7bb0e5648a2c04c42d143d3c5678a9578b00f123c8d65805ac125baaa61c17529855f96bf283feb0070fbc36c5801afbe11c2bd7c5670ad25ebc36c57ffa05e43440d89136affb12ec24557fb883a5bd2bfcc17521c95fdea1d847926115ddeb6597769ef7068c7bd57f5892e4d8abf9c2732dd14cce2249332aaf31e0cabc57f18e46198abf7c4bd0915249649296baafdb010401f864eaaaf1db423992b52aad5fae1379750a61f153c987545fa8be23d2bc3c54d2f0d5fa645e84e6aa0f1a04a83477f8c521dfabc9c20f0c9e5e4ca1d57e78e421152bc6c94325925d7c2a7894911a2252c45e978d29155f1619687732f895f96139842aaeeb5dd41f157e382fa17aabf0d6c70ecd5f7e35b875507b95f162a697c4afbb05fc0ba8b3eafb704c410d83acafb30f0c3d457d787fe0fec19a842aafab247cb4d57d1afa244dabe9c1971f295f461f59130af9f04cc86757cd88e64682be5c4732d7551e63c79478af931324483525f8dd61c6492f57c78e32241abe2c78f23855f0e0c88576af830144029866a90ab1b5c15e4221844220b642a882ca9a31e0ca6857bf83da08babdec44727555eee37e864aaf7300e401984f0af6f00d401c8578af6b1bec32557b382fe5d8abc5c6292f155ec6929812cae1b0cf4b864d71805600b46b857af84f609dc01757ada5ee3a02bd5c56f22815ea6abe948aaf4f15cc46a8920af4b18a43888906af4715843b357a1a5925d7abcfc33f005d5e762f5979b8d720f82aabc4732aad5e660c9893aaf2f05f4baf512d84560ea283dd12d033a41eabcac83903495e4e23481170af15e4603e807b0d415b7eb6f975eaf1f4b242f55731832243f2b96c8990bd61ad44984bc782fa2f1a8e0c26f2e625cb48e082baaf1b065c2bc578b8f1624c2943c2cf250e195ab81c3372e055e263918664af0f16c42bb57858f6e23d447d893125f61adc1f25783897a120a48bc48f122e3a02b81c2712e055dee22f977aaea318b437e93c12ea25deabc0c17f099a17b2b92d725031d5dfe01f803b05715de632797790c915df6013802b03095dee9e093ff2ef312fc24157778586063abbac755120d489e37a9226a8bf1e0ca2f5773a24240740d890c08527029c3778292aee301ec03a831a89df1324277576fa0fa3ed40ce9130aedb1bbc483576b82165a7abb4c1a32261117622e84e0aecf05a4a76576584e60cd420c83fca75710649d557638a9e13342f54e1b80ee01d41e94e119c3638443388e169c3319e470c57618892523286cc48f21b15d4e3bb84732ea65d7e2a79758aebb43f489481931f595d6e50b88bd23fd5d6626585eaaeaf594405b57558bf2061ab1dd63b011a0b02ba9d5810c815d4622e86d8ae9f03cc05e574d84b60f4aba5c7770dba19e42a78473099618ecac085eaae931a0c3325747a05644c40d890cead6b1114b5a529d804e4a72ba2c45d09055d0e34193892e83192432684b308b61bec241573f80f201f40ed573da24241cc0c890f6892f014c24b802eae770944117573981ea5a9ab9bc6992e6b03dc0ed4f1b84ba0c8a78bcf1b1e2e203ab99c2c3030d463e8c890770ade463ab98c2bf2cd20bbab97c54f0bd55cb615f966928995cae232856aa3d70bc48f582f8a4eb0d04b7683fe8cbb1be4b9080412e5618b43b382c32536117c36c856b2e5a0e94ad7865d24e95cb637c972b2c7a08441ea9275027619741d6572bae4201fc25f972aa2e345c4117572b84221922b94c6e305255c9e388848f122e1962b92c0270ad55c8e1e98372ae43193cad48210ae3f4bdc32c571d8676523c2b081830ace403c114802ea2ff4604839856f22fd1aee26586bb120e4bec47b91b0ae37217c483873105254fae3ed842d27d60f82b8cc08d0175535e19a9719020a477ca6b8370ae330cd4aad821300f6095c0958370ae2f) (ReplayFast.packedGroup 6 0x3aac3c185ed0eda1e446d195791b16153c3f18d9d0de651b463983cf076a0c9c7978401162604741aa8f1710ed55e66d187b3119e3aac2f6876d0f2215b458987e31b3a1bcca368c73079e0ed4193811d1e5e10041aa887723765cb42ec8d7d0a9a16c47889578ae5b18146ad940d17313cbe4678eab1b461f8c6ce86f328da31cc58991f51b321f3ca418f2f1a8d233e755879329ca368c2248b99185e233c6c5972d2f3b35f47d48b12919f53946d18eab0f2611246178b99085a1db430486071ab635f4061854d0b6204cca4b88db11c6233c42081c3038a5f0c589547f876a51fa18dc27306355cb63058d5b24c71c6406192629f53153c3c185b126713cbe3fe8bee9d571e0c3c9842d0eda33d43db832d1e5e10045898eab1b16153c0be97852e5a5e72797d86b19ea0cb43db87830f2610b43b691f51b32189c5898eab1b16153c7d44eab962661acc2f8cf5065a1e4c2168b990c0e05d475588991e5e0f9438098569d572e6419687b70f0617b43b687910ada17646be854d0b6204cc4988e8d22ce3aaab94c2670812029c17e83dd10065ca2c35d85f19ea1e4c216876d1b422c4c20694d12f8a153c6be86071b15617e67a8da330d22c4cc2f92731a8e61acade8beeb0d76074c30889ab0d353946d14f15af0a5cb478a58678be64ba2c2ec267308961460be8bbea6230ed408e840506a92406b7b890126214a4e19687b5252561260868146b08f1bdc3a15845a5e20f729fbc40b27ee4bc697887c6a5471c6c951578790f60d4ab3ec76d2f0d477619a8375020a556a24ac49508cd19a68ee967d0cd160e6146948ab03b1024b6957fb84ae5b34af357f7843e226443c8388af2700a40c254199292250c49892c928315db6aa08146ae3f5c7c46f55fbacd20af2a2cc78328b1227e44f83e4a8b3087c478879907114cb6499932d11e14cf620697c4a5d70bbc129933ca5471bc4c2350f984ce4a8a83ac4d92de53ea60be89312f0a22645554f1582fa2aaeafd83e48f2717b465b8fa90f26368c21f8b988f271e443c98aab25d62c4cb278c73023a17b465b8327076a0f3c3b6856d28b24c1430384011b3617646be83550c5215342d88f1510ed3ea63c8879315562c4cb278c73023a17b465b83b5079e15b4bb69075083a5864b09812d025e449c87c802300ea064c05a8fa8aedb1e443c98aab162617b465b856d2c9e31cc1e783b5023a41d4b09812d06860fe2975caab0f2617b465b876d1b16153cb278c73076a0c9c589811d2eda21dc1aa8401081e4bac5f7576d8f6a4b24a0c9578a67304cc0bb92d12672179ab72c7b704ca541e264976ca6231db49884f2fa6c24f7a555cb9919ea1edc2f68cb70f2215b479785d9155635f2797cb990eda17b465b878319ea3cbc6d1929f1b160cb43c987e31b3a1bcc58995070c0a356aa83c71530c6479c2028bef2dca31ca797cf2f19e94e6e12982329e5f17b465b87830eda2e6494f8d8b0c0e1edc3c8856d0bb23cbc6be529f88620cb43db854f252705fc32e85eb12a71ae435a8a8f12a51e4e6d087930fba368a797c5ed196e2e64555c32d0b6215343c1876d08625024797936c8f2736843f498388cbb10c4196817f2f0917b69498b130bda153c67a865d085a1114c228c2f1732368c38b81770efa4a7c3eb465da5262c4c2a7876d0cba35f42d8879318e604742bb88cd259251040bb8b988f2717b467a964f155519762f68cf515565fec5f78a4b148e4a4c589854f0f2631cc08e840f0cba366437481fd2a0e0cec82e939b0bcd541e3b688f711ea285c468887b0c7a15dc3ce83588cbb2aac5238a4b0bda33d43c997fb06764a4c2f187b90f2215b482e83ff24ea19723c9c41b287117b62f692930a9e1ed45898c7302fa047420287930bcd17b63c8856d0bda17649498d7d0b622c4c0be83d70bc6062488745ed95564a4c2a78b1302fa17b421695071b461f8c6ce86f30f965b942008bef04ca5fdaa83c5ed30924a4a2f6d2932a0e153c55597931b4661446d1877d162605f437987cb2dca10045f78265173210e499586b10bd95e4e9498b1302fa189c3da8a1f0c1636746ad86dd2ec61c2c26688f7120e099c49e8c2eaa0f1db455592932f2615b4a838d98afef60741f055078efa614458983332fee2fbc204950726562e62bc9c333162636646d197933093112c61798491731605e3058d5aafef18b43dc841f2fed5e4e37c817d0a9e1ed450f860b1b3a356cbb1870b099a23dc47a88fb11a24becbba8bef083e5e4abbac40904ca1b8cbba5557a60a1a5a949caab302e4a4cc2e8d7d0a9a16c493995571a8d605ec2e87e3302d61968ab83a8b02f362c3038da295331b7417e946115323e1ab40c08d2d014a4e94995bd15554a4e9498d8b30ba3664bbc8cf51496291cc229597302d4a4e1eb8aab1b324a4c21091f4a527617494997798fc6368a949cbef16261024132862d1b162aacc2e86e30df215b4ab4856730ca351cbbc80a703f20a5443088bf252618246ad5865a4e62aaac31c71502ea10e4aee87d6ac130ca413281fd07c658241ab5861814e11cc37488bd09e16176c2e8d9cb0bf4ab46cc585daa3a2aaac2dc56128cd6166b658184a6371db42a685b1101e4c6a94fd29f0bcd615e1328beeb0ab24c4c29c8f50bc949062bb92410bc9597619484032ac607f4b2e58518fc6))) (q (ReplayFast.packedGroup 6 0x11a49e0842717f210248cd51b587121dfc3c1832d0f6e181c9b091b50a9a6004a04880f255a2e6a8dad6df0c3a350c5ca91fb02ea4f24637889d2c9a20dc8da8beaadbf2c3cc008ac8a6c34d843f7877f1632181c5cf94291b0610c40ba987ea9a33c542fe877ea7d30cb4bfb8cce9e2b470478a951d1b814bfe202840918fe3704b268bfa9e2b1dfc30e91c10f060cb43db8dc11aa64c442f692ad1b5a203c2a685f91b113b1620087cc8eff3c5476287eb0bda18743b691c1065a1edc6cb8b111a8a103430086eb0f8e35ec4a4854d2f8a1dfc21693051b1d3c563c1876d1d8a4a7c30e832d15922e3c20692fe9d8b3b1478a8d949d8b547478a93e91d8a17b29f4c7ef1b213b169f48f151d8a2e5c30098011af54fa69f48f15080a10246ca8c712c9a2fb29f4cb111e2b1db43c1832d0f6e153c78a93e902fa620ca2053e98f061db42a79293159120369fd880c9e2b10042a78ec50eda1e0c19687b727d2203ca6898371e2a5e5c204842d11ea4c143bf8c771b6659345f954d1962a47d458e53e98c3a1e0c3db93e9306e10245f2861d1aa2593463453e98c3a2c2297fc54f0f6e05f4bcb93e92dbd3b16a68861d23821e0c1968d971b82354c7628c7f2c9a2c7c0be92ff17f5534630e91c10f060cb43db84011b2e37046a9854f23ea203c6d65419885e2d8aa04c61d171e60046a1536d876a31fa407c76d101d21662608540901f189c40784730dce2162988c7ef1b7546fe2a794190f8e1a94354893111ea46fa8fdc43126213b163db9837163d24ce8e08b1e8fff07340ba8933107a47ea30ed4d10712621cc3e98810fd616d43b6856d0f061e4419687b703be18742ec9273174625446c38ec50a9a4db4a04461d8c0e36545cb86ff0f96073420093c9113a1ffc30e5887a9a20e243f59273163961f6c40876d0f060cb42a7929315923c5421693050a9e4a4c19687b7173a4fec47a987cb10353441c487eb310161fe2a694090266238c42081bea9a3621cc44987f0eda18042fe8b111af62e5c206854d08625342c3fc7830eda153c2f187e90a6a61fac44d8872382622458f8d97174a10342fc84312f8a3622c44c76d23821e0c2a792931749621e9399881310e17f46ca58878eda1e0c2a792931745621647a88fb12624bec35b83e2b10723d447d893125f61adc4825881a4e647046e0580188621db43c19800b0ff2e7c9498d90a7ef1bb49fb580580fa6012ba0d3752e814e4e9c997f0b0fb05f4a20587b885e2daac3cc6f92fd961de038803f007a01bc1e98376b0eb030c817561782ea4f24b0b91b4b0e701d42a053bd80f24ef2492c4c91249601603a8542a623601498853c9865a10c49e452ff84ca5b7a435c50725fe21aac38c80105a561be63c8c0505fa2f6ac36c3b518094a4e2189292999f0cb4667586b9b5a19e46dd5863a3960f7613383dcb03b1b0c3e557c988b61212555d1cb254e2aaaae3c6f70e42571aa83c7152a0d21be4378304a8471c7ca11561582a2585223fc5830b0a11fcc3557c3833e4102b55c17d2d555e9e37597c8af3b189c373946caf0f1b2c27f546d8f6e1c5c1338906a7bf5e1c44c4f1582fa3c529cad13703423ee28e0d46d0fba47046ca87e51b4210cc3c197a7272a4becc2b895d1b0e17fcbce5395a8da1f748e097a7163a1f8c6dc87e51b424e542198783065a60741f2893327be2fe41308c39080a1bdc390831118fa14ac15d87432ab25e740fc866d0a6a36ac4ac8d51142e5f0a78ac7b70eda153c78a51c18fc61f74a368db90fca36843e883d706f211445d1853528da1f7458e81750fc636e43f28da1272a0de4c3186f7238230e449992fb12ba17eca068d64b0c751b43ee8b1d0fca36843c1832d17f210242fd98631ac9604ec099396b0d7049c040585f88d21622be1c76b0dce18f29b0c6f326c151b69ca87cca8bf45ac2d45395a8be53943ee945f080210cc9ca85fb2f864e543ee945f0f0617ec6ca8433163a05f4a369857a5f6257444e92a90aaa1f5c35885eaaf874f7cbd3cd9502fa2c729cac7dd28be1e0c19684011aca4e5458e579da72e3592b96c72105e555e695693030de6369aa2fd45f2af1563ea8e8d9caaf31f8cade84012a3a2fd46c896d324e622746a68b19255253f60be923ea8fb05f4bac545fa8be1c043e4545f8fc61f9420087c90de636742fd945ea8db17fc6c35395b0c62e8a42cc8590f2e4e52a2fc7e324e64ab46b08da717ea353438a86272da65b9444d54598d661f5a9cbc7150fad4c463b6832d2621311638b8c44a71709bc1794f2f8d861b2c3a14f17acd20bca755c7270cc90a6614c82a90db1311638a8c44920318a4a7e88f0919f4bdc478480f8c4e11ccbd3462b8c560cbc407488185fa51f243ec2732b1d1e4e0af81428bdb17b41c48cb68717098c17e829287131e4c216876d0f063aac4678f1708922e6461789010802106c5898c73076a0c9c08e835510fa21dc46392f7110251641c583891b3604cc10d87231afa19ac3058607091a356c6c580c32869240678b8b991202362c7978d5b0c165e72797c9011b16233c8fa8d990c4e1db47978d47261e48143cb93969203233c8fa8d991d561e4c78b8449185e1e0ca2f8d7d0b621f3c6a389010dce11cc6cd87232715517e3038f169e5f153c3da8eab119e1db437f946d18e6517c3d54f17919e) (q (ReplayFast.packedGroup 6 0x62563ab85eab12717ac3ab922aa54b4a94bb2589191f621040e248cf919e23dab80c0c32e021eaac47c4b9093961fe313987eaf971b9cbe59234a89f1bdca2750f98f6e43e229bc4d309fe14dcb53588d82ea0f8ac45cd013113103458f52a5a54a4eaa674c74301f615021c4cd3d071233a283dc6031a7d069e0e580a5034d3ec683d8fb0b10f10dc21e8c9eb1071f745d1528384364a0a148c29501ca0a42c40d205261e23dc3cb8a17246961fe3749212982f1c5438b8c169bc31f8c6f057cbaafa5f2aa59c5ad2965618621a83e0a9335264c30894aa2df45ec81582c922dd61f621c83e0afb75f6c2cb583784ce5f1ac08d26b0f556006bc285ea924b11cc3738924a53f1e3c94f57fb8a9e11cc2bc4835917a20d2b8fd71f0b2d2a3e3d9832d151e49eabfbc7df1b6d4fbe2a685ad0f6e0cb4099878f27dd245e3c58916af5b610c90257a981f6150abb4d23512be1f1abacc7ed1b3d5d4ebd688f6ae37472c3fd945307c121ae38680c310d62202974c721244d4a961fa92e92c76081c952473d8e7a1b62b80c8f7118e50d2941c2fb25055b7637a943c926f5b7449b4e138cee19bc70956f78b9a1e9ab5dd1bb26c14dc62649370acef1c7497e5615a40a23dc45e84cb08e61b9c27355f5a40a560498d449f896e127aa8bc09303094bf637886892cda3e3432392fd0f4953f6049818ea943130cb3b51d38dde029c8e953b78f5604742a795f499470c9c3bd84708e4b1c9465042d5849e07cc16a822c8e4b1c94651536d918e1422415c82b10a6545a97fc08501894a4615295aea4bf550409f52578b361d9a8bbc5c30b053c5e15596d09e2b106cbbe4f1186860ffa762d23508e65ea22abc0bb2e3209fc1fe41eb83d637042ab92ad1b5924ce01188fd80ea04a23cfc21f1b69155e58f81eb1b822acc680855726da31fc193951d0f3d1fd63da92670aaa4d5a3cfc76b0c6a61ac333948317f5199e20789328aaf07ac6e08ab31a02106c3e6438d814e2fea0f5cb1f03d63c52195c279276d07ae3b48ab31a020de40f58ec50656354c375838d1b6a155c5fd8415014e1f1c4a588bd2ed213b22abc71b0c5e354c37583350f7e29cc537841927565d9437b8273247605ccb1d96cb03f2083c1038dad254a365cba98d792b3636242aa975911ee285cb8597010cda495c333852b08c213821c6c32b03d62acc68083790ca20e345fd84192eca1bdc139963b03f2083c9038dad1e2e19c4b858c3b12062364b7b438d9d8a0e342958d66871b0cac6a987690dd610543e3894b117a4a421aac55524910cae29a8ec483d73b145598d010f82497c2158c7f08260c9c9b683790f220f3c3b485351aa61bac3e3894b129222f443d835506a64bfc6cb84cb065607ac05284ec86571da49f641eb8f064db45598d010ed20de43c883cf18fe497c3e0842b0a6a354c20986eb0f8e252c45e894911fa0c9c43d835506a652846bc811b25fe365ca7e832b10f218645388a6d1b1217040f5880b04720e34b0a8177265d07ae3c1936d156634043b483790f220f3c63f925f0f8210ac29a8d5308261bac3e3894b117a252447e832710f60d541a9811b25fe365ca7e832b05061cbc3d88a7114da1e7c788824523f614ac402923d0aae359c8bb8311055630ec7d597c7014207ac3fa54fd8ed253f43cf84af264953f62569324a5ff09cc37b85fb1ace4bfc18882ab18763eb40cb90fd07d62e9421d918aa5ff13240fc82bd013e13b292fcc7f08264db41bc8791079e4612762c7eb1b452ace3c8837907ae47045598dc11d8a0f3c9b68425163e10348c24ec5a3822acc6e087e91b763b146d18769163e4bfc33694fd0dee4ffc2958dad1ace189c3388db50e3614d43a18d530622497c61d52ffa3822acc6e0876925fe53f65fd93f717494bfe8e08ab31b821fa46dd8ec51b462c7c20687690c3a35e4a7e8c3b199e4bec4a787c70dca1bac97f54fd8dee09bc188852b1ace14d46a986eb09921f1c4a58a17117a13b4b5d809f08d20af49e081f92e1636b243ac87506094bfe6d691d11aa53b168e094e31567470458f832d0f823b146d1931124e64bfc3798d530f92365c0be8ab3013e029c5fd964d26da31fc3b794fd11ea23ec43d92fb06a6333c48281f91876098418882bca9fb47049398d53163e3b146d193110de61f24a7e8d969567132c0be8ab3116e4b242f44ab3899605f42f488fb25f624143558ab2a36b05f4adc4ec5a3822c7c3db951d1b763b149399303255a354c36d87011b5a2fec3138265236a029c44d971b2ed3132c2648d970bf6359a8dac409236957ee390826f062257ea78bc72104de0c4478b82beabf757ec17956df8b16157424255eb8996241aa68c40718fd518618b97faa87b1efcc0854098f72559a914c7bd24514e0e0ce9768a4eb09f493a52278f7a489a8f7c02123dd4dce9c19372a6c31e1c9cb531b8eee50f232cc7850cb148d63bb9234a5b31ba4a3041f183e257aa8fdc77525b12ace26584ec92671ba4a3081fd15651dfe37a87428edb1a04959461d8c3a1dfc1c487eb0bfa17b230ec389126610348e0861d0eda354c37587c71286478c8dad3c917493c563f48dba901f1b9cbe543898efe18743b6856d0f061e4419687b707ae3c54a6883890b6a46d458e8d510c0e17646c38f490a9a4c6c490880f023a23546d58c7d0ae6) (ReplayFast.packedGroup 6 0x5a1e363862d0d7e18bc3a184c301f2094caa1869c9e1f3c1c76f82891c7138b677f8ed3051238b2452c243048e3b42221c2831e3e3c2c7718ecd1e6e0564919828931fe222c71e88a5011663ec2214ed788d2161a735ced71e1e0d3c735531fb20a1b1c35f931f1bde57e43a1531f83f200fc7638e15320a1d8c316863332720dc4b43992504aa057c0818213263e4a5c18890b7074a64cc229941b258e14a46e08dad02e65c2c48192c91b2e56e46b35687ad0e6414c97825931e564e6c8286c70c5a1afc31982a5327262bc3a15939854a5a1cc8286c70d7e1d0c10598f2ad0f1e9cc828e151d8e1e940fc862d0c6657e43a098af1b5a370437287712e1622bc4a4968708021f1ab43c4c10ec60dc40b59686b24f42dca6e4e158cda649c3d28e14ad0f00fc36886bf057e082cb4359378da21afc15d8c7f150f2a1c5fd593589f6121298fc62d0c6600fc12a931f042564cec9287631bde0a940a08370b2573b3c31c8ef29c2b18b4c958e14b2631604c87592b8c5e64aac97c6c70d7e1d0ac93c66d320a1b1c35f99270e852a1e2088a86a3c364145398a6f29f60f0c63f8f0d0dca0ebc36886bf129622f476e8bfb2abe0af4736809f0a5214cc6b391e11aa53b764a4887b1296285c3b886e50ec210440fe8edd0c820d6408b856f0b0e35e2c96c04129f718b431884bb29f639b2c93d9270c5e64acc93862d1c2b18bcc768e14b25736d43388dbeb24f641435f8a730062649ac94c1cd163d649e99880fb1cd964963b1862f0c660e9c47294dc9d833b0475a59238f161fd2c8cc6d10d7e0af41888452b22300dc121886c83f709640fd953b898a54eac82d9111b761afcc8c83c326066412c8cd9111b766464ade9905078a29cc5379923324a1e8caaf85d4b24b647cc88591998fe381cc86862d1b5a18bc5fd81fd32323b8ac91d9111b7618b46d68da3321a647cc6887ed07863c346e08c7f1dc656f4c90c1fd17f5647e316862f3233130c9a359119b766444c8c8da30d7e6476981991b8fda3702c8cc62d0c5e1a5c30f87a6b22f18b4317991580f201dc34d59138c5e18c4c4759118d7e4c0cc84590f897a5acac86c62d0c5e36b43378db4b21730ec17e8bfab2131e94bfb58d18fde6342152c62d0c660a94c83c255042564166df87e91b81640e76f86391e7554a60059528b2031e9c2629250b1ff06d40d78e5b1d6658ce0859632b1fb18b4317869704a64d469a8869ab1f7396c79b82cb1e1563e6316862f00ee14bc34d5159869a0d3c8ac58f7a77a63d626085469bbf377c6cf54e3a9c6368a54cc263153163ce26198bab1e3445426986f509fe14e4b5358ef963e35e408e8c7eb1db36d43388dacb1d715642e08584b1d31b143668742afef37046dd87e91b7d50e685e94389bc71f74bfb4de19bc2378a7dbc7211f6d377e2f68ddeb0d31f94c7354e5a9c661a46cf54e3a9c636f43f08dbea9c75394a7158e78bda35b2c72c4cb099a34fa98ec4c12639638e3f08d94b1c335dc3f08d6cb1bf30b417e8becb1bb36743ef8da0afcb5f941fc58db8fbe296ac6cc7dd14c525b6208841512d9635e2ac9466b1ab1bf43418648af83170c3d1574186d20f324a3c94711763a029bec6930d2a020290fc7232f81482e34286628aa747a405f85048aa333ec67f87e919f907ee01f921e814b094411640a1823a4c244a688370352028405281a5129223444a58a170ee61bac239976926364df42bd8245096207ec2a8855302b6482a9bbd7490dfa1a0c9bb55938d065d027e8d2970f7a1d9c2b3855b2b2600ba51bc11d1fa128d651a8a370101634e05b80bd0dee5942a01c10328055a3e029968eb1a31f9c6df5715a5c65c541694ac7848e2b1a41ec83d037d5aae19496aaa77310249dc584f8436613ac67c6c9250163360b19480b197465c83e856f23355e6ebcd9200859f1c4c16758c9a5921d4c92458c78dda10543e353f588624fd2c62c4cd06aa49e428458578fc2367aa2cc55530ae2aac1f2895528b1630e37987c8b1830ca43ba9844b17f1e1c3eb57e182660e42940c78b25015e763de86cf09be5f824acd79d12b162f63c287d6b05b43a43de85f709ba137cbcf8766a7d31e349f453998a9e4e629ddc40502fa4eea8dec62730592a5613382d1152a46f2c30c7530e8e1d343aa91c289e3099cc3044e989e21aa427458bb8c5e18b434e58b98c0e177ac5bc40b0dda099444e894d02fa1f1c3a583e2b16b1b9c3b887c6b16703e490458b18cd6199423096f0859f10bc667821f152a0b3a9efc32928ba101c3ba93deb15f096410958ad868209f41ff54cfa05244ac0d890cca18b0dbc12894cea04340840d890c4b1574b248dd85e90bce1ac43a787d6a5031c4494054b78ef604741ab543b825a584ca5b53098dd64d6a8e8c4192eca0cd4a1d930923a25d9ac54c08d005d4a9620c92a4af471ef4bd153018e22123c3149300b14f00fc01e837283d707ac661572380e200fc01e806f2e4562961b7847906e94a9619a90bd25495d0639197f12e821992c51c5fd172d24963138924b14319e43388daeb13f32f430e8cfab13b07345884cd799ae187468e589b8c02361aa2bc7b728ad62663388e80a89305fca2498978eae179ac4ac55502fe17aac48d8910bd5515e0bf84cd306e226c47b989528ad624e21a817f099a60ec44d88f73125))))) (q (q (q (ReplayFast.packedGroup 6 0x57e4178842507d6379c7594e6b868e2a1c73b81eb1cd6581c5e3c3eb08492b46bee8bc715a13cc636386d105e23a5479b4de78cda379a78dc6c70d7e1d0c29a95f91d2a57ea786c265308917d68f185f49def1e7c61d4ef3b22e3c6a777d5bd08413a5631786331d17094c1184e779cee3c9a73ccc7f324236b273bce771cf139fe73f8413080a34f273fcb59080e2c1a73cce792b7a31fc5fd840f163d39e663f8dc108262c7a73bc79f03d60e9436887630c5a1afc317863306de0dc461d8ac31bce62bcade8dc12d1a0afca2799009bcf0e9455dcac303d61e924f8ce7f1d2a194c745499d9d3a39e41c08ea08f3f18bc31983a5058a08d43cf84551ddd266eae280652d4d0e261c48de683d727c41d2862d0c6207ac55d8e771de650fcbfb8535133a266c03e84849de7643ca9196b29db701f403f83cc9d87642c6dd4abb957639de0f590a903d60e944f8807d00fe12f4a904cd399a63b0a6f2c50122d5266e36386bf0f46266a6ecc4ab09523d32669ceb70ca63b3255dc9f129c63ae46ec87a28b0f05a4ba043d38c5e18ccad841eb8b0e0f4c0f589f1074a1b1c31686bf0c5e18cc3a1952504b603ec15282311bca05c455d992b1b6a194c6698a6f2d1d37961d289f10f462b0a669cf390c723b6a2c3c58707a627c4316862f0f4663b46df45878982161a4cec1710d8e1afc2e6899bae9a1d0a2c3c17103d627c41d286c70d7e18cc31887430f96096c07d974d2cc659840188a73005d0f4e4f88f3f03d60e9436387610d7e1d0c07d952504b63bdc1e995bd0f96501c1b48ef31cee3b344cd87a31e9a161c2b78d1519a62acc6f2499b84b627c40b88f0d1c7a06744ce899b11f10f4e0f583d31bb329cc79843d393e21afc0f586c70e86096c1d295251e7e1d8431786310f463d34a7183d30a5605a40b1849d1cee161c74a95fd1e8e15bc2c88dd89e6327c435f86c70e86096c1d2952501f605c447c8031263d3bde76c83ce9de748249e686250f453ae66dd991b1b453ad612d88729ccb0da4af04e5d8ade39da0f5c9f10d7e36ec0f5991d1b4507ae1d281eb1b7e187c3d14ac383d636fa552cd01311237024f8c9f1323d283e3bb8eb493e339744f8479f8f3e330a4f8d4fb0d263ae43d0862f074a18cc12f82310ec218b431885350a5614f424299131e6227c49238a8b141e2a94561821f19852b0e3178db4954b3cc461d4a0f9dee3bcc732856f1af127c61d2862f009e283c56189f12bfa087c5528ef71cfe164477a4f319d721b1c12f86d11f363cc45378a0c9e6353ec75c86c70a6a097c29e86d10c5e0e94319823105e20bcc29583cb2bf23cc4aaf84510da21d8c96983fcaabf1afc981842a9e631afcafd4f058d8e1b4418a80ef05e53ae675c8da29cbb18b43178e5c9d733ae431783a50c66097c11886c70da218b478282f11cbb130c72e4f05a9f63c1434987a104be1b44363862f074a18cc1188eb90e820bcc077955f2bfa11447cd9247241257c435f8f3107d61f2caa183cb311663baaafc1632cc65a7a798d4fb1e0a1a4c12f86d10d8e3ae43a08f9b0c5e0e94319823105e603bc92387610ec6533408a8615019e29bc94b4f058c5e0e943169525268d3ae66d194fb0f4218bc1d2863304be08c43168f31187662ccaaf84c3058e4d1c3a08eb90c363c12c8ccd01320b10bc6614f31a9f61e84c828f310c3662cc75f5905874a1152c45c76102d21612c26c3a51985557e77b861b1d6d53ee317862d04be0e9434e807d07a5478696c984d2ac53c360798eddacc202d270ac4c504ba62ea553c62d0c66641a1d2c3a5150f1afc98143a5874a622c12f98f3150e10046e0862d1b5a1b945378a7331160e9470a990507860f1c9be87a118fe2a9caaf91e127fa2fea553c2fb06320c545fd8c3b03fa4b641318aa6950f29bc6e08a730c5a36b4c4583a5320a646478683c3078e4df463f8edd06322a1a76ec3a532320f0c63f988b0f4229bc53999051e1a37043168dad075e1b4435f82bb29f62fec76e93fcb2330e94c4598fb84be63cac45ce151e9d5da66e094d1a9a23402b46ca730da21d8cae283fd3115586e03c8533016d570e316862f04be12fc34e531f94de2834a714eb58dca5da2712ce251d720a2475a4ea984260d9c15f43a5974a0e94a6e8763074e2c7c98f95c306e6586cc7d992f1d8e3854c829933084e3404229991902ea0ba4ae284439cf239040d88e96874b2c7c98f87632b860dccb0d98fb1d8e1b4435f8ba5074a3ad475c84431d2e571415e8e2505122fea1d2cb1f074a110e0b9817721d2365a1d2cb1f039a368c98f87632b860dccb1581410b8207240e5856d14de3b1c0819297068e29b4538961b31f664bc70a83790d8e1b4435f862f0c663aa415e8bfb084e3ab41f58093074a110c17a95c984a608ba756ce9b1d3e0a247114ea98282163431895c51d3e3a847568247101612a4b468ea8ab8729bc98f961b31f664bc7638e150da21afc63f842508560af45d299332b965724c9c96070216570ac9ccb1f326f064473959338ec618bc31983a729ba0fac222822f04a63b3474a81ab1d6564be3b1862d06de36b4c9b8dc0b1ff1314c5d58fb9c2a64143a08f4eac37586cc9281612e695a1e03c80773175586e76399050ec603e4b43961b07515a1e35f86c70e86130c316862f2d0e094c0b787a70d39) (q (ReplayFast.packedGroup 6 0x1fe440a80ab0106003404395331d392636747862f1e762044aaf8dd90ec212ecb5985851cd6379478280e71e96056c3168631090a138c59680411dfa38e474d804b131a26444cc86711e8d3a6e019862d015e20241418289102a455cb3c8e9a90231d8479d84bb2d6616147478de51e0a039c7a5815b0c5a18c424284e3165a20444ca8e3910363b8a77ec7a9078e2cc24cac62d0c6212ec242862f009601144c689911ca6396c337916b0a4a2652771c0330c5a2024057881505060a24b4d91571c8937961248241048e3b8cb118f1e90373cec31794e31bb1204678280e705f63a3c7a5815b0c5a18c479d84bb090a138c5968ee52c4238e401988111dfa391c25897d490233c14596862d0c623cec25d84851e963a3c71c962105f63b94073815b09c63964019862f2d360b2440a88111012206c6ec8de501913a3e79d8b2d26f23a3c79d84bb157a53ec7834e8fa6f212ec55e87612d6616143168631090a010436887630d7e01340778e6b1d1e0ea4ae5847f04b2596c15e836f291e4c0c213537980a24de2a7dcef90da21b1c79d84bb157a0bcc72c82c915b14de674a86731d1e1e9a91bd4fb1e752cc636386d10c5e18cc128822f046248dc1cb80fb26f12cb67988f3a964f2cb4598848f164d570ec9b8eaea16f3abc0ca8f269d1f12fc316862f268e64b4ae14847908e0c126eecf050c5e3cec25d95fd2422376474796011e6238e479d8f31216e3c1406f862d0c6212ec24284e300821b1c3178633010a5a6c40a88111012206c11b81ff1bba014411882c5005e020406280fb26ce06c445283971d0d581e3178f3b097657f49088dd92c0218b4318848509c61d84b5985851e623c1402086332c4642dc72c804d01de00bc9238083046e096cb03963981ce038c71556079d1e201440980ab1c7137666ec8f4109623d1a747c15b029a3a3ab01c59110153bd602580491de94f369e68f42a16f00dc0198e269bbb08dc85b81fe9bb737743388ddaabe33d34b1c8f46ab83097c92355b186da57e2ac5c7991b6d557e289916a9c0338046cf552384760a2c164958aaa43188c76754fb8c5e538e288916aa82b1a5c9a387a687370e6c1e953cd9e961644748531f88161f1a854c54d0af13c6e3b0862d0c62122478d84849e7f019c0ee4deb8ec216a47a18deb1e953ce631195529e6f059c9064f318c5a18c425d99349d67013c0858eb29e0b3c1479d876109765acc2c296891d913c6e25e85849bd73d3c74887970b2237aa782cf050c463b22782cecf1d913bde3b0804f00a616a2779c04d28293b4e0b584c10bbd3806316862f1c013b3e0b395529d9b5304c6e4e6b809a39aa75bc16701e20792759c6330c6200ecc544ea5849e0b7485b4ea18c46077a74fc6e72afd39e604280a89cef03e49114e4b81e2488a721c25f0f4263ca712c16d2e69379e024823f10092a9e316862f09862a9a55ec62d0c5e2a9e3a0925094f3037c0738e4a8f3f293c96c89cc8ce7094cc7943a5b1fa1e92178c6710cde36da16cce43035606b471f41eb8f3e0e9416c8673085a2a9c61d81eb0f3e613436386d10ec60bc45d284311a020fdc53c8abc9577013402882f8954f6134553867283d7613433981eb154f10ec5d241eb98761e7c339842d074a1b1c368862f03d6481c1788abb154d07ae3cf8673085a0e9436386d103d638946f382f09c4b1e7c55dc311157907ae3cf83a503d60b6674a883b157507ae0f5876306e60dbc3cf8673085a1b1c36882f105f2013473582d88f3f6134339842d03d60e9436386d10ec618b431995bd1cee34042178e25314e29cc5618c3b0f4a3a54c5782f105f20dcc77980ed0f3d389631995bd0c5a085c71286729cef18ccade862d0ce610b4b2782171c4b61340f583a5158639e43d2866d1da63b8c1be8e951d9d1e7e3d287a702d64df216cc2d9084d19ce1d28cc3074a2b0c3cf8c3b0ce62a1c73b8a73157a1afc18883a510763c140f587a50f4e0a943b1954302d60dcc2154abd83d65fdc502c62d0c5e64043d2483b8c5e18cc12782308ce73bdc33983a51d4211447984673874a3bdc7508f310ec607ac3398a050da21b1c7cd8a871cee0fac63f8ba508322c7c5fd883b157a2aec36386d10ec618b43198e95315e645cae082f306e6076c04594031c4a3ab241dcb1f1d3e18b46d687711dee1b443638ba5074a3a846d181df039a3b3474a82f3017e20ea55ec3a5158607ac55d87a70d2a2af2750ca870cda2aea502d8a71409389671281ab0326388274fca871b8103ae07596549c8739ec0db8e429bcf3a5455dc1eb0d8e1afc3d287432fed19ce1d286d10d8e3bdc33982f31d2a2aea339c62d1b5a0d1c5438e771dee379c21582e9017e1de43398e9f1077077c5438e77080207ac5d28dc1163e368c37281cd0f8e3aec75b8943070220ec0e14e9f868e0e9478d8dba8ce70d1c5438e770ce610ac397817303d61d8436886bf321257e415e9669174a2c7c0bb91d91b2d379e3398173068e2a1c73b86d10ec60ffc2124673868e1b443638ef71f362a1c73b81eb074a18b431786331bce572c75282f304623a5403b807b046e45247508e411d3e3acc1d980450856076cc868db51b5a0a0c74b867314da580a752ce6b1d4a0ba44ce4e6b807a18cc3188093020a00ba6f3c3471dee2a1c73b83a50d8e1b443178e6b240e) (ReplayFast.packedGroup 6 0x89663e87dd18f5080e0ef81ff80b23b220f4c03b0c6618c4779405b8ec2016c2d440ab8d9e1afc27f405b896a57f202cc05b01b6020c07180df0156016470f8aa71d4a38f471481ff1c6a116432981e91c425b5c71181010356080c24988312c09080e0ff8e35010611a436785911c6e145c30f84c123e107a6071805901562a9c71e80df1c3e3a9471481ff1c6a194c101804d2c6607a2101c0830c5a18bc01f8225156907a602c80e30156037c70f8ea51c522a9c71e81ff1c6a194c36887630c5e388c1018e2f07fa33e41ec81e8844b18e4713420380b2038c05580df1c3e3a947148aa71c7a07fc71a8653010618b431782a51c4e18e46d241e99c620b84b2d40598c6602ac31694cb01be020c3178aa72be6396c7228639043a016472a81e911ca39441018eb3073639043d48e4f035e1e745e642039ca2395472987610c5a38fc2d4859103662eea0f4c0df2be6016472a821d1ca6020c0558aa71cb618cc31694cb1c8a18e43178e470ca607a43d18e0c83d32a9c3cb8e5a80b3037caf9821d1ca6020c0558aa71cb618cc31694cb1c8a18e401d80db0c5e130402c8e3f0492391c3298ab711f26494727838119c90166260808301be57cc10e8e5308b202ac5538e5b0c6618b4a658e450c7200ec02d80db009e059447c80811c9e093c723865300b222b423b856d03b101660f4805b00b2215c427891b044a080c1da867e8493014441d88f93249087628881d483ff144c0eac62f0c625ae20e8c459092102b61108134815758e4af98a7881073cec78280ad01063cc4b1c40839e76020c782990f0ada64c478d84e303aa2cb471c81ff1d5e5764055815324aa5b5c4228e5903623a42063c2370492092c12280c71dfd02ae7828f3b010664c442180ab1e625762055cf3b0106643c2b681d51e0a208ca9399311e36138c05594f91e62020c71188451c4102ae40988232a5202aa056cb2d1e76020cc988f1b09c6643c2b68f0503aa38e407192371e8607440568eae83a33c1479d8083165a38e407184bd32623c6c55e8f4f03aa054c01a81d109c6643c2b684ab043a3964b4d881510262094a878de729f2092c77c8e9107363c6210ecf3b010612f45968abd1e9e38e40ea990f0ada3c14020804d1d4a58cc77c952f1d2107fe07180adaa4e209c05641d59e76020cc988e7283a33cec04199311e0a57640e88f171ce63c140cf8f2683a33cec04199312b863c12063c6d10c5a1afc3198ed11d52381a057c19303a902b60c9967881073c1479d8761165a12ecb598585010638e40c981a11d5e3c9cb2b80ad01063c1405781cf03a207343b08f3b09765acc2c2856d0c5e00cc0c98f4b1e9e3c6475784b10f3a092c7358e59008a0214b6a806125ae207c4778891018e16ec1de8501068e45acae593cc815f020c3b08f3b09765acc2c2856d1e0a02bc01980e3032606847a58eaf1e4e056c73596571cb23c6402280ad1e9e12c43ce824b264102b678280830ec23cec25d96b30b0a064c7578e6b1cb202140d08f272cae3c64071862d0c6212142718abd26f256c47838ef9114a3b7c164828910de02b2057cb2d1c71020e5968e391e0a2cb479d84bb01062af4b1c937903fe3d2c316862f006650543368f0502b63cec25d96b30ada18b431884850d7e18bc29a8525260645ac77a861b15d62d045948b4916861e3438886e50ee218ec48188d90cae3a0432a821d0952202a043c539322d020e0ff8b2d0c5e18cc043807701f608c4041408783fe3c147a5815b0c5a18c479d84bb090a138c3b096b30b0a2cb4317863308fe58e40438231046e38e478380af2bfa48446ec96011d3639ac77140af9e7612ec0ff80870c5e18cc118807b0ec25acc9a68584810f11fc59680839c723b947828b2d2c7207fc7a5815b0c5a18c479d84bb090a138c3b096b30b0a010431786330066500cafe92111bb23bd440280af10260a0c055969b0106021c33a9297024a041410b8eac8ceb013472c447f83fe3d2c596862d0c5e20ec404804f00a63bdc4c9898f131227c4af885910cea11fc71a480983fe20ec79d84bb2d6618b43188485165a01044c68e3908ff07fc41d8f051e96056c31686311e7612ec24284e30ec25acc2c2862f0066038ca0195fd2422376477a8805102602acb4d80871cb239ac75741ff8ec23cec25d96b30b0a2cb478280410ec618bc3198811133211fc71c80e303fe3c1c472824f248e02040af83a688ff03ec78341ff9e76010425d96b30c5a18c42428e8f03fe26647828f4b02b62cb43178e3900662024aaf899508fe206c48f48099e0a2cb431686311e7612ec2428f4b1d1e01044cc8e3900665acc0ff815b1bb23bd44c88809102a11fa4ccce8f0ec23cec25d96b30b0a013c00f80671d8e581cb118ddc88ff3a3c1bc8f051e96056c31686311e7612ec24284e3165a01043178e39133202ac90880832bfa04f494b41ff8ec216143168633046e07fc7729623042a649402780fb08fd266601980ab2d36003472d8e472aea394a4c6c7610c5a18cc4c649919d1e0de47828f4b02b618b43188f3b0976121427187612d66161459680410c6601340778e3901c626444c6c23703fe11fc10a48119d1e0de47828f4b02b618b43188f3b0976121427187612d661614596862f01ce379440880ef2abe37644c68ef51c72264673580331012))) (q (ReplayFast.packedGroup 6 0x3b64a8e869a939300640388143045e262cc3c87b900e6287c3ed869b0d8e1e8c76c964906760eb24e3c03d00763b9a4d3c779288d265e08e85b521150e6e1cd918706a241e24c5c29514dd260e407926d0f5525eea8e829514de01cc03692730c06150a4b4c3930ece211e1ad8ed88d771ed435d48318de61c743a14295852a29a4418951d14b520c60a189df052a29a43f18969108e593453189cd24e620c45468a271426281cc438975065a5ca24b4c72f028601b40388320908f1f8c42395bd30f21f9c3f189d913922754172927313a625a44e848478e5e01b403982fd108e25ae9398548908f61e44238ab9140607f44b59273150925ae01f803b1f2e029c4cb4847b0f200ec02082e524e625ec4c181fd13f625ac42389f8930700f401d8a0113162a4c540811d014e3d8a4bdc03d007600fc0208f97229e41944bd80a71306262a4bdc97b14ed260e23980a7130525b61f486d8923b0474830439b86960e6a48dc03f00825ed2477c14300da00ec01f80710e0609cc19082bc852b636c4eb806f00da01c40398a35157a0a54c6c891b123a010401e88a9151623bc3b290bd149e290451d8401134d0a563ee8abd028600f402089e713c6246c4b6829513ba271c4f68411115223bc4f2496d8f821bdc01898d8852b1f74037806d007a01040388073052a272450188a911de27f44b693ed13fd0a564e687170fba1ecc037806d007a0104038807304c6104414a8ab9115223bc55093ed15510a5620886eb0c4e0a524f1c7dd157a1bac4eb87c10f66050c02089e313f62a5c38b86d300622a4c37b862713a6098c208829583fa13948e293fd1296217c14a890689cb22bc4a493fc852b139414a49e78ee21dd455b49e593ca4fb44f34abf8e36482a55ed8db144e14d448e4ab79236280255ac7733021275ec6d89d7140e636454689f500821b4c3e08031149e1bd437b8a27155b29e44e649d7b1b601c40a1801906f208b43e0803b007e01043ee8aad13ae298c29a86d300c600c45138a4f14aa1bdc239821f14ea27348a58f9f05124582556c14313bd208e1938822951f1dcc375926b240925ee4bd811d13f129e62398a78930f1bd4018496f8a4a28ba412c6e50ee611ccbc641e58d0a3b620a1caad028656f44e64143955a261c412814303ca281a412caad30f2293c412840112ea1ff420489f51dc2284a0f2c825155a61e4527896f151a2ad20a1cab7142609944128aad30f2293c23980830eee189c4b781430f6601bc036803d007601043c496d3151e226c2a6854f142e541c51d8a41246a4714517866d13ea17ecbd187a503ca25d41ad8fb0956f20945569879149e20c455ac9f50ffa25d2556c82512de050c0208a6931b62ab43698031139a293c37a8a27293225d253cd3fd12be47124f8c6ef25b5269e3b893ec915b00f401d88ad1de2416401e803b2f312096412896f05ca050c4d389d7923a29a24d3c96f02860b944d387e7148d269e4b788ef24e6010401e88a914b62ab44e68a3b144e29044ba89998aaa474a4cac21b00c5264634287a28c971bc4325498d8f122a3a4c3d273144d25a601e803f0082261c239915b210e07f408e8968930f00f401d89d7131625fe053811d1ed925c63cd8799235d25be0a18a630fba29a4a8e8a6314b61f8c0a14965808e4b8248fd48f06764b0c115900e923700fc02089018de2193a477c55b007a01042c4483b907613fa411c6272681050e0a18a6f135a00f400b80150082208c0c388918ab61622411c06f00da208c30c81dd112200f401d801727a210b4224844b12ea284c09f8a07039a10341968f7327ce04cc52086071475236682f8f93032e43b2411c8910f8201bc036803d002e00540208a4703b625d44118a8b2572298c509818502ea10344568427155a1fa452d48ad807a00ec55f482392ea224400b80150a961d942ad8a41030e05dcbb085e7142623ec20692fb2792208a448c03d008222445238a69260616243e682e5127a4ae438087652e461082448c975039a25d4037806d0c32077401e8017002a01042c4855b030e2242453d2ef0d725122452c6eb265d1ea63d498769037439c80190a68287206c0a18a6e912f153c196886f82fe215eadd85e6828701cc037807100da28d4037806d002e00540a1885710de07944ba8187148e22440e689ac912300f401d884e90df1cac3ed86010c0610b4224844b10de25944c3897f12e225bcbd9929f0266165447a486f90de510447a89ad1476284c503929f02661652437c17d02ee269a42bc1431481213e83097d321dd15c689e97ab20c1050e03785fd00e624f495c86070bb601bc00b81431426281c51d89ad0ae2291a423c473014e3e92421cf35228520ee26785469063106c770481b903629ba413cf6520b2064c8234571826600f402085ad1d1a40fc86a857127dd206e44b881b104b01bc036807100e628d2411c93d140d206e5318a13127a18745034815891e49da409c333314d20463768f0c90131ddc95b48058df65fb23d4c33321791a2e028804d0dae1b2c17c44918de21a2cc14406188b2018445388b50ada53bc24841d7908e075a259c4b32f9119fe16483048ceb46e4a26822c8caf30ec2ddc439182911fe3dc87bf084911de2bf876687b34704578439b869e41fa101c78d120107fe0ff86230405092678380e11cb1) (q (ReplayFast.packedGroup 6 0x27461328bf528c656f46dc49cd82fa33ea4e4cb1902ee2e7a4e3c015301a43a24e2c17509e126b69268476931706b47f24987859240da4bdc5590b8616124baca7314961f843f38a6b2a3a297a4b7c23b266e19fa4b1c053009e15842d4492f80a6013c2e185a892374814ac092349203005413e96be91df2acc5d048bb802a1c8490386852b8e4bf48ab48ad82c6043ca75925e90270ccca22480581861c3428348038dea2afc031862f06f6276c29982d52486568a3d7c68712c51ea680280d701a6151c2a080950e425b023cfc015294111de0b5847729e504de0d581368edf531456e4749acce162a333c201016e0abcb2846638f7e0cd4acd46558f021c2c24786770caa22ec281464b82d615fca79430385960b248b942c7a03a405c163902e851f157c90d40a381460c0c1474649802a1d7c98592ca8af70c9c1da89a68aeb10641b744e582a2053c8c844c78e0609d405882bc852b058c92f422f811a5d520f1c151026d050e13d80cf013904fe2bd87490ae903560f7821480df00540374071802a03ec037cf5f11f21e92036c72719c25d24ad7974280831bc43448648807f0e9c47283a8807b0054027892e80371dcc935972e80334f8493c9762802f1af436682c0802b0a54537801900361ea420080151426050c4ef826703c6005c3b886e50f8e250c96491e3007a17f45209449135900f600c8a63045e078a00cc017002a006c14a8143151a00640208a6f13be281c196842f007a0ebc97c8812807b00640a189df00362a34503842f065a099c0f180170ee21b9401e803f06ee1004c22404180362a3400a8295028629bc52d803b889a287a00cc0151425005e00a8a130036010400b93c1149d005e01f8041002e193c5274017939a005c5278a630de2192a00bc1e30816006c5468015007e0104527864d0de21a0c3b78a5a802b0a54537801b028600f401f91df083229d403680150032277c4ba80171482182406a8a2f135a00ec0618662802f078c00d8017151a298c3b4814313be00f401f91df0832273413186ed12ea006420087b10f8e252c42f8293144e201452786270fd25f1c4b78a5a8077006c036806f007a00fc8ef81db0032050c20c8a752241006600b8447003600f401f91df0832050c4ef89cd05fa287c52d4017898e01bc00b813f003601b401e803f23be076c00a814301a20cd4b918071003208b420c803b13be27344ba8a07135a0bf452d806309ca2954053821f1eae3e240d88f74898f006c0a1803d007e477c20c8a7500de01b400a80d103b6131c30189df12ea26b451780c31ffa198e01e803b1eb206747e644c7803601b4037803d007e477c0ed8143083229d44ef8975140e26b4523843b039a447c1f589c683cb3dc40d88f5080e7098c20482931006333a00dc1e514d201cc5138663139a050c4ef89f50822198c333866d1236050c036807100360c844c581e5003200fc26382fd149e19bc0fe8a55229a1c8cbc487db0846111c116466780e627d400d81e514d2289c33189cd082220144e84663828601b4038801b0642079447784252efd192e52d81e50fd229a21eac775080e6172039c06d00e6006c1ea84e30a85131e00d8a5a87ab0a54537801b14b6078c30187ed148d0e6e3f6942c806306d40de90a0803727d414a8a6f00e201bc01883d5007e01040f1801b1202293a117c7eb148d006e531822f00e201cc31a869d0736284c38e81430032006c03987eb1212291c30184c726c50e6e0a189df080e6024a2e92fb0fd6253c5238535316a289a117c64b149e1b941178a130736602437b965d139908be3258a4f0e3a050c0378017003201c41178a551246198c116844706765a841d3422f8286277c00c80710ca208bc2fa8a07076a199a1cdc71d0f76006c039980907361fac52a8a470cc6180c263c60109350e6e0a189df28ba099c3258a4f007a00fc38986712bc647844e686e50c4e1ec444d8a17120e5c2c263839b0db20a6cc74464b807e010432545f5888e1eba0f1c1e514d100c60f28a6903c601043698a4f09ca079401886f700de01b40388073155a28d2272c1e5130e289a0f1c1e300e2010436981e500623b6437b866d139a13943cf42e5aac607f42fa41e383ca01bc0368017002a262c01889090dee212421182e503c6061445689749063018c3428eeb143d199e10f89c483cb01b4039897b03ca471c3e586ff0a91079633381e50836284a333c1e5083610044c581430cce19b441889df140e333c44d92f711e2204e4098a5490630794c3c807100e62a34a8e86a090271134982466783ca050c20f8a75131620c452d81e50cce2a344c5841f1026106c200876f8286277c4e682fd0edd199e4c581e50286107c53a88310ccd265e0ce81911ef9204e0a1801900e24c14bc4822d072e204a333c66714b507960f28eee8edf050c4ef8a551426281c167c267059d199e4bd8a630fde291a0f2c07100de07941ea898b0286006433394770676111c391958c8ccf10740f29879132e298c5278a5512ea27d450389cd0ede19c419383b50ccd265e0388143003201bc0f2898b12f601b401e801b008201cc391936329c2162c5318a4712ea27d44cb8a3483cb10044c5987900e23bbca4189c90e4651dc76c81e50cda27460a189df149e27d44e68a9914b52726777898b30f201c403989c9088e) (ReplayFast.packedGroup 6 0x15e2688466800300045298a6107ca28e452288bf147e13ac53384ef144a1fb452c826d12c23a34526805712064b243dd87b512c218a401c80830dea1c743058e8d145a26ac5268711099a492497786e5255e152c50882610ece377436c44ef89d6299c27788d3149a28cc2e187ed11ad13aea8e8a5924e6289431f84ea917f0f9451c8a450c0a22fc533951d24e614fa45fc7e10c0e29b2275d2ad14990f9652284eb149a0f94512863f14b213bca8e8a6689df1b9c02b890b0fc222fc5368ec709de23b231fc63f2afa23021f2c3e524e6299a1f2c9610072020c01a877100ae240c48587e10fda478c46a8a6d14b252cc37a8a1f0e3a28cc21688fd147e445449f922702e6394c192826107ca284247ed2c906aa149451644eb89d64ab453348ed947e182451648c1806600e427444eb948a13ac4b087ed1d1a2962275ca4504db1f84536400189d609b400045bf8b8a3e32136c033006a25cc1368a4d0b7e23b45128ec7118220e40d48177135523b64b9826d149a16fc47688fd14661dcc9bd8ec491db1b7c29a8a588b7f25cc2008413081a10544f98a111396128e10791d104e61bf4b1d976484db00e404186e50ee2015c481890b115e4b2445f88d512923b8c7628aa926b62894519840d13e6284419a87bf288a28e41aa85231459015e01b80390dca3b0202ac68927fd000651f84eb000229642fe8f0c8003294c53084a30b9a4e042fd916b0bf213ac51c878b145a123c38889730ada1ec43e086190c520014000805500ae17f45368535144a1bac26484ef235a3bf445b85bf081a10548dd92af11da26aca53826c9dfb294c24780331dfa3efa78dc08d03093c363ef8a6c9e0b137cb3a48d79f1a2962251c4eb094625cc2008413081a10544b08a3f13e628444e583352eca4b1c0c08ea4894729842758a33147e1dcc2518a251e0a17ec51644a3946625cc3b98a53006600e401a85f9147242a446b88d1107225240d48aa90f8e05cc52686df0bf6476452c8a2d0ad2128c0208689091e58dc8444f058dd613bc94a87c69dfb294c01b80350b1a123c908915d21124664158836d0855257e372895f155123f601c86fb090223f48cb44eb94a6299c27595bd139513ae93980330072547452c8a250dc64ab4526863f121622fc2758a2d0bf6522c51f463f8dba18fa275c0330072132437084ea9de704cc95e91f29dd71ec42a793570f553b961d787ac9dc700cc01c948a938b10344e2463f806e00e4337863e9dc300dc01c87790c8123f60198039006a12048e78fbd210e0ac41b69721004a00a447e92169d8b153cbdb495f92be3b12277c033007213ba469c7730a9e5edc46988bd1d8f00cc01c86eb29153b1601b80391d831dc43204b3199d6101c6344015802a2cc2756c01526393aa600a937c9d4b00547e84e9d802a5e7274dc0152d1d3a3e00a982c9d1b0054b3b4e6d802a4bf272dc0152845395600a97f49ca70054c334e51802a5e7a727c0152f5d125e00a84969c8f0054b8e4531802a14c2722c0152e1d283600a8a0c9c830054b6348f9802a23e271fc0151ebd38f600a95969c6f0054aa74e35802a4ea2718c015274d38a600a95509c4f0054ac84e23802a506a710c01520a5387e00a905c9c1b00547b74de7802a41426f2c0152535378600a8e6c8bab00542ea4545802a15126eec0152615376600a91b299cb00548f64bbb802a46da26bc01509ad2d2600a92a0863f005418f4b43802a4a5a017c015005d020600a808096831efc3de8188965b0544b0149378e2e24da594c6f104252bc603381da95d70a2c91e4abd8d1262ba55cc71d2fcd2ade04d84e0955b1d84c2f808295531dc49164aa184664f5c12987ac952f1d843ae976c8947159c2b084a2952b053c09a4a938f6246fa4ffc70d13fd2a363da9398951710eca1248bb91764dd233fc0e10cfd0f5619483d4950b0cd4a1c4a819bc6378253bc407318129d63c3945894df10d454a49378f0e24da534c7b5306d298e37b95fa93f31e3c4fc490181322402325c75d0c950cae3df832a8b7711042dd4a5b8dda4c7a52ac6cb3161293e3bb97fa922f1c4448b4a478dce3b12520c42f27d128ee3f2931093cb100c4f2457d8afa592a2bac0ef23b5074625381d089b70cd42ba414389b6050a48fc445123d08e611c9694946b01e4c7c44958ac61252517c0dd25fd24be2ac892e944f05a4b1a4a138f6e5c4a503c7b5283d280e21a984a94031edcbba49ff8dc656124fec7b123f527eeb65923093f3155499c49f58ee660f24f6c4092c2d279e3d897a693cb1de4b0449e38de25b82001c1510005277e00a84c504ba4c624eec36d2521276615396d093ab2e8c5c0840b16b51dbe3b7841508262f6a4e9c44b0e5651324e8c40d2791272600a87851b5e18bc3c48cbd06761e1c6c1874d0e9e27243df87b314be53043e9905d13a213342658d611a9a1bfc91c49d1973e179447b88fb120e20e436d87cb080250ac4ea49c98c32274467d89d3197a1ae435989c90bd24aa44ad91f3173d1ade35c86b70f6a153c9cc985293a7367476689d311ee285ca418bf504c630d4b5a841b18f22764319862d0106369c10b846903be50a476092d893b32c6419d87bf0ece152c93991d31a99275e3bd94b493ab2c64c6b9429270a35ca4e9c6b913a630d413195bd17e9274ea4781730bd1)))) (q (q (ReplayFast.packedGroup 6 0x68449d5097a00243940db90a49ec3531c56e4ef18332066c7b048279de2209a7f7d09721ce06c47f74fdf9fbe06ec0d781b91fad3f7e40d81ad03563f7a005c2c90015465e57a8ac902fe2c427f4cb7118e6073456e4fcd9eb23f340cb8fe8a3235a248bbc0f924461e9a8b0c3cd088e10828aed51d1631453e23d802ea29b0b142264887843e123c443514b9632447e58987ed1639445e58d87ef162542f62aa933b06a9357e3bd9488997718bcab34a1996924a3a46bc41d0f9d1e7e0b680f90f3d1f5613787258c5a1bf436c46498ec61922195c7dd0ee62a3c19587e10e4a23dc9548869129a256c3e38aa925e618fc35586db0d4662fc3ea88d71b6236046cd85bf1b491f563ef87e10f821f443ea8de31d9a360c6d385c5273d1f563ea8d4f1a8e350c2df8d488fab1f5429a94e48fab1a1450c8535223e571c617472586561f7c2a787dd0ee61eaca2085e502e605fc0bb86b90d521ac43e3894b128621a48dd863f317e47cc3ea98e51ac2358c6af86f514321c923eac7c1161e2c5c2ff87d129ca3dfc76647258faa1c9465f8caf19663dfc65d47d5986e309c6158f7f18651c96a478cf90e4a33b2195ca8f0fba1f043e8832b29ca378c29a8d4e86571f543ef87e1087e2a3c88b832b197a36746a68a5f1b06244c2e286910f4e0f1c29847d58ee61f5454983250fbe10e421f842d151e1f4485e8943259251040b98177229a452ca468c9ea29b110456c514ba91e2bd285ecaa921790cae2c687730faa2a4c19287df088210e421f842d151e15b42f1862d222e32f46a68c3519f6519c37d948f04561efc80782c32e56235c10d832b2e4e358288bc7e1151e1dcc2a786d30d1211a488b911f25e6252446885730b561e8a88fcbe50a6a2fba88bc4412b8e309429a8c2ea17b352499185351b4d221e061871925c65c5444386b926d93ab60268eaca14f12eca8f508783de0842841c7650b0541fe01180d09f233e441449116a0f3024c04c82f4a0cb014c25c95c08ed71dac0a0505d81ea12ecb3d476b8ed6500a82cc0fb0e82130c2a1411f8b2203f408f505382de176a828cfe921c206c48485049a37662fa823d6eb239a62fa801c78723cd3f462a6878f28093e0682490e7033a3e027ded6bd260113a623988b709d13ec689b9083032244221a2c02506893e960fa82309f3f04c456281ab03623fda7cbcad117193e2630d8aca98c30ca41968c609a431f243619674970b1734abb4b3b832e064c82d4acb95fa2b2cc288b8495fb2cec57e81771a412cee0ba817f16753df62e99652868b008c1a24f75814e1b8c26592712f2d094e028825301013dc60e6944302ee5e5447d4f6f864e080a7b2c1cd29853ceea1391f285cb0ca420182e499c7030c464407385fa01ca3fac78f0fe931461468c238c722fc260dc4091e75304624798c495771b1435e8aba885f30446978ce3085e3142608cc11183610f46524c11886e10cc6084c0d98462d8421f8c0c9ebf10dcc824f578dd24c9a41ec13310793b963368ee4918305f44604f51acc2598c0c6407f80fe01ec2ed4f3b84ca1bbc35d4f35a3761f5a798ccab064e319a173c2e7200a1b6278fc4690a96160a786d8af06dd3bf63bd93b69dc754248ab8a889d8f137426f802e9d8b0cdc1094ec18ac2486275fc3c30f493a76133843707c1377626e8e9c994704ccc484adb8ece160c234808294cf55b447b4a61b14a01ec12b94f306e1296603a83cc94a71c4cc0d491f845a094412987a48e4f11cc95a931a85f315342d8880884571c9c13c84450456523c48f91eb01260be2526ca1f260a4d443d24a4580fa4f2a516d157145a481a51fc25904be0dca51cc6d31b5928ce2468abe945b1a04c194a118b8617046cf4a0184b6095c15c49f389f6120a4e4c0f5054223f6b289692911f011c00384a925bd1daeb1588132b9516f60a885bd111e078a31ac8fd139217f461686350ed6272e9398c248ed71dac3f48c388ed71dac4e4c7ef185d1dae61889c9185219e436e876b26061c045ec861f099655fc23485830a96474c56c49c98cf25d2c91a8a4712162354527819715b123f63f18c3a8d5b1ac4356985491db621c60784331829235e3ef8dae91a718b43b348c1a70e078245fd81f03c120ae75f83eb1d2d031648d9465261d02b647b88fb25f62802006c33306dd002e11d882b103e0314005800d0159218621b94a489df09541b743dd994625520f0c7e1118253044ad81e10fae1acc3f387e11182218444e93030f9a1c0437f957917ea35341ee896116310f7620088bf03fa472458c41e18fce1f84460889d0ea20784a6087cd07ba22fc4e48cfa87bb10041ee83de83c31e243f387e1118232f43f387e111821e1c6c194c112b61f943f387e1118236dc31f8daf19c2078498186ff096613bc47e855922ed230646088ed157e234ca8e895b187229f46608789272e14446b248d391da54744ad863f0e2e1f5c3c38db30d0a235c4698abf091a35dcb808ba29183547446048edaa3a23b24b0c17d277123f63f38d7291db18643e894e491af5f046c348d39b0e3dfc6b248c192b618fc6d948bfa8de33ea392c5010e4a22fa1eec40102fa0f7456d48bf994e4b0c68d47258d0a29f4392463f8e1e62f2277cda72c2a3532275c24d2f7d02e6b2880b88947130c2a443e58832128a136c7b52bd5) (q (ReplayFast.packedGroup 6 0x234a326d31506be11da037c0f300dd0d76ad9864d06ba095c9bf49998e5e266499c5111a222064c7e2533b80d6019c2ef53398982187c52285dea2a31fa458e4a3597262e8c5478b969333266451a816b0f761cbc99c816b0f764544502836904b60f34a3a8424946b266430f8a34a6734c0c35f9150946b1eec397853f20a205ac8a88a351fc33c1c3998f4e9fbf0da43d249998c3e2662662ccc51fbe06b40d58fe09f3f01347cf533785565d3a4ccc999265f1cbc8f2905189821522423c767108e1e927ecd051265e06b40d58fd8a65f3ff40db90a09f3f03b403749999332145c99349998e5e1eec2e685d1264e1824c1f89990ec61d842a491c9146a01943d294cd1bcd26662e693270c1224ec7cf81df133243860e98ac89333077c0e98b5b172e2e3c4cc8b9490df15544374fcda07e39466f08e510f4a094c1d4484f9de2213a7cfcf9f155a24ea7cfd5bd1f3d23ae4cb8fcd214223ac8704f9fa64e1734562c51703be262e8f581d383a63e7c4c58ac4a64f17348b1c72f0a7d0c0e2ad893f07ce1134ab48424858f0c0c163916322f94c8ebeb8426a643083c544436186c24dfa88ec129262a008c05a80aaa0e34ec48af50558c1206227d1d0af037a402a7c5d17b264244827b1cf8b1f463d8c0d090709f1744747c581a320a94bbe6318c6d18b6187463d400b829e002a7d1c19d033e3e8a8a5c72f24da452a26ac4d50139453e8a78fb5032644128a7c19525dd41168a79120932f41144cb81931ec544e689c8fd2a29f3e9c0ce90729d8b398c7f4437786ee0dc25a4cb49229e384a1bbcec506ed4c860d08fa6a63f0fac213531d95a60bf456c5163859a458a949c7bb2e651e4e8218ba0822b1d8c3b0811483330664877410382061e4a821c7e917453dee03580670bb53db61b883770ec60ad2005c38100153bee0b594ec83a73e7c84e40018002074a778cefb209e064c7b6493b82ca4a4a413c93b104e3bc47bd9042a08b265c8225319970210345d153119702073467a530b96e22b245c08405104d4bfe35e86cd0d8e608c15e44c7869e3fa2159c7670566131c720528f884a383494752fd88ee0d8c8af52f996362b741da8ae8a5df06847c2419b9f2a066c8774b039ef206748204ae396aa2c0c2038ae2837342bc89b81b921dd4b86b168ec886070c0c16352db899e5c2296bc405082633fa965c19d1f7d4af678d9674857f54442a3853f2a36019438182b924f20afc27f81ef2a0211ec10a83391c6d4ade046828ea4c3056493052b5839a32da160c6bf0da20b028a8d15126294abe3168581252a193a950c29d055e1b6294dd2072a094a5e35f86d1057d4a560b5925329ea11da8cfd1431f8a06848cf52938f76594a948d143233e067c84652798d864f9293bc6bd306949b693b926d20c149debb781a1033e3db2936d3831f2949a63dd82c330b1490e25b84a085670a7c159515f82d64c52230c7bb2f125fc42308660a27306747ae50d3812e0362618d0d317ed18d631a8c30944710e451150d397ba2acc5f050b18e560bca847c447293538662088bdc856b0ad4b4c48558d8621525f3cc2705fa2f9a709c02f063e119a707ce131c32383a81bd68329ee490a7f8c0db1fe23d627f3d0d3206d2a0e7f38a831b513c2e2bf83929e030fcc3b34ed196c60bf45ad483b898220ea715c083057238ac7808f0b18a23b42806d00d211e42c284cc4b724d1423e0de9138848b0914121824b22bd3f5686b90dd0c7242d21c3c37f070e45a240dcfd510352d0e6b8849c822b04545a14d718c6235c27f8c5170a8d3f9e33c96109fbf3fc40d890989037206c7ef8fe7037a423a92ac3e70ecd490e319876689370a1c5f8446188c2126a122d155048a464a7ebc0471fad48e6028824f0101408e81181b31fb53fbe0228fe49f9315549494fc79f8e3f227ebc0451fad12c612584b09f971e9c8ed40c9a29a03227e3cfcb035a06ac7e34fcba07606dc7e54fd59fbe3fbc0da81b31fa948de12a825b06ed3d667ac8ffd01ba3e2a918d03f010148b65c0843317493d6607180df1eb1486e53587df14e5485e67c8ced1d0233c2509c7ed1b3233d46c591eb1afa32dc31387710f1e284a908d1ed0c1d476e8ed920b8fd25d628fdcd651b66245c6ca503d8e5e40f28f8cb63185a30ac6198917184d12fe25f845b09661a0c24e50398e5e40e281fd03f149520ee41d8548a3db1ca4a38505797ee0bf461b40b9817259440328e40a07b5fdc6f187e31b79273e4f082fd139d3f3e81e905703623f3a8f5cb990fda2e8a8f3c72f23bf3b3475c51db9b421fbc6de5039a0c61fb48e8415782a6055a7e4cfc9208606c481c506984f641a417951d9a83a0c1281fc7ed14d5308e1448c229ea703840728f5288c71b0424d84630b112cb60238b2c82af055c0a590ac82b705340ad903ea1a706c40da90d2a3a32fbc17e8c2e896312c4a6c51cf8fda2fba8e4c0f50a9146fe2d38146a36f23b461d51b382ca177a74bc7bf0f721f843f387e51a720dec69a4e619d2e3aec73083711d7a0d340cc8adca2a30d8c23b4f939f26066c8764241a2a245e41209154a2a3090c1239150a35b446c11e9128a1cf1b642f99776911b168c54b484b82b26442414c2dd026b093c116400f84860dfcb20888b111a20a4425800f02690edeb3983b69de71e1c779493b904e) (ReplayFast.packedGroup 6 0x1fc34d42bf8982546c39487db01ea54dc3d28259057d0c0e8e484fd2a320fd4bbb42bfa78a023405a8ab11bda4a4a140c72f05024794c7a87290c1241442609053022a06243ed83eb12d10a063e482bf098204543dd872f11d61f6449583030be218242c4853f0a8e5444556846309f20194a9d8e530502439a181c72f022a13043e488eb0fb2144495c83028a23183c288892b0e5e045426087c911d61f6429392730946645418184472dda5ada293c60f0e5e045426087c911d61f6418182bf0e5e24ac08a84c10f9223ac3ec87bb07d60fd4397850d155a1b6438285270fe2452a495c1150e5e24ac2f886092a9614fa495c72f0f92045426088eb0c1e143449593c523e924ae39787bb0fb20c0c397862d07d60fd436c86fb1efa128a475d305307e1f6c304853f0a8e4d3424099148f931e9415f811509821cbc3e488eb127649cc77386090a4e1fc40c492b90e5e3ad44954ee78fb2183c2a385f100ca162427c8e53060524ee3ec872f20a214fc03b80f90c120c0c3d285d307e6111c90a96ed042647d48a548eb8f921f64397811507d60c0a3e4c72f0f4a0afc08a87bb307e1f6c2f886090d7a1b1c3b3930d0f9223ac8a5492ba23e40e47b148eb87da23aa181c1890be2182455685890a7e13e493442bf92561e84260872f057e547c07d825d12760c8215fc72f022a130449587a10f763b9c2f886090b1214fca888aad090249ccc058a4d06060afa773c72f022a24ac307983f0e5214442868ee7057209640c492b9088e4a2c9ba953a9dcf04549e2983e92571e942e984c1022a1cbc49580fb2b6e096c19096612cc6182495c818e92572ab4397811509821e9477387bb1ea60ae4a348a011ec224ac2f8872f0c1e4b6c8288f7d81f2452a7b0c7a52cbe4c9a7a9c72f022a13043d28ee70f763d4c2f886092a22146a7a9c72f098204543d293c51dcf1eecc1f87db0be2182435e86cd0d8e1d9c2c4853f2b6e0af424081f09d9f40fc7094ec58be25c92730d34107be226443c8e510fda33049fa8d869ca332dc9fa8d7c9bcf5df4ab94a138fda32da4ccc341005d221e21d8886931702341f6818492d31f3c8a548eb86b6108a28dc9690f49045630f811489ab2e4c5cb8ba3156a2e4208ac9990e5e04548f284c103b263d4829851709aa13f4981898a89ab045426085db02e2176439791e500fe266426a893b292113563dd81151ef613042ed816b0e5e4794c7a851703b2146c4cc9053142623ac26a92b92a7a49cc21348eb904e438226ac4c10bb605ac39791e531ea0524829807f09aa074c564850123d6107c20d8ed123da0de447544d5899e1ca493984d49527134c9ec4997932e3b9a4ced27323d524ee3dd8a05064654f4c05860e907736846ad8d8b156a35b2415c7731525146e3b187611bcd1356947842a822b4d5c9b18999222a183c267872924e61eec39781150b0215fc0a085110a2e3b3c293846709aa13f428d812510764abc2c085d30ba2193441587a500d20144a9d483b888647aa415d5192ca24e941388e128a371eec27e81410b02174c2e8842d222a49cc0949315223a007c011806f1ca2146a221c2d90885146e28d87a11e9e47ac3998fd88a371b4439787a5074a57e417982bb2422146c5648ae905b2267228dd1eb05b220ac4ce92b489ab16042e985d1107602ac36286fb262a1934929847709aa1e9419b8e1304a601a4a9d41158ba617444cc91150c1e144428b85271276146c29384cf0e521eec08a84fd26f22ab4b2886d928f60a8c05a41158a4e133c39492730f76045419c8337066a0ccc8f68143207e2d2208ac5d30ba249cc397937b0229146e02793db01023afc12c8a88822b135439781150f4a0f24918411584a628fc08a866b0a361b6249dc999222a183c28b851112764d8a08ad5db0229284e7f889cf81ce3d4a49dc5d30a4e07742e8872924e61eec39789cf28ea109450988272bbe13f455685892ca224ec2ae8fcc942717449398a13207e3782509d27328ea10942e981dd0ba21eec3d282531592284c7be839f1cc257e47624a13a4e651d4212893d0ba617441d4833f067a40fc5a495ed1ec201c481c9018939f174c29381dd085a133c394911524e61cbc9ed938326f2209c98587a1079a4acc0348a01139e4ae47b08a131639273e39792730e52133c9c18827222a1eec9088ac92dfa38c44e78de6a6f3149c26787290f7613f45569651016a48ec9bc530b8e52174c2e887a504a61cbc93984cf27b64e0c0ee842d222a1eec413938525724c2c9bd82f3140a0974a9e8322a617077441383250ec654f47b08b11163a4df49855385a7b6174c0ee91150f761cbc9088ac92dfa273c1fe937b8d8a1b44a80883a939f1ca4397876306860fc495d937b09aa3f644e78b48a70710942158703247657b408a80692bb63b629bed3e715e94dee39492b925760c729bcd44b23d94d8e4cc9115307d4d5e4cc9351a4e6476a9a6c6bd2f0d4d0667f87ed19e9473e8e78bf8a65f447c81c8f8aa1eb0a9cbdd5019a03243d40db90baa64f1e941c98ed89333187c4cc51518fb21b624ccc999265d0b86170921ca29f454458d49998e5e266499c4ac58ec62ab41b78128933326643049326933317344cc87cd03be1744562814123d65b140e94ac58b9a183c4cc87cd155a24ec562419ba29e066c898435d86ba))) (q (ReplayFast.packedGroup 6 0x3dc621a83d49ec704747b84f618a723aa2777c08b03a52d362a788c090c347344304ad795ae2b945928a7916990d861bd86f106c258f47774f598dca2fc27a9c0252f250b9637482e486c30104369836127393cc63f78b1a861b0f9c228940906191aee13386ba861b0f9c18684209ccf399c6d14f0d88fe49542124ee7909e438273ac43527cd07d639781f50982547c9398e7485af0b5c17186d89d8f17247234e758e5e07d42608f532b6d0c3618684529cc73e948a2924f0841393e3f78ba091db23b4458d919236d124e45884929bbf377c80390ab036e43aa6efcddf1fe606c484d4ddf835a06ac7f141e583220792630cc6117310f4e0bf83d298c31f9c5d24137820204da508c10b29592806c738d9e83eb07d48ed872f140249cc508853e94031cbcc7b860b1bbd27ce9eb8a00931710c4a0c495f98c23cc2057c0e3015d22ee02888ba826f053409b467f847619fa0a5c78b2e4d04860a5812082b704444c5415382a6056a348c4bb13e50836348820c8143257c050496f809225ba723c4c100e137ae3d18dea981b11147234a078e32281a562c7bd1c9d146e73a8ac51d9500c6018901a892b110421c8c0c872b3ad40c441f59dce171c39784951dce170c39781f51e1a3d620fac5c92aa61cbc7b0860b1d8e54440fa87bb072a3b9c3d08e630b32146a731d1eb1cc63d8c3998031806240727b1cfe720193d8677391e6872b172492b839524bd3b9e0fa9273150e1ee43d085c70e5e152403b85990ece211c1ad946709f107d62e181f51dce1cbc7b087a5322e3d4cc7a4f618b8607d47b087bb2d913d862e181f523ce3b9e3dc8a872d91247e0c98e388caf288c66142b3a8ce497a0fac1f50b8e1cbc15984959ea6546a159c1f50e5e3d4c29f85c30b92554c0fa8f0d0e5e171c2a3806505663b9c2cc8eb48567109c27c84950f7a158426996a525fe0aca24ac1891dcd07d62e185c70e5e1ee49568a8724e64c0c3d297ef2392152429f86bd0d861b14c8a849500ca03bc30284990cd6492c32b81f507ce0cec17a891e8caf13e40c4809d1c8116ee32b85bb086a3402263cf191d9239cc2638ede9423182c5084f598a7e3d4e30591e69e53012c02290329423170cc68977914213c36c8780aa9e172c6c3f18b1e9e1358545864eef8d221e92773c84f223d3b3e3978ec30fce47426efd8d11b3e61a46ef4ec781de63d275ac7bf28610df61bf837d2171135e36b81f709ad398e8d3873322f93986308861509b259d26f6d2cb21112b160c88eb0861f5bbc22a430d861e0c340404199958a06648308195209d0666562819f03312b1683e913103224412526c159029a432a502cf29032a3ac2500d375046a0cdc1b749cfada249b24b4d07d20ee0d2c835493b82a641da495cec72ce923ae58f87e7162508361069534912b00d444a484d9e123c1c23b47c9804a07cc776470581de4d52327c84929a5193608294ac8a4f109c21282b106e51446173906c89f33bbc21243d38a9e215a102c84d040907960ce81e48503273c7ac41158996006a037d3191591005e3978115050205ac082801729da02341e9806f1da50f4e04685cd0ba2546c3048186802f0a0400b861f1da5005e140816b002e187c0c6c4c10bb5005e3dd81150502005c2c0857f01564d343b387db07e641540c643cda246430c0d8901e831b045414080170b0217343979511269a1f6c54984ff0df61c0c21687bb015615fc3b383f3064a0f4c0b581730c9a4934bbe87a52cd654ec10d91eb223e473c9a084091cc101be2fe8186802f1cbc99c8115050204140b587bb002e53b404681292c4a58c4b8c85d100de4bf4326929509b6541495e818c802f0a0408a816b002e53b2104cf0d0f49063e95c831c802f045414081050f7615fc00b8e6b0ece063c39486090fb60fcca7e418f822a0a0400b8093020a4c5c95c8184802f1cbc00b87bb022a0a041e983cd0e0a08243ec8105031e18bc4fd43d3a6061f3435f92fc831f0a0408a8209031e0f342e8872f0d3609643ec87a1002e04140b587bb0e0a0f4c56289fa87a704541048017263d0f3608a8209050215fc2e687bb0e5e234c1f983a583120d76304853e858310242068bf88413063c00b85d1050215fc2c085cd0f761cbc98287db0d7a1b1c39593030ece4bf41049251322a1fc499742098d22193c1b2937e831f005c2e882810afe16042e6811502d61eec39787a52cae0d743e6818f04123afc32683d32a3e1b4471590b12071082614095a5022907ee3b383f32eed063e1b5959c802f0a040b581150e5e005c3d082c10fb2063c10486bf0da2645c50283a503f60af2104c1150502005c39782c1031e17442bf85cd0f761d9c10492fd2a3e0ae2104c36504b253da0c7c7d9022a0a042bf85810b9a04143dd862d0d064ab446986fd277e0fccb658209031e18242f992431d9d0b0600b87a10ba21eec98287db0d7a1b349578a4d24a257da00bc57f0b021eecad987a52cae005c3ed83cd2c460b021e6ca010afe05ac3b38f0b06be0f3200bca010d8e005c3b3836b29ed118e72083748503187c140935105021cbc99c42818c3e0a02181d5f9057f398c56e4281822a1eec39784c10502546c39486090fb60afc0b885db155a0c0a15fc11505021cbc260951b0c121ca43ed91c909fa577c3dd82bf0f4a193c181862f155a) (q (ReplayFast.packedGroup 6 0xc642b093b108550c662e385c9027e063c0fd84270627292c18b430d831e07d4ac7818f0b8635b40c78a4b027e171c2e4818f03f6170c2008317061a182c41d430d831e362c2d5818f03f642242008df91c123f9c601854f0ee6374c979894911a215cc23486d31c0a11cc2928dca83f707ec0c7c18f2a3a063c186813f0b92171c189856127620c64303897486330c5c2154313831e0c3409f85c90b86171c2d58319143e182c1f5925905c2167cb3281d308560c5c18989b686330c340c7813f0b92171cb32842b12ea0c5a18ac7e117490ace2a79240831f0c3409f85c90b8e07d4ad0818f0ac2616cbd18eb507ce0d0c7918f9f10362e7a0c7c30d031e106c2e181f50565063e0c7860706c1063e18685c303ea10040c784191fc5063e186813f031e0d82186c3192a3a0c32189c967134626d477e89ba861b0c3418c8a1f027e172421686070f76171c2008313062e285426a832524950c4e1868319143e04fc2e48599085a181c3dd85c70802108cab4924b089a0c9418983150102285426aca6b13624f9c5214319861a181c186831903ea170c20084d5083e3f8a26ac7bb027e0c74210872b0fb6167492582db06b61e9412e92ad2a750c6618687bb027e170c0fa96c92b42109ca1482ab0c0e0624877884f159d0c36186951d06310e86189831501010c662e385c9027e0c3418c8427062e1f84535439d862e109a18cc82506190c5e18b831901010c3609f8bab2b4217242e381f5073a1584bd18dbb2852297c67d8b9f061a10e489b439d83ea2d346dd4361a9823ae20fdc1f51b3904fe09f87bb03f60d847f98a1e86c304fc30381fb0b8607d4b3282b388023f8a0fdc1fb2a3a0acc2e181f51ae50ace09f860703f6547409f87bb03ea492c1928cfb1b2210045cf83d3085a10d43ed872b186907ee09f87bb0b8607d420082b303f635cc50f842d0b321d9c1928d7719de2e4c9f38d6a8567181c09f41fb856604fc2cf8599143e10b438e966d0c161eec2e485c308020d843b9839d03f61b6c37b87c709aa250c96491e32496229c192881117d907ee216966d0e861a543b395551d5a07ec19283a103a62e5a1d0d3e7174e26c47b0439d99e633b47be8cf686c32e8c6ca8d6519fe0f4cc49832d065230e4660836118f90ace09f81f508020aca1b0c44b2a990ace67d8b9f1b7236440bf87730a9e179c8fe92a928e6253461a87c70e561aac3ed842d13e904fe2e1813f1ada3f3449288bf03be1bcc30297a324e6170c3de813f0ac217242e3839d2762107475a82b307ce0d841d085c3123a35e21cecfcd117e249437986052f4604fc2e485c308020e741d08b9319de2c346aa8f651851249609f85c31ada04fc85585c31af1247693985c9123a4a6440d491d8f66333c5c78ac916c62d6c5cd8b710e2a1324b7d43a193b61c843a187a10d2a3ab48f482ef25d60e84731413f9f9a547409f439daf4649cc2288453073a60847248721084259b4a7b8a62827f247445f85610f7a3f342008da31b422e643b9813f1a8e18143758d5b0f8e13244a58943117a46eca068cb7124a33d419d88d3101e3662492c43930c251b431f8c2f14fa366a09fc91d173236846d188bf0ac23f3420085ab09a6249467a93b12dba31cc2158b13185e5c1c08e84410e36366c31f895712aa23443fd813f155211a43698d98924b1bd421c8925126a4bec4ae89db0c7e366a49ac9351d3a2fbcc0a8c2e924b05d4589491d947222fc2b08fcd0b8610048038fb70c0a23243f093b10f7a31f40ef96c912a2247458e48c98fc21ecc67f8d651aa2407c38a88c918721c84b368dab2f96249433682652b8e2fe2464c4c901864fc446488c30ea2618a7dbca391f9a22fc80385251f6e1f8445f856127621ef42e196c903be134c7e696dd18fa254458e8c39023a110482d8ff387ce492a7dbc7e1080233fc6b28951163a109ca619815187128e645f8561201a4ec463f8ba50f7a170c0ef96c9163e073448e48bf9f9a170c51c8ff31f9a54742e18fcd147222fcc718d8a917f170c7e688bf1472100482a90070b560cac7db906b0e3e14946a8930f2cda36aa7dbc5010f564aa44ad81e1281a11046608c391f6e523c07792d2a00f1f845d14a399af21004a8e8a391b2d3f9e3b9854f24922ad447a86e511a238142b984690da528e62d58dc1200e1dcc55a8fe70dca11a451c48bf9f9a406445f8ff3aa3a3fca855c5c321371f846bb48bf9f9a4064a8e88be999f1bcc5c889b1199d22fe45f8d8b2113100482acda106562e6245fc5c331c6100482a906b0a4a28d4195901f117e354251aca35171d41ae6b2832b172141563d592a903c21f8480fcba3203710e467f50199f9a5474806cfcd104b170c41250079b82365c6b38a8f0a4a354a7f9c5c331c120ee41d8bef0dda36827ccc6891f313fc61e480809fcf153c92287aa999f1c7c2978ea90e8520966808a73080210942138dc100aa36b4554894323c620943de85613042377466196f3199e30ea412c943259235e46e08b1f1b2e20948da8d530a4a359a7e6cbab1f9a49cc302853e9f9b3f342e18bab03ea10045a6841b1fc735cc6c88b191b3a2e7c7b18c78969b170c0fa8d7319f6364458c8d9d173e10e45a64acf959e2c040bf8b3c9f9b07d46dd4fa58df255925d5c1f529723ae25d3ca8f174e2eac7bec6e51569) (ReplayFast.packedGroup 6 0x33563be8cd4859b0b34a1a4ff58ea61d343aa8ff50bd53a7e3ee8d9298af11ccae3866d1d3d304e60991c118ad426e15e8428a1333404849c7dd19f942263ee8d4ea0eb1f746b147458e8a57a2838c7dd186d41ae1aa821f319d128625a84a0a0bf51544d6947aa0b71f7c6c1503da07a36e282ac20f31a940c63ef8d90931b189c3bb898ca05b1dcc3729436a03f10144304ac1a5ee237456050198d5649aa806c5550f02123c92490bd11ee4bdc3cb8e8095835f6c94049fd8f1e27f235ac77508261f1c4fe89430d6a5e3a452c77511492a362ae8ac092af255c4aa981915190eb6b9d83aca01319e496c4a75865229d27fac7b731093fce2aa947c9fe313e43e64feb8f2e1e648c44ded9bda44fa18dc27906353f9e0828f029fc7367cbbc8d9c9fbb05ac84c4fcd8f7e41c27dbd5c31d91380e7018ebc90c310dc43089389f47091c8ec4f81881a1b7c3b987c69ecf47446ce4e29890238a259dcf8116763e3c0c88f66908f3afc3d283c9108d3e7e13e834103ed3ae63b28eb89ecb0cb49ee400b81c2002a7b0d1b926cd3d6679185f69e8f4d3c12987a49e471ef436186cb09a65d5a043d1db010d3bf604295229daf054c0ab905e9d8f559cbb64ec58ec23b5c0414eb99c6a0ffa75ace3d0bed3a76b6f85848227044c7624a839506369cc508db69c0b4a5ca7882b896db1d8c3b08ada8a8f01f403a854691df23bc5b64aeb8faa09bcae8468d848e2baa248c68d092106ee70281bb226939fe25d97448377381487681bb2011398e02781631bc20512728c1b5037643ba45fd4e531a222fa396d4910e5a3942730c6852b91394603d80fb06465244a258a44898f63442634e3b887233aa70ec2d708a515d62ba80272c7d38260d681ab1fb92a561bf8a949c0b381488381ad205938160d781b51fe937e65b88ba3080e2e026fbc61b1d910d861b08fa32ffd12c625890dc9ba71c248014dcba1aa06c48184cd381f6334a66cc2b5199f03d4667820095af2b5c5ac4cd38cce4a84667d3a52a053276294852f248d322e91c83aa98cb6074b3a4bbf8ab64454c124bb397662efa26cc4d309b214fa601ce7f18ce103464e4ae198ca2b845a8840716012f4e2ad8584979303d4a744bbf997a4fe45e94bb3997a10cc21f8b869757336430e8df6896305742584ba98ee61dc43ba8c8a971b06c48134ac58e422b125aace7f15c92b5e56b8b34960b1bb47ac4389871238721eccb0507b22d52505c6c505e507be5c681ef0d7e1f2c30a91df01061d843b1875b15b618b42928d99141635b25c6c1ef0b6b3b2430d8f4a8b6716cc6b485b51b09291ea6394c917b528863f38c788947645425141ef8f9a07ba2d9c5b30b5a35d20f7d1df0c2207bc5108a4716fe2eec0c08e2728ce2e646be8cb7028e5f3a5bfcda1162610545f74a478c22291c5104abd882631ca51dc27725d128860f78611144228ea1edc3db126128ee6d18cf5173210e48ca8a3b17de368ca72843904ca2af497a9563196e2d5ea2a8c72957b10e46be878711324bec43c895d294e18fc6178d9b00c629f410d8e5094433684c208cf483df07bc49a44e5949a139485741ef96ae184430a8a210a4a14a429794e5177617cc5b083350f7a2d943d6836f2a5a07bc55e4b6587963fc25b0c76f163a2fe42078c7c96af288449a82c196ae0b045f0841519fd2d5e57a8ad308162c725a6cea90f452c0e34a83c90f592bce29c853301012b3e03e9872944318445108a4791fe185251dc7bd0c2a41d42294a219476184430a86f70f7a136438f852f2de633949aa8453148e186c81a8a212345291e2299141226e16ec5c985ad172928ee3088e610ab61bdc3de86150e3e28e42c24a218b7628845d24a39820a61624d1c7bd2599259ea489344926b466c30d9130924b2f5c5c68b7f0c3a2ee248ec6f7257d135626a8b5691df2d945af861d16c123265c591c116f922fea8e84c690773b2c0c98e3a904b2c0c85745c79e06181416685c68f5336dc65e83b518f1181689c900a8b932de44778b808b8f3e84837819d22350f661ec8b5889ab135459a45818b021fac3f28b588b032d543f08b5689ab2c1c30e8af2898f28ec6db44bd81de1ea209fc13f17450e7639092eb0e850c668498feb0362438a0dcc31903710d861b081b3036240ba1b0d0d1036a3f9218cc319036606ac8844319a13a06bc86840e5863244840728f948633039c0718fa683f705ac25e85810bc1063e04184af094e3d1a09fc7eb174102be65783b518d5021e1cd8db880e301c4543813e80e3021c5258087031e171c2e1813f0b92100405786050d8e18b435f807119d219b46b68da11b32283c6a340af8b86021c0c785c7027e1b1c31686bf0b9210042c6807103be3b240fd81eb143e182c9e2859f19d23abc748866d035602bc5d98bbf1792291c5d441fb9b1641546b6408783f6181c4ba80868627014431789b114ae25e40e68cd2861b077c26340878b8e17240c781fb027e271c1ce86050c0e07ac2e18401010e426c464900680e301c4043c6c70d7e1d0c043954283f704fc0ef81fb009e01345588443136107ee09f81df1d9225440c786c70d7e17242e184010fc207ac50f859f1d8e4f1474887431d5e06acaa180871469063e0fa8d9d027e07d40ef94291d9104fe09f951d03f504fe0c7813f0b92171c0fd8313061a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145c499505d9d7a572c0ab81df03a5034606c852f01a1415e8e394e49fb71bc4b904fb396e22e841da8b7882bb053c0ae90ac928b18444a286149f1313048d94ebd83be055c4274ea383be213a701d51d29c935c638f850d0db10c6618c8d711ffe06dc8514d71835a06ac7ed415780be1efc0ef82d902ad31967b387a915971fbc82b43ad875a0e9a0abc15724aa055c8e394e5143e077c0ab94e50e3a49b48a48075020a572c02f87bf089227ec9aa86f716c249320abc05f02ae2b2c1f584c7177f4f4c9814acb82ae021a1f7c09b0be6061a0abd51d00be0fac21586f729ca1c740ab85f3247210ac37b805f0f7e539438e96cb02ae17cc0c3810b07d60fbc0ef850f06c23d6216cd5d516da584c14bd5d91d9109c639c873f13f5017e0ef829704e2291c210805f2422380c751808b2b963ecc89a8acb05b21f3c09f405f80be09c46b884210f9e080202fc08704e235c4210829703be2efc02f8198977f35c45df92311ae209c4a7287bb199d2efe1388297177d09c614b81df09f2319413895bd23623a8c75e8acb2622073432f427189f251a4138465f82fa2e5a138c29709f2319492f91b103be09c4a5e9131220a3e248cd42719ae2319492f94e5010e1eecae59231231a457c7c191030c16287c2d486f704e20a7447e42718166540cc23827104de197c832905d089a420c1d44f838a4a183a7acc13f1731319692f8c65025a15a414b8f5909f251a414b84f903be319492f94bd1f06539430385b31401497e27c829724b3077c0cc4c65852e43a427c829718ca53943de84f9052e319488a8d7124af021c8c6c6f70e3a03d4bab4d7189f20a5c0ef819a868b0d146b884e0852f0a5c8c6842124ab1f340434297a31a10840c48b4103be471c92881052292584cad28b6d29ca182438e829730b14946b9c926ca31b06242f98b4124a20414b0995a51f262db427c9469010e061404c8b41231a60ba928c4f924a251a404352518312077c27c926d1e36042c8e394e523621824a6f81df238e49369269747027d49360ef97471731461e8c1879b230d463604c95a2a3071e643cb9182a24b40848925141a4e649327f6d09503623fb287fc7970f364632499c0d91266035a2d0c5a122813d0625384ad1e81433681490cd036e43fa7acc0f521d23d62926d2ad26c949160e69096a48301dc03d95fe9f6744d488a805e9f27041478d4bc397862e225d6c1f5002d2d765c38bc116ba318c5d64f839f663e4c0d081951f0548e650f8612a4631c7438f8612a42b06246cf8acb0f36443a5e1c17d1785484e15780f313de5d5c54992a096ef2bacad7443d8f9208b221bc8ef124a10f421b8b76a3b7387c1ff51d98842209a8d5cc3918761f84617515baf821a142ac88a90b86517a89ed1ab158540f61f584209fc71e9c03887cc91b3473c63444c7898e3f8a429cdbd18fa0ed4660423bafee378c81e4087a3b6021c6ce419183222362111c23b059219fc111885310e1440e3ae87610ab25ec27ebd1410f2e450a3d7c7af04593f063728a768f5f1ebc11a41e3a2423f5c8579141227a402c877810103c612b407092de8b43064c7e044b98b4212e262cd273226912ce2d484b30b0500de01c803722b5197e32f95c89843019c71044f7a562465202fc12f025a01d402f438789ee11721bec38706fa432a49dcc2102b224ea610d12902aa4182609cc591826308247ec0f511f9075e88190fc81cf039c0eb51af9b3e476463951ab8efa1e2465f51758ab216a215ac7bf2dfe57e415a41578f7e600a0a9c15302ad3c8e3678f22a25f484c6394fb585460adc36c41979f6a065c8824987930e45d2846d08d235e15bc8d55103a13a3fdc87b800b21e54136607986d186d03fe0418e731d923abc07f8f4aa0773b6c7b5ca590a853b5e38086ff2e31125ebe190ce82af055c76b81512075067624b8234832306447b58193209906460ce81911f053ece8978fb32205484e2028cf4a42358b475e4fb383263eca3e4c1ed0f9147deaf0812f297a575cbd851d9876a32da8e8ccfd076a327a8e7cd4f076a32b2057c0af1ac52d0e046926c897312e45a1496f81c225ba0cbc19720f9296603b8a58a39b05c42ed4e0b8ca6382a8e0d0d511e93cfe0328f3e902b1e2c40a51b9a4e6354a845d08b228206747e051b7899a299c1aa51b59ace123c6da4c638812099405386ef23ed291ea638a4718c51c36c6f8d908d771c3435d51b1a5ae318c2068c7ca34f06447e950c3a18637028d1c78f1046614a8c4c7e31a9d452e2aa854f1ad145166368d75076a32c289ccbdb023a2fa289ac0bb126602f2891d12121ee064c7d35077a2525cc483b4fada0ee44a40ce8faca20f234452750ed909e0fac78149ff814e132c4ff50eb8c521c4c13650e78fbe30d2871cc71196a0ed46c94cd58f0e335286ac78f1045430e2098c7ea17b36443f48d929f7b123c7de49218dda484a352c94d0eea4d6c35289209feb1c4424788c725ee1424c2792809583123c4a58ac1129133563c48cd49c23132c131886490b732d47088d6a85270994149885b2592478c8d846e38dc63fcc26580a724e1306e2658c1b0812375a31ac63518690bf617e8c2a8c6b18d461b4cdf9bfe187466f4e118c3a364a6fad5dd26c1375e3a38ff499af37d466b8dd69c1f383c7084433886632fa855cb650f4d) (q (ReplayFast.packedGroup 6 0x102414940b19dae1f2a02bc03f00be00dc551805701623e84484916680af017c01f8aa3006e015c058c7bb0ed6066202bc5ed00ad023e0858f1a80af2d043b5926c806f00fc02f827115461c7456d8037066a5d9492a8556806f09c45518adb00be00fc8e3871d0f7654fc01b80f331a6066437a96512b5a0c4415392a12426134402b81fb1c82629202bc813288a113419b829b10364c648ca403795461eec138953f15b6017c01f871d01ea333cc6981990dee4e8c058950309f6149429984f5139209bc04781fb19ca183c2c68e2100ae0e940e980372ace494c23c84e5033a23bc12081e303ae06548b7408f80be2a8c3dd871d04e2333c07a98d309f64f04a81826f0a661494058803f0dee4e8c56d8199222a0494307881326d2395404780690d3a1dfa56dc05f007e1c7486985ed811a1c743dd8189030a3e4c2f9833919b20dd21b2cd9f0bda376a0fdc01f00ce04aa047c05f007e4e8c0928fdd03f6492c1b295050576023c7094a05940a3b2a138c03f04e2066a551c03f20ad09c6138803f143e2b6a138cb41154604141388aa3020a2d0401f8f8b15b61f64a8e89fb0dee3d645bf81cd18020b048984c0180be00fc56d951d1eb20734551810516821f644fd86f7066a4ec423b85f118021cec7eb8f9505162fda5bfc05f2a3a3d6437b8105168200fc5bf8d9f0bda35b40938c010be24ec43b3977d1bde420c26098b8980352acba34adb8f9a5392551c03f24d91ea63298aa281a32fc43388c00807f077c01f80d10f521d6c4228b6d1d6658ac7db48458ec21d8c3ad8297123e58ac4228ada807f0344832805f007e0da40688c21052e3c5c7db4c21807e0344531c6c70d7e63ec3a148e580d601a4c5d42a58da21afc15e836d052d00fe06887630c5e18cc652803f150e03443198c21143e18bc47282a514c60aac78b808b2159298e04184690d9e1afc27f891f263e0fac531491f923e3b22531ca630899329606886c70d7e1d0c3398a8701a2537477c8e911e320e046608cbf0fd632da48fc91f1d5d308670180d0983f307c75d814f1cf5307e0a681591d0d03460ef80d0873b559c2d1924e84eb56d41ce40d184ea03443dc933e92db17c4a4243a58b523084a794057a49616742cc85e100ae25b2068c0d124e60e925aec17702ea33ca1d2c0d1074a547460f43a581a249cc1d24acb84f611324b6c0671c810e9602f80d108363e241d28275226a0da41b182012eba2b2ca8e876b03a625b490a8e4f16b925b698186c3194903467c483a504ea017c21383352ec203443b5896d0c165114a79807501ae440a4b6cf8900be09d42138335074a5d844b68eef010e3af638e86f50a2e4eb475e4eef84ea25b47c4805f084e0cd41d297611dde4c8c8c6c51727593bbe1d2827512da017c0688f89010e1c7421383352ec20fa475e86c3194a145c3074ca58c1232924b6c0d1074a1dac88140d180be09d421383a501a23e844278eef1eb103467c483a504ea109ca3a913515260344bb6896c81a3017c19a9761010e1c7437a86d904fe03424b6c4271eb2021c40d871d0dea25b289ac3a504ea08044274fa18b464ec2631d51d0a7d10ce2198cfc8e7b2fec6cb8d0118c6354a1d2cf8900be1cf420d92732a3a0e9239ec73d1f12287c0434f89a49a539239ec275278a4c7c93993030de60d7426347378e6e1cf2652d675159e53ca60fc5170a7d27be21d8435194925164f7894490ab215460f8cbc9bdf1bc437a95e89597492c7694a398d9a1b543628a389317064c7d04855997a61ec5c341f38d8a07cc3d7415d82b205723d4c59f1f110ad63f58d3a855b0c7c2c2429b86720ccc14d881b009e46fc5a4429b96f2262c5c0427580be107c13a82a3056a021c3dd91b3231909d60ef805f083e021c02f841f08320ad413a82ad05361ea438e831110aa017c3dd841f0ed63d6475e81d290ab041456547a9909e021c38e8157031109d60ef805f083e37bc04386f7056a1eec20c87a906da215438e86d904ea5bcc3b580d12207074c7ac4def80be107c20c82b50f5204140438acb8f761c7437b98588f53213c043871d0dee49a215ac05f083e53920abc7bd245d017e0ab87a90ec61b4402f8acb07fa5ce43d4805f1596055cade80870ec61b441fe960f22065ba41e786c70d9e1afc15a8def06190ad615a8742a20756f4a724acb95962a1c3d44acb82ae1ea402f94e503be1b1c3ed92b907d658bc56595cb215b110c7ac4acb8f52077c7db47a982ae42b43d4805f2206520c92c87cf22691ea6856815700be107462c9257215a017c20e910302ae1efca3a92b924720c741e781df20ee46bc3d48acb2e79495e856924daa3a131a856d24d215a440c02f815729ca52543ec92558f7e540c1398ccea49b017c0ab87bf220642b4a7281df0332495c89a50ada15a055c215805f04e61efca7291b3010d48e638e8ccea207055c8818ed700be1f2c20e92732e3148460e681bea3671c74a8151518f7e0fd48a85103810e055c02f94e50e3a434e3df9739179209cca8150ad810e055c215805f0f7e4634a725065950e021a701ca8729c931967278b9e82af055c701805f010e131ca4192b928ea0c741e781df2eba3194891505da4ee0ae493c928b04293af636c850f21a5380e0ef8e0302ae017c48483cf1d7a3eccbae4ebd9d7a017c70192b920ba) (ReplayFast.packedGroup 6 0x18bc31686970eb62db4b158dea808b08740f4875b16da186436380450c0217f430187db278a01a4732962b1d923d2c7578f191d224f340d581010f3616f2034c21d0eb62db4041862f1e863d2c7398fb700d1090673980698ade2c9a022c21d03d21d6c5b680010c5a18bc0348e652c5607fc02d9601048214ac29d861721d253b4b09807b068e0db434e8f13048a0112120c0010c5a18bc34b8dea80d307ac30c81e30a7a14d42958069266e082614b824080d307ac0f18069043a07a4000808300721b1c35f874314c663cc339823704b23bd413886170b1a3b247a58e7300b20822138d0e9138e53a4138430380022d1a15fc0012d0d0a6e07d84c111f10026041856f095a016430d800884e31b443b186bf0aad078e0008de30c5e18b434b8ec501062a0470781e28493103467e42419d8a0902104c56f101507663ee8b1a83ab0004041862d175e2ed42398bcc802b102c40840018002188c00a8f3f0001005600a800103be18840004015802a1e8a07fc6d10c5a1afc15e8f0f17e10056000879f0f4d002e7838ef905923962000c00b061a0002005c00101fe002c0b883128003075407f800b0ec6000400a81d906e20dbc0b587a5010611a405580f5098209644bc808083b3075400a8001010611a405580f501fe1afc00586d10eb61e94afc82bb057e05ac88e40158002020c23480ab01ea03fc26086c70da218b435f862f02e21e8400a874303b20f245b28a5f14a2295c7568f9b0cde58744f041d983aa03fc3d08e070da21afc15d808308d218b47938f071e9e3b7cc81849a808b020c01c8ec924c23c62000c1d501fe1b1c368862d0d7e082400087430f4a588c15d84d1098247247158271010618b47a78edf18a238e2000c0ff0002170c14d80fe800303fc104816b0c5e18b41de84a30d2a3ab400587a10f22020c7648f071e32092472c8159048e011473781d91e863a4425381b100010a6e76485ed1e0d08260058209155a110a104c1d501fe002c3b187a106e20c0a0eac0ff010611a43ad81d5041205ac14d80ab01f62a9c1558fdf22390a6e0ea820901fe05ac03884010d7e4c0c5538e470f4a3f7cb2b90e9053508260ea80ff00e2020c2348aad041202ac55387a50982473429a890e84132ab40ea80ff00e208247bd849f0f4a05c4723449f954e0752104c0ff03aa175c556800b1c8e020c316820883ab3c1c317863101fe01c424f8f431d92130404184690d8e18b435f85ed0e863d3c3d2873302e200540ea8ef93206382a2f6c0830c5e18c424f8f43094e012c02c879100721e8478c815924b60de474a8ef927b60e04748455786e6426a272c36d042d134630f80fe88871afc36387431fc2020c3168b33169611cc59140718b8a01c21dec0ff0b9a002c120431392f2391a153c8eb16310a6e31689f714d628f45288a2b14861de49f641d5810611a43b0875b0c5a095c1b3903681ff03fc2da81d484e3020c3168e2f1daa308c7954241810618b4b0641e39cba3d320eac00b162503fe3d38271010611a407f800b0f2218b435f862f0f464cc412081e326062a9c12f934702c60f2c14d852b1c1a07545b081e91e423c947348e893196047a07fc7a701fe09c60b48241801618b431787a3266219b412f93470a5614d450689931dee26244c0894712f908264c7898508e625f207fc6190f2203fa0f4cf410105075e5888b1715922c3c48b8b0a839f28544fb840714d501a67388e5e80c32c643ef8b1c8017002c0eb81de801718bc3188271054e002c03092e11df6170c24f816b03ae073c55380691c8d073e13882a700160184aea87610ec61d6c31686331c0a08247c586bf0d8e18b47219623233e1d0c0e787331b4d018600582a704e20e94ae28061125e3bea030c271054e075c3178631093e002c1d295c500c22a9c034c31314950186153800b074a57140288069011a3acc07a86c70da218bc7768f9b2c46649c5048a5713c2087c77c400b8016211403041cf810611a4c814061854e09c400595d506d2307c317863103ae01c424f960103fe020c7a184a706da0d1c23486cf0d7e13fc3c8862d1fbe2a9c251872f0482020c01c880711260ef477f8e2d2479002e13882a7001656944cd84191f25002e153827102d613040eb80710bb603d403083691fbe04947a38aa703d21d8c0a084431d22396478c8ef900162132030c2a704e205ac26081d721d203d43178631093e020c01c95cb0252184430781ff2c02008cb4880170a02145c05b8237088614942718bcb1e863b2425381cf00c10a9e15384099e4e3b240cf8e72861b2a9c3d242a784e2075c2608071155a473414b80f50ec63edc8a38373061909c63d382a70f4e09c4204875b16da5d9a204c7a704e21d6c5b68e65074b42dc76442718f4e09c4153c0f903ae4822138c62f052e3edc759805b155e2f2407a97391e963b143d187a726622a9c138862d0f4618bc3d393470a4a097cb9c95bd0d8e0a9c1d287da84e3075c36886bf057657e45b28df701062a441388a9e874b249c5e383cb2cc50a9e0eb8614853738342154293858e47c2138c56f1379075e13881d70c46187c316862f0f461e9c261825f01ea4d1c29a9625248e3eda138c1d70c3e078e316862f0f461e9c2618bc90a6a4d1a0ebc623123e188c3ad829703ae17345b641d79df60676bb387a6832b))) (q (ReplayFast.packedGroup 6 0x47634a3b800228ea530c00125d129460008cd29457000466749a38002268a48ec00112392866000956693f70004c2c49f780023c3216bc00105ad27c600092fc872b00041ca49eb8002594a4e7c0012ead144600085109393000494949c7800249a24dec001143102e600080b89337000483442e780020b9a4c9c0011d811dae000876a931f0004530429580020a52409c0011025199e000866693130004b6e429980020a6225ec0010979261600092188c9700043254477800211da4c0c001304125f600096c892cb0004c6949578002635a49fc0012f45249e0008e5a923f000495d491780025ec2487c001287923fe000985a91f30004b6548ef8002603a472c001245122fe000980a915b0004a9e488f8002489a443c0012de5213600088fe908b0004b83481180025b6223cc00108f1201e00096c28f9700049d8450f8002143a3d7c00126291ea6000964885870004161439380020e4a3bbc00129e51d9e00095a28b4b00042d24763800251123b0c0012a811d6e000953e8e4f0004ab446d98002551a368c0012a011b3e00095028d8f000483646bf800224fa357c00124a51ab600092248d1b00049254673800248ea337c0011e39197e00089fa8ca7000436c463380021d9a318cc7908260caa317c1772b7118b621d8cc28aa7154c56945ed8c52508454543e5927a51dca3a844706761c8cb76900f2e760f922f0c48f2e010f96ae487ac861b0f9418645bd866a476a2dac10b0b51155e4ab91f289e710c499e44e58002519a268c793173d12fe0be8c1a894f2e94251cb9f0fbe2e8a24fd1f31981126e00085ff1e7a5f0445684bf0b511256389848f110e04cc10f875700b1124e0da90c688875d4c1aa4409a3f6361a1dec02d004a13821d2c0010f763c021c3cb5d06cb197c5c0431795ea2acc57441d9963a076458f43138dee4a9455c93aa83ab07545c9430d96b610545d14309974a0c0ec418ba085fb4db44a542ef86660ea216cd0ff1fd6469216ad183230e467215fc8bd13e10a9600086f72eca27ec9d54297999224f4620427182ee3e5a129c43903150916000816926ba1d9a120d1fd13a108fe62e821f192908de6c48d9724ce354a118cb59164a2cfc5728b0716aa2b44452421da5722b62104cd75023a31ea102c7d10929078e05e974f00ee078a0ffc40d19f507ce1d1938b08a507ae21f8cc083d30bf45f541e3acd202ec05e82ef004a3d820eacba10b622e520c7cac908722bd20accac9087e2ba209bcba308262dc209ac43f181d04960308b1e823f35e46bb80ff8fbe35ca07ec001115903a609a87ae801f053400740d185aa07ca063c091070d02ae2798e7e81130cd4752400f8366003a041c6af0d5901a63b98eea80b7054444740598f165c7a024c4a9165901162b48c0c8087273c0cc40398952047a005c439208d00263bb8726800300240ef80008013188c000cec900160004004875b008a07ec5b6933b0b1a00044728053031e013c0ff80510086020c01c8e911df23d0c7a7814d047e116432984930ff10116005806700d600240008aad0bc20112005c05b00120004041803908d23b2402c80fd155a05ac0058f4f095e012405584c11da603d4ae2858d01023abc11b859f1d22011c0a692df026d012602d80fd155a05ac0058f4f1d92002400084c11da601a406380890091031e26080010d8e1afca8f8ce90c1622fa024ce390106016c07e8aad02d6002c7a784af1d92016400480390c5a18cc78380c701a2588c78c815901d201dc12690511df21cbc024923d0d1a0a0c2728f2681d32ab431686bf0c6618c410a8213024a0db471b408980b2020c23480f517925734b34820101023abc2808e59050608dc920820b035a02241a39903040a3b7a068c08308d2640c07f40698012016c07e8aad02d6002c7a78069000238046cf84c11d921d6c316862f060603a471c891f05b206840538f2701a20c5c15240e98012016c07e8aad02d6002c7a783031d92020c234862d1792080485b82b132063662034c0011b3e18b43178dc70ce23722005cec900b2000404180390c5a18bc70a8697057e13140348f070e5e5964129823704b23c6477c81590092078c91e830903aa3c3c162800b0a4a03a20f1c083094e39bc7a141d59df201247838083007248f418482831e1e52a400540fd9d92016402d8009000217649de93f30b1a03f4260808081fb020c0348f4f095e00e43178633029205ac0b881651ce63c6474880fd049625941bc838104623be2034c00131fd016e00480010c5e1d6c5b6862d00b616d41b2405b9e9e002400098fb0b6a367c7a5879b1e310026004861f008b3bdc00088e500a60144027862f1e9e3be47a193cd0f510026543861f043a1d6c5b680830c5a18bc02280690a6a14ac00486010bfa3d0c7a5805b2c564f340ea8b27166e11cc59041d59e4e3b241d281a10c9a38e202dc0830c5e102412040098eb62db40228069001258ac02d853b0a5614d4000808308d21b1c3b1862d0d7e18bc319861721d2271c735976729da584c03d836f0d3a5b6c3a18f13062207542298360801314ac29a853d03c61864041858d1d9210247a58e730ade27ac00441e38c2e43a4a74820880d308740f481e30c0617f430080010c5e18b434b8045043a1b4403481892dd2459c6f541e3843a07ac0f181e98002) (q (ReplayFast.packedGroup 6 0x3e64bc18e49004214f42ea423180b204ec1188237143e180c11f82bd151e0ef467b834917350ef690288f511a257d41a88a4e8693481447a887911ee22f450b8a8f099610b43b98449121231dc1938437157e018c246821b25c630acb808d56857b14d4301823f171e287c09d853b0a7a188c30f82bd166210442248be50bc21bdc139868508c10af62b697fd085a0dec58284491212596c14b8e630206051c3d698cb202a0fa4559429783a60facba3423f8c3e3e3211bc5351aa6016411b8a8f064a14d41bd83492bea117c6d6423780b2132c2a787730ada1ec409d8535151e1004a6884111b1208dc5fd88f711ea1bdc1398a17117a5e2c8ff8db52dc636b2118c535080e0ca466983d70a6a287c301842d151e2c141e989b31d1901663b9813b0a6a365c50f8603085a01641188d43153a32446e78d170dd61324746832907aa37a400a8c4918ae2ffa118c42d0ee615b43d8854d148635145cb8cf318e23a343758ccf06525f1415e8c21046225244a1978b23c6558c66d8b3717bd08c61bc893d047e502c4a588bd118e08c450d8d071706306474684c90e32030c6918509141e1234247866d2d4633e2118c6eb0ada0f544f482971d1a203c118423f94f6340c61e8e8d18a20f5202cc909143e1124301856d027614d402c868500c6564c0688a790dee14ec23040599af61dcc2b687b10a9a01643648cb51b1e17b46164059981208fc6448c9516e6317438c848f02660162118cc0b16d2311c6268c1b183904ee489951d0bf208c409d42bd8dd62ea43e342318a6a08c42e285ff125e1a4c34a85bf06f614f43a0873b0e6a42ac4e7842b04e619cc15e83bd042908c649786930b8a109429e90aa827717e42da85c5125e1a9c0c489630a6a17fc34986950b7e180429e8a0d0c4642ac06980b7033608c409d90e08d4f008c012818912c614d42df8693091624bc34a866d0c0217141bd853d0e821cec39a86232156273c0cd8215025a08c415c818f0d4e0b04c6545b58bf25bf429a85c50bfe24bc34986950d0a0dec29e87410e761cd485589cf20ba16d4013802304fe23e424e83fd07f61d943d3969f0b5116d62e285ff125e1a4c3428e210b6a188c0cd89630a6a16fc30089b715ad16d694e8187093a16d24dbc92f1c4217142ff89630d261a54342866d0b7e14d429e8a0d0c46034c09d87a70b52378424e8159253a47e40e98acc827704ec59f49638b8a14d41bd96f70ab2126c2ac85c5048a3cb2497c6930d2a19b42df85c50a6a0dec027804d004200740328067125e258c2ff84e1136e188c55981d306c20fd47a849bf8f1a37aa4dbc9b3136e26ec48d89be9c03019c03281da9bef2c742038adc9be748b421f84311a0137ae389821f250d376e0998c1e9b93425470490a49b8b1e3c7e44da58b8a005a6bacee913d524863d889208ec31d840a34d3d8ab22612664c599002d2f360b584eb15110b363c582cc8aaf020c2ab49238d064e242ce87a28da31a0449195af2d390c3e18783fa88bf1b4c4698f8d08be1b44bc14adf881a47f413298b707c64aa4c4b410d828e04346644ad5a75a2f3406c46a795ee2b5459744718e36248c9418742859b123c31487b70aaa133423896452b06230c16686a695ab2b7c8f08ad49a73099c3c5821f2fc134a669c87e51a79315667e87e31a01085e10b8025017530a661c90e718aa1f7c61d4c23984630a2568c07726a909c65688b0704e234a26b8c2252185352e3e083088d932e4c3648b969a0b416c6f94ce98a9a4f8c77988db0d624d0a671c7c102493366a8484eb28a12e9ea42839496db13ac1d44b05951e2e9c5b686ab0dca4204682484990922c145b64cd39b2e2a3c6a94ccf880e31c25b6c773151e1f1c5b689429993500caca8370994b1bdc3394c05889a100442486f70622221c288929b27152f6e6028bda98ef100470c86f704e647fc65c443791ba153c364843718de31dc7e88c6a886f1ec4a4e8d8121aa3692102c205086d314637586e51b8930166358c0530fe31d2620c887200a47a253ccd4517da31c453c8d8c984b2a3c375920511ee22f45fd8dad08e660e4afa4c23982a303c30e8c36901b18a440646698d061bf43344c21985a3dc46384b6da5921eac69f45e19a8634fc61285e11a951b265ce8b6d17222e5494086c90f5517b619385ec983f1e0ca3f4c1b82fe1dcc19484070f8e006c4a186b9305530362208c24980303f43d34bd59c421f2a2f6c78f0bd92f3604b8652862f0c5c58d4bcb963e2f1e58c87e316352ede37086ef17e92ed60628cf687a3529c13183d096ff106cb7e8b7e975f2e7c3f18ba096ff47d4a6b94a28e6311a47d24195897e1cc40ca4b7d97162f545db861d16f92db65ce8b79043e2d8a5aac13319812d1e0998cbe967f2c245748ac9161a2c2c58a940d24de203a59bc6852b8d2cce2208ce2965b0c6c3b3430b848e0c2c1dd42eda5320b9e17682e6964f1e9c1ad893e96470e346a94b2182fe48020abc17702fa2e2a000c00102ad2b960008fa0873b00041ce4adb80024542559c0012a551cde000873691fb000447e494580022512556c0011d7928e60008a38806f000401b40578002015a553c0011ae12a8e0008fb4953f00048af49ad800226b2548c0011f99211e00088469517000482f472d80021cb2543c0012a892a060008e1c94c7) (ReplayFast.packedGroup 6 0x1dacaa649c98fc22e624e1d115030647bc00e4313aeca5ef43dd86f7006e23e418989c89377134c3a28547137525ee2ac8f3d048a25ea088ce9d06d2458200ec01d022126ce00e89b28a13007428445db803a176a4e0c01d17a90c4e00e83128537007414d45bd803a16f24dec01d21551e7e00e879e855b007415649bb803a38a24dcc01d1d71124600e8490936b007475a49b1803a2b124d4c01d1939269600e8b4c934300745b241ef803a07ba4cfc01d15e50e8600e83a09257007449544d7803a135a231c01d08c525e600e8b4892eb00744de496b803a39b2480c01d1201192600e86488a33007428c4927803a277a477c01d1d51022600e808891af00746ee48b1803a3a3a3a2c01d1d191a2e00e89268a8b00747294045803a0112298c01d0a6114e600e8e448a6f00745064533803a3902291c01d1c7d144600e8e3c890f00745424399803a38d218fc01d1c610bbe00e8e2683f7007471141e5803a38820eec01d1c3d076e00e8de4839f00746f04191803a1512040c01d1bb101ae00e8ce480cf00745dd4065803a0c7a028c01d248d00be00e802e809f00740404037803a013c01b87bb0e3a14cc29c85250a6a501ca3b83350dea287c1f483eb0a22223c3e5860f111a1a348559102809f14d40ef404d9b9644ea01bc01d0e3a0cd437a87bb006e264c4c28e230aca23e40c34037866a1eec319801d0a6a389c7c14021803a155430c87b10f820d1c3ba87ed173e2e3c7ac926727da3a3447a8df91736242486a8b78803b00744d8401f83ea184200ec065003a00dc035896b003a00dc477401d83ca014400e8ab10be217ec30f92ad006e0194010806b2282121c2a186ff03b9007602881e503f638044bc806700ca007c00e804d009e0e6430f94a3290604a405a819080a307940ed8e0112f2019c0328051003e0074010804d009e061440d861f255a073c29180b72bd20bbc0958129210611441d4836903350bbe4bc801f003a213c177818483cb076c01b8a5e83233f1c0c881e50b223dca0fdc04d1c02013c0fd81d285df25e4026804f109e49b41f5836083f72ac42fc8a3c83bb235c29b41cf806e019403592730a8500de0328af1006d014e23b8370806f073c55881cf12f2019c032801f003a0084026804f006e06140298535016e26c41b083eb24da04ac09485cd0e8a4e0201bc03712e9073e026804f03a626c2029c03714a629aa01bca6b0f8225e40338065009e014c4d881dd006e07ec34588b105de268450a8425039e5fe20fdc97900a6019c03281dd143e1c7400f801d07de061455883f3194a0fac35f80b503f649b2345c05313622684033806503ba487c4cf868b14e526864bc81cd1495267e4d8805300ce25e403281dd14d61f040278a1f009a112453282c1084e4914525468b93c2295a029d21f14d61f044bc8053003e00742fe86010c06061c34581db138226e44da89a91376123c206817d22022b7c4cf900d14ca270c4d082ef0849076e2fe86030c02487c0ed468b8bfa180c300921f11621a2c0ed89a1934a27044dc89b5134241ac4dd41db80ca019c0ed801d003e061c1cc8a57147a123c5184a7380a201340278a7294d754745354a798e3a194a52fd21b14bd29ce84f8ffb036e437a532c26f06221c847cd468b88921a2a477d03f14bd22c622388b08d171a2c55d88ee94a729cc3ee8a6485df014402782ee9413098c87549e19412087c4f048b1867638ca102c20511610bbe1e182ee8733014c026804f1bbd0a561cc829493331e345294111822226640c24a4fa112354a521c7eb19fd092658d82491b7928ce34097889437626c6d049e98fd633f24e7d77b278126de3f58cbe93673904319496398de32cc1da8d84925f46c444f8b1c92271c7444748c18e2e62fa44fd1b10f86101c57a48578e163da2424c26f0622513ca6f9312901f1ce493b47f587261e9a3e1d1b115b91d5e92195130f450b3613382cc8e9f05fc2aa832d086237143e188568d9338ec6a944b38f7207d4c75876b0c3e12ca24dd2730c3e4da42ac87b909351a9e0ef805683eb547498186f90dfe07d435387b9096603f479e84c683eb1a9c3e685c303ea00fc6db8b4516a51a9e3e68d3d177e49cc956839f0b862eb401f915c873f4f3c259839f28051a4e5cf843119f512ce2ac84b28bdb01c459345578ef6153c3c483270aad17860bb8d8a8bab175458945db808a13922eac03f0f9916fe2e180168b6b181c00b451f8f76287c22683c306663afca2a86930db21a341d48bcd0bb51426017847d1fb504563758114896f1a3430744618cb6147ca89445f896e473221bc3630c650ef615c927724f22baa1a4c6270fe90af65c690ca846f1bcc48741e182fa23040f0874f0eae4aa4b7386b90d62227a118c17d2bdd01662b6813b0a6a016411882bd046e0d246438c931932132c9338c25151e23dc37b840129a209ccbad43498ada08dc2a78535143e180c484842d160a2cc493288f7117a582c99242bd8462016409d853518fe287c301823f069214f415e4349951e32047be8c82857b1c741a48449057a32046038b8f2e0228cc2f0434986f621242268b3718090af62a7926511ee132c38e87b108922f6c20086f70ce60af40168ab72a710af62a7926511ee23d426584010ee61bdc13980e92eb6018c21b8c5e846f1bc436985351f1a)))) (q (q (ReplayFast.packedGroup 6 0x106c9678af481b7100456e84f915320872032c04d1e16138c39785fd0a7d0136981811111d6044437c87010d8a1b0c35e872f083a187c02684c30f45013630f8623162a2c3423984e32ffa080439798052f52150c06d80ef00ca2c442fc804c80cb1b84032404d961e2c3430c8ac92d5e3314a76804d02a616bc8bf8ad312ee25cc98e830105e621b48ab8f90883b138cc0285cd09c60cbc24d87cd0c2e4e0469095e91e2a4522088c6f9162a1c0435e84e30e5e1f6c20e85fd1b4a1f3458887a30f4e0314261825f300a0444586441d89c6458a202c0fb0c3e24b43b390a686a720c42ad851e84d715a4017424b886a13340bf94570ea61d1c3a687553001046e188826f3061006ea4796b502e6100400d41199af2354c239854f023213842f1811b160e357c13897a11199046e6a984730996153c2be84e10ef209cc12588f711ea4aa450b88d1129a4c6c134857906a262d408d8b58849748146a9411b883a1c04bad41198abe138408c8639023623341258dc3164a09a62a78d5e8497046c45b855f023218e431b88aa823735e4270811b034f4b24902411ba3c64b246e18b2527761ae40d341198b0e1ae408c92c90236370c59281a78a9e5f8a08dd5f51af104662c3826904d61aac27083290abe1de4481883310ee17743208ee1263611bc2368b35153605f42028bb906ae0d4c08d811904961fcc0d387f88b0f13842c3854f1a822cd40be93bb113a4aa491f45878b0e138448185dd26362cd4a3e93072775177643b83291b862c9420294b68b0f13848f193bb164a13848f193bb2bea2cd22becb1f09c2354c6bc87fd17f5157e6a98d7908e6153c2709235121623546af8b1e89c3321c3738065191d11965d78ba488bb46246a9439fa4e635321b5c44713721392198c55f068618ca0fbc5bf0f4d03369398d4080db01b4a8e8d7280db520c03692ad1add032639792730c0618046d280c787ca40ec3d3406d8dba35ac9398d4109962fa458680a7172649c4025406588e6132c90297e911ed012e0bb923e801301b467784e30012012c19880c70e8a24f430185fd2dee1734a1f825f0d061a3c7b589bd10e603243628065004a033474590b080cb138c004804b0662031c395893d0c025bdca1f825f0b9a17f430186830e8a1a3c7b588730192190c0c495712106160c32286c50f761d843ed8065017607dc1748623068b066c87040c98e561eec06483450ca609dc156806504890d1622e84e108ca160a064c72b0f760094745899a818f1d1449e872b0c0618042fe87bb04de1c9437e864701925bdc2e68f6b2782083c4de80c72b9d03263929751068901b6004872b009617f449e860101920cc467986030f76138c2b6920511ea2374036836b151e5fac160436b8e8a34745c58d0d195234d47e88da5273e33e2036c0090e56012c2fe893d0c0203241988cf30ada180c3dd84e3068a1f54211806d0c9e33e43ab8a8f233234742478d0c868b404c1a288d286630cc4311804a8663012c30f84e3127a002402585fd0c02180c06483310f761d843d187a70cda097c1b585870f46130c0c484f9137a03bc07a8ee6871f213c564436b88f206240cc8afb15ee246c57f43318f761d84b7b85cd287e097c2619059065e161c9af836b00a203bc07a81890572066c1608ac915f22b9c0998dc8865f16142be858a819317f427192ad0f9a0324b7b85cd287e097c26185871d39032667993030e024ab45da8d1117c615548e98af68097012c39580090fb624f43dd84e3065e211c3a280c8865f138c004804b255a1cac3ed893d0f7603266788cf70c0e182c679961519de0e7c1c7404b8012012c3a292ad108d012e67a8b81127a17742808609193e24f439580090fb633dc67986e70c4e04cc3c7842d0f6a132c2aa926711ee23d447d88bd11ba1654498884127c6165c198832f0c36012cbdc84ed09ce070c2368085103a03222eecb81127a210c67b92e526e2233465088b30bb9210e2718cef108614fa423d34119f5210e004858d0c1e077c2ad893d0f761d8427198c3193e33b457a8133128e4c44ae38a85108e0b0485244b9937a01f44d2439f9246170c1cf8762871f156479e97c10b861d8c07e85a9097245ac1af88a880130e3c67f8cfd153a24f4956858d1702327c57a813300122a5ca8e8cfb0fde17542fe818916ba4272004caf519ee2e042718cef0a9a16c47d4880919e6002433685fd2d4a07e40ef93110912210a1c7c7c1071e17f44f4438f99e62a7449e838f170204cc64f438f953a499c47a88dd19fa290c2aa87810b1a4b442cb87970f36123447a887911ee4bdc49e872b0fb6327c90b842d071d290e67e8a431562180c4f44ab18c0634b254ec93d15622a74678860719fe182c0fa8a01255a2aec677951d0fde627a55dcd271a16344c4c18d30956327a454ec60119e12a5e0a093db152e16124a3c66d0d0a251c67c4a858f4a1e8c52c885893d327a467a4a7b81324452539c1772bdd29ae202932894cb0a8c3674a5f974210e467e4a5785863c6a006c3970019294ea2085e9099635020f2c1e5143128762dd8a1d1749292e19d84e5075207b40ed4a3d877e082c006459d957e1a144c887a50b3a01fc8f283cb1d3528c63cf98e886271c741894a158e3a3292506c721066a1efc37b8ca506224e8c0ed863293c31a14a1f49dfa8f6) (q (ReplayFast.packedGroup 6 0x5c6447587cd08361af4198907903be06147338fe6866310bc767917c80e71f9c6a98d0117f6330c039800305ea30ea175c7b90f76477a174d455029e3b8a170c0d70e3e1b1a16ec47728b50ad619682670e26087c478932d2a9224640db98708513159c233427189921edc13393f10e32421212ec6eb09962c82121c43b1a7108e674f8d94844f43b49364221968227ea0f2c387232d022620c8088837303cc320419381f618e20abc7c1113d053e0b589ac829b192c54841438f7e0cc209cc78b158104a63da89fe82031ec435240eb95463db205cc75f0171028620980a081cf0ddc34487a481cb0d840248ac90b8e2d7a071c5d10ba6013a069c5af1e05025e69487e10569025602f8ac880b71e9c49387a480930df41db402586ee04ac01499070901003e30587bb01fa456a003c0071d610016b8681e48007000c002875b000f1efc3de8386800b000c758875a80070974075800504ba3ac43b5909d1f0a43bc0cd8003068e0db41b490f121fa001c28b802522460a24007910905d24a62012c2dd2439001e002825d0336000c1b490fd06da43c41a38eb10ed6001c88785171d62130430f84bc800f4274879838104863e1487780e3029a011c019800701de4a64162823910a2222c3fc83b9094a16dc0699299004e025c04a8024800f3e1487780e3000e4272001c0051f0a43bc071819b04ba3ac43b5909d00665a2c0138023012e025499a8129025a43f403e816b0ada443c02d800321e60e040038eb10ed642740a68933004b011c75884bd0c320124886963f093a1634755865b1016194c25695312215000e12e800503365a2c011933521fa016c094816b221e01d403d807d012e00947c290ef01c63ac43b5909d029a0394891800312660b1417482eb03722ddc878828901ce186425e4003804a3e140718501028608b41bc800281cb20a416e837901ae001e28080038006001a02dc23d0486091c87990f113ba43da003c5212219001612e8643033600141b484ff266900160028643033600fc3d386431076066c4f8825c800b190cbae85170c86055c1709123048e039412e883b0ed60d940a7810101de4a6406982c505d2009c13883810c3e168400281930aea5ae42c68651027220b4113400580b6001c0028220832744fc0c98fbe85cf0b9cb2d43b7a2e60df486883812315055e0ab825d1f72064c075913684e3262c88d41578c8609740cd827102ae5d7499a810709f206be1ff86c526065f920abc64304ba09c4ae58365020206bc0cd83af06fe053c54a882f11260edc0ab83bb047a091c89189dd131646b20abc64304ba06bc0ab819a876f190c12e82712b960d9408081af152a20bc449814f06fe066c32a82430776055e3c8879b02ae27c42d041578f7e1eec3de815684e3190c0cd825d068e0db41b4975d035e195412183b706ca05043b586490f761ef41384655a232064c7ce43659ef2064c85741af837206bc765876a84e32e845d283652946620a0abc15704e1192603887a68c8f15643bb43b782020dfc0a783b71529190e075825c82af2f0c3f187dd0c862734a8e81568c872f14a8e8bc084bb3a8c127c623109d004612a824f04b60aac12e90dd00f601dc0468011246e096c8658255216a0aac867834b04ba599c87a8fd518e9004604690b9216a0414a7681290ada53a41b79703002214cc4bc845b21ad19065158667053a1b3a31cc73912ca13d452844ff80465a2a240c33906dd049e0b889a10bbd02d637d84812b524acc26784ff0a4a03d405a84c31dba009434f85d32e42049c2c54637a9fe1a422f2c0f5009d178631090528bbb401c5d245af8482500c0ef8b992dae0d822c3c09f272a4652120d10917322c4c12081df1676500c89b81ab03263dda120c1df173209043ad85871f622c4a2c3d4031d6e206a120c7bf0f7a090207ec0fd1e7915f66d18441087210fc6178cf5291e32da120cafd1d4d07d658987bb173207d41208a010ab2181c2be858700be204c3e589ef15fa44222c3c5590b0e06222bec24114021564589857d0b0f1f2c02f457d8482280458987bb0afa204c02f457da29a07d22bccabd1b4109063038b9916261784120839d8f7625ea120c60b173207d46b68d8b0032356a0facb99162607d46178607257224f41208cf483eb07d4ac7858d143507d60fa8c2f257233d20fac1f524162c4c0fa86df173230bc3038579073a112c120439d8f760e74120c40d02ea362c1208cb6873b0f0c1ce457997322c4c0ba8d8b18e64d6c4a192c92b72605a0facc2f173236849e88607127a10b40fa8d6d0f9a32dc6c58401112d15a699a8f548abf0cd49ba822d23ba1afcb764543a6661bd432444e186221bdc3908a1f13b6112cae38ff90986412a236c4cb02fa375c5db8bf50d762f6220ed31d16310706bf98ae882a705cc495406580ca04443978124822304440a981c10f7625ec0e081530b7e1fb40328b0b1592107442b88c3254e22e488f84c90bfa2c449928f1f0bc910760618ad9043a24f4587800916260c062fe8ae90e9e2c420e0c065229d054e5868065223e04445858ac90bfa18045888b0f2f5a2b6410e893d00121d3c574411180ca2c7206dc841038e0702032c7cd009b01345858065162210047858b1b0992445c3009303255a2b245878701162a19542aa8ad30cf22c5c982842d01b6) (ReplayFast.packedGroup 6 0x2e4a10bc04d042e1ee448b421780e6071c10b87cd0352013495693030de6090413681692eba5bdcbc891110f322e82136c04d0f721eba120c4e30f7229143d7421789c601348a4807d00ea4c0c3798549009a584c98186f32292138c3e681a9255a60142fd8603253a57a45c284648353138c100824100e6071c0d48ef1044e06d4b6b86048353045c2008073039a138c13681a9009a01cc10b93030db65474271826d2b961ee414780a717da2fd4265804b11ee22f42738469170a2fdc3d787e3300a180c5fd428f9ef206c40d58f5d2dae3e120d4cbef1b161bbc05384cb02ee06a441a84ec84db01343dc826d2a3a245c52291491a4109b602685fb042e54746908253b00a452210bd5cb042d09060268420842f584c09684ff038e074a0cad2ad02fb3a7425d858a82532e5c65a81331af5044e311805e80e73a8403980a7009a02b40898b5b02521f3420083eb2fa205f4ae59153215e0d84894809306fe0a3c2728bdc82fb04a498186f3015a044c3e683eb00e6029c9568bf117ea05f45fb86790fc6450caab8bfa82fb138c19785cd0b7e2fbc3f38bfa825301cc0538113009a584c89c90608227013403980a7013e000c42795cb03a62d6a056c04d1fe101ce271951d00e602b41008f94815b4ab4a58973703be5a5cb9f8fa70e663f1435086250f3e1e9a039c4e3009a4ab4039804d255a31e45fa81fd1b4d01ce03994b12d2e08647ce40739f2a085c88c404d815a013403993030de61af43e68401083649ccb2692ad1a9a369c5fa8cfb022636442fe85f91b76360c5cf80d323ae400c6b9889b0d620afa089ccfb17ea0994265817d097e4fac6dd87151ac217fc67d8d8304a62e7a056c04d00e64c0c35e87cd0802106c939964d255a044c0ca826d015a2f8467b8cf31a02189c0048129182902b6b2692730f9a106c20093030d7a01cc02680ad0226065413682411ad62fa46bc86e30c0235a2120d64d24e61f3420d840126061af43798073009a044c0ca826d05f2365c198893d063a1c341c382408663593493987cd0836100498186bd0de601cc0268113032a09b417c8bed014e4ab46c684e923c6099465a838712090be67ba979717f611b447d893d25f62f749e48b5a84db2f946758d451aa609940be860331ca4faa120c18921ed0656956964d24e61f3420d8401009a02b40898709070e07840ca8bf117d22fb4ba580c517ed06561c380a7032a33bc67b8cf32ebe4b242744195814e06546c68d6b172e475c8f184e883c31f446758d451a822e3c364932b0ea20f4a089c04d00e61f3420d92732c9a17f42fc811317ca33ac6a18d531ba62e3a089c7cd083601cc9819273015a4ab4b5284890bfa1bccb26811317e22f845f48bfb16b611cc21c87e3234209045fb41138f9a106c039804d260617e493980ad255a5a9424485fd0de61004b2687b90226090417481e11af236b466184731be646820f0c70903c20cc41368cf705f22e02198cb951afe0be651197cc84db09942a69003173626345bc41e183c233ba089cc55022635e46d68dbf1b1261ac17c41138e1207840898b9b200635fa0f0cd6920062e4a089c709014e1f8c2748a5f20923612056c0d30f72593493993030d7a01cc515804d0de61f349568113015a126cc7583631a7a566c34b8a8308ba029c7e240ad822649cc3e6841b00e60134200838703c22e3c6758d451a8609b46a9860331ca34fcc4a870b015909b638487872655078602687cd08360e1c08981890f72593498186bd1456029c7c24113809a01cc98186f30f9a100420d92732c9a2f945f08bed08da2d6c0898beb1fe623ec97d93c911e62f7449e8bfa822759343dc86011026126c61840d38f9a106c03996a524e64ab430f95e92701013698186f3163201cc98186f30db61f34200841b24e6593495687b901a62c245698b1515ea01341328603163e1c240898ae904820ba2089c62724f6226c13685fb1621034e98186f3178e01cc3e6927316122c7c301804c80e74c0c37981131626034c3e693030de6044c1538073085a100420d927303c22eb457a94550a7e2ba43058609065a2c3c588886f159107868ae811380e64c0c37987cd08364ab40f085d5022609063dc845108a60ccc1e18ebf28aa053c9a986d9147e44b434d4113a6061bcc0f085d50d7a1f3420d92732c9a4ab43dc919103ea367400b87a706b60da4319832f022609020f0c7cd007e01cc21693030de61f3420d92732c9a4ab43dc833108a2078419983c328aa053c5448d7530c90cc60ef93030de649ccb2687cd255a0cc43d383690a7e0804197860b0c122e9c4274331a6061af403986f30f9a49ccb2687b913e20cc41ae93c48663077c120ca2b109d07862f681e10fce1cf20f0cd9119f607846dd4073a6061bcc35e964d255a1ee403982e90fb6131a039d3030d7a1f6c03940d39e622c62039c7cd083649ccb2680731626077c1208e672e32034a039d3030de61b1435e87cd083649ccb2681df04825b5c97682f500e623b41984241a6061af43ed93030de6090498186f324e659349764241898e593495687b905d2077c98186f30f9a106c120807317660cc6a14913680e71f3420d93030e021b1435e927311d60cc403982419cce0902198c8eb0f9a106c981870124e60cc43f38d531a022fec66189ed17490cc6981870124e6))) (q (ReplayFast.packedGroup 6 0x3743d7814d122e2a34b13403380ce060c0c080112b5600bc86780332a4242bc1b08ac903423de4b6880f329d24ecc9d591ef025900ce008904100ce060c0c095ab005e433c0768497034642bc7bc973501ee3894b6894e902de432c9e393b323de436c02d879b041100460338181219e0fd401e803320820044b688f7903460fbc023831d08920e4a023ce930ecd004601e803300ce433c7498047215e5cd407b81df02da02641438f79055e53a479182d70a6a0042023c03d0066019c1fa83f31fca0604749849715920fbc04482a905ae2b6403b80468113410486790b506ea0d4456e40478132096c07d8320806700f403390cf1d2600cc1438f792da203cc1578f2305ae011c008c0f300220c82023ce93032500ce7f280672a4242bc06f803d008e06041f780331592019c0c18181219e02a4044915281530a0ca9090af01be0fd41eb90cb01520d1c26d841713b222847bc88171cf102a67498add22920d2c03d8075216a0aa416b832115b201de48e80c3161500ce17780672a4242bc86796d11ef22b4c14690b504aa24a48658a4d016206041f780772da23de401983f51d260d1c1d28455015205ac34c90db0e6e12c2054c2db217208f4b688f790066548485780fb0646013c11b84a5163a49843f5886c80ef1114ac4403d83ce01dc860803d015101de8608fe5071e01dc0f38387013101de1c790410576430403383f51fca433c1d090af01e23de415c887d24ee068cc138076874341040338fe50302433c749849715ba0d441f790b500ee11244438393963e1f34030438f80ce0aec0c0812d07030fcc35f42bb80ce060c0c0808883cf433c03382871ef20e0485782231fca2f2414190c100ce0fd40c181810e060aec04487cf092e019c4948a4d09a6433c07081e7026e07341c74381aa425aa40789040850f068c0d090412a4242ba10cd6d700cd03b603390cf1d2603b486080850eb63de41458ad3275656ac1de8ad120b9021686790c11592019c0c183d71fca0d84182803d010903b656480ed06c2548407b9223013103b603390d101da4d5496996b50c12056458f4099a196433c82093c7069a2b7201ed0cf050e0a2c85a803d1ef101de56c9375070100f603396a700ea178cb8c809929da433cb5480771592022c1b0803d01632d848fa8218807b019c1fa83f305de3a4c1b880b1074a00f458f8a6100c1088e03390c1219e02a414582228153433c7f290c107ae019c0c18085215e0e4c569408581c25484b3f90411ef2068c0428efd015242e440c88a3082e0d1c1a895af21690e4e86781a104475ce47bc41e79252432c8a495a5287601f403d90db25ce085492e81e72172088c16486511f461e443ce869d21b90e3e49490cb1d260d1c8a495a5287601ec86d92e70ada085492e81e72172088c33f865110e223a4b5690dd156656fa1c3c445072e2b641c0c2c9217103c68608fe501c2011c01a90cf050603c47259681219605541a682472d2e0e04ae9964712de0b141bc843d21710e06252851921b612b427d90d6860b433c14190c11fca0384a90904121a20b2c1c080f11c96432c0aa834d048e0c1443892d524660de402487c92d2e19d21c0cfe52182434416590cf1ef249dc0d1944d15b103761418f7901ba430415c82cb125228bc8658821048e21d21beca4f1aa109d60268c68823304646e641f197362e8c5c98a0f171d03566f98b7880d7465486781bd205500f61c98454807314f4911837d06f614d409d853d0a7614ac0e787a30d0a1a5439d87350e82544c01e896500725b5c161865f04ea0d849cd82c715b2422c6f688250b222d9a01cc53d0f461cd429a837b12ca14ec1be8689065e5ff434a803d0d0a14ac09d95130e821ceca8e89a10f22213c01c80d500d63eec870403988562d8483e919b219e4664c65803881ab1a2434a81f1084a0ae406a982e83e31a2413986733062404c0f8863286ff25941c74047808e3fba1bec16906fa57841e4853686fb0dec29a853d0a763e344d0832f02d21eba1bbc53b0a6a41641d085d70f590d963d9878907ba47ca1b1c04104ae1b4c1bd966d01f614ec055876713420a6484342f79eb63ddc0d88f8e85e314443e542ad832e59fc0cc4221a956024cb768105055902665698b1104420bc458987bd0a4a49cc04c861512f61602178c535044349cc58881250133445404c86f531e21c74489847b1202271a04cc2210132181c2fe860905e22f4c17b98f485e30d8c303937316962b745648609222a05cc2ad81172b4a572c4f2938126b22c0436084e505e10d8e30385fd0c12445439783648133088456e85fd0c0e182488a81730f7a49cc4dd86bf042e0b0c192864f030a0264489836306cb005c5e9854722910d8e5a58b0104ca0f8c8f18f56844317f458991150f7a0d8c93982c304420cc45a842f195da2cac59c8b4b26d65b3c0998b4f05e24362110c6f50e3a00dc11043638bfa49cc88f435d884e00dc21543318fda2c6217cc71d0a850afe3f58b1a84830994205817f23fa229c1f192a90e96253452d40b5a74202d210bc9c30d7d08063cd93e283531f8458941958cd65bc433240cd819a01ceade84e30402138c03981c70f9a06a402682171de2090498186bd0de6065430f8b992dae1304a8f8ff1208a40f4a14928d1da1090610b87cd035201345ad8b7112fe) (q (ReplayFast.packedGroup 6 0x2e4c0098b9b08e62e6410c8ba30ee6006c09d8b950a9a020c336880903e248d42d5890b007223548548ac9022e041a041cb93012a2e3c5cc80131736006c0418b91034616ac2fd930f172d020e5cc801b02762e5402a8ba50f0e004c5cd809517262e3c041871b0d0a4e342d581a281072e6400d813b172a140404a8b8f1726004c5cd8473173a123c041861f0345020eabd95132351015604a8b8f1726004c5cd8473173208640b68ba2803702545c78b9300262e6c2398b9904322e8c0b684a680272e6410c801b00aa020c065811500262e4430184a68027020c08a8013172e1ef410c809502f209bcba8872b094d05e608a8b9f0e1602545c784c91702004c5cb821917461bac5c987730f622d6c4ea826514b6252c4a189e72f4a478cbef8b9d19c217f406a41158e4214ac1b183772cd9032e5cc801b00aa2e040418b9304322e8c3b98b63022a2d6c0658a5b0e8a04ec2958943174a28745ca96bb172104560418013172e1ef45c9821917461dcc3d8809520aa4ffc4e78b9d0cda28642fc8b79172a0cb42a6820281972e7c5b1805517022e4c10c8ba30ee602545c78b5b13aa296c4a5885f07162b2202ac01b17320cd40098b97127e004c5cb85fd172a08640f3401b9732032c564805516e22e4c10c8ba30ee602545c79309023a2524468801b172a42a423486d3094d006e10c801a81972e64041c11500ab628c009c095171e08645d186eb17261dcc3d8854f0996004c02a80cb02f2502c200817b0c022e540d38b711bf24a2cb7c8b79064e1e3c301920501061adc47a880d11a22e743348a5517420f3c9ba80772cf9069e10c8ba300aa004c9e0846902d905ee04a8b8f04322e8c5c98179281610040658b6300aa1bf4009854f0d9a1c8c38e8b9d173e1e4c1068da50f4619b40bd820f24fe55620bdc401172608645d187730f622dc46fc8f6f2df22de2065c05500261eec10c8ba3012a2e3c5c9872b04de5d44065940b257237e20bcc095171e2e4c065c1a7128501565ad82191746015420a8ac880ab178c04a82191469004e04a8b8f099608645d186eb0f622e4c5d2801316c61c5c0658b81143a099c02a8b5b13aa4bccc3092aa80ab025410c8ba301962e040098b63171e1bac50e83d516e2129c10c80550611045610c830881972e9404a8b8f04322e8c5c987731592032c9f68b950fba2e8400dc13b094d004e5d28095171e132c10c8ba30dd62e4c1628ac904461efc00d8b790026032e186813680271e245c9854f012a2e3c10c8ba30dd61dcc3d889af13564fb408a940b156a2e540b9817b02f2252c4a489432f1a2e4400192f70c5611ac3fb8013103e22d406581d11cae40cc4988499064a2e742d28659070a3f92111c21900de2e4c10c8ba3174a02545c786eb156a2e44a05894912961dcc9f68b95022a132c2a787b11702088c5ce849925864e242e442238c521c3c3c283db120d086604a8209171d025610c8b99012a2e94111951d0fce2e7a111c095174a08648038b98812b0254269822304322e645c992731746181c5ca87ed173e1c7401b8ca516e22d6c9fe894911a2275c5644237a3d62e7a04ac219050e0a3411b8b930432088c04a828d17322e5c3d592a9129a09a45d187ed173e00dc3a28b7117361b949ad8ac884d32e4c5cb82190f5623d443d88d111ee13341118287012a0a343da948325721f3c5648b7f16b62d8c200864916e261fc1d7877b023a09a45cd873106b10a36309852518c22e7a04ac21904462e8404a9869174902565d08b990fde2e7c01b8094850f0864111828d173e31841438b91099e1ca48f582af8f7e1bfc3e7983f07d2194a146c219050e14945c842878a02183a111d273051a2e541438223173e1bd45c0821917322e4c5d1813f143e1d14549842d173600cc372826114ee2dc42ce851f127a01bcbe28b78851b088c5cf8287170208645cc8b93051a2e8c09f860b0c0e1d145c88b9717361b940378ab4851b181c5cb860b17221eac47d92fb1592287c21696ab12c2471c5b8841f16b50a1e5d28223173e08645cc87e104ab54745d142378c162e42111c99d04332e4c9398ba304322e941118b910bfa2e5c3d592a9129a08dc5c08535173e3e045644237846e08f629a8b9e846f088c5c8927317462e4c10c8ba50bfa2e5c3d588f511ee13342a78601172a1ec436f8ab50f263ef420092b9173a5be45b1959316f22e6c3c7882330fe2dc45ad87cb12da5d92111c2190c062e9210cd2730a6a128a104c0731591079e2538ba3061207562c686890da614ac0d184690d822e442d585cd157e2e4c5ce93b5282e20520d1c0390f5905b65c987730bfa180c3008b9717222e548a587ab11ee23d450b92f711a215cc2d581d502da2e6c3d1866d0d063a045ce416d8dca4e4431d410788024c649e3813681e703cc3cd87971f5d03ce7d587991f8503c6396854681db030c61b40df81be030c61d87dd1871037e6b387dd1ac903766b390751ac902c611c8d96815301cc6a640899b222e7c6dd855718f1011e2538c290112030c02340998d7a282a044c4a7285e30a2042c0471ac101de8ac915506a2461202dd07320de0b247e940479aca1f7c6b3403da2a64cd408383f8804b60cc01240338f7629e2008c21900ce060c0c08e931fca004486895ab005e00cc0428223060a4eac8578361092e) (ReplayFast.packedGroup 6 0x2640b189ea8133004c00680370f7e0cd4319809931664ccc091860f2cb6015c2868a1f15b6438204cc71d0f7e14ac50f82ed2026188c56d8033194a09fc05d834480271efc19a863326661c7401b91c7001a048c9e3836f021205042b5972b005a00cc652918d02be02ac38e8099019618643a18623315e074c00940cb959e04aa055d333231a050438e86030a5e14a450080990e86096409f804f02ce074a04cc3f50fb5003619a800d130a159469e81fb0e3a264c09181dd2dd200948ee83350f7e061cb7e898f165223e2012c335194a076c10390c52e0500360068025013228f447f8537022a14bc3094099804a0cd40e883fd22ca283422a4025804a14f40934025801a048c19a8115013200941b797052e9a097c7974025822a0264361833503a20ff400696d722ca115455c87bf004a566c90382f30a1a151406585370c2500968b2845515720cd409180ab145a0bcc29180cb2e9a009208ac335001a1efc40988ff131e14dc02785290c2502663df81d10ece0cd41fe916502462ae422a86532dae026408a817b2e09074619a86cd0d8a003409385370196579419a80cb0d9a1b141b782590e85057e19a80fb01960c6a093c123280e5392006c00d066a0772006c07500fa0cd43df916507fa07440af812708aa015447f800d278e292c275864d0ece60bc9519156824f0cd403e807502be049c0e8845522c9057e19a83fd22ca5dac0af93c683a30cd41fe807b02461efcb5a970502f61c84b6b82f30e7e1d9c47c850d0be6184c94e8f4482f75ad419a83fd22ca0b6c0f6920725462834109412382f60f2c9e38123066a0dbc0e88a2702f60f2c9e381230f7e1cd415241d180f61efc513873b0e6a1a2410995ab0cbe54e20bdc0d31606034c19a87bf133e14dc0bd81dd03f61d8c49f84870c66158c0e881d506ea51ec35696d724622afc90382f308aa182c3d18ab7156507563df877683a3148c3d1417b8a6e0cd43df81d1009e14a40bd41d1866a1efc297817b8c1e04de177863281a70cd43df84c101a60dc41ba81710536095c02785370a5e04dc3d0863331d20ff42f884b6826f130419a80d306e205c41ba82570a6e1efc34685de824f01541d4411584a209341b740d3866a1efc23b40cb84b613ba037c16b03dd01561df83c1009d01460259487271d00860378b9f001e0084a8e83028043003c010806f173e01540658b9502762e647c687e100a1032e007802100de2e7c4c88b9d0e1e00545cb80cb1722123c8db40cb80de2e7c2928b8f04aa00545cb806f173e003c0108991173a2b242aa92652552256c31f894d11ee4bdc47a87b50fc24c245cc8b7103aa068ca2a8b9b0cda2de43b8894107064fea028cba324e612ca007c0cb00aa01bc5cf800f2a3a2e8c0108ba501062e843b48603172218045ca871d0f7600545cb8ac906aa40349548b9d129a4c14c638b5b0dee14f4af3853b2446014429a837f253a062455b8ada81972e940378b9f001e18045ca80550042020c5d087812a3a2e8c3b48015172e15543018b910f6a2b241aa900d11ee23d49548b9d142e23744a680cb0cda1a045cd862715525c2c4988401026e07e4192836e81971e049c989710f2e464a007cba5004201bc5cf801500aa032c7ac87a30f4e097c3a287bb01a63e0c2ac8245001d034e4bd832f1352183a010c0cb00de2e7c00a8b9700aa2e8c0698b991eb21f842e885c30ba62e945ca860f0a5e149447780210f4a049c5b840d38b5601542e085cd0b9e172c5ca8ba10612034c5c78781002a2e5c2aa926711ee23d497b88dd0b2605ec08a8603172105ee0378b9f0a7a013c248852b0d0e2e6c5c898991739034e11e806f80aa01bc30f872f173231842df8c6480df1cbc06584a7002a2e5c0e88b9502f2180c5c884cd01962e8c36f87b506aa01bc47b93051f7a2e72037c015172e07445ca80d3174205e43018b910e16133402a943f2dee097c336817b1286240c0658ba30dbe1ed41aa88f71f7a2e74391868317361dc4554863b2e1646f42008469050a160c2c58b5b0aba06541cb935f00de4ae42af976483a305e4065872f034f1804253417ba59205e4065872f002a2e5c253860317220d543008b9482f3032c8f540d38196410a00ac05502f21afc00a87cd01a60fb427c4015812a00545cf85fd23d505e604a801500aa17f426c9674802b025402a855b02f22e040bd8745143e2e6c21680152cea445445884df09ba235c2268b7109c20b945ad4015812a287c38e87bd058600545c786f50cbd00562f98173012a0154c618ba302f61d145cd87710dca189c35f8325143e10b40bc8b810f621c743048b910f7a132400a8b5b0dee221c0008b6304c21c6493e922a82f702542fe98c31eb105e604a8a1f00aa156c0bc83810bed05e602a85f302db019c1f386be822b123424797f11739025604a8107894e032e1049273171d025612a8d4b00aa630c5d18ba5012a17344e4409580aa1f845cc808380725bda02ac2191746006c0658055172e182418a40559726006c0838b950b5a020c02a8219174602545c787e1174a4c3c3a28b9a820f032c00d821917461f843058ba48197020c02a801b012a2e3c5c98b9101961d145cd898326e22e5c3038b948197006c10c85dc8107006c30c8219046d015600d8219027d006e10c801b00aa0c2200dc095171e))))) (q (q (q (ReplayFast.packedGroup 6 0xe7a054c7d10062003c05487b90192367c58981f51afa362ca4192b902ee005c6ba983f07ca2fbc7b3831d196e103c09990bb278a4242064c11101921f4400787b929064ae418e80f9039a2c2c20e860b0c36005c6ba83e5161e42fc0998ae881f34ae4a4187d10062003c05480c901f204a420e8be702ee182cc1f801707ca07a421695ef11f621040df813324e62f74656840f00a104a6018948325720c740ef912081f300c40ef87d1001e1ee46ac8d93313a182ca4192b9002e35d41f2831d31be04a485040c98062077c3e8800f01926274a4192b9063a30b4c6f80c32cb63ff2064c501019249cc03240c9899a1f4400781770bd24ae4a4188f7118e4f845ec840f00a2272a054c791022202a2063c0f921463ffc0de9126815302a48ae40bb8fa2003a054c0310f220d1c02f4031a4e602a4018861f0c02180c05d951d03a102ee02680310bfa547406380ac815354740518111006217f402680c90159028e93980a880634ab493980310f9a5474051804d017613e42f1806d022236dc6a698811b4d00c693992ad0c3e05f430f93030e021f34a8e92730146013405d92ad04da188c03d980502d25e4443985172b961c042f1814b004204649e280312b6a0b6431a84411d8504660e9802081474ab493980a30c3e0cbc13680c582d23d52051d273018a028c58440c581462c3495680a3162a031405d40a3aa3a013495692730f2202ec08c8073004205dc6348d41144a28a46a48d4d0ef2103c08e81fd14a623dc47a88fb10be20e405181950349046602692730176178c956807302322f946a6948328d21c2420081e0817702ec9398b1100e6351205dd51d017607c2066c7f508a102ee93995bd040601340fd816f03da02ec09785fb300902ee0fd80cd023a01343e684210042081c04580bd2e3202ec0488fc700ea17e4b574207804201cc1138c0d087e176c65641eda4e607b20b7d2ad24e607ec026973f2d2e5864245816f03db17ec0328b1882df033473b8f3902de1e9c35081ec840749cc0268add00e609d2032c065161107ee026861f2a3a49cc69085fb04a62f4a0f8cb1f00e646e2018d5cb207a452408281870d32024c01841eda31e4234088958a83cf0a546ba885d150d077601081cd1b15076e0ed8d970fbe36520edcdfd206237ea0eacd010fbe33fa0e8c1111631067621c817f14e906560fe88af10f64b641ac83570cfa19ec193920e82f74c5c001413f82ee49acaf74135828a051c03d802b005208b40ca4111826a04fc3f785d5026a05ec0ce80730c0604420cec17b026a1cbc0398bca82f704d4026813502f649cc584417b826a05ec939845c82f704fc09a87ef0baa05ec939907a82f704d4956813f0fc6003c09a872f0fde17540bd819d02ee13349398c6917ca3524207867920122a64481890d0c6a4b2443f893d0c02567c2bd8cb2833b17f49398d4482f756f409a414b9a9e01cc58d413f826a2c6c03992731a9d04d6397823b010e04d43f4813f0c06358a09fc72f010e08ec3008021026a1cbc11d808703aa04d43f48d85029632fc099878f027e1cbc11d8555099a05ec6d89305085a112461b80c303a105ee26685550dbe1ec42478fbd11be165a0a5c13f026a1fa439780870476180c300844728ea0cec3c98d631b0a17f4982900f02f636c410d814a827f04d436f87e90e5e021c11d819d127a180c61b87930bfa04fa0cec1350fd233f43978087047632fc0ce8d850f261d3c0eac5fd2179067639780870c0208ea09ac72f047604d43008086826b1cbc043823b0c061cbc6c38087047604d42fe817b0f2636f43da87811aca13340ce8551312a23dc47a88dd307630e449e80cb19824b443ca815e833b1cbc043823b0bfa05ec9828447033904d63978087047617f43c981351b7906763978087047606743018d64833b1e4c0ce8c39198210ec6c385550196030c26681d1b12205dc8a7419d8e5e4ae411d417b8e5e42f46ca41638fba32fa0afc32d086215544a998950aaa197209fcd9319fa092c6b141359b6619dc204412b899a123c533959e824f14c45e44123a90201ec73e411586c20082084c3350ed60dca07cd0230362124a079c59b143103be1ad863281a7110431640b7826a30ea053cb870186342202ac64b0339004e13189be801b0084a038013001a048c06983350f7e009496382ef2d16539429e853b0a6a188c1be8067016e07642f9926d028203bcb5a805519760dbc27583ab07ea1d9cc178ab3014e03e41c68098814f36f45fc80a701e503e63ee8bf7082a5d1a077c00d00260094091940729ca188c19a92c70a6a14f405b81d924da05040108ac30022032c3ee8b471b09032e5aa8d8681571efc80280ef121e0b82012c6110a56185a009c335006e034c3df863305de004c18f83990aba032c0198def004a03e4b2a858a804b00343df83350c66004c2ae80d3024600dc177831f07324594b74810d0e3a009499987052d0a032c55996a300661b6c3b3842d238e008405583cd02121e5c8c041099b7a353c65f8bf7186e36c46c987b11c21032e2868ab6815718cc2ae96852e321c14055873b15662a9c55b40ab85f60084086871d0e865a8c37889f301325d1c1458bf117b22fdc5f98671130d004e3df83350c660bbc3df83350c66003400986c5290a0ff204cc28f1f29004e00687bf0026) (q (ReplayFast.packedGroup 6 0x370400f8715093d02b6b6b96130f7e00d41b0842d044e0b0c1174047803e047c25381770192584c0238445293639dc0564047803e011c0bd8fd3023a31f2064c01f0006523c0238ff6817b007c25381db02ee08ec0c480bd28aa10948d89104817b007c253817708a2035488440ad809a0d8201ac035013f1dac003cb41000d01b629a837c80bb2844302404dadae000a01ac01f006a18042fc804d0f2202c2026c0350c0217e40268dff003e08e2026c01f0c0217e409d81da806b00d4056806c806b02f42ff806d29be169c79485f91422027c2cf858d0c3201340bb90ef221e443482781c9039612a401a8637221615bc22c880b08ea0174265923f0dce49c2026c01f0c02013409d8308817b167c2d18584815b0584906406d8b4617e4311884f072a49b2028c1510b72239c090404d803e069a020c01f19e210346c3403b803e477a018c7e71a01007e026803103e2017c05e806d006207c40ef95bd019200ec41384212572007a01dc7b9122e1abc01d401f803e02f4036803103e2077ca8e95bd00a2265a01dc7b903d9007e05e806d006207c40ef951d2b7a01043dc8699007603449a280ad0c22007c8fb8649104d02b6ade951d063a4ae405640d1ab7a00c4a8e8699063a02f403681f103be1ee4a4787af23b102f6064804103121f341f58bbe80a30144c37406d8062077c09895bd008201b4523842103120794872406d808200c403686110c1e1ca4c1f81e92b7a111c52c80bd15260aba036c03b2b7a31643e6812900e201b498140c9aa3a01440688c790fce0322036c0412b7a00c4210806d03be04c437c86ff23aa15c20f4c03b00623f8c01d80312a3a010430881e90f4d02a649e80a8840f01c4a2a42039756347a0fdd56f22e107e63778a0883e301440268adc83db15a43d741e9802e014463c40c9806201446394041a4e6010406441e78b0e10dc78140b781a602da0f0d12f162505963498cbc826300c40288fe881d346d46c440d59be6195c06a40d180a231fa060c16513d502fe28b881a80770144018803a80c7536c47e40418c120144026803118e631fca8e8a208077017c56e402d805a065402082c507ae00ea016c3d70fc201040f0895f1ebe06543f686190f822b0c010976927ce365c01680bf00c61a143d282511db102fe133802119864bd444d88691ebe0f5c16284571b6a1c4c10f878d22da0b4c1c88233017e04c49ea94ce805b099c1eb976919864bd444d92f710d231fc5388a6d15860b1421182830dee079c0168db50e26087c52082b5059e266416983b3076212ac060923c805b0dec0318abf0d0a034407486610f5a142c01680712cd5079e561837b19860b141d78a411b6a018c55f871b01a259bc330850b111e2b3a0f0c0411ebe06543f0861903c20ebc0f3840106b6330c5618021065a29049f38db51b2e2afc4c885ed0d7e117a0f3c0411ebe0f5c16284570fc21f040f341e180823d7c1eb82c508ae06543f087c103c2079e0108619154a077cc94912a83c32b0c2008f5f04ce192466180211b12090c099878f1b6a26541c841958fda1f840298dba82df22740998175039a5572029c7ed173e1fb41eb8041058a47b46b08cbd0ffe0cc2020c0410fda014c63c8329080e05bc6c88e75173d05be3f6804100a631e43e0861923be099c30480211ac210d438c80c328ba226c463819514ed014e30c804105d61f048ef839b058a1c9c75f9455098a014c304898102aa156c01081e723ca414c06b85f103a5014e02087ed1b22014c5fa8241173d014e3f6839b28aa1f0430c91df0e4e16646c18d9107860ccc175805307363afc33694550786186417587ed13e20cc4990823126de369a020c7eb04ce0f5c3e0804102de287c010842d03c2364c124908083c305bc50f842d0042010430c8267058a0f5c3a280a903c231c46678d8d0eea0ca4372984483c30f5c3e09081080e1f0a054ca1f0f761c9c19983c328aa05f441881e70afe02a20b7c0410fc2186413382c507ae1f04a72802108a628746cb90810802534475f868519b102a65b68372808302a43f0861904ce0b141eb87c129ca114c50e815518fe29dc3728dad0d1201043d281f9075e4f7a0aac7bd130235d4aa640a98fd6186416283d7143e18243038021085a02a40aa86eb02de1c9c2ad817d0b66358c2ec8f4904e105f6418851e82df0f5c3e0892f30c205ba054ca1f085a008430487eb0c320f5c0be81e10e8a02a20f0c7c107ae24bc13381e102ea2b747e08b1483c3099c278889b25f6231c4a78aa918ea357453b871901860656354850482fb1ef41628aad0042181c30486190e4e156c0be859d0b66358c2ec80c3206905f630c851f1b6212842d98d631b0a1764c034155943e10b413382c507ae353c3a2815506a61c9a0b7c6eb04e20f54635415598d23f046a4407380e647820a5c40d086a099c840412f8c52648a07cc1fd0dd21de444d889910be21ec7c38291134e0d5c0aa8ac681470ca421c83de80e707f4374877904ca100c194889b1132285c42f887b238a3e1c14889a706ae12bc123889480a3547407c80a3006203e40289273025e01cc6a3412fa4e601cc3f38d5282531ee44bd40f9aa3a00c41538051815a01443049273019300c46314051aa3a0142054c05f163501463e88031001e02a458c8d9d1b22520c5fa840f00a2) (ReplayFast.packedGroup 6 0x1f6c38385fd021e0a1c40d8b8716d608245e08bcf17622ef41498b752a9a0aea149c4070eea0ca4166428780ca17f40248188821f17f402481890c0205042fe804905f6180ca48810f0e4e0a1c27c819915922cac56c8b3d14de2c020d3c06500924c14300860306f221542fe81a722ce05047d88292834f0bec1bc81a7059e48740c4881a859f1ec41bc8855170e2dac5e08bcf1762099c16784cd0f8a2192024d3050c02287c2fe927529220c749d582f3009232f2179d3050c020ceca3a948107590126a488379240605144b3804885272b245958b4f1672125456c40658c021cbc00b811100ca045607d951480cb01943008017022217f41f287db0d9a4c1493a82350c460a4c15a860325320452149c5fd0c064a6498286010f5a19b414940658222180400b87a70222180400b86230bfa062430192990f761f441799455078e0f1427c87af0a62066403242f3ab2a206c00741238c02633498281230be90b5e2aa9780856b4d2c7889348854b45f40da901c83db0a946c141eb8aaa1334c2185ea834f069c0f641e982220a9415d41a7997a08240f481eb092a069a148c20f04660a44105412b8e2204aa152ccbd186a36bc24a8d6085231254117428f857e0862101c203262e0ffa146cb571b3d046e39086f704de23f408d42298f7a1c84443826f0622310426e84df200a0bcc228822904d5009609d802484c3000c18a884e82cf0504427407984c201e40b3828d0c42177a146c28d0b9a077a146c26100f21782130c6212c5109461198e1918b508c60888d82840b5b3415c9461308e130c2f2420384f24eb2056c5fb0a3a4b4cb3a4077868e17f42fc856d04620814147892512be080c05680771956525c09988e31112307a03bc56d00ed02b62b6828f015a34ea118c5fd08ae17ec2fc823104c20ad418b8b88846317e42fe85fb0fba3354102828d054a0a4412894a70a9a16c44aa8ef3239608c4b7582d684c333541a38205063e0c5c1528861203e098218fcca71a36305c2a68f3306c90c5e66a840710c202b462541718ed60d82027c4c502e2013a18ac76b03a50c364de95250f4d0c26228898908a909ae3de826b13650c16389878d2e2d03762f788d6803f007c06e4303803e0d72042c01f01090bbe00f837c8197007c0654097803e025a176c01f0af10b9600f884685c3007c6fb42db803e1f0a16cc01f125d0b5e00f83d885a7007c42942c1803e30a215dc01f09a10ad600f8b7c855f007c861411f803e047a0ecc01f03b1049600f812480c3007c03042a7803e2d82152c01f18250a7e00f91b08537007c8d54087803e021a14bc01f18050a4600f8cd6851f007c1c4428d803e2322145c01f05810a1e00f8ae0850b007c4fb427f803e149a13ac01f207109c600f934084db007c88f4269803e4c8a130c01f15c5096e00f931e84b3007c7e54257803e479a112c01f044908ee00f823a84ab007c5524253803e3b32128c01f1889093600f8ccc8493007c8314243803e2542120c01f1b5508f600f84268473007c5fc4237803e3542119c01f198108c600f8ca8845f007c61c422d803e2dba111c01f1b41086600f8b1c8427007c64d420f803e36ca106c01f19fd082e00f8d648413007c5e841f1803e361a0f6c01f1be107ae00f8dd483d3007c62941db803e37020eac01f1b71072e00f8d94834f007c70b418d803e10aa0c5c01f085105f600f8c7c82c3007c6634151803e3212098c01f192d04a600f8cd08243007c6bb40ed803e3232071ca591db61502040c081315a26d41ff84dd09be0d0c01740df8332295c93640d1803e075467d40bd8786034405e945b08320a7c06f80e3127a05f2071c6f71289037e06f83c31ea9037ea2a818d01a20f0c05e945b0832082c19986bf01c614bc054860c817b02f4a2a406f82ce01ba068d45507860ccc1b980bd86f6053a058c01f1b7902b63b9856d1f1202b40588433065a2dec577840d031605d4b8d8cdd12aa4d842fd8cca816301dc3b9854d015a1e1c21980b115de10348e140b1815a10cc99e8316815b339c5eb84f309a901de3ee8ac300ee1fac2fe8a0080ef18743c087730a9a044405687bb197a216c03b840b17ba2de40bf8a032882308cbc2842d188102b63ee878119be20ac20684d480ef20ac42d406d80ee25a202ec29706c1001e003900b00aa062402e8361052e067c0d08fd30c9a3d7202ec76b00b90156805800703a63fdc3b591a6809713349fe894b128663244904035803e037c07640058c46001401a86010bf2012c09d804d003e352c1b081d3278a06240069747082635c2025c01f006a18042fc84a70476171405e804d03a61efc1b096ed12f64f1405687cb138201545a140478006074a002c01f008e04ec30085ff0bf202c41848d651b7a3704266877d000a2ccc61c4005803e01b43008dc1008e04ec18480350e42012c216901b0f7e523cb5a80d1188210ac1b383c1000a5b5c83c973506c1012e00f80470c02370409d8dbd0efa17fc6b28715061217e402580b080db007c3008dc1008e04ec6de877d0bfe359438a85f901620c240f5804b8fae2554953804b00d9034619d8445074d03262469174808f007c01a86010bfe17e4253823b010a076c2e28177017a1efc4bd811f28824aa44ad804728aa0322023c01f094e05dc08f94412552256c04280470193))) (q (ReplayFast.packedGroup 6 0xf405b80150fda014c61a4015805a003c0f680151af907b63ed8729001e356a00ac0b7143e003c3c8930527a200b401e8d9d0f6e005c36f82651b36099c2479301099a362c00a8435092a078c146945d1136231c40240b7805a1f6c394820b03e24c1450f820f091e00f49e8822f04ce0f5c3ed87070f76008421a8495018608cc28380f3118a230c46582d9250a472c4008e8112720b443998212807b00f4010802d0fb61ca49e89305016e0de414881f0816f00f43ed86cd143e003c17282332b0e51d4200824303be02c4be8403d807a1fb401687db0e524f4450f9305016e03e60f68b9e816f00f43ed872927a2287c00782e0807b287c007803d016e09c469540b785e2003c5cc802d0fb61ca436693d1143e4c146398d5b185e366c6be80c3092a078cac3833b28ea1afc200961304062c4c6b680b1146d00f6016800f307d00b601e802d143e003c172402d816e4f4450f800f186a367401681d4816f03e430387db0e524f4400780b702f106963f6822e81f3003c0fa40b78fda08bc1059893039500f601e85a309ca00f42cf87db0d9a0ad43d3403d8c0e1f6c39493d1143e4c140079275007a077c07c83ed075a08d4a8680b681f3003c50f803d00e21f6c36694750b7a0ffc3b287a70b52039652c9220816f100400781f5143e4c5c163805d045a1fb45b5403d8c0e49d43ed87290d9a4f44982800f0f764594ac3949507ee08d498b82c3253a1d940c3808d016e00f454f81df01c900f601e968924da0d8456440b78f46623c2d440b18162008405b81db0fb64f44394822f041610ec21a80c30466083419d820303be090c80540b781f2086c50f829b0162008405b8a1d06f603cc19d81af02e6287c6d18b1f004264a40ef8c7f05d21c7c4b58dad1552253441b81a5023a35e44ab86bf0c210ba60108d670406030c805421b81f2008401d82eb260a1f6c3948265087610d40f182e119ea366c6ad833b28ea07d4c1f900f1afa17c435f821b2502234c6b68911205a3662170c26500421fb41728d610676030c10181df2852402a132cc350fda30ba0f1ca13197903e607c93d1007503e60588a1f06f6310407c80d504f2078c53088070c25078e6d180213252077c58f8b2303c63e5207cca1f06f631045fd87210e5e0b14010879106f225ac6d682e11a0209940798c7f065203e4c468b1e85c31c8417040b18fa2008421c8441087e02c41798cf50536094c65b87bf05d10bce3e88f8881631f843f280b1004210e474b87e1087e11043e8820d0536094c11982e98e423104170d6b505c20632079d54d28aa03cc6ba42e1a7561efc4b582e885bb209c0dd40319a5e00c469b42d799ea1f9c67d42cf8fba615a164c6271f0e218c3ac4097812e34ba02dd16f00b60d348139169059245e2166ccf91a1234942218d18857f005c12b42bb89721e9426089a0852b42641064281adae0a02149cc4104750a3e3408a3326ea5a72143c59d0a3d09de13b827b04d509fe223800e84ab425c7048fec849708f43e5818c8153242405440838b9a020a11fc6a704130a3c58941bb81ee2c3a091c3331e6e516c79b827e8183048c1048335018206ec28b861283775d84b2d40c183be08a43df81d315ca18443b080c1088e06ec58685ad161d08260ef87bf0006011c18a80071ca23ec4104803e84531efc5008b130006011c18a80071ca23ec4104c29515ca03043d3412382460cd449f81df007e1efc6ba804683d31d8402341238246086458997650fd60cc45868b1f1636181c3a283030c122c3c58a8b0926e22c2a0d3c7710ee62cba0c7d4550bae2a2a0afcb1f03b2029c03041238352086207bc0f7024a029c0ec80f781ee048c2fe8b1281ef2c4407b8b13024708640c78b19014e0afa07bc123031e2c6410c8ac915ea1edc007844b014e2ba458d878f01ed048e10c8ac915ea2b64133843502be2c440918b130c062c2c0c8c24b0f8a0b5a091c12315e9057e56c821915ea17f40af418f84322b2457a86df031e2c4c0c88ad90c062c2c12585fd162106460c78b13001e08645648af508960c020c7c72f066208620afc02d162503de3b4815e814f2bd407b8ad9014e2c4c091c02d0431043e1bd80bd28aa0ccc1e1864905b903de053837b0e4203dc37b8311110e09bc08d89db11fa513c27c83670c9202f445d8ff90a3a4e2a07bc2190e4225ac0538b1315ea1f8458f8b1515a624f43b88ae927ee2b22053c52b0a6a2c2410c8b0b0dd604ec5878af5047e2c543138771014e100414580f716220d5447b8a1714d25c4456c40f795ea0b8414584c90bfa09540c782290e2a62fc4ac8ad8814f132437593ed0f8e2c444a589430bfa231c8dd90f9163e4d8456c8715085a5b942a940658892003a024c339066e14cc22d8978801f4f440248065001e17f498292750676048c1d64065a0ce012607b800f143e17f43ed87070092019498286010c0651d431180a71a4a2f046278dd1086a61d2053c0a7021e2dac0bf91091ca23fda087c2c7043606445e78bbd021e2ec20c8c17f086a4422087d8cf06a9029e60a8cf9014e34246088d1881ef180c94c400f8c0618049828065143e1f440f6800e817707a41184049943e180402480f7260a02ec301806503d903de07b86010f76287ca48950b13d606446454049943e01940248603243a4c1430081a7197a) (q (ReplayFast.packedGroup 6 0xae422853e8053008c014802b003600545cc80190fb2111c1628011063a2fbc0528c7304d6050c0ef8228814b098c0148cb70446005421682c5064e10448bd8bad0202366c052866d0d062a646cc40a58f5a02943324101937e3b9418240bb82ee2c4a00cc01b017600443e58cc90f4619b42f88015088e152c0b9842d058a008400c96ed020e32dc5898d7d1b1629cc099878f020223d4b5b88dd297d041e0108011020e179c47d884104da021c908410780221fb40e54101996e35f46c58d9b119e57ba00cc01b002a02ec3e585f107e61efc3b1860b004205cc00c40bb803600541f981730f7e00440bc80bb0c161d8c3038019803207d205dc011002a111c1f5826d03be05e41f983f522ce021c05d81cd215d02ee1118c7305da35f436f8775214a04fc6c586bf2876125a00cc0110fda082c0e58019024102266c5822318e6356c0258bee810f004406581e30fda04cc6be4053829a1e9a00dc1110023014c00887bb004202ec04380150036111c65e897b1aea02246c181332852077c85740898176367200dc0890176006c6954089802202ec0438015085a1eec04481d502021d8c19293dd1631040601081d50112040465e874f1b050406008802107ae02240ea893d186a052c0dd40bb80221eec04485e303aa00840078601085a02ec2e68603287e5bdc336810104fe0f0c3fa83970aba5bc4a1982cd012a101c16d409582fe0252080c0110c02360c0108cbd03aa02243a780110c0602240108d6119f6019461a8b1901ff05dc0f540bb80221804010823101fe33ec032827f0c0602ec61a8cbd1ac207443918133018605ec09a8fe481ff022401081d50022003c216874f197a24f43018c351ac2099c0c840fb847e021a07cc7bf021103de3ae864681a31104460404f84be013a050c4dd051102568fe83e10d565e6a030c1f308a1011607d8b2c802300446dd403b82ee5042008c01100420224030817703aa1f4406881ff281d0046022808903aa00843ee8db70fa2178c00887bf012a047c01d82c112ae5bdc2e68445291e35d473b822106c10256010808900c205dc2208937008a07543e88011023e255c82d40458fa20494129808903aa008465e843f02ee62ac4a1809526b61e243ee8db71eca01143e885cd01a231e43df83350ec6416c2aa981301ed025635186a91e75022604a8089010d025604a81d5011242f204ac0890bfa08ea044c0531b22022404a816d010102566c880a10bf617345e98095229260146c88217011102866c880890076050c35f80a107e60052050c341125502566c8855b0f96022667d80951b062e7c0ea80f91b2202241bc80950bfa05940508d9c81f302241bc8bb31b221ef404a81d508a2041c3b08d0502664342050c1bb02de2742044c089012b364430381d51b761f842fc8d9c811336446c18053197a022404a8dbb007617ec6b080a106761afa050c55b0f7a075467d946b0d7e2864192833f067a055c0a98df48113156c2fe8d9d127a30d40ea819509ca33ea029c0111ae5011600880ff03a900b698484c905f900460088b9e8037186417240118036004430c803b1b0600b43038d90805b004430c803b03aa0e6c00a802d0036360c3058d610892498c61a402d8022075400d8d830c3200ec1cd8015085a33ec0298c350896181c65e8d91065a4f74198401b83aa004430c8773073600ec00a842d003633ec0298c35089632f49f793f72f8a189c3148bf505b2369c82a802c80370754008861900760e6c00d8d910c12358400a85ad0b1a15b42248447186a03e465e80c30e4604d409990db1fca479406b401b8022186401d81d5073600542d6801b05ca111c65e89f90661006e0088619007607543b9929f00a632f449e8c34802307546ce801b046a36ec008828d0a9a1e1c0508cbd087e01148188ce9302602242d580f79ac214b418640a1846a07540508ce3046a36ec00d81d50c6200446c840a1851a006c11a821b002236ec0ea804520621e1c2a6877306561004a2a947b0b56045c0a082b30aee553435888cd085a3cd2022c23503da36ea008c21b1b0608d46dd81d51bc60ad43de854d01ee0044b5a833b291e1114022822b0802049452e817302aa234c1258daf18f2369c55480a1027235344568d6080232c6400d82351b7615340ea8de30ee6004465e81330f0e075463c8327282604046d788e10b2e12349c482d11b4d00460ea801b197a04cc11a8dbb04360ad46ce877305c2631c5fa8419021a0042170ccbd128646eca0685fb1ac103de11a80f705810b4631386e513f90ad615a82351b76086c00d81d50ee610e414681bb081a05d4b8d8955317e1acc35192f130f903de11a8dbb0036075422082d107ae0a3446089552396271407b42d1846a0ad4092801b046a36ec2208d9d0bf6021406182c50f7a086c0ea856d02f640bc6f1845505a2015416bc62122ed0b460ea896d07d62864a5d902a856b034411acd9d293e3674007842d0036153c146823504fe01943018d61163232f461a84cd018605dc651423580360a346ce800f085a075407b8a732552253467d8773081a08d2146c21b1b0508d6a2989f4845b537c12a421b9b3a001458c401b8ada006a109c11d20c2584c899804683db378c0ea40b7adda213a018c2d7006100f68899011036242ca016c20f0fda36ba00ad3d1143e) (ReplayFast.packedGroup 6 0x1b44008410f821e0042102c20500210b36b4e801085932124008411b82360042160c6a700210ad618480108567285400840a7814e004205ec0bd00210a4651880108107020c00840858e5e0212146c913002100ce0198010807300e4008400d801a00420d1c1a3002102ae055801085130be4008427593c20042135c72f05d5064e0c9801081cf039c0084267b0620042132c3130021098e2ce801084bb32940084037806e0042129c80f002109465198010827704ec008405980b20042124c509002108fe238801084771cbc160423998820042022c045002108dec198010823f1cbc08f41258e5e049211acab3002108c64a2801080af015c008422f954e0042114c76d002103c639780f08447398400842219476004210fc9b10021086e9898010842f268c008420f923a0042105c72f2f5108064b5801083ff22ec00841f3900600420f6cab9002107aeb0d801083c7259400841d591de00420e8cabf0021071eae38010838b513c00841c38efe00420dfc745002106f634580108367243c00841a593c600420cac88f0021064629c801082f7221c0084179909a00420b7c909002105b6b36801082cb558400841638ece00420abc72f2921055653e801082a73dfc008414d8da600420a5ca1f0021051e1bd8010827f47a400841398d02004209ac689002104ce342801082571d0400841278e76004208bc73500210436390801082131c7c00841078e3a0042080c71b002103fe37b801081fb1bd400840e58de2004206dc72f0d310366188801081a714d400840d18a4a0042065c52b0021032629e8010817714ec00840778bf602bc8268fb30bfa115406980bb00ee032406c93171e09032616c80c309f240a203bd14500ee4bba05dc5f912c63ecc82685fd158603444ad883f015e115406980c305a602040b981c50266058a052c769014902d607d89631f6602ec11280b51586237c95c8603118e41349f080ae8177258c088801105a61dd49f68535239d00ae4b185551f6600ac05d8225016a2b0c46d8603254e492405740bb85a6104c97c402b82220044169802b0bc63e248d787eb18f6183c05d850d142902ee169841117ee0ed412840098012180c95c8601015e3ecc82689633086499a05acc7b0402316a052c77518f50026004802b85a60b6c20391d08013003c21682d31f66113412e8008805341c411740078052001c05285fd089200aa052c02908920292003c007089202d2052c007014902d630180a48057001c56c87bf002202d401580bb004205dc06488f711f6231c4208c2f184e003c13f870b099a10b4607860118561d8494c8133037e140c09581c7091a30ccb5b96ed03a503260038ad90c5e29cc6218601187d02ee0038c2c816b001c11740a584ca08ba014c00f000e00443ed872b0051021e0de90a480d74654867806b03665ac48984029834a30ba00dc44700330cec0d74013828a051c03a907e800f006c0098603058a005494c84470f7e001c65785fd0c02180c6ab878f004204cc008820b0dbe2c2c6d28015085a35642aa8a7302ee1ad447a88fb18d61654420813f037e35d43d187a7038e068412f83cb03a6049c04c40078036005401080130c060b1494c8601088e10b406185fd0fb200a409a8007003204cc7f2400780422c3c6bd81770c5e001c06d88fa8053030c0088da50c020b1455080291966360410f90168053006424a8b1701fe363a00ccae901fe32d2009c0130036005422382c50f7e00440148019010e1fb418e8021019609246ba90c0810f008400a842d0022182c015820b0472029443585bf01fa0322015c7ed00210066014801b0042004c00c80112eca00ac30580870fda02960e5820b24c60482043c015088e1efc00885bf1e7a03f4072917480570064bb280290036005401087d9088e10b4162860f123e00ac0be823303e2072c0658237064e1e3c2aa92670f6a23d42ca978b1046083c9bb8240805700443f680128053006c00a8021002600643ec8447085a004430386090b6a0224014802b00420b14008831d0fda08cc043820b02fa07c41488239110221ac193878f026a219c4008e831d0a42fc2ca858f0eb100a61628011005609d2009c019003600543ec8447085a0b140088b9900260bfc7b38223149232dcbb286df18e61dd419380290c0e18244228d7d1ab6351c09980c3092a215c6cd8733118a230c4659377115e21e43fd88411b3218ec31e94792612070c237884a805300542238cb72eca31cc19382230dbe2e646c5802906820d0c4ba8d4703ea0402014c2232eca31cc3ba827307fa07d45898401027e35f2009c01b002a2e6400c8447085a0b140088223196e1b7c0148c730f965d944468cc90f460c745f7866d04c6004c6cd86831b32189c0448d8b140e356c305808701764242044c7cb00ce156c06040298052006c00a844704462e641628347014a0c745f784110112181c0a38087031a42ea044c22317de10441318015088e32dc1938775068e1ec46c580891afa183c3c7855527da20ac1648d471ada02d46cc40898c160222052c01b002a1f640524101802a10b400b8d7d0f4e499c1d7888511e902961118775068e004436f8b9903ea2c4c6be82ed014900a6008801b04461b7c00a8b9900321f641a1802904e65d941fe8c7303ea2c4c20087751afa029609f8d8b0c12)))) (q (q (ReplayFast.packedGroup 6 0x21e2ad87cb011e235c04385fd0f76181c0dd8a3900ae08d43d2408f804e2242043c0270f76156c319835f0b11009e2ad88d7004e59d2024c7a70581009e2ad87bb0c6601243e58de70f76156c31980490f9617f43038087004e12140dd92c5122a015a043c55b0f7618cc19c87cb030901260248a7b051901d62ad81070f7609440728139051e08a411b863308fa01d49ff80b91366235c13b88f91022027203ac139038e0b42036c513096a12f2035c0070249017ea2a80168053056c5a08632803700a400d80870225006e043801b079e002401487bf00be0014035807500da44a203ac02106321d6cbae406d80da00848a49613020a01d415e80ad295501b601087bf1f5a41dc3ad80c71f9e0fac0cf902080d7572c8b3907680b72b7402d937500d900a610481d9010e006c1e7800915ba1efc003810700ca180c300800f0bfa03fc56a802115b210b4574821916162c6c5888b0f064e1e0c3d880a5018615546ed8e4d2841006e00d81d90052029c00d8030805b01f400f4029803607640148623005900d60cf8fd2805300a422280a70042006c00f8035005a044494c80d300aa03fc13983eb00022f24129402d80363e22014c029058a01ac139833b07fe006c0108087014e007c1018035011e02ac0108c7f058a007c38c803503b6007c08880ff1f1200c4000810101d200b406982ee815700147c4408f888240ba014c01b0f7e023c1498028814f006c04bcf890222032a047c01b1876006c3df829280d7076400dc021010e09cc00382b30036111c13f80ff03be0fbc085908f2c3e01ac1b0405b95ba016c56c408788320444006407d8a0200d2039c0ff015501ae01987bf0a1e3eea021c08d04e60a847c980172efa118a01ed4550221005e75080730312029c27c809700860a7c03e8017015e01ac7c980b524ee00f200bc0a700e613e404b829f031200840078609002e01ac89595cb020a4294a8b959880fb029c03984f9012e0a7c0c4802100fa003c304801725ba01ac89590012b96021a03ec08f00e6062405384f9012e0a7c2f985f100865df45a08021015e4b7403595cb22a64524ad28a392c26533c03e80db01aa0eac16f85830e4a239424240af8bf6095a047c0730312029c27c8097053e010c0108157229201ac27b86090b75010e03980430212043498b80af012e13e40538021053e287403595cb299d010e02180a7011e01cc0c480af012e13e4010829f002e02d4895926d0b76023407a866e8087023c03981890be602bc04b84f91682029c010829f002e44ac2dd817b007a010a047c073031217cc057809709f22d0405385fb053e01ac51c8163016901ae010926d011e01aa05ac0a7053e025c27c80730042572c0828a392a2e0bd450e94ce815f052c04bc073012e2d0452b409b88a611441d18010812f029c27c926d09f201cc7a98189168245240828a3900fa01ec0c2809b007a02bc0b180b501e2569c2fd820a807b01cc08281850136029c14f84f92b960084a8b914900f628e4ad291531ea62d04108803d012e08d416682d5144e31ec6d481fd17ed025e0399613012e452205ac2a905321f6454040afa4ee0ae4392821481472d0406f4097818a044204ac0211ca20152039c4f91d420b6405380210336066450295cb0eb6095201dc11101a500c630980050c2d005e0538021039a090c67a80a700be00ec00b8021014e05d40f081bf002a10b46398a6b25f6253c5548d98802f00c401080a702ea00ec0fa87bb002e044400a842d18e629ac97d894f1f0235b42ad87a7048a2f4a018c021014e05d40f080310312029c27c81df03ba439201dccf5014e07846398da3004205d43ba84390fbe0b3c3ee80a311364bec434894f12ba4c2431f803b0fa61e2404a80e501fa03fc6e38a7f00e62ff204accb71b360554099823f053500ee3eb86a30f8d00c601d81e10062029c0108cf5012a017c21680148077029c01081cd053e178c0c48021014e05dc27c81df21c900c601887e1014e0084018803b19e900c601080970bc6062401887ed015d025e05a8097016a319c0538297004205dc69788a519d63d8c68a81651a662aa44a192c90c5e034468740b598fe029c14b802102ee1dd48fe93bb2032229a057c57d0042029c14b8094814f057c03bc077014e06ec300820880ef06ec031c26d0c02049202cc199109e299415b8062805708bc309400b8c0200241d7800b002e1e9a005c009075e5bdc30187d10bfa06fc005802b00b21ed46aa8d69229631b46588d6f23820d52015c00b0f6a002430c81bf01a60ebcb7b8603005601dcc72914b0482468c0f840778252093465c81610f5657d447a834f220d00ae098815101da4c3c960891a801700242fe83af2dee1f446b5805903950026010802b158600248718f890bf602bc38a82d30fba32fc0888077021a17e44b18225281a25543fd81d900164c2484982ef04f20652015c0fb001217f48714009805600247c485ff00562b0c16987dd197e3ecc21f913d015e4e5c4aa92a70c5e0762015c0090c0203ea004c963005602d40048ac3052a08940ce8020801300ac05a896305a600248d787eb136e33f43a780208013044400480d311b10046b968010800f1cbc00341158e5e0452147c28f002100c63978030850f0a1c00842bb85760042054c0a900210096012801085a3) (q (ReplayFast.packedGroup 6 0x62fc94487c680932c6c3ee8036808b00dc3e8803503b204ec0d44043962600ee3f08037963e01dc01a8b1f0016082458f8037161200d40048b11008606fc1ce8f09162900de01a8b1f00122c44021803715ba00ec58b8629020e011400d891f02de0e745858ae9161a1e341938068808b00d458f80091622010c01b8add031a2b4c144860b00922b62021c03715ba00d458f800916222c3c0218b09008a0634569828915b20344024c04b161501160058a930565010e01a8b1f00122c4401b8add0eea00ec58b812f27da0c9c20081c10edd00de58f8035006e2c243e5854b00762c5c0048b1104ca2b4c93288f703f2087201dc035163e0024588803b006e2c240218663161a0694b0a8b14808700d458f800b001200ec58987bb0fd62c6c00a81d11aea00840ef8265001a183c290825b03a500ee58f803500162b743ba803b04122c3c01a8009162205bc0df81f315d22c545848327069100ee01a8b1f00122c44010803b03a2054c10e839d091a2c2cb808b0c807700d458f800b041100d6031806b03750096c24881a803f011417d801d2dae187c5a0801f006a010c0058025034617cc0c08127022e00ec0d9865f04fa2b6411182c6808b00d400e801f16820084b6b861f0c46010c0058025034606040958127022e448432f82a480870074035801e806b0074088800b03b1007e0248188803b5b5c30f8623000a00845a0800f003a4f141f585f1002e5df41a39685003e00d42c280430c32044406980bb1792120c84586051bda209425481b10b2241842b8805080872a1c8b34035803e003c00e83eb002e00d47c9836d278a17cc5a0811102c601d200fc00f00f2007630f801f0f46187c5a0801f0c46003c00e810507de00d401d84c30086001c0228061006214b44de40618be21f2a022c623001e007c030801c8087003c00f8b410c3e010c0c4403b846a068a01ac3f51471007e311801f24da00ec5e4401f82222d043b580212dae188c00580c90196019400f974701320684805807d038a0a9c006828a801f2d0401096d70c3e188c0228171001e13dc9368bc9011a1d2427d803501a501165a080212dae188c0b88b41000a187c022808d0e92056c4b68632808b003c5a08021000a5b5c30f862321160d843028f0302165204c66916707de01ec0a48fad06f21e6c041808700fe011452f8dbe810f0a0482282cb158d020e00296d70042188c1b098cd0c3e1e9c088407f803a008400296d70c3e0d84c6687a6806b047c2b898cb036a00d200ecb410c3e007403c926d0372064c171811480f32d0430f8078803b2d0430f801d00f34f141f580438bfa17c4066401d80425b5c30f926d1792034c00e92910f5a1cccbb59772803b49b4b9c8043179213d45a084fd0ca6001430f808d0e9225b4b33846108ce007431940659f26006cb534061802e0fd41f5943b018a452202dc0cb0061013e08680d900c204fa024c5f90375004607f826f0236036411c82e7002211440ff801a804f1554010817f002a10b41968aab1106236ca3c956b27c5002e3008009020e1eec005827f0c46009a01cc28b032d009e0dd81890192034c00981e302cd002e0108601001600e4032801b0092188c013804f2ee205140e9404f804e188c01c800b0092006c00780650c021eec0279403299a2234531824b0332016a027c0270c4600e40248118804f188c00580390092006c0108601001e00249e29167001a0a9c01340398c0200243dd86230ec206240dd8013808e0082005c0210c0200243dd8623001606240f481ba8017019430180830042180400487bb0072004c00587cb0ec21e94a42866d0266011c0eb40398c3e00e2024c60300ca032406b4013804244a40249027262e004c87e81ab2195012601081ad036243f48b390ca804f002c1e79124801317f40ef8049001217c4303804f004e1eec00b81bb00ae1e9c077976701bd012600485f30be2009c08387cb04ba584c0ef818d009249b40a5805f83225c62024c04f001217c43e581df020e17cc12e82a7031a24d4589400980420124044805f0c0e013c013816f2572021c50080092cb601e4a5785b300fd021e02f804f0f4d012602f804f0092181c0dd405f810e05bc027805f316601e2043c08f09a60a3407e8609020e1eec04e8087043e2b5204ed4d50521023e0108609011e0224071408f811e386c9048078811f013c30386090296113407187a301ba1eec01381bf23aa098c3ab80a104ee08d2043c02103a601e43dd804f180101fe8649025036e43ea027c027020e181c2ec807f23ca0274146804f03860c6c15d8016809f0274146814b0f76013c1f483f1026d013e01386070bb201fc8f287f1013a1eec3d4804f03aa05ac0438609037e052c30387bb089222fc11098af014a18cc1b985f1011d02960a588bf0892182407e86070eca0294047824b01cd029608389c6813b009c303860923ca2162047c02105b2062c11682dc810f0a1c00b407584ce096a013c14b0f76156c01381bf020e021c00b88d70e4e01d404789b308fa119c3038aae811f009c072855b0f76041c0df8087002e235c01987271595021e2ad863301ca1f2c00d814306820fc412484df0ca5009e0138017010e156c0a5828500cd021e01380170702052a03cc0570411009e2ad88d72cea009c2ad80870b12156c30380790b05) (ReplayFast.packedGroup 6 0x8e00380010046007c13481ed047a1efc5154023803e0094a0080130072007c003802d296203f4b3f80910066000401193c301160084012940105160ad406a90cc804b005c00f83fb004e0092016c0130331009e3df8007000207b4515402580260a9c0cb401f803e1b3436a8a2b1d42009200fcea10026007c151884e803f001c36b86cd04ba005c750801f0daa004c413829d054203ac1e58204803f010c311801f0d9a1b5451580258026213a00fc025003e1b5c36a80070002006c0bd88ed0016015a012c043000e00040058027275e001c00580250dae1b540098001089e00ec13d82ac804f1b5c36a80070002006c01b402580020fa4227826f0479007e00f800702963e2200fc0130c463ec200ac021103602fc30a806d0b51004e00a80012806004a00ac001280600843118046801f00940104007801e188c010800f0002007400f80170f7e001c00a80270d96145401885f7111a011a013c84f00b228aa00ac015003e04443d3800126be097c3d1401f801e000400a801d02221e9c18680f503360da442740158c3e003e0888257003e003c3dd8007175a005400b81df0fb21e9c11e836900b1007e12b8007003e181c0c4401f84ae007c1218021000e05cc00784010002083411981f1086220f49e4401f8fda095c5a0800f0002001c5d68189196e005c5cc8cf51afa13cc6b6855b01de0962007c04b001e007c0b4800103be005c1af802704ae1eec3198477005a03dc0818935173206240234027803e003c00b835f02d2000412b826b04e218cc206802d01ee08cc0e58027008100b63de86bf08f1007e12b800f0f761e9c0fb897c80330664010926d0eb62844ba3400f84ae001c3dd81df01bd000600f8019005a003c0ef800124a100b600c801f001e496200cc00f000208f401e823d0f7e063400c87bf005a008406086bf0ec60dac308401f8002007c0c6823d0f7e0124000801f031a0da411e836d01f2423c01f401f803e00ba01fc00f1f1100f60308f88805f003c021401f801e077c00f814f1682281200fc02d013e007a016c33b0666005a00fc01f001e004e0ef8012803f003c0ef80011682041400f86bf005e04b200fc10516820624b7694e72dd25ad400f812d08f2535caad97d9075219140fd401f92ae07ba00cc25b01e5003e00f800f0002008400286230c3e00b4a2a948f031a0a9cb2d8019033100b60008021047a0a2c0cd8199011600660a08254801f188c00e80010042003c4278199011608f400c827f291e025c016400f803a00840028141008d0006000801d001d000601f8017067600044ab86bf00a9000601f81df007a008400082ed055e07343f0817d04260482000c03f002e000400781df2dea10b40108045039a5f42022c03f002e09cc000943b18e635b408e907c807f003c5a08a19001e2d04000803f00360114087403f83be00f400780010312028c4c0855b00de53b201ec00f00025fcc0288016801f00040279493002e003c01e805b007e002a02dc04f0002524c00b800f007a010c02280a8809f003c000804f04e60c3a027c0170002003c01e845313be008402781750529013e0078453143a442201ec7bf0f761ef450e845303ca3a9a007c001291e005c007804f04d62814310803c809f0004a478017001e0444022d47b031e011201fc18f0221003ea4780170002003c164844b006203743de817a801f00fc0868001038a0364a47801706660d1c13782c5050600841bc8217001e086c9c5839728b6048c18c8fd9048e2d74183887125aa48cc0ae81c91d3211da01fc001038a523c01f800f29bd00fe06c89d3009d003e067968a80030004021801d000200fc311800f000200fc00580050036008402d8261008e000c04a82ab0546050404d8fb080b7002c3de805a801f0444000c001001e018c00b9455057e02f2031c00f00020154030861504ae05e2030c00702dd0156b3884470c21003e16b805506761064030800f035d018602a827f08321efc0008791050600841bc83eb088a018442782ab0eb65cf400c80e100c60194a66804680cb41dc49d830a80c7213c3ad8019004208ec06180590a2a0212030c7af13e205a43d34055802e187ca2a405196820624017c5f11431006602a80208003001410380170096081c00b827312ae04ec0b7805101fe158423f8071080200bc00c96130002060c0308bc90166045c0f581cf0f5901860ef80b1044d00be2b081df002e00841f585f709be1374023842d002e572c09e83a3044e00bc1588f9e80a3077c07f801704e60cec23f8401004200c4107850f00ba572c09e81bd016e49d415883a309ad012e0038256809327c4a2a4045a8aa09ac0a7404382220b0200cca190032005a01dc28b006f05ec2274025804a0ffa01ac219006e06a401a80cb006e011401d87d10c2d00ee02281bb0086100401d8b13003e019a021c0370352010c2fd8049006a034c02281bb0f7e014456c810d04f2018458b804b162a04d40a6816d080a068a025c045037609e401a810d16162c242648b0f0ee22aa4025894b085a3fd2030c035021a034c02281bb006e08ac13a81590402069c0254051806e2c2c58484c9008a2c3c3c387150dda00843d8844107a21d1c025404380862b4c2fd8045037600d4069801f2eca020456e842d0eea012e01b804516162c3c58487150dd6))) (q (ReplayFast.packedGroup 4 0xc003800d07d6052a002c0050006001c0048188800b00140ef80008017001402140018002002c228800b0006003c08295171f260004a018189002e2d0401085f101aa079c17b400f8016000c0c480010be2003c06a84f700523c0a007c00108a2002e0018b41000e0004007800b000a3e240038003001e0fac006801122a6014a008c0070006003c1f5800d054e00040f6800307d610b45a080070032017c113400f800a003c7c4800300020044009964326961e9a009c021000e004c200818d00e60172009c00316820084936875b06c10046002800f1f12000c00395a52c26454c79e86150c2207bc0bc818c801f000c003800d08020cd40108001001e24fc8b3804d00b9003e002800300421844b768ae51382024c1b0400b80221152002c01d0007008c003802b0026000c086851b00b1000e00180150046001c015976500160092001c007002a002c011801f0002005c00d8005000600b40138455001d00b601180172322006a015c623002b077c00a4025802600040154015800e015c01381470046004c0008025002a5d94015c8ed089e3ec200ac00700ae051c0128027004603fc00f8001002e0c3c118802b08aa01c42b08c010029009e00381470046004c0868058804b008c0098007020e0162011c02300263a8c0118013049d) (q (ReplayFast.packedGroup 1 0x2c0019613000a1efc0a5842d044e023416181868017002c0028ea1001a000400387bf0006052c21683a505864adc113933500a500367508001000a) (ReplayFast.packedGroup 0 0x35000e3a8400680010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39988 : (runProg 6 (evenMask 217) (s39988,get4 s39988 0) p39988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h96 h104 h110 h111 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39988 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3339,Z6936,(R u1 Z4 1)⟩,⟨Z887,Z4290,Z887,Z887⟩,⟨Z1500,Z5173,Z1500,Z1500⟩,⟨(R u111 Z2433 111),Z5838,(R u111 Z2433 111),(R u111 Z2433 111)⟩⟩,⟨⟨(R u68 Z174 68),Z3572,Z7137,(R u68 Z174 68)⟩,⟨Z1070,Z4490,Z1070,Z1070⟩,⟨Z1755,Z5352,Z1755,Z1755⟩,⟨Z2693,Z6184,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z398 1),Z3763,Z7355,(R u1 Z398 1)⟩,⟨Z1195,(R Z4822 u78 78),Z1195,Z1195⟩,⟨Z1977,(R (R Z5520 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2788 117),Z6454,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z644,(R Z4008 u78 78),(R (R Z7678 u46 46) u110 110),Z644⟩,⟨Z1349,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1349,Z1349⟩,⟨Z2177,(R (R Z5620 u32 32) u96 96),Z2177,Z2177⟩,⟨(R u57 Z3002 57),Z6770,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3388,Z6982,(R u65 Z27 65)⟩,⟨Z938,Z4416,Z938,Z938⟩,⟨(R (R Z1547 u78 78) u96 96),Z5233,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2487 111),Z5962,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨Z237,Z3602,Z7190,Z237⟩,⟨Z1108,Z4598,Z1108,Z1108⟩,⟨Z1816,Z5420,Z1816,Z1816⟩,⟨Z2718,Z6250,Z2718,Z2718⟩⟩,⟨⟨Z464,Z3805,(R (R Z7430 u46 46) u110 110),Z464⟩,⟨(R Z1233 u96 96),(R Z4840 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 Z2021 111),Z5559,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2836 117),Z6542,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z666,(R Z4056 u79 79),(R (R Z7772 u46 46) u110 110),Z666⟩,⟨Z1381,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1381,Z1381⟩,⟨(R u111 Z2226 111),(R (R Z5636 u32 32) u96 96),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3098,(R (R Z6814 u46 46) u110 110),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3467,(R (R Z7049 u46 46) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4438 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1573,Z5260,Z1573,Z1573⟩,⟨Z2585,Z6038,Z2585,Z2585⟩⟩,⟨⟨Z289,Z3679,(R (R Z7234 u46 46) u110 110),Z289⟩,⟨Z1127,Z4704,Z1127,Z1127⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z5441 u32 32) u96 96),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2739 117),Z6318,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3868,(R (R Z7479 u46 46) u110 110),(R Z541 u79 79)⟩,⟨(R u121 Z1279 121),(R Z4883 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u104 Z2078 104),(R (R Z5588 u32 32) u96 96),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u104 Z2904 104),Z6634,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R Z729 u47 47),(R Z4104 u79 79),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1423,(R Z5032 u79 79),Z1423,Z1423⟩,⟨Z2269,(R (R Z5652 u32 32) u96 96),Z2269,Z2269⟩,⟨Z3158,(R (R Z6874 u46 46) u110 110),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3533,(R (R Z7078 u46 46) u110 110),(R u4 Z158 4)⟩,⟨Z1023,(R (R Z4457 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u65 Z1698 65),Z5326,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6110,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z340 4),Z3722,Z7295,(R u4 Z340 4)⟩,⟨Z1163,(R Z4795 u78 78),Z1163,Z1163⟩,⟨Z1919,Z5492,Z1919,Z1919⟩,⟨(R u53 Z2756 53),(R (R Z6388 u46 46) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z3922 u32 32) u96 96),Z7570,(R u68 Z577 68)⟩,⟨Z1319,(R Z4923 u79 79),Z1319,Z1319⟩,⟨(R u121 Z2121 121),(R (R Z5604 u32 32) u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),Z6733,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4204 u32 32) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1471,(R (R Z5102 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2294,Z5784,Z2294,Z2294⟩,⟨(R u64 Z3267 64),Z6909,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3353,Z6941,(R u1 Z9 1)⟩,⟨Z897,(R (R Z4320 u32 32) u96 96),Z897,Z897⟩,⟨Z1508,Z5200,Z1508,Z1508⟩,⟨(R u111 Z2441 111),Z5852,(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3579,(R (R Z7154 u46 46) u110 110),(R u1 Z186 1)⟩,⟨Z1088,Z4510,Z1088,Z1088⟩,⟨Z1763,Z5365,Z1763,Z1763⟩,⟨Z2703,Z6194,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z422 65),Z3780,(R (R Z7366 u46 46) u110 110),(R u65 Z422 65)⟩,⟨(R Z1207 u32 32),(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2003 u47 47),Z5538,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2808 53),(R (R Z6480 u46 46) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4016 u78 78),Z7700,(R (R Z648 u78 78) u79 79)⟩,⟨Z1363,(R Z4976 u79 79),Z1363,Z1363⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5624 u32 32) u96 96),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3012 57),Z6780,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3422,Z6992,(R u65 Z31 65)⟩,⟨Z954,(R (R Z4423 u32 32) u96 96),Z954,Z954⟩,⟨(R Z1551 u78 78),(R (R Z5237 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5978,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z249,Z3620,Z7194,Z249⟩,⟨Z1115,Z4626,Z1115,Z1115⟩,⟨(R u4 Z1827 4),Z5429,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),Z6266,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3823,(R (R Z7440 u46 46) u110 110),(R Z487 u78 78)⟩,⟨(R u57 Z1242 57),(R Z4852 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2062 104),Z5565,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u117 Z2846 117),(R (R Z6556 u46 46) u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4068 u79 79),(R (R Z7799 u46 46) u110 110),(R Z677 u46 46)⟩,⟨(R Z1391 u123 123),(R Z4995 u79 79),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2239 u123 123),(R (R Z5640 u32 32) u96 96),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R Z3102 u122 122) u123 123),Z6830,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3473,Z7059,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4443 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1594,Z5277,Z1594,Z1594⟩,⟨(R Z2608 u122 122),Z6052,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z304,Z3686,Z7243,Z304⟩,⟨Z1135,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z1135,Z1135⟩,⟨(R u53 Z1874 53),Z5456,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2743 117),(R (R Z6334 u46 46) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z546,Z3876,Z7492,Z546⟩,⟨Z1293,(R Z4887 u78 78),Z1293,Z1293⟩,⟨(R u104 Z2082 104),(R (R Z5592 u32 32) u96 96),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u57 Z2917 57),(R (R Z6673 u46 46) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z759,Z4126,Z759,Z759⟩,⟨Z1435,(R Z5036 u79 79),Z1435,Z1435⟩,⟨Z2278,Z5688,Z2278,Z2278⟩,⟨(R (R (R Z3205 u110 110) u122 122) u128 128),Z6885,(R (R (R Z3205 u110 110) u122 122) u128 128),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3540,Z7086,(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),(R (R Z4462 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1712,(R (R Z5340 u32 32) u96 96),Z1712,Z1712⟩,⟨(R Z2663 u123 123),Z6130,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u68 Z361 68),Z3727,Z7299,(R u68 Z361 68)⟩,⟨Z1172,(R (R (R Z4800 u32 32) u78 78) u96 96),Z1172,Z1172⟩,⟨(R (R Z1946 u40 40) u46 46),Z5508,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u53 Z2760 53),Z6406,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z3978 u78 78),(R (R Z7584 u46 46) u110 110),(R u68 Z586 68)⟩,⟨Z1326,(R Z4931 u79 79),Z1326,Z1326⟩,⟨(R u121 Z2128 121),(R (R Z5608 u32 32) u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),Z6740,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4224,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1475,(R (R Z5117 u32 32) u96 96),Z1475,Z1475⟩,⟨(R (R Z2319 u46 46) u47 47),Z5790,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u64 Z3275 64),Z6920,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,Z6949,(R u1 Z16 1)⟩,⟨Z911,(R (R Z4369 u32 32) u96 96),Z911,Z911⟩,⟨Z1518,Z5215,Z1518,Z1518⟩,⟨(R u111 (R Z2450 u79 79) 111),Z5858,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3585,Z7176,(R u65 Z208 65)⟩,⟨Z1098,Z4564,Z1098,Z1098⟩,⟨Z1787,Z5382,Z1787,Z1787⟩,⟨Z2707,(R (R Z6218 u46 46) u110 110),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z430 65),Z3786,(R (R Z7393 u46 46) u110 110),(R u65 Z430 65)⟩,⟨Z1212,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1212,Z1212⟩,⟨(R u111 (R u104 Z2008 104) 111),Z5542,(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,⟨(R u53 Z2818 53),Z6513,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z653,(R Z4031 u78 78),(R (R Z7723 u46 46) u110 110),Z653⟩,⟨Z1367,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1367,Z1367⟩,⟨Z2198,(R (R Z5628 u32 32) u96 96),Z2198,Z2198⟩,⟨Z3052,Z6785,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z35,Z3430,Z7011,Z35⟩,⟨Z967,(R (R Z4428 u32 32) u96 96),Z967,Z967⟩,⟨Z1565,(R (R Z5241 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5994,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z264,Z3642,Z7200,Z264⟩,⟨Z1119,Z4656,Z1119,Z1119⟩,⟨(R u4 Z1838 4),(R (R Z5433 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),(R (R Z6280 u46 46) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z493,Z3837,(R (R Z7449 u46 46) u110 110),Z493⟩,⟨(R u57 Z1251 57),(R Z4863 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u104 Z2067 104),Z5574,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u64 Z2868 64),Z6582,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z710,(R (R (R Z4072 u32 32) u79 79) u96 96),Z710,Z710⟩,⟨Z1396,(R Z5008 u79 79),Z1396,Z1396⟩,⟨Z2245,(R (R Z5644 u32 32) u96 96),Z2245,Z2245⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6840,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3498,Z7066,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4448 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5297,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2613,Z6066,Z2613,Z2613⟩⟩,⟨⟨(R Z328 u79 79),Z3710,(R (R Z7261 u46 46) u110 110),(R Z328 u79 79)⟩,⟨Z1153,(R (R Z4750 u78 78) u79 79),Z1153,Z1153⟩,⟨(R u117 Z1903 117),Z5471,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),Z6354,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3880,(R (R Z7508 u46 46) u110 110),(R u4 Z555 4)⟩,⟨Z1305,(R Z4899 u78 78),Z1305,Z1305⟩,⟨(R u57 Z2091 57),(R (R Z5596 u32 32) u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2922 57),Z6715,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z773,Z4142,Z773,Z773⟩,⟨(R Z1443 u96 96),(R Z5052 u79 79),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2282,Z5728,Z2282,Z2282⟩,⟨Z3211,Z6892,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3547,Z7108,(R u68 Z166 68)⟩,⟨(R u117 Z1056 117),(R (R Z4467 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1726,(R (R Z5344 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2668,Z6150,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z371 68),Z3733,(R (R Z7316 u46 46) u110 110),(R u68 Z371 68)⟩,⟨Z1177,(R Z4811 u78 78),Z1177,Z1177⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5512 u32 32) u96 96),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u117 Z2780 117),Z6416,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z3994 u78 78),Z7597,(R u68 Z592 68)⟩,⟨(R Z1337 u122 122),(R (R (R Z4939 u32 32) u79 79) u96 96),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2156,(R (R Z5612 u32 32) u96 96),Z2156,Z2156⟩,⟨(R u57 Z2951 57),Z6748,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4252,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1484,(R (R Z5121 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u111 Z2334 111),Z5812,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u64 (R Z3289 u32 32) 64),Z6924,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,Z6972,(R u65 Z22 65)⟩,⟨Z916,Z4382,Z916,Z916⟩,⟨Z1531,Z5227,Z1531,Z1531⟩,⟨Z2454,Z5866,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z218 65),Z3593,Z7180,(R u65 Z218 65)⟩,⟨Z1103,Z4586,Z1103,Z1103⟩,⟨Z1808,Z5407,Z1808,Z1808⟩,⟨Z2714,Z6236,Z2714,Z2714⟩⟩,⟨⟨Z446,Z3792,(R (R Z7407 u46 46) u110 110),Z446⟩,⟨Z1224,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1224,Z1224⟩,⟨(R u104 Z2013 104),Z5555,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2822 53),(R (R Z6518 u46 46) u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z658,(R Z4039 u78 78),(R (R Z7750 u46 46) u110 110),Z658⟩,⟨Z1373,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1373,Z1373⟩,⟨(R u111 Z2216 111),(R (R Z5632 u32 32) u96 96),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u64 Z3070 64),Z6796,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3458,Z7037,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4433 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1569,(R (R Z5245 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2576,(R (R Z6014 u46 46) u110 110),Z2576,Z2576⟩⟩,⟨⟨Z277,Z3672,(R (R Z7223 u46 46) u110 110),Z277⟩,⟨Z1123,Z4682,Z1123,Z1123⟩,⟨(R u68 Z1854 68),(R (R Z5437 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),Z6302,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z517,Z3854,Z7459,Z517⟩,⟨(R u121 Z1271 121),(R Z4872 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2072 104),Z5584,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u104 Z2895 104),Z6602,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z717,(R Z4088 u79 79),Z717,Z717⟩,⟨Z1418,(R Z5020 u79 79),Z1418,Z1418⟩,⟨Z2264,(R (R Z5648 u32 32) u96 96),Z2264,Z2264⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6852 u46 46) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3524,Z7072,(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R (R Z4453 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u1 Z1663 1),Z5312,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,(R (R Z6086 u46 46) u110 110),Z2639,Z2639⟩⟩,⟨⟨(R Z333 u79 79),Z3716,Z7276,(R Z333 u79 79)⟩,⟨Z1158,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1158,Z1158⟩,⟨(R u117 Z1911 117),Z5480,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2752 117),Z6372,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3884,(R (R Z7527 u46 46) u110 110),(R u4 Z563 4)⟩,⟨Z1314,(R Z4903 u78 78),Z1314,Z1314⟩,⟨(R u121 Z2112 121),(R (R Z5600 u32 32) u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2929 57),Z6719,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z784 u32 32),Z4178,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1450,(R (R Z5060 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2289,Z5760,Z2289,Z2289⟩,⟨(R u111 Z3257 111),Z6905,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3564,Z7126,(R u68 Z170 68)⟩,⟨(R u117 Z1064 117),Z4482,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1738,(R (R Z5348 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2677,Z6170,Z2677,Z2677⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3739,Z7344,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1181,(R Z4817 u78 78),Z1181,Z1181⟩,⟨(R u104 Z1962 104),(R (R Z5516 u32 32) u96 96),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2784 117),(R (R Z6434 u46 46) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z606,(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R Z7639 u46 46) u110 110),Z606⟩,⟨Z1341,(R (R (R Z4953 u32 32) u79 79) u96 96),Z1341,Z1341⟩,⟨(R Z2161 u46 46),(R (R Z5616 u32 32) u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2955 57),(R (R Z6760 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z864,Z4266,Z864,Z864⟩,⟨Z1496,(R (R Z5125 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u111 Z2428 111),Z5822,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3327,Z6932,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,Z6937,(R u1 Z5 1)⟩,⟨Z888,Z4302,Z888,Z888⟩,⟨Z1505,Z5177,Z1505,Z1505⟩,⟨(R u111 Z2435 111),Z5839,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨Z175,Z3574,(R (R Z7141 u46 46) u110 110),Z175⟩,⟨Z1076,Z4494,Z1076,Z1076⟩,⟨Z1760,Z5357,Z1760,Z1760⟩,⟨Z2694,Z6185,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z415 65),Z3775,Z7357,(R u65 Z415 65)⟩,⟨Z1198,(R Z4823 u78 78),Z1198,Z1198⟩,⟨(R (R Z1998 u40 40) u47 47),Z5524,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u117 Z2789 117),Z6464,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z645,(R Z4010 u78 78),Z7692,Z645⟩,⟨Z1352,(R Z4971 u79 79),Z1352,Z1352⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5621 u32 32) u96 96),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z3003 57),Z6774,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,Z6983,(R u65 Z28 65)⟩,⟨Z940,Z4420,Z940,Z940⟩,⟨(R Z1548 u96 96),Z5234,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 (R u104 Z2489 104) 111),Z5966,(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩⟩,⟨⟨Z242,Z3603,Z7191,Z242⟩,⟨Z1110,Z4604,Z1110,Z1110⟩,⟨Z1817,Z5422,Z1817,Z1817⟩,⟨(R u53 Z2721 53),Z6254,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z469,Z3806,Z7432,Z469⟩,⟨(R Z1234 u96 96),(R Z4845 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u104 Z2058 104),Z5560,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u117 Z2843 117),Z6544,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z669,(R Z4060 u79 79),(R (R Z7787 u46 46) u110 110),Z669⟩,⟨Z1384,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1384,Z1384⟩,⟨(R u111 Z2228 111),(R (R Z5637 u32 32) u96 96),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z6819,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3470,Z7053,Z88⟩,⟨(R u4 Z984 4),(R (R Z4440 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1578 u32 32),Z5261,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2598,Z6042,Z2598,Z2598⟩⟩,⟨⟨Z301,Z3682,Z7236,Z301⟩,⟨Z1128,Z4708,Z1128,Z1128⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R Z5442 u32 32) u96 96),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2740 117),Z6322,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z543,Z3873,(R (R Z7484 u46 46) u110 110),Z543⟩,⟨(R u121 Z1280 121),(R Z4884 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2079 104),(R (R Z5589 u32 32) u96 96),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R Z2907 u128 128),(R (R Z6638 u46 46) u110 110),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z730 u47 47),(R Z4112 u79 79),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1424,(R Z5033 u79 79),Z1424,Z1424⟩,⟨Z2271,Z5671,Z2271,Z2271⟩,⟨(R u64 Z3171 64),Z6876,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3534,Z7080,(R u68 Z159 68)⟩,⟨(R u53 Z1027 53),(R (R Z4458 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u65 Z1700 65),(R (R Z5327 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u123 123),Z6114,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z345 4),Z3724,Z7296,(R u4 Z345 4)⟩,⟨Z1164,(R Z4796 u78 78),Z1164,Z1164⟩,⟨Z1924,Z5493,Z1924,Z1924⟩,⟨(R u53 Z2757 53),Z6394,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z3923 u32 32) u96 96),(R (R Z7574 u46 46) u110 110),(R u68 Z580 68)⟩,⟨Z1320,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1320,Z1320⟩,⟨(R u121 Z2123 121),(R (R Z5605 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),Z6736,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4214,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1472,Z5105,Z1472,Z1472⟩,⟨Z2295,Z5786,Z2295,Z2295⟩,⟨(R u64 Z3269 64),Z6910,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3355,(R (R Z6942 u46 46) u110 110),(R u1 Z12 1)⟩,⟨Z901,Z4344,Z901,Z901⟩,⟨Z1509,Z5202,Z1509,Z1509⟩,⟨(R u111 Z2444 111),Z5853,(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3581,(R (R Z7163 u46 46) u110 110),(R u65 Z202 65)⟩,⟨Z1090,Z4528,Z1090,Z1090⟩,⟨Z1764,Z5376,Z1764,Z1764⟩,⟨Z2704,Z6206,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z424 65),Z3782,(R (R Z7373 u46 46) u110 110),(R u65 Z424 65)⟩,⟨(R Z1208 u32 32),(R (R (R Z4827 u32 32) u78 78) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u104 Z2004 104),Z5539,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2809 53),Z6486,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4026 u78 78),(R (R Z7701 u46 46) u110 110),(R (R Z649 u78 78) u79 79)⟩,⟨Z1364,(R Z4977 u79 79),Z1364,Z1364⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5625 u32 32) u96 96),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3013 57),Z6781,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3425,(R (R Z6997 u46 46) u110 110),(R u65 Z32 65)⟩,⟨Z961,(R (R Z4424 u32 32) u96 96),Z961,Z961⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5238 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5982,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z250,Z3637,Z7195,Z250⟩,⟨Z1116,Z4628,Z1116,Z1116⟩,⟨(R u4 Z1828 4),Z5430,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),Z6273,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z488 u78 78),Z3830,Z7444,(R Z488 u78 78)⟩,⟨(R u57 Z1245 57),(R Z4855 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u104 Z2064 104),Z5568,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u117 Z2847 117),Z6562,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z706,(R (R (R Z4069 u32 32) u79 79) u96 96),(R (R Z7813 u46 46) u110 110),Z706⟩,⟨(R Z1392 u123 123),(R Z4996 u79 79),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2242,(R (R Z5641 u32 32) u96 96),Z2242,Z2242⟩,⟨(R (R Z3103 u123 123) u128 128),Z6834,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3489,Z7060,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4444 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1597,Z5282,Z1597,Z1597⟩,⟨Z2609,Z6054,Z2609,Z2609⟩⟩,⟨⟨Z307,Z3688,(R (R Z7244 u46 46) u110 110),Z307⟩,⟨Z1137,(R (R Z4744 u78 78) u79 79),Z1137,Z1137⟩,⟨(R u53 Z1879 53),Z5461,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),(R (R Z6336 u46 46) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3877,Z7493,(R u4 Z548 4)⟩,⟨Z1299,(R Z4890 u78 78),Z1299,Z1299⟩,⟨Z2083,(R (R Z5593 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u57 Z2918 57),(R (R Z6674 u46 46) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z760,(R (R Z4137 u32 32) u96 96),Z760,Z760⟩,⟨Z1436,(R Z5038 u79 79),Z1436,Z1436⟩,⟨Z2279,Z5692,Z2279,Z2279⟩,⟨(R (R Z3206 u122 122) u128 128),Z6886,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3542,(R (R Z7091 u46 46) u110 110),(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),(R (R Z4464 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1717,(R (R Z5341 u32 32) u96 96),Z1717,Z1717⟩,⟨(R Z2665 u123 123),Z6134,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u68 Z365 68),Z3729,Z7300,(R u68 Z365 68)⟩,⟨Z1174,(R Z4806 u78 78),Z1174,Z1174⟩,⟨(R Z1947 u40 40),(R (R Z5509 u32 32) u96 96),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u53 Z2761 53),Z6408,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z3986 u78 78),Z7586,(R u68 Z587 68)⟩,⟨Z1328,(R Z4933 u79 79),Z1328,Z1328⟩,⟨Z2131,(R (R Z5609 u32 32) u96 96),Z2131,Z2131⟩,⟨(R u57 Z2948 57),Z6743,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4228,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1476,(R (R Z5118 u32 32) u96 96),Z1476,Z1476⟩,⟨(R Z2320 u46 46),Z5804,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u64 Z3276 64),Z6921,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z6952,(R u1 Z18 1)⟩,⟨Z913,(R (R Z4370 u32 32) u96 96),Z913,Z913⟩,⟨Z1519,Z5220,Z1519,Z1519⟩,⟨(R u111 (R Z2451 u79 79) 111),Z5860,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩⟩,⟨⟨(R u65 Z212 65),Z3586,Z7177,(R u65 Z212 65)⟩,⟨Z1100,Z4566,Z1100,Z1100⟩,⟨Z1789,Z5389,Z1789,Z1789⟩,⟨Z2709,(R (R Z6220 u46 46) u110 110),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z431 65),Z3787,Z7401,(R u65 Z431 65)⟩,⟨Z1215,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1215,Z1215⟩,⟨(R u104 Z2010 104),Z5548,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2819 53),Z6514,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z654,(R Z4032 u78 78),(R (R Z7728 u46 46) u110 110),Z654⟩,⟨Z1368,(R (R (R Z4981 u32 32) u79 79) u96 96),Z1368,Z1368⟩,⟨(R Z2210 u47 47),(R (R Z5629 u32 32) u96 96),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3062,Z6788,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3451,(R (R Z7018 u46 46) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z968,(R (R Z4429 u32 32) u96 96),Z968,Z968⟩,⟨Z1566,(R (R Z5242 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6000,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z270,Z3647,Z7205,Z270⟩,⟨Z1120,Z4672,Z1120,Z1120⟩,⟨(R u68 Z1848 68),(R (R Z5434 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),Z6286,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z512,Z3839,Z7453,Z512⟩,⟨(R u121 Z1265 121),(R Z4864 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2068 104),Z5576,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u64 Z2877 64),(R (R Z6585 u46 46) u110 110),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z711,(R Z4076 u79 79),Z711,Z711⟩,⟨Z1397,(R Z5014 u79 79),Z1397,Z1397⟩,⟨Z2248,(R (R Z5645 u32 32) u96 96),Z2248,Z2248⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6843,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3501,Z7069,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4449 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5308,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2623,Z6074,Z2623,Z2623⟩⟩,⟨⟨(R Z329 u79 79),Z3712,Z7263,(R Z329 u79 79)⟩,⟨Z1155,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1155,Z1155⟩,⟨(R u117 Z1905 117),Z5472,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2749 117),Z6358,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3881,Z7512,(R u4 Z557 4)⟩,⟨Z1310,(R Z4900 u78 78),Z1310,Z1310⟩,⟨(R u57 Z2093 57),(R (R Z5597 u32 32) u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2926 57),Z6716,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z779 u32 32),Z4150,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1445 u96 96),(R Z5053 u79 79),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2284,Z5737,Z2284,Z2284⟩,⟨(R u64 Z3216 64),(R (R Z6897 u46 46) u110 110),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3548,(R (R Z7114 u46 46) u110 110),(R u68 Z167 68)⟩,⟨(R u117 Z1058 117),(R (R Z4468 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1729,(R (R Z5345 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2669,(R (R Z6154 u46 46) u110 110),Z2669,Z2669⟩⟩,⟨⟨(R u68 Z372 68),Z3735,(R (R Z7328 u46 46) u110 110),(R u68 Z372 68)⟩,⟨Z1178,(R Z4812 u78 78),Z1178,Z1178⟩,⟨(R u104 Z1951 104),(R (R Z5513 u32 32) u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2781 117),Z6418,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z599,(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R Z7601 u46 46) u110 110),Z599⟩,⟨(R Z1338 u122 122),(R Z4944 u79 79),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2157 u46 46),(R (R Z5613 u32 32) u96 96),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2952 57),Z6749,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4261 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1485,(R (R Z5122 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u111 Z2336 111),Z5813,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3317,Z6925,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,Z6973,(R u65 Z23 65)⟩,⟨Z917,Z4392,Z917,Z917⟩,⟨Z1533,Z5228,Z1533,Z1533⟩,⟨(R u64 Z2473 64),Z5869,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3594,Z7181,(R u65 Z219 65)⟩,⟨Z1104,Z4587,Z1104,Z1104⟩,⟨Z1813,Z5413,Z1813,Z1813⟩,⟨Z2715,Z6238,Z2715,Z2715⟩⟩,⟨⟨Z452,Z3799,(R (R Z7419 u46 46) u110 110),Z452⟩,⟨(R Z1229 u96 96),(R (R (R Z4835 u32 32) u78 78) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2014 111),Z5556,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2833 117),(R (R Z6519 u46 46) u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z660,(R Z4046 u78 78),(R (R Z7759 u46 46) u110 110),Z660⟩,⟨Z1375,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1375,Z1375⟩,⟨Z2219,(R (R Z5633 u32 32) u96 96),Z2219,Z2219⟩,⟨(R u64 Z3071 64),Z6797,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3460,Z7038,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4434 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1570,(R (R Z5246 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2581,(R (R Z6016 u46 46) u110 110),Z2581,Z2581⟩⟩,⟨⟨(R Z279 u78 78),Z3674,Z7228,(R Z279 u78 78)⟩,⟨Z1124,Z4690,Z1124,Z1124⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z5438 u32 32) u96 96),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2736 53),Z6306,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z529,Z3860,Z7463,Z529⟩,⟨(R u121 Z1274 121),(R Z4876 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2073 104),Z5585,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2897 104),(R (R Z6614 u46 46) u110 110),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z719,(R Z4092 u79 79),Z719,Z719⟩,⟨(R Z1419 u32 32),(R Z5023 u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2266,(R (R Z5649 u32 32) u96 96),Z2266,Z2266⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6854,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3527,Z7073,(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R (R Z4454 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1689 65),(R (R Z5314 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z6094,Z2645,Z2645⟩⟩,⟨⟨Z334,Z3718,(R (R Z7283 u46 46) u110 110),Z334⟩,⟨Z1160,(R Z4780 u78 78),Z1160,Z1160⟩,⟨(R u117 Z1913 117),Z5483,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,Z6374,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z564 4),Z3885,(R (R Z7542 u46 46) u110 110),(R u4 Z564 4)⟩,⟨Z1315,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1315,Z1315⟩,⟨(R u121 Z2115 121),(R (R Z5601 u32 32) u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2939 121),Z6722,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4182,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1464,(R (R Z5075 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2290,Z5768,Z2290,Z2290⟩,⟨(R (R Z3259 u123 123) u128 128),Z6906,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3566,Z7129,(R u68 Z171 68)⟩,⟨(R u117 Z1065 117),Z4484,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1743,(R (R Z5349 u32 32) u96 96),Z1743,Z1743⟩,⟨Z2678,Z6174,Z2678,Z2678⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3741,Z7348,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1182,(R Z4818 u78 78),Z1182,Z1182⟩,⟨(R u104 Z1963 104),(R (R Z5517 u32 32) u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2785 117),(R (R Z6436 u46 46) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z608,(R Z4002 u78 78),(R (R Z7648 u46 46) u110 110),Z608⟩,⟨Z1344,(R Z4963 u79 79),Z1344,Z1344⟩,⟨(R Z2162 u46 46),(R (R Z5617 u32 32) u96 96),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2956 57),Z6764,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z873,Z4274,Z873,Z873⟩,⟨Z1497,(R (R Z5126 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u111 Z2429 111),Z5833,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3331,Z6933,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,Z6938,(R u1 Z6 1)⟩,⟨Z890,Z4310,Z890,Z890⟩,⟨Z1506,(R (R Z5195 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u111 Z2438 111),Z5842,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨(R u1 Z176 1),Z3575,Z7143,(R u1 Z176 1)⟩,⟨Z1081,Z4502,Z1081,Z1081⟩,⟨Z1761,Z5361,Z1761,Z1761⟩,⟨Z2697,Z6187,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z418 65),Z3776,(R (R Z7358 u46 46) u110 110),(R u65 Z418 65)⟩,⟨(R Z1203 u32 32),(R Z4824 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5526,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2805,Z6474,Z2805,Z2805⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4012 u78 78),(R (R Z7693 u46 46) u110 110),(R (R Z646 u78 78) u79 79)⟩,⟨Z1355,(R Z4972 u79 79),Z1355,Z1355⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5622 u32 32) u96 96),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z3010 57),(R (R Z6775 u46 46) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3415,Z6987,(R u65 Z29 65)⟩,⟨Z941,(R (R Z4421 u32 32) u96 96),Z941,Z941⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5235 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u104 Z2498 104),Z5970,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z243,Z3606,Z7192,Z243⟩,⟨Z1113,Z4620,Z1113,Z1113⟩,⟨Z1818,Z5424,Z1818,Z1818⟩,⟨(R u53 Z2722 53),Z6258,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z476,Z3808,Z7434,Z476⟩,⟨Z1235,(R Z4848 u78 78),Z1235,Z1235⟩,⟨(R u104 Z2059 104),Z5562,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u117 Z2844 117),Z6550,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4064 u79 79),Z7789,(R Z675 u46 46)⟩,⟨(R Z1389 u123 123),(R (R (R Z4990 u32 32) u79 79) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2230,(R (R Z5638 u32 32) u96 96),Z2230,Z2230⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z6821,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3471,Z7056,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4441 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1590,Z5266,Z1590,Z1590⟩,⟨Z2599,Z6046,Z2599,Z2599⟩⟩,⟨⟨Z302,Z3683,Z7238,Z302⟩,⟨Z1129,Z4730,Z1129,Z1129⟩,⟨(R u68 Z1864 68),Z5447,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),Z6329,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3874,Z7490,(R Z544 u79 79)⟩,⟨Z1282,(R Z4885 u78 78),Z1282,Z1282⟩,⟨(R u104 Z2080 104),(R (R Z5590 u32 32) u96 96),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z2914 57),(R (R Z6640 u46 46) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z731 u47 47),(R Z4114 u79 79),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1429,(R Z5034 u79 79),Z1429,Z1429⟩,⟨Z2274,Z5681,Z2274,Z2274⟩,⟨(R u64 Z3173 64),(R (R Z6879 u46 46) u110 110),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3538,Z7083,(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R (R Z4460 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u65 Z1703 65),Z5336,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u123 123),Z6118,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u4 Z346 4),Z3725,Z7297,(R u4 Z346 4)⟩,⟨Z1166,(R Z4798 u78 78),Z1166,Z1166⟩,⟨Z1931,Z5494,Z1931,Z1931⟩,⟨(R u53 Z2758 53),Z6402,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z3974 u78 78) u79 79),Z7579,(R u68 Z581 68)⟩,⟨Z1322,(R Z4927 u79 79),Z1322,Z1322⟩,⟨(R u121 Z2125 121),(R (R Z5606 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),Z6738,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4218,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1473,(R (R Z5115 u32 32) u96 96),Z1473,Z1473⟩,⟨(R (R Z2316 u46 46) u47 47),Z5787,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u64 Z3270 64),(R (R Z6913 u46 46) u110 110),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3357,Z6944,(R u1 Z13 1)⟩,⟨Z903,Z4364,Z903,Z903⟩,⟨Z1510,Z5208,Z1510,Z1510⟩,⟨(R u111 Z2448 111),Z5854,(R u111 Z2448 111),(R u111 Z2448 111)⟩⟩,⟨⟨(R u65 Z206 65),Z3582,(R (R Z7168 u46 46) u110 110),(R u65 Z206 65)⟩,⟨Z1093,Z4552,Z1093,Z1093⟩,⟨Z1765,Z5380,Z1765,Z1765⟩,⟨Z2705,Z6213,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z427 65),Z3783,(R (R Z7379 u46 46) u110 110),(R u65 Z427 65)⟩,⟨Z1209,(R (R (R Z4828 u32 32) u78 78) u96 96),Z1209,Z1209⟩,⟨(R u111 (R u104 Z2005 104) 111),Z5540,(R u111 (R u104 Z2005 104) 111),(R u111 (R u104 Z2005 104) 111)⟩,⟨(R u53 Z2810 53),Z6494,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4027 u78 78),Z7703,(R Z650 u78 78)⟩,⟨Z1365,(R Z4978 u79 79),Z1365,Z1365⟩,⟨Z2189,(R (R Z5626 u32 32) u96 96),Z2189,Z2189⟩,⟨(R u57 Z3014 57),Z6783,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3427,Z7004,(R u65 Z33 65)⟩,⟨Z964,(R (R Z4425 u32 32) u96 96),Z964,Z964⟩,⟨Z1553,(R (R Z5239 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5986,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z251,Z3639,Z7197,Z251⟩,⟨Z1117,Z4642,Z1117,Z1117⟩,⟨(R u4 Z1833 4),(R (R Z5431 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),Z6274,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z491 u78 78),Z3833,Z7445,(R Z491 u78 78)⟩,⟨(R u57 Z1248 57),(R Z4859 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2065 104),Z5570,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 Z2848 117),Z6564,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z707,(R (R (R Z4070 u32 32) u79 79) u96 96),(R (R Z7823 u46 46) u110 110),Z707⟩,⟨(R Z1393 u123 123),(R Z4998 u79 79),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2243,(R (R Z5642 u32 32) u96 96),Z2243,Z2243⟩,⟨(R (R Z3104 u122 122) u128 128),(R (R Z6835 u46 46) u110 110),(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3491,Z7063,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4445 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5286,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2610 u122 122),Z6057,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z310,Z3707,Z7248,Z310⟩,⟨Z1146,(R (R Z4746 u78 78) u79 79),Z1146,Z1146⟩,⟨(R u53 Z1885 53),Z5462,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),Z6342,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3878,Z7502,(R u4 Z551 4)⟩,⟨Z1300,(R Z4893 u78 78),Z1300,Z1300⟩,⟨(R u57 Z2086 57),(R (R Z5594 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2920 57),Z6682,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z762,(R (R Z4138 u32 32) u96 96),Z762,Z762⟩,⟨(R Z1441 u96 96),(R Z5044 u79 79),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2280,Z5697,Z2280,Z2280⟩,⟨(R (R (R Z3207 u110 110) u122 122) u128 128),Z6889,(R (R (R Z3207 u110 110) u122 122) u128 128),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3543,Z7098,(R u68 Z164 68)⟩,⟨Z1044,(R (R Z4465 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1718,(R (R Z5342 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2666,Z6140,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z366 68),Z3730,Z7302,(R u68 Z366 68)⟩,⟨Z1175,(R Z4809 u78 78),Z1175,Z1175⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5510 u32 32) u96 96),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u53 Z2762 53),Z6412,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z3988 u78 78),Z7588,(R u68 Z589 68)⟩,⟨Z1331,(R Z4934 u79 79),Z1331,Z1331⟩,⟨Z2136,(R (R Z5610 u32 32) u96 96),Z2136,Z2136⟩,⟨(R u57 Z2949 57),(R (R Z6744 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4242,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1479,(R (R Z5119 u32 32) u96 96),Z1479,Z1479⟩,⟨(R Z2321 u47 47),Z5808,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u64 Z3278 64),Z6922,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z6957,(R u65 Z20 65)⟩,⟨Z914,(R (R Z4372 u32 32) u96 96),Z914,Z914⟩,⟨Z1520,(R (R Z5222 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5861,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩⟩,⟨⟨(R u65 Z213 65),Z3589,Z7178,(R u65 Z213 65)⟩,⟨Z1101,Z4570,Z1101,Z1101⟩,⟨Z1802,Z5392,Z1802,Z1802⟩,⟨Z2710,Z6226,Z2710,Z2710⟩⟩,⟨⟨Z436,Z3789,Z7402,Z436⟩,⟨Z1218,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1218,Z1218⟩,⟨(R u111 (R u104 Z2011 104) 111),Z5550,(R u111 (R u104 Z2011 104) 111),(R u111 (R u104 Z2011 104) 111)⟩,⟨(R u53 Z2820 53),Z6515,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z655,(R Z4035 u78 78),(R (R Z7737 u46 46) u110 110),Z655⟩,⟨Z1370,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1370,Z1370⟩,⟨(R Z2212 u47 47),(R (R Z5630 u32 32) u96 96),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u64 Z3064 64),(R (R Z6789 u46 46) u110 110),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3455,(R (R Z7027 u46 46) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨Z969,(R (R Z4430 u32 32) u96 96),Z969,Z969⟩,⟨Z1567,(R (R Z5243 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2560,Z6002,Z2560,Z2560⟩⟩,⟨⟨(R Z275 u78 78),Z3651,(R (R Z7211 u46 46) u110 110),(R Z275 u78 78)⟩,⟨Z1121,Z4674,Z1121,Z1121⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5435 u32 32) u96 96),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2731 53),Z6294,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z514,Z3840,Z7456,Z514⟩,⟨(R u121 Z1268 121),(R Z4867 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2070 104),Z5582,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2891 104),(R (R Z6588 u46 46) u110 110),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z713,(R Z4080 u79 79),Z713,Z713⟩,⟨Z1398,(R Z5018 u79 79),Z1398,Z1398⟩,⟨Z2254,(R (R Z5646 u32 32) u96 96),Z2254,Z2254⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6844 u46 46) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3503,Z7070,(R u4 Z149 4)⟩,⟨(R u68 Z1008 68),(R (R Z4450 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5309,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2634,Z6082,Z2634,Z2634⟩⟩,⟨⟨Z330,Z3713,Z7267,Z330⟩,⟨Z1156,(R Z4758 u78 78),Z1156,Z1156⟩,⟨(R u117 Z1907 117),Z5478,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),Z6362,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3882,(R (R Z7518 u46 46) u110 110),(R u4 Z560 4)⟩,⟨Z1311,(R Z4901 u78 78),Z1311,Z1311⟩,⟨(R u57 Z2095 57),(R (R Z5598 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),Z6717,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z780,Z4162,Z780,Z780⟩,⟨(R Z1446 u96 96),(R Z5054 u79 79),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2285,Z5748,Z2285,Z2285⟩,⟨(R u64 Z3218 64),Z6901,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3550,Z7119,(R u68 Z168 68)⟩,⟨(R u117 Z1059 117),Z4470,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1734,(R (R Z5346 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2670,(R (R Z6156 u46 46) u110 110),Z2670,Z2670⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3737,Z7333,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1179,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1179,Z1179⟩,⟨(R u104 Z1954 104),(R (R Z5514 u32 32) u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2782 117),Z6422,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z602,(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z7628 u46 46) u110 110),Z602⟩,⟨(R Z1339 u122 122),(R Z4948 u79 79),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2158 u46 46),(R (R Z5614 u32 32) u96 96),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2953 57),Z6751,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4262 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1487,(R (R Z5123 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2339,Z5814,Z2339,Z2339⟩,⟨Z3319,Z6927,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,(R (R Z6978 u46 46) u110 110),(R u65 Z24 65)⟩,⟨Z926,Z4396,Z926,Z926⟩,⟨Z1535,Z5229,Z1535,Z1535⟩,⟨(R (R (R Z2476 u40 40) u46 46) u47 47),Z5872,(R (R (R Z2476 u40 40) u46 46) u47 47),(R (R (R Z2476 u40 40) u46 46) u47 47)⟩⟩,⟨⟨Z225,Z3595,(R (R Z7184 u46 46) u110 110),Z225⟩,⟨Z1105,Z4592,Z1105,Z1105⟩,⟨Z1814,Z5417,Z1814,Z1814⟩,⟨Z2716,Z6242,Z2716,Z2716⟩⟩,⟨⟨Z459,Z3801,Z7424,Z459⟩,⟨(R Z1230 u96 96),(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2018 111),Z5557,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2834 117),(R (R Z6520 u46 46) u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z663,(R Z4048 u78 78),Z7761,Z663⟩,⟨Z1378,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1378,Z1378⟩,⟨(R u111 Z2220 111),(R (R Z5634 u32 32) u96 96),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3072,(R (R Z6802 u46 46) u110 110),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3462,Z7042,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4436 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1571,Z5250,Z1571,Z1571⟩,⟨Z2582,Z6022,Z2582,Z2582⟩⟩,⟨⟨(R Z280 u78 78),Z3675,Z7229,(R Z280 u78 78)⟩,⟨Z1125,Z4692,Z1125,Z1125⟩,⟨(R u68 Z1859 68),(R (R Z5439 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),Z6310,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z535,Z3861,(R (R Z7464 u46 46) u110 110),Z535⟩,⟨(R u121 Z1276 121),(R Z4879 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2076 104),Z5586,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2898,(R (R Z6616 u46 46) u110 110),Z2898,Z2898⟩⟩,⟨⟨Z722,(R Z4096 u79 79),Z722,Z722⟩,⟨(R Z1420 u32 32),(R Z5025 u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2267,(R (R Z5650 u32 32) u96 96),Z2267,Z2267⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6859 u46 46) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3530,Z7074,(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),(R (R Z4455 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u65 Z1692 65),Z5319,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z6102,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z335 4),Z3719,(R (R Z7288 u46 46) u110 110),(R u4 Z335 4)⟩,⟨Z1161,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1161,Z1161⟩,⟨(R u117 Z1914 117),Z5485,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2754 53),Z6382,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3886,(R (R Z7548 u46 46) u110 110),(R u4 Z566 4)⟩,⟨Z1316,(R Z4917 u79 79),Z1316,Z1316⟩,⟨(R u121 Z2117 121),(R (R Z5602 u32 32) u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2940 121),(R (R Z6727 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4190,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1469,(R (R Z5089 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2291,Z5769,Z2291,Z2291⟩,⟨(R u64 Z3265 64),Z6907,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3568,(R (R Z7133 u46 46) u110 110),(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),Z4486,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1746,(R (R Z5350 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2679,Z6178,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z389 1),Z3756,(R (R Z7349 u46 46) u110 110),(R u1 Z389 1)⟩,⟨Z1186,(R Z4819 u78 78),Z1186,Z1186⟩,⟨(R u104 Z1966 104),(R (R Z5518 u32 32) u96 96),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2786 117),Z6442,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z609,(R Z4004 u78 78),(R (R Z7656 u46 46) u110 110),Z609⟩,⟨Z1346,(R Z4964 u79 79),Z1346,Z1346⟩,⟨Z2164,(R (R Z5618 u32 32) u96 96),Z2164,Z2164⟩,⟨(R u57 Z3000 57),Z6767,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z882,Z4278,Z882,Z882⟩,⟨Z1498,Z5131,Z1498,Z1498⟩,⟨(R u111 Z2430 111),Z5834,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3333,Z6934,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3352,Z6939,(R u1 Z7 1)⟩,⟨Z895,(R (R Z4318 u32 32) u96 96),Z895,Z895⟩,⟨Z1507,Z5196,Z1507,Z1507⟩,⟨(R u111 Z2439 111),Z5843,(R u111 Z2439 111),(R u111 Z2439 111)⟩⟩,⟨⟨(R u1 Z180 1),Z3577,(R (R Z7148 u46 46) u110 110),(R u1 Z180 1)⟩,⟨Z1087,Z4506,Z1087,Z1087⟩,⟨Z1762,Z5362,Z1762,Z1762⟩,⟨Z2699,Z6190,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z421 65),Z3778,Z7365,(R u65 Z421 65)⟩,⟨(R Z1204 u32 32),(R Z4825 u78 78),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5534,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2806,(R (R Z6478 u46 46) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4014 u78 78),Z7695,(R (R Z647 u78 78) u79 79)⟩,⟨Z1358,(R Z4975 u79 79),Z1358,Z1358⟩,⟨(R Z2186 u122 122),(R (R Z5623 u32 32) u96 96),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3011 57),Z6779,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R (R Z6988 u46 46) u110 110),(R u65 Z30 65)⟩,⟨Z942,(R (R Z4422 u32 32) u96 96),Z942,Z942⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5236 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5974,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z248,Z3613,Z7193,Z248⟩,⟨Z1114,Z4624,Z1114,Z1114⟩,⟨(R u4 Z1822 4),Z5428,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2723 53),Z6260,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z482,Z3809,Z7435,Z482⟩,⟨(R u57 Z1239 57),(R Z4849 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2060 104),Z5563,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u117 Z2845 117),(R (R Z6554 u46 46) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4066 u79 79),(R (R Z7792 u46 46) u110 110),(R Z676 u46 46)⟩,⟨(R Z1390 u123 123),(R Z4991 u79 79),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u111 Z2233 111),(R (R Z5639 u32 32) u96 96),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R Z6825 u46 46) u110 110),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3472,Z7058,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4442 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1592,Z5271,Z1592,Z1592⟩,⟨(R Z2607 u122 122),Z6050,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z303,Z3684,Z7239,Z303⟩,⟨Z1134,Z4732,Z1134,Z1134⟩,⟨Z1871,Z5452,Z1871,Z1871⟩,⟨(R u117 Z2742 117),Z6330,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z545 u79 79),Z3875,Z7491,(R Z545 u79 79)⟩,⟨Z1288,(R Z4886 u78 78),Z1288,Z1288⟩,⟨(R u104 Z2081 104),(R (R Z5591 u32 32) u96 96),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u57 Z2916 57),Z6646,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z758,Z4122,Z758,Z758⟩,⟨Z1430,(R Z5035 u79 79),Z1430,Z1430⟩,⟨Z2276,Z5687,Z2276,Z2276⟩,⟨(R Z3183 u46 46),Z6884,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3539,Z7085,(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R (R Z4461 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1706,Z5339,Z1706,Z1706⟩,⟨Z2662,Z6126,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z351 4),Z3726,Z7298,(R u4 Z351 4)⟩,⟨Z1169,(R Z4799 u78 78),Z1169,Z1169⟩,⟨(R (R Z1945 u40 40) u46 46),Z5507,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u53 Z2759 53),Z6404,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z3976 u78 78) u79 79),Z7580,(R u68 Z583 68)⟩,⟨Z1325,(R Z4928 u79 79),Z1325,Z1325⟩,⟨(R u121 Z2126 121),(R (R Z5607 u32 32) u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6739,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z811,Z4222,Z811,Z811⟩,⟨Z1474,(R (R Z5116 u32 32) u96 96),Z1474,Z1474⟩,⟨(R (R Z2318 u46 46) u47 47),Z5788,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u64 Z3272 64),Z6917,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,Z6946,(R u1 Z15 1)⟩,⟨Z908,Z4368,Z908,Z908⟩,⟨Z1517,(R (R Z5209 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u111 (R Z2449 u79 79) 111),Z5855,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩⟩,⟨⟨(R u65 Z207 65),Z3583,Z7173,(R u65 Z207 65)⟩,⟨Z1097,Z4558,Z1097,Z1097⟩,⟨Z1782,Z5381,Z1782,Z1782⟩,⟨Z2706,Z6214,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z428 65),Z3784,(R (R Z7388 u46 46) u110 110),(R u65 Z428 65)⟩,⟨Z1211,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1211,Z1211⟩,⟨(R u104 Z2007 104),Z5541,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2817 53),Z6498,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4028 u78 78),(R (R Z7708 u46 46) u110 110),(R Z651 u79 79)⟩,⟨Z1366,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1366,Z1366⟩,⟨Z2191,(R (R Z5627 u32 32) u96 96),Z2191,Z2191⟩,⟨(R u57 Z3015 57),Z6784,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3428,(R (R Z7005 u46 46) u110 110),(R u65 Z34 65)⟩,⟨Z966,(R (R Z4426 u32 32) u96 96),Z966,Z966⟩,⟨Z1564,(R (R Z5240 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5990,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z254,Z3641,(R (R Z7198 u46 46) u110 110),Z254⟩,⟨Z1118,Z4648,Z1118,Z1118⟩,⟨(R u4 Z1834 4),(R (R Z5432 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2727 53),(R (R Z6278 u46 46) u110 110),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z492 u78 78),Z3835,Z7448,(R Z492 u78 78)⟩,⟨(R u57 Z1250 57),(R Z4862 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u104 Z2066 104),Z5571,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2859,Z6581,Z2859,Z2859⟩⟩,⟨⟨Z708,(R (R (R Z4071 u32 32) u79 79) u96 96),(R (R Z7844 u46 46) u110 110),Z708⟩,⟨Z1394,(R Z4999 u79 79),Z1394,Z1394⟩,⟨Z2244,(R (R Z5643 u32 32) u96 96),Z2244,Z2244⟩,⟨Z3105,Z6837,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3495,(R (R Z7064 u46 46) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4446 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1601 u96 96),Z5288,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2611 u122 122),Z6058,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z323,Z3708,(R (R Z7253 u46 46) u110 110),Z323⟩,⟨Z1151,(R (R Z4747 u78 78) u79 79),Z1151,Z1151⟩,⟨(R u117 Z1900 117),Z5466,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2747 117),Z6350,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3879,Z7504,(R u4 Z554 4)⟩,⟨Z1302,(R Z4894 u78 78),Z1302,Z1302⟩,⟨(R u57 Z2089 57),(R (R Z5595 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2921 57),(R (R Z6694 u46 46) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z771,(R (R Z4140 u32 32) u96 96),Z771,Z771⟩,⟨(R Z1442 u96 96),(R Z5047 u79 79),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2281,Z5717,Z2281,Z2281⟩,⟨(R (R Z3208 u110 110) u128 128),Z6890,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3546,(R (R Z7103 u46 46) u110 110),(R u68 Z165 68)⟩,⟨(R u117 Z1053 117),(R (R Z4466 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1724,(R (R Z5343 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2667,Z6142,Z2667,Z2667⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3732,(R (R Z7303 u46 46) u110 110),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1176,(R Z4810 u78 78),Z1176,Z1176⟩,⟨(R Z1949 u46 46),(R (R Z5511 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2763 53),Z6414,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z3990 u78 78),(R (R Z7593 u46 46) u110 110),(R u68 Z590 68)⟩,⟨(R Z1336 u122 122),(R Z4935 u79 79),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2151,(R (R Z5611 u32 32) u96 96),Z2151,Z2151⟩,⟨(R u57 Z2950 57),Z6746,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4248,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1481,(R (R Z5120 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u111 Z2332 111),Z5811,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u64 Z3281 64),Z6923,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R (R Z6967 u46 46) u110 110),(R u65 Z21 65)⟩,⟨Z915,Z4374,Z915,Z915⟩,⟨(R Z1521 u32 32),Z5224,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u111 (R Z2453 u79 79) 111),Z5864,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩⟩,⟨⟨(R u65 Z214 65),Z3591,Z7179,(R u65 Z214 65)⟩,⟨Z1102,Z4578,Z1102,Z1102⟩,⟨Z1805,Z5406,Z1805,Z1805⟩,⟨Z2713,Z6234,Z2713,Z2713⟩⟩,⟨⟨Z440,Z3791,Z7403,Z440⟩,⟨Z1221,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1221,Z1221⟩,⟨(R u111 (R u104 Z2012 104) 111),Z5551,(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,⟨(R u53 Z2821 53),(R (R Z6517 u46 46) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z657,(R Z4038 u78 78),(R (R Z7744 u46 46) u110 110),Z657⟩,⟨Z1372,(R (R (R Z4983 u32 32) u79 79) u96 96),Z1372,Z1372⟩,⟨(R Z2215 u47 47),(R (R Z5631 u32 32) u96 96),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u64 Z3069 64),Z6794,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3456,(R (R Z7032 u46 46) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R (R Z4432 u32 32) u96 96),Z970,Z970⟩,⟨Z1568,(R (R Z5244 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2573,Z6010,Z2573,Z2573⟩⟩,⟨⟨(R Z276 u78 78),Z3671,Z7220,(R Z276 u78 78)⟩,⟨Z1122,Z4676,Z1122,Z1122⟩,⟨(R u68 Z1853 68),(R (R Z5436 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),Z6298,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z515,Z3841,(R (R Z7457 u46 46) u110 110),Z515⟩,⟨(R u121 Z1270 121),(R Z4870 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2071 104),Z5583,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2892,Z6594,Z2892,Z2892⟩⟩,⟨⟨Z716,(R Z4084 u79 79),Z716,Z716⟩,⟨(R Z1415 u32 32),(R Z5019 u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2256,(R (R Z5647 u32 32) u96 96),Z2256,Z2256⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6848,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3505,Z7071,(R u4 Z151 4)⟩,⟨(R u68 Z1010 68),(R (R Z4452 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1605 u79 79),Z5310,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2635,(R (R Z6085 u46 46) u110 110),Z2635,Z2635⟩⟩,⟨⟨(R Z332 u79 79),Z3715,(R (R Z7268 u46 46) u110 110),(R Z332 u79 79)⟩,⟨Z1157,(R Z4767 u78 78),Z1157,Z1157⟩,⟨(R u117 Z1909 117),Z5479,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),Z6366,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3883,Z7522,(R u4 Z561 4)⟩,⟨Z1313,(R Z4902 u78 78),Z1313,Z1313⟩,⟨(R u57 Z2100 57),(R (R Z5599 u32 32) u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2928 57),Z6718,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z783 u32 32),Z4166,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1447,(R Z5055 u79 79),Z1447,Z1447⟩,⟨Z2287,Z5759,Z2287,Z2287⟩,⟨(R Z3237 u47 47),Z6902,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3563,(R (R Z7124 u46 46) u110 110),(R u68 Z169 68)⟩,⟨(R u117 Z1062 117),Z4474,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1736,(R (R Z5347 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2671,Z6162,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z377 68),Z3738,(R (R Z7339 u46 46) u110 110),(R u68 Z377 68)⟩,⟨Z1180,(R Z4816 u78 78),Z1180,Z1180⟩,⟨Z1957,(R (R Z5515 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u117 Z2783 117),Z6430,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z603,(R (R (R Z3999 u32 32) u78 78) u96 96),Z7638,Z603⟩,⟨(R Z1340 u122 122),(R Z4952 u79 79),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2159 u46 46),(R (R Z5615 u32 32) u96 96),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2954 57),Z6755,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z859,(R (R Z4264 u32 32) u96 96),Z859,Z859⟩,⟨Z1495,(R (R Z5124 u32 32) u96 96),Z1495,Z1495⟩,⟨(R Z2346 u110 110),Z5815,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3321,(R (R Z6928 u46 46) u110 110),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,Z6980,(R u65 Z25 65)⟩,⟨Z935,Z4414,Z935,Z935⟩,⟨Z1544,Z5231,Z1544,Z1544⟩,⟨(R u111 (R u104 Z2485 104) 111),Z5954,(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩⟩,⟨⟨Z228,Z3596,Z7189,Z228⟩,⟨Z1107,Z4596,Z1107,Z1107⟩,⟨Z1815,(R (R Z5418 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2717,Z6246,Z2717,Z2717⟩⟩,⟨⟨Z462,Z3803,Z7425,Z462⟩,⟨(R Z1232 u96 96),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 Z2020 111),Z5558,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2835 117),Z6526,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z664,(R Z4052 u79 79),(R (R Z7764 u46 46) u110 110),Z664⟩,⟨Z1379,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1379,Z1379⟩,⟨(R u111 Z2222 111),(R (R Z5635 u32 32) u96 96),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3076,Z6810,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3465,Z7048,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4437 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1572,Z5259,Z1572,Z1572⟩,⟨Z2583,Z6034,Z2583,Z2583⟩⟩,⟨⟨Z281,Z3677,Z7233,Z281⟩,⟨Z1126,Z4702,Z1126,Z1126⟩,⟨(R u68 Z1860 68),(R (R Z5440 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),Z6314,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3866,(R (R Z7470 u46 46) u110 110),(R Z540 u79 79)⟩,⟨(R u121 Z1277 121),(R Z4882 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2077 104),(R (R Z5587 u32 32) u96 96),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u104 Z2901 104),Z6622,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z728 u47 47),(R Z4100 u79 79),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1422,(R Z5029 u79 79),Z1422,Z1422⟩,⟨Z2268,(R (R Z5651 u32 32) u96 96),Z2268,Z2268⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6865 u46 46) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3531,Z7077,(R u4 Z157 4)⟩,⟨(R u68 Z1016 68),(R (R Z4456 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1694 65),Z5321,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,Z6106,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z339 4),Z3721,Z7294,(R u4 Z339 4)⟩,⟨Z1162,(R Z4789 u78 78),Z1162,Z1162⟩,⟨(R u117 Z1917 117),Z5487,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2755 53),(R (R Z6386 u46 46) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3891,(R (R Z7562 u46 46) u110 110),(R u68 Z574 68)⟩,⟨Z1317,(R Z4922 u79 79),Z1317,Z1317⟩,⟨(R u121 Z2119 121),(R (R Z5603 u32 32) u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2941 121),Z6732,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4202 u32 32) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1470,Z5094,Z1470,Z1470⟩,⟨Z2293,Z5773,Z2293,Z2293⟩,⟨(R u64 Z3266 64),Z6908,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3570,Z7135,(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),Z4487,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1749,(R (R Z5351 u32 32) u96 96),Z1749,Z1749⟩,⟨Z2690,Z6182,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z392 1),Z3762,Z7353,(R u1 Z392 1)⟩,⟨Z1192,(R Z4820 u78 78),Z1192,Z1192⟩,⟨(R Z1975 u110 110),(R (R Z5519 u32 32) u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2787 117),Z6450,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z615,(R Z4006 u78 78),(R (R Z7663 u46 46) u110 110),Z615⟩,⟨Z1347,(R Z4965 u79 79),Z1347,Z1347⟩,⟨Z2166,(R (R Z5619 u32 32) u96 96),Z2166,Z2166⟩,⟨(R u57 Z3001 57),Z6769,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z885,Z4282,Z885,Z885⟩,⟨Z1499,Z5157,Z1499,Z1499⟩,⟨(R u111 Z2432 111),Z5836,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3337,Z6935,Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39988 ok39988)
