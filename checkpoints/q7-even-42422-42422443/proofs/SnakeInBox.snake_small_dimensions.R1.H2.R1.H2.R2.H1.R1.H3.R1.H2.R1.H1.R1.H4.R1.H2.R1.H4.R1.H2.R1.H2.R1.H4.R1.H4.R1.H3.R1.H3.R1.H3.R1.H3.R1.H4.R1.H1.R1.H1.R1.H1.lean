import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s32883 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440975) (lf 891789696731430924) (lf 90117)) (node (lf 125355601207428) (lf 139647037456468) (lf 1044938474622795836) (lf 125355601207428)) (node (lf 121509793849541) (lf 1026916379263664174) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859787) (lf 1144052852273938516) (lf 1859787) (lf 1859787))) (node (node (lf 1646745) (lf 3473785) (lf 693635711844433940) (lf 1646745)) (node (lf 34637904994319) (lf 14630469660) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511432038939215151126) (lf 138552290541646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 1022420479036063758) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 139646903238700) (lf 6936804516513626652694) (lf 14161191059)) (node (lf 1405189058262794264) (lf 1135030259721961500) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1135030266232520908) (lf 9150548930943806783542) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056411) (lf 124805710331942) (lf 2056411) (lf 2056411))) (node (node (lf 120409073868947) (lf 1008906381149601846) (lf 8191327234213792120864) (lf 120409073868947)) (node (lf 8412634141899923931268) (lf 1117010363385823276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 1135019264605585484) (lf 1859779) (lf 1859779)) (node (lf 3375389) (lf 122060555444318) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3178841) (lf 6124985643284297842702) (lf 1335431)) (node (lf 8486322021408760414342) (lf 1026940570868416602) (lf 999907975236206654) (lf 8486322021408760414342)) (node (lf 43435743043599) (lf 9371954891426951331886) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484325) (lf 9372062999808240975958) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 738671706910261268) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 1116992771199516700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061571270) (lf 123159932829786) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138555110105316) (lf 1022401787874983958) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1237015) (lf 1144009971319816197) (lf 990879889286758426) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 981880382318559276) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364418639) (lf 9298276005921082507318) (lf 69825364418639) (lf 69825364418639)) (node (lf 1148555360443678942) (lf 1130512370469748792) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10805797007) (lf 1026922978548154426) (lf 999920074561929252) (lf 10805797007)) (node (lf 7896134315035445444742) (lf 102266258800686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563297027211302) (lf 981897974504915022) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309863) (lf 6493920523659648335884) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1613957) (lf 3424613) (lf 846754799432466446) (lf 1613957)) (node (lf 11879653541) (lf 1144039658604183652) (lf 999920076843630662) (lf 11879653541)) (node (lf 44535523156041) (lf 126456051843126) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911023) (lf 9371972933313251541088) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 113258757996572) (lf 8191183112428646236180) (lf 13892722831)) (node (lf 3959840787) (lf 1026932871938015260) (lf 3959840787) (lf 3959840787)) (node (lf 123709622509721) (lf 138553901154406) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783975) (lf 1022418280818081818) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410071) (lf 14630469637) (lf 8191327230915257237530) (lf 3825410071)) (node (lf 16912982202) (lf 16912449580) (lf 16912982202) (lf 16912982202)) (node (lf 14967070927) (lf 1008908577555513402) (lf 14967070927) (lf 14967070927)) (node (lf 3293443) (lf 124807723647038) (lf 3293443) (lf 3293443))) (node (node (lf 1297054836503805968) (lf 1144026463994478597) (lf 999890383050096678) (lf 1297054836503805968)) (node (lf 13490512069) (lf 8043600166933097791534) (lf 13490512069) (lf 13490512069)) (node (lf 15638257893) (lf 9298140911126400680014) (lf 15638257893) (lf 15638257893)) (node (lf 3408183) (lf 693631312589963276) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598041) (lf 3457387) (lf 6124994653782087483412) (lf 598041)) (node (lf 12550758539) (lf 119852807585820) (lf 12550758539) (lf 12550758539)) (node (lf 981902380672499858) (lf 13690896460) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974931) (lf 1022408384273760268) (lf 974931) (lf 974931))) (node (node (lf 9731956877) (lf 1089580) (lf 120956211822612) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 123151745450012) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825607806998102042) (lf 9298077847537477845046) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905641238745) (lf 120957017284640) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14563942553) (lf 16912449541) (lf 7969840204539308245024) (lf 14563942553)) (node (lf 4765294659) (lf 1135019264605519916) (lf 4765294659) (lf 4765294659)) (node (lf 6510223393) (lf 9371954898024021098554) (lf 6510223393) (lf 6510223393)) (node (lf 3162383) (lf 124807857963078) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 1144027563976278094) (lf 972878680487870520) (lf 11208532131)) (node (lf 14698520779) (lf 7600977388355065577518) (lf 14698520779) (lf 14698520779)) (node (lf 909411) (lf 1008926169741606996) (lf 909411) (lf 909411)) (node (lf 3309887) (lf 738667308863750156) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286731) (lf 3244369) (lf 999876089398935564) (lf 286731)) (node (lf 88858040197222780681601030) (lf 1008923973201428566) (lf 999902477678149692) (lf 88858040197222780681601030)) (node (lf 130305886822541) (lf 1144009971320127534) (lf 130305886822541) (lf 130305886822541)) (node (lf 1663147) (lf 9298140915524447191126) (lf 1663147) (lf 1663147))) (node (node (lf 1006739467) (lf 3375485) (lf 8559982885914686996500) (lf 1006739467)) (node (lf 91277957880799342247591950) (lf 16643981340) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 119311441748167) (lf 15033172052) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 124804099866638) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 11678048302) (lf 972859988790198294) (lf 12013756563)) (node (lf 136901614297257) (lf 1144039658134208540) (lf 136901614297257) (lf 136901614297257)) (node (lf 138553297944780) (lf 8412697182392592056374) (lf 138553297944780) (lf 138553297944780)) (node (lf 139104664395965) (lf 1130512369261789222) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537319477275) (lf 1116992772072472630) (lf 747687702258040868) (lf 33537319477275)) (node (lf 1630279) (lf 1117012562409111596) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 9371909871923351961676) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211553) (lf 127558584336488) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3293529) (lf 8191020979543525720078) (lf 1597579)) (node (lf 2751782949) (lf 1144034161046044762) (lf 120960775290942) (lf 2751782949)) (node (lf 100949364644900102929465358) (lf 9371981913024715604014) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735143) (lf 9298167939321234718810) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000834017446539126980612) (lf 3244417) (lf 747678906165018644) (lf 81000834017446539126980612)) (node (lf 1369121227842846736) (lf 927843783054671900) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9076798002144061472918) (lf 138553095848026) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 1130504671606538262) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546404981246148614) (lf 12214919222) (lf 747682204699901978) (lf 84023517546404981246148614)) (node (lf 102816351084699) (lf 1144009971319816236) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195727) (lf 8265060181606887161914) (lf 123710025195727) (lf 123710025195727)) (node (lf 1148555360443678942) (lf 1022424880169648188) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14966595727) (lf 1116994971229945914) (lf 6936804525309719674918) (lf 14966595727)) (node (lf 8486466157489704943750) (lf 117659421818926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288199) (lf 1117005965339295822) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506477) (lf 666609716033650700) (lf 3506477) (lf 3506477)))) (node (node (node (lf 581639) (lf 3408231) (lf 999877188910563342) (lf 581639)) (node (lf 15637815465) (lf 1135033558995271782) (lf 122060555403344) (lf 15637815465)) (node (lf 12396644407632502292496) (lf 112162668904506) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040927409) (lf 9298194966416557129828) (lf 16040927409) (lf 16040927409))) (node (node (lf 7600842263877932630150) (lf 119852807454725) (lf 7969840197942238478356) (lf 7600842263877932630150)) (node (lf 12282388627) (lf 1144026463994478620) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930329) (lf 139654889193596) (lf 136904298930329) (lf 136904298930329)) (node (lf 16577781943) (lf 124809334964250) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972893717) (lf 15033475168) (lf 990882088712699936) (lf 5972893717)) (node (lf 69823216672815) (lf 1008906378532012076) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114587343) (lf 8265105217603160948794) (lf 17114587343) (lf 17114587343)) (node (lf 3514795) (lf 124809065988158) (lf 3514795) (lf 3514795))) (node (node (lf 1297089471455625232) (lf 963883575726948357) (lf 990893084902883376) (lf 1297089471455625232)) (node (lf 15638012101) (lf 9150404811357684154414) (lf 15638012101) (lf 15638012101)) (node (lf 15638257833) (lf 9150611994532729618510) (lf 15638257833) (lf 15638257833)) (node (lf 3178809) (lf 8191048000041778364428) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1187975) (lf 3482023) (lf 7231799298206673846292) (lf 1187975)) (node (lf 26941055082509) (lf 139646432804892) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544182333624451366932) (lf 125358016593996) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 679987) (lf 124803965501452) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 102263507337260) (lf 999920073488187412) (lf 11879587985)) (node (lf 101717107859607) (lf 138546787287068) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 8043708257722201391158) (lf 121510733439131) (lf 121510733439131)) (node (lf 1121531563521933528) (lf 1022439171941974048) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 32437539397651) (lf 17046741118) (lf 891800691847708704) (lf 32437539397651)) (node (lf 13624729795) (lf 981897974504865836) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 9298276008120105762874) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178773) (lf 1130525565549002822) (lf 3178773) (lf 3178773))) (node (node (lf 12013854883) (lf 119855693643860) (lf 8191246182614638837816) (lf 12013854883)) (node (lf 13893197963) (lf 9298077843139431333934) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 1026943867054456916) (lf 811051) (lf 811051)) (node (lf 3227973) (lf 7231916387398939181068) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 990900779068473356) (lf 548899)) (node (lf 100616656707747) (lf 1117010364258517078) (lf 1044956072446328892) (lf 100616656707747)) (node (lf 1062962225558880396) (lf 9298122879135705120814) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315693645) (lf 9298167937122211463254) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403029131) (lf 3473789) (lf 6936696429023057936404) (lf 10403029131)) (node (lf 97318524510375) (lf 918834384642424860) (lf 97318524510375) (lf 97318524510375)) (node (lf 122610110881943) (lf 16912449620) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131109) (lf 1022407285298987028) (lf 8121131109) (lf 8121131109))) (node (node (lf 46731190542357) (lf 95663149137925) (lf 999920073622405142) (lf 46731190542357)) (node (lf 1531963) (lf 1135043453861691420) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 8486511180285328752694) (lf 53332690034767) (lf 53332690034767)) (node (lf 1139548161054572732) (lf 124809335062566) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 18143888187405) (lf 927843783054671877) (lf 846766894060372004) (lf 18143888187405)) (node (lf 118210990497987) (lf 1135032458745249836) (lf 118210990497987) (lf 118210990497987)) (node (lf 134705812644037) (lf 9371954907919625748556) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178789) (lf 639588117061419020) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 6493974567954688507918) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1035951068658057312) (lf 127558113624126) (lf 3825541157)) (node (lf 122609439662223) (lf 102266795671606) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735087) (lf 9371972930014716657754) (lf 8523735087) (lf 8523735087))) (node (node (lf 112159850864772) (lf 139647037456389) (lf 990888684977258516) (lf 112159850864772)) (node (lf 1450159) (lf 1008908577555300380) (lf 1450159) (lf 1450159)) (node (lf 66526426882133) (lf 136354475212896) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800631) (lf 1022424877619511318) (lf 8523800631) (lf 8523800631))) (node (node (lf 14429659287) (lf 12483354682) (lf 990893083426488346) (lf 14429659287)) (node (lf 9224218816401005428890) (lf 13825065004) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202833862871) (lf 7896134307331279798330) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389599329) (lf 138001326407740) (lf 8389599329) (lf 8389599329))) (node (node (lf 14966513807) (lf 927853678659469317) (lf 8191183122324250886182) (lf 14966513807)) (node (lf 5973286983) (lf 126455514972206) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394278) (lf 8265105228598277226574) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 8559955859918876213260) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1630343) (lf 3178857) (lf 990900779202691086) (lf 1630343)) (node (lf 3959791659) (lf 1135043454465704056) (lf 3959791659) (lf 3959791659)) (node (lf 5839167571) (lf 119859250413626) (lf 5839167571) (lf 5839167571)) (node (lf 130857723297968) (lf 9372081023002843512934) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 3288473615) (lf 126452897726492) (lf 891794094777942036) (lf 3288473615)) (node (lf 1499191) (lf 1008919572671741980) (lf 1499191) (lf 1499191)) (node (lf 1117012018962432152) (lf 8264979114614571089974) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121131097) (lf 1022408385615937568) (lf 8121131097) (lf 8121131097))) (node (node (lf 10268893333) (lf 15301910628) (lf 792721500716531744) (lf 10268893333)) (node (lf 12685025441) (lf 927843783054671916) (lf 12685025441) (lf 12685025441)) (node (lf 6510338137) (lf 8265123232001670463546) (lf 6510338137) (lf 6510338137)) (node (lf 3227913) (lf 138003608223806) (lf 3227913) (lf 3227913))) (node (node (lf 1319057) (lf 1008919575154917454) (lf 8191201142220318539824) (lf 1319057)) (node (lf 5302231115) (lf 7600896323561772761134) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 9298276019115222040654) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309881) (lf 6789122472035066576908) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1187973) (lf 3473779) (lf 990874391325884436) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 1135002771930857500) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544308436063486509076) (lf 139651667968076) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007267) (lf 972854491970469900) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 8926167084) (lf 720658407912374294) (lf 1812111379)) (node (lf 1107986675685277846) (lf 1117010363385823260) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956933029675162) (lf 9371873831031705026614) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121530463204868280) (lf 1130511269615927332) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 50031738707979) (lf 927841587856785462) (lf 999887084515213344) (lf 50031738707979)) (node (lf 55531042054213) (lf 117653516222508) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709958062240) (lf 8043708269816829296716) (lf 123709958062240) (lf 123709958062240)) (node (lf 3293461) (lf 124809468690512) (lf 3293461) (lf 3293461))) (node (node (lf 10773096719422698307588) (lf 123154362794068) (lf 999920075904106552) (lf 10773096719422698307588)) (node (lf 1679437) (lf 8043708253324154880046) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 1117018059967332436) (lf 1941731) (lf 1941731)) (node (lf 3227975) (lf 8191183108030599725068) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 990910674673270796) (lf 1335429)) (node (lf 127005875298467) (lf 1144031962157006934) (lf 120959432949822) (lf 127005875298467)) (node (lf 1695823) (lf 9298140893534214635566) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 9150621006130030886998) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476787339) (lf 3383707) (lf 990879888884105236) (lf 11476787339)) (node (lf 1071953480082866342) (lf 981884780365135900) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122609976631495) (lf 125358687682646) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564565) (lf 1022424877485293588) (lf 7852564565) (lf 7852564565))) (node (node (lf 83572884127876) (lf 1026916381478387758) (lf 6936696432321592819738) (lf 83572884127876)) (node (lf 34638576115755) (lf 819750793317302316) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701903) (lf 9371972910223507357750) (lf 69825498701903) (lf 69825498701903)) (node (lf 8523735135) (lf 1130506872911527992) (lf 8523735135) (lf 8523735135))) (node (node (lf 10478020867438799962124) (lf 963872580610506757) (lf 90165322694692) (lf 10478020867438799962124)) (node (lf 118211393151171) (lf 1135043453861691436) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074083391570215076) (lf 9298276018015710412876) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162407) (lf 5682263784414951669772) (lf 3162407) (lf 3162407)))) (node (node (node (lf 565253) (lf 3244383) (lf 990879888481452046) (lf 565253)) (node (lf 11342766245) (lf 1144037459715145824) (lf 999906875724660804) (lf 11342766245)) (node (lf 1071970524325265550) (lf 117659958689846) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1958095) (lf 9372063002007264231514) (lf 1958095) (lf 1958095))) (node (node (lf 81605370723237347941498886) (lf 1105948) (lf 7305739396888977145876) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 927853678659469340) (lf 1466419) (lf 1466419)) (node (lf 103972048137830297584074776) (lf 136354743648356) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114800375) (lf 1022439171270885398) (lf 17114800375) (lf 17114800375))) (node (node (lf 7896026202252887867526) (lf 13825515598) (lf 7969840201240773361690) (lf 7896026202252887867526)) (node (lf 68723570860077) (lf 15033172012) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245099727) (lf 9298086856935755857978) (lf 122610245099727) (lf 122610245099727)) (node (lf 211114555015264) (lf 138003474776124) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 122056529363086) (lf 963882479369502796) (lf 882796790993633318) (lf 122056529363086)) (node (lf 7047028805) (lf 7527091332868290822190) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 9371909873022863589454) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244337) (lf 6125012663782550487052) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335877) (lf 3342697) (lf 8191327224318187470862) (lf 335877)) (node (lf 11745452195) (lf 95660598984732) (lf 11745452195) (lf 11745452195)) (node (lf 14430134467) (lf 136351925076026) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 675616916563476492) (lf 958563) (lf 958563))) (node (node (lf 5435957261) (lf 139646903238684) (lf 999880487445446676) (lf 5435957261)) (node (lf 31339772698647) (lf 1135020364117164060) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844703002698) (lf 918834385179476022) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 113643491687329514818043960) (lf 1022424878290599968) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805780629) (lf 15436144742) (lf 846764695037116448) (lf 10805780629)) (node (lf 12617973920) (lf 1144016568389681196) (lf 12617973920) (lf 12617973920)) (node (lf 6510338081) (lf 9371927876426256826426) (lf 6510338081) (lf 6510338081)) (node (lf 3195149) (lf 1022435875822960708) (lf 3195149) (lf 3195149))) (node (node (lf 15100813457) (lf 1117005965339246599) (lf 999920075367235632) (lf 15100813457)) (node (lf 6107553867) (lf 8412553062806469427246) (lf 6107553867) (lf 6107553867)) (node (lf 9150634525732254580904) (lf 1008923970718318676) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440955) (lf 7969714092754625363980) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253521) (lf 3375481) (lf 6493947549655459119124) (lf 1253521)) (node (lf 1433647) (lf 13690830876) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 123159127523406) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 999876089734742028) (lf 2023651) (lf 2023651))) (node (node (lf 3422740499) (lf 126452763508780) (lf 6936723451720333836310) (lf 3422740499)) (node (lf 1515577) (lf 1117012562409111580) (lf 1515577) (lf 1515577)) (node (lf 123709890977997) (lf 1144014369366638646) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007707) (lf 124809335046180) (lf 1007707) (lf 1007707))) (node (node (lf 14698111123) (lf 963870384741597238) (lf 972865486348484640) (lf 14698111123)) (node (lf 112713432342723) (lf 138546787287084) (lf 112713432342723) (lf 112713432342723)) (node (lf 811075) (lf 963882476215369804) (lf 811075) (lf 811075)) (node (lf 3277079) (lf 124809335472216) (lf 3277079) (lf 3277079))) (node (node (lf 125905424130211) (lf 138547391594580) (lf 103359462228028) (lf 125905424130211)) (node (lf 12248998395249496195084) (lf 9371873826633658515502) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958115) (lf 1135033558256894036) (lf 1958115) (lf 1958115)) (node (lf 3440973) (lf 7969840193544191967244) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 548869) (lf 3457359) (lf 76971183161356) (lf 548869)) (node (lf 1368103) (lf 981902372551442437) (lf 990899682778054716) (lf 1368103)) (node (lf 112713566560397) (lf 1035923578652622894) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859755) (lf 8265123247394833252438) (lf 1859755) (lf 1859755))) (node (node (lf 1646761) (lf 3506553) (lf 7969687075554907602964) (lf 1646761)) (node (lf 34637770743847) (lf 15033171996) (lf 34637770743847) (lf 34637770743847)) (node (lf 103367511405016791359471638) (lf 139651802185806) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056371) (lf 1130506870092955662) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 139647037456428) (lf 990893083158052886) (lf 10403111059)) (node (lf 12416639145) (lf 1144037459110920220) (lf 12416639145) (lf 12416639145)) (node (lf 123160135155916) (lf 9298122883533751631926) (lf 123160135155916) (lf 123160135155916)) (node (lf 2056379) (lf 137999849865254) (lf 2056379) (lf 2056379))) (node (node (lf 981886983751221386) (lf 1026920779524898870) (lf 999920074293493792) (lf 981886983751221386)) (node (lf 1026930679425286276) (lf 1135024762163740716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859747) (lf 1144026463994544204) (lf 1859747) (lf 1859747)) (node (lf 3440925) (lf 124809469722718) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3211609) (lf 6789068429939049660430) (lf 1597575)) (node (lf 8486322024707362447494) (lf 1117012563281772634) (lf 118753162035262) (lf 8486322024707362447494)) (node (lf 52232104534031) (lf 9298185929530488422446) (lf 52232104534031) (lf 52232104534031)) (node (lf 15906676941) (lf 9372081014206750490710) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217805837) (lf 3539327) (lf 8560027921910960783380) (lf 42334217805837)) (node (lf 1450033) (lf 1135007169977434140) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 125358956118106) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 1022408384944848918) (lf 2023543) (lf 2023543))) (node (node (lf 47832446984211) (lf 1144009971790233646) (lf 8191075029336124031002) (lf 47832446984211)) (node (lf 94905178124557991190806554) (lf 1008901980485435436) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12913288357932669026390) (lf 9372062982216054931510) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 140204511772910) (lf 138001057972280) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 14966595739) (lf 1026922976333217799) (lf 1044956070835716132) (lf 14966595739)) (node (lf 8486430125394151096454) (lf 112161863598126) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726957799) (lf 1008919572671791182) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375405) (lf 6789068428839538032652) (lf 3375405) (lf 3375405)))) (node (node (node (lf 122887) (lf 3457381) (lf 990895281644470286) (lf 122887)) (node (lf 12416524453) (lf 1144039658738401380) (lf 8560289158177139441734) (lf 12416524453)) (node (lf 53331750412365) (lf 136351656640566) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 9298194964217533874272) (lf 17114718415) (lf 17114718415))) (node (node (lf 11745222795) (lf 5637373957) (lf 8560117993903508357140) (lf 11745222795)) (node (lf 11289668611578869858322) (lf 1035940071326973980) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 136903762043081) (lf 139653412798566) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783959) (lf 1022420479841370138) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893719) (lf 14630821978) (lf 999920073890840602) (lf 5972893719)) (node (lf 34638576148527) (lf 17046683692) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587355) (lf 1116994970223018042) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 15234367550) (lf 3416479) (lf 3416479))) (node (node (lf 10625756950164750401552) (lf 1144026464464650316) (lf 1044926379994890278) (lf 10625756950164750401552)) (node (lf 14564270279) (lf 8264961095818015064110) (lf 14564270279) (lf 14564270279)) (node (lf 136904835916005) (lf 9371927887421373104206) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424567) (lf 693631313797922828) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598057) (lf 3506539) (lf 6789077440436839301140) (lf 598057)) (node (lf 837765199679471754) (lf 126450682658844) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 46734814781461) (lf 117661435084876) (lf 46734814781461) (lf 46734814781461)) (node (lf 974899) (lf 1022413881831981068) (lf 974899) (lf 974899))) (node (node (lf 11879456911) (lf 360455) (lf 999880487445594132) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 125351037141020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610379350227) (lf 9371864823832450269238) (lf 122610379350227) (lf 122610379350227)) (node (lf 136905641238713) (lf 124809335013408) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14564139161) (lf 16912523388) (lf 990895282852429856) (lf 14564139161)) (node (lf 13356277955) (lf 1144026463994478636) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212121) (lf 9150611983537613340730) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244303) (lf 1022435875957178438) (lf 3244303) (lf 3244303))) (node (node (lf 11476967587) (lf 1144027564110495822) (lf 120958627594296) (lf 11476967587)) (node (lf 13758980235) (lf 918829987132964910) (lf 13758980235) (lf 13758980235)) (node (lf 909387) (lf 1117012562409111636) (lf 909387) (lf 909387)) (node (lf 3350935) (lf 747674508118507532) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3260753) (lf 1044912086343729164) (lf 548875)) (node (lf 88859811084653856798556166) (lf 1008923973335646294) (lf 990910677894496316) (lf 88859811084653856798556166)) (node (lf 130306960629901) (lf 8043744282121173909550) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023323630321834) (lf 9371927891819419615318) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812045835) (lf 3391869) (lf 6125039689778361270292) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 16912449564) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441748119) (lf 15301640276) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 1130525561790906382) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161240211) (lf 819750793317302277) (lf 120956345892886) (lf 14161240211)) (node (lf 16711622825) (lf 1117019159478976540) (lf 16711622825) (lf 16711622825)) (node (lf 138553499295948) (lf 9298140897932261146678) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104127525053) (lf 124805710479398) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15944730714125) (lf 1135007170581987382) (lf 828752495550857252) (lf 15944730714125)) (node (lf 47834057990211) (lf 1144034160575987756) (lf 47834057990211) (lf 47834057990211)) (node (lf 107598678076773038304280612) (lf 8265123241897275113548) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244321) (lf 5903597691702104670220) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3359067) (lf 6125012664882062114830) (lf 1335443)) (node (lf 3288670247) (lf 1144034161180262490) (lf 999917870841004094) (lf 3288670247)) (node (lf 100949364644899552838074382) (lf 9298276001523035996206) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 9371954915616207143002) (lf 7449927759) (lf 7449927759))) (node (node (lf 79174300680324) (lf 3277185) (lf 990883187419037716) (lf 79174300680324)) (node (lf 1369121227708629008) (lf 102260219002908) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 9076798001593970114710) (lf 139652607492186) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 1130506870629826582) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044238889312262) (lf 12482723845) (lf 990883187821690906) (lf 10256777044238889312262)) (node (lf 1126003273486450858) (lf 12214255660) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202833862875) (lf 9150503897146556252218) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523849849) (lf 1022425979681292348) (lf 8523849849) (lf 8523849849))) (node (node (lf 10403111055) (lf 1135009369605242938) (lf 828753595062485030) (lf 10403111055)) (node (lf 1646665) (lf 119858445107246) (lf 1646665) (lf 1646665)) (node (lf 135805324288167) (lf 1135020364117213262) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359023) (lf 7969660049559096819724) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1171591) (lf 3424615) (lf 7305793436785970806798) (lf 1171591)) (node (lf 15637881001) (lf 1144040758115811430) (lf 999920078051590232) (lf 15637881001)) (node (lf 12396644407632502259728) (lf 113262180548666) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906709681) (lf 9372081021903331885156) (lf 15906709681) (lf 15906709681))) (node (node (lf 1187857) (lf 123154362794012) (lf 990895282047123476) (lf 1187857)) (node (lf 12550824099) (lf 113255335444508) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454570696) (lf 7600896327959819272246) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577650871) (lf 138003474497562) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825475609) (lf 15033171975) (lf 747685503234785312) (lf 3825475609)) (node (lf 1432213954964701238) (lf 1116992771199516716) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 9371954918371161194702) (lf 9150548933142830039098) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3383707) (lf 14764761150) (lf 3383707) (lf 3383707))) (node (node (lf 10625756950164750401552) (lf 963883578881130574) (lf 8191183127821809025072) (lf 10625756950164750401552)) (node (lf 15638143177) (lf 9297978763947629002798) (lf 15638143177) (lf 15638143177)) (node (lf 16712016101) (lf 9298185947122674466894) (lf 16712016101) (lf 16712016101)) (node (lf 3211577) (lf 8559982881516640485388) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1253511) (lf 3359091) (lf 7305586274501646270484) (lf 1253511)) (node (lf 59926672416805) (lf 11677319196) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308436063486623764) (lf 126457528238156) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 111830139851395718072385586) (lf 1022424876948422668) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 792721505079378060) (lf 112155286667269) (lf 1044956069761974292) (lf 792721505079378060)) (node (lf 100617327796375) (lf 139646433132572) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 8265069186607118663734) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121531563521933496) (lf 1022420480512458788) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 32437539397643) (lf 17046757502) (lf 87966299439136) (lf 32437539397643)) (node (lf 8338874188302428700867) (lf 1008919572671741996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958095064) (lf 9372062984415078187066) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195157) (lf 124809065988176) (lf 3195157) (lf 3195157))) (node (node (lf 12013887651) (lf 123151745449989) (lf 999900278654894136) (lf 12013887651)) (node (lf 14698504387) (lf 9371864819434403758126) (lf 14698504387) (lf 14698504387)) (node (lf 614443) (lf 1035951066443415636) (lf 614443) (lf 614443)) (node (lf 3260741) (lf 792710505600253964) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 8191246158425383026700) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 1135024762768031830) (lf 8560289152679581302844) (lf 100617059377319)) (node (lf 1062970472097464460) (lf 9371909855430677545006) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7315693613) (lf 9371954913417183887446) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476770955) (lf 3506557) (lf 720657308400746516) (lf 11476770955)) (node (lf 97318524510351) (lf 927841584031383580) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804250415303) (lf 17046683732) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131093) (lf 1022408384810631188) (lf 8121131093) (lf 8121131093))) (node (node (lf 10182728842672787832836) (lf 963865983540641797) (lf 6125039693076896153626) (lf 10182728842672787832836)) (node (lf 34638710399027) (lf 1144050653250650140) (lf 34638710399027) (lf 34638710399027)) (node (lf 69825498701915) (lf 9298167919530025418806) (lf 69825498701915) (lf 69825498701915)) (node (lf 1139548160517701820) (lf 1044959919260631078) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537319477269) (lf 927843786745823290) (lf 990895283120865316) (lf 33537319477269)) (node (lf 118211393167559) (lf 1117019159478976556) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474179749) (lf 8486529206778466173004) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195173) (lf 639588118269378572) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3490139) (lf 6936696425724523053070) (lf 106501)) (node (lf 7046766629) (lf 1135030260326170720) (lf 1044957166320730174) (lf 7046766629)) (node (lf 131405532684431) (lf 112162400469046) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 9150621008329054142554) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 229381) (lf 6936804515414115024916) (lf 1171471)) (node (lf 11879702673) (lf 1116994970222805020) (lf 11879702673) (lf 11879702673)) (node (lf 66526963769431) (lf 138553498501216) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 1022425977131155478) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429642899) (lf 13690830853) (lf 8191183115727181119514) (lf 14429642899)) (node (lf 1126002723126591642) (lf 688172) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321431) (lf 8043708259921224646714) (lf 15101321431) (lf 15101321431)) (node (lf 1729451534465302624) (lf 1022435875286089788) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 87971266216078) (lf 927853682350473292) (lf 8560118003799113007142) (lf 87971266216078)) (node (lf 7047028807) (lf 136351119769646) (lf 7047028807) (lf 7047028807)) (node (lf 8781695141208057757862) (lf 8412679181188222074958) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506479) (lf 990874390789013516) (lf 3506479) (lf 3506479)))) (node (node (node (lf 598023) (lf 3211625) (lf 8191246159524894654478) (lf 598023)) (node (lf 3959808043) (lf 1144050653720461432) (lf 3959808043) (lf 3959808043)) (node (lf 6107603027) (lf 123157785346106) (lf 6107603027) (lf 6107603027)) (node (lf 15973843120) (lf 9372081032898448162936) (lf 15973843120) (lf 15973843120))) (node (node (lf 5435957263) (lf 138547391594524) (lf 81369229672468) (lf 5435957263)) (node (lf 34638441930803) (lf 1026933971449659420) (lf 34638441930803) (lf 34638441930803)) (node (lf 9150593986187843141784) (lf 9150422830154240180278) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121032793) (lf 1022420480244023328) (lf 8121032793) (lf 8121032793))) (node (node (lf 10805780631) (lf 15301927012) (lf 990888685782564896) (lf 10805780631)) (node (lf 12416589985) (lf 981886979388424236) (lf 12416589985) (lf 12416589985)) (node (lf 53332690018337) (lf 8412697184591615311930) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260681) (lf 127558583386174) (lf 3260681) (lf 3260681))) (node (node (lf 15100813457) (lf 1008919575289135182) (lf 972874282441359408) (lf 15100813457)) (node (lf 5167996995) (lf 7896044228741662457902) (lf 5167996995) (lf 5167996995)) (node (lf 136904835899561) (lf 9372062995410194464846) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326265) (lf 6936696424625011425292) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1253509) (lf 3506547) (lf 8559964871516177481748) (lf 1253509)) (node (lf 90673421184014633310388236) (lf 1144009971319816220) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1761367) (lf 13825114190) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 120955675107340) (lf 2007251) (lf 2007251))) (node (node (lf 3422724115) (lf 117653515894789) (lf 7969714098252183502870) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 1135024762163740700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029609626) (lf 963870381587464246) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 1130512369127571492) (lf 2056315) (lf 2056315))) (node (node (lf 10404368996933625331722) (lf 100061195714565) (lf 1044923081460006944) (lf 10404368996933625331722)) (node (lf 55531042086981) (lf 119852807913516) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709823844512) (lf 8412643151291691417676) (lf 123709823844512) (lf 123709823844512)) (node (lf 3162391) (lf 138003608223824) (lf 3162391) (lf 3162391))) (node (node (lf 88255274378863047984037892) (lf 126452763508820) (lf 1044956072177893432) (lf 88255274378863047984037892)) (node (lf 44535388921925) (lf 8265069182209072152622) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056429) (lf 1135032458745249876) (lf 2056429) (lf 2056429)) (node (lf 3260743) (lf 846753699920838668) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 8191327223218675843084) (lf 1597573)) (node (lf 127005875364007) (lf 1008926172224684122) (lf 999906875724562494) (lf 127005875364007)) (node (lf 52232238784583) (lf 9371927869829187059758) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941733) (lf 9298194958719975735382) (lf 1941733) (lf 1941733))) (node (node (lf 13624270987) (lf 3408255) (lf 8191075026037589147668) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 1008906378532012060) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976631447) (lf 136353804124246) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980582645) (lf 1022435872601735188) (lf 16980582645) (lf 16980582645))) (node (node (lf 83572884127876) (lf 1026916381612605486) (lf 720660606935629850) (lf 83572884127876)) (node (lf 94905178124558541550665770) (lf 837765192095219756) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909938767) (lf 9150620988537844842550) (lf 52232909938767) (lf 52232909938767)) (node (lf 8523735103) (lf 124806918291512) (lf 8523735103) (lf 8523735103))) (node (node (lf 10478020865789331144716) (lf 963872583764852794) (lf 120957285416996) (lf 10478020865789331144716)) (node (lf 127007486173379) (lf 1144050653250650156) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892455) (lf 9372062994310682837068) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 5903624713299868942348) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155205) (lf 3318163) (lf 990883187016384526) (lf 1155205)) (node (lf 11879653543) (lf 1135032459349426276) (lf 999920076709412932) (lf 11879653543)) (node (lf 1071978770998050958) (lf 119858981978166) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1958063) (lf 9372081016405773746266) (lf 1958063) (lf 1958063))) (node (node (lf 9961593105863934074886) (lf 102263507337244) (lf 828743700665794580) (lf 9961593105863934074886)) (node (lf 3959873587) (lf 112155823800348) (lf 3959873587) (lf 3959873587)) (node (lf 103972048137830297449857048) (lf 138553766936676) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712130791) (lf 1022405086678351898) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 688133) (lf 990895282449776666) (lf 1253401)) (node (lf 68723570860061) (lf 15301640236) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612375) (lf 9371873833230728282170) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162371) (lf 1022439173821022268) (lf 3162371) (lf 3162371))) (node (node (lf 122056529330318) (lf 981896877879017548) (lf 891803990382592038) (lf 122056529330318)) (node (lf 5973352521) (lf 7600878309163263246382) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738633) (lf 8265123242996786741326) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260721) (lf 6493947545257412608012) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598021) (lf 3359083) (lf 999920073085534222) (lf 598021)) (node (lf 12550791339) (lf 360476) (lf 12550791339) (lf 12550791339)) (node (lf 14430134419) (lf 138550948364346) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 1022401787203895308) (lf 958547) (lf 958547))) (node (node (lf 3288604689) (lf 139646432673799) (lf 1044916484390240276) (lf 3288604689)) (node (lf 34638307680279) (lf 1144027563506122780) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765696389844703002650) (lf 7896125297933001785398) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 136905775456473) (lf 891800693793931296) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416393365) (lf 16643981317) (lf 7231970441589584003104) (lf 12416393365)) (node (lf 12617908384) (lf 963882476215304236) (lf 12617908384) (lf 12617908384)) (node (lf 6510288977) (lf 8412724206189379584058) (lf 6510288977) (lf 6510288977)) (node (lf 3244301) (lf 124809335308356) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 1135020364721520718) (lf 846777889176649784) (lf 1335331)) (node (lf 6107521035) (lf 9150422825756193669166) (lf 6107521035) (lf 6107521035)) (node (lf 893027) (lf 1117010363385823316) (lf 893027) (lf 893027)) (node (lf 3473723) (lf 990879888347234316) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384593) (lf 3408249) (lf 6789095454835348815892) (lf 1384593)) (node (lf 26941189349415) (lf 13825064988) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106488855) (lf 125358150811726) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 1130494775464869902) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 138547391594540) (lf 990883187553255446) (lf 10134659219)) (node (lf 1405154423445192728) (lf 1135026961187029020) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 139103322218715) (lf 8043744286519220420662) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007675) (lf 1022418281623388198) (lf 1007675) (lf 1007675))) (node (node (lf 12550627467) (lf 963870384875814966) (lf 120957017128992) (lf 12550627467)) (node (lf 125907840311491) (lf 139646433132588) (lf 125907840311491) (lf 125907840311491)) (node (lf 811043) (lf 1026932871938080844) (lf 811043) (lf 811043)) (node (lf 3293463) (lf 999917871176597592) (lf 3293463) (lf 3293463))) (node (node (lf 92370051022980) (lf 138547525812308) (lf 972880879511126076) (lf 92370051022980)) (node (lf 12249124497688531386380) (lf 963865983540953134) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056431) (lf 1144040757645852756) (lf 2056431) (lf 2056431)) (node (lf 3457357) (lf 990895281510252556) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155655) (lf 3490127) (lf 972854491232059404) (lf 155655)) (node (lf 56628540153895) (lf 981902375437156438) (lf 990900782289698876) (lf 56628540153895)) (node (lf 121509793849485) (lf 1116988373153251374) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056395) (lf 8412697199984778100822) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793767374980) (lf 3187075) (lf 990876590349172756) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 15301640220) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038389123694614) (lf 14362001492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 1022424877082640398) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 11677319173) (lf 846759197478977558) (lf 12013723795)) (node (lf 12416639129) (lf 1117018059967332380) (lf 12416639129) (lf 12416639129)) (node (lf 138553499295962) (lf 9371909859828724056118) (lf 138553499295962) (lf 138553499295962)) (node (lf 2072701) (lf 1022424878693253158) (lf 2072701) (lf 2072701))) (node (node (lf 18143888236565) (lf 1035927978779656246) (lf 1044956070567280672) (lf 18143888236565)) (node (lf 1026932878448541828) (lf 1144031961552699436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 8265105227498765598796) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 122060555640926) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3227993) (lf 666610814337318926) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1135026961791287386) (lf 14764605502) (lf 8486322024707295297670)) (node (lf 52232104501263) (lf 9150620984139798331438) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484301) (lf 8412724223781565628506) (lf 16980484301) (lf 16980484301))) (node (node (lf 80999653353768227677749252) (lf 3178881) (lf 6789149498030877360148) (lf 80999653353768227677749252)) (node (lf 26941189365777) (lf 1144014369366392860) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798002144061571222) (lf 126458467762266) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523817079) (lf 1130494776001740822) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256632912558071889926) (lf 1144009971924451374) (lf 8560009910810986151962) (lf 10256632912558071889926)) (node (lf 103916399648923) (lf 1116988373152940076) (lf 103916399648923) (lf 103916399648923)) (node (lf 12913288357932668993614) (lf 9372080996614564446262) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 140204511772894) (lf 124809335210040) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 10805764239) (lf 1026922978682372154) (lf 792724798043455526) (lf 10805764239)) (node (lf 8486466154191170060422) (lf 113261375242286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 1026933971449708622) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440941) (lf 6936642381429482881036) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3506533) (lf 972855590743687182) (lf 188423)) (node (lf 15637749925) (lf 1117019160351539302) (lf 120960775290960) (lf 15637749925)) (node (lf 12396644407632502292552) (lf 138550679928886) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 17114718383) (lf 9371981940512506298464) (lf 17114718383) (lf 17114718383))) (node (node (lf 13892706443) (lf 9060384796) (lf 846758097967349780) (lf 13892706443)) (node (lf 12550856883) (lf 1117004865827602460) (lf 12550856883) (lf 12550856883)) (node (lf 136903762043033) (lf 138555109113976) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783927) (lf 137999044558874) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214797333) (lf 14630838362) (lf 1044956070164627482) (lf 2214797333)) (node (lf 69823216705591) (lf 837769590141796396) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967038159) (lf 1135009369000935482) (lf 14967038159) (lf 14967038159)) (node (lf 3449251) (lf 16844980286) (lf 3449251) (lf 3449251))) (node (node (lf 1297089471455658008) (lf 113255335444485) (lf 7969885243834116915238) (lf 1297089471455658008)) (node (lf 15638012103) (lf 8412535048407959912494) (lf 15638012103) (lf 15638012103)) (node (lf 16712016103) (lf 9298167932724164952142) (lf 16712016103) (lf 16712016103)) (node (lf 3473719) (lf 7969687071156861091852) (lf 3473719) (lf 3473719)))) (node (node (node (lf 79791760605869320014184452) (lf 3539307) (lf 6936651393026784149524) (lf 79791760605869320014184452)) (node (lf 26941055131685) (lf 136347495268380) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 119860458373196) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 846753702403866636) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 1105964) (lf 990910675210141716) (lf 10805715085)) (node (lf 93696104730988573316399126) (lf 126450682986524) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610379350219) (lf 927841584434233398) (lf 122610379350219) (lf 122610379350219)) (node (lf 136905641107641) (lf 138003474546720) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7969822190145161576596) (lf 16912539772) (lf 8191201133424225517600) (lf 7969822190145161576596)) (node (lf 13624713411) (lf 113255335444524) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212065) (lf 9298185936127558189114) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260687) (lf 124809335324742) (lf 3260687) (lf 3260687))) (node (node (lf 12013838499) (lf 117656670355540) (lf 999900278654746680) (lf 12013838499)) (node (lf 13893198019) (lf 8265060175009817395246) (lf 13893198019) (lf 13893198019)) (node (lf 909355) (lf 1135026961187029076) (lf 909355) (lf 909355)) (node (lf 3547567) (lf 990883186882166796) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 7305793435686459179020) (lf 286739)) (node (lf 88859811120682653817520134) (lf 1026938371710943318) (lf 8191327249606954909756) (lf 88859811120682653817520134)) (node (lf 1062970472097464516) (lf 8265105211006091182126) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 8412724221582542372950) (lf 1941613) (lf 1941613))) (node (node (lf 1812062219) (lf 3416479) (lf 6493974571253223391252) (lf 1812062219)) (node (lf 91277957943850287122137102) (lf 17046683676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122610110881991) (lf 15435874388) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 1022401787740766228) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 837765197262700590) (lf 999881586957074454) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 1135033558256893980) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 9371927874227233570870) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703836) (lf 137999850012710) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 33537051025429) (lf 1135007170716205110) (lf 990893084097576996) (lf 33537051025429)) (node (lf 56630687948871) (lf 1135030259721961516) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076771388835266596) (lf 9298140910026889052236) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277089) (lf 6124958620587021942796) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3391835) (lf 693632412101591054) (lf 1597587)) (node (lf 3825541159) (lf 1026943869269082208) (lf 1044953867785797694) (lf 3825541159)) (node (lf 122609439695047) (lf 9372062977818008420398) (lf 122609439695047) (lf 122609439695047)) (node (lf 7449927727) (lf 8486529214475047567450) (lf 7449927727) (lf 7449927727))) (node (node (lf 918813498284261508) (lf 3342721) (lf 8191102047635353419796) (lf 918813498284261508)) (node (lf 11879702697) (lf 963872580610506780) (lf 11879702697) (lf 11879702697)) (node (lf 1777753) (lf 125359358771296) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 124804636590102) (lf 8523800679) (lf 8523800679))) (node (node (lf 118207768879251) (lf 12483338298) (lf 792718200973688858) (lf 118207768879251)) (node (lf 1126003273486450842) (lf 12482723884) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101321435) (lf 9298077849736501100602) (lf 15101321435) (lf 15101321435)) (node (lf 8523849825) (lf 1130512370738184252) (lf 8523849825) (lf 8523849825))) (node (node (lf 14966546583) (lf 1135009369739460666) (lf 7231952430489609371686) (lf 14966546583)) (node (lf 4899528773) (lf 123156980039726) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 1144027563506171982) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408175) (lf 990873291277369356) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1237127) (lf 3457383) (lf 882783597659455502) (lf 1237127)) (node (lf 1400875) (lf 1144040758250029158) (lf 1044956074325377112) (lf 1400875)) (node (lf 12396644407632368042000) (lf 12482936890) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15973843176) (lf 9298276032309361573990) (lf 15973843176) (lf 15973843176))) (node (node (lf 1140973581) (lf 125353386082332) (lf 8191201126827155750932) (lf 1140973581)) (node (lf 12550824083) (lf 963883575726948380) (lf 12550824083) (lf 12550824083)) (node (lf 1008925627905540248) (lf 7896044233139708969014) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2039929) (lf 1130525562596212762) (lf 2039929) (lf 2039929))) (node (node (lf 5972959257) (lf 15033491552) (lf 990883188224344096) (lf 5972959257)) (node (lf 12685090993) (lf 1135007169977434156) (lf 12685090993) (lf 12685090993)) (node (lf 1843297) (lf 9298122885732774887482) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 15235514430) (lf 3178761) (lf 3178761))) (node (node (lf 1319065) (lf 981897974504865797) (lf 846773491130138672) (lf 1319065)) (node (lf 1044953874296258756) (lf 9371765740242601426990) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638241481) (lf 9150621001731984375886) (lf 15638241481) (lf 15638241481)) (node (lf 3227961) (lf 6125039685380314759180) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1384583) (lf 3391859) (lf 675621313334919188) (lf 1384583)) (node (lf 59927477755949) (lf 819750793317302300) (lf 59927477755949) (lf 59927477755949)) (node (lf 102762974708232082422267924) (lf 136353133035596) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023669) (lf 1130511268005314572) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 113254932512773) (lf 990876590483390486) (lf 1204243)) (node (lf 828762948696850582) (lf 981902372551442460) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610245066907) (lf 8412643139197063512118) (lf 122610245066907) (lf 122610245066907)) (node (lf 1121531563521802424) (lf 124805576114212) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 50031738724379) (lf 927841584031383557) (lf 972865486348337184) (lf 50031738724379)) (node (lf 1613893) (lf 1135020364117164076) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764448) (lf 9372080998813587701818) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227925) (lf 15235514448) (lf 3227925) (lf 3227925))) (node (node (lf 8338730055520019054755) (lf 123154228576340) (lf 990910677626060856) (lf 8338730055520019054755)) (node (lf 14698504331) (lf 927837186387722286) (lf 14698504331) (lf 14698504331)) (node (lf 109412288176133264657432618) (lf 1135030259721961556) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342661) (lf 990888684440387596) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 120955674951692) (lf 1138821)) (node (lf 127005875314855) (lf 1135024762902249558) (lf 891820483057057854) (lf 127005875314855)) (node (lf 8707854107422429315212) (lf 8265123225404600696878) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 9298185951520720978006) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 3539325) (lf 720657309608706068) (lf 13624254603)) (node (lf 97318524477583) (lf 100061195714588) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441649815) (lf 119861129461846) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 1022420479438716948) (lf 8389566565) (lf 8389566565))) (node (node (lf 83418980732527781374738436) (lf 963865986829303854) (lf 6493974574551758274586) (lf 83418980732527781374738436)) (node (lf 34638710399003) (lf 1144052852273938460) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690001999) (lf 9371954895824997842998) (lf 53332690001999) (lf 53332690001999)) (node (lf 2089087) (lf 1022418282294476848) (lf 2089087) (lf 2089087))) (node (node (lf 33537319477261) (lf 927843786880041018) (lf 8191201135623248773156) (lf 33537319477261)) (node (lf 127007486189767) (lf 1135033558256893996) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074085041039229124) (lf 9298185946023162839116) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227941) (lf 990869992742436876) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3539291) (lf 720654009865863182) (lf 172037)) (node (lf 3825606697) (lf 1135030260460388448) (lf 891820483728162884) (lf 3825606697)) (node (lf 1071978770998051014) (lf 113261912113206) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1958119) (lf 9298194960918998990938) (lf 1958119) (lf 1958119))) (node (node (lf 9961448974183116652550) (lf 1089564) (lf 828743699457835028) (lf 9961448974183116652550)) (node (lf 1450153) (lf 1135009369000722460) (lf 1450153) (lf 1450153)) (node (lf 66526963769429) (lf 139653010145376) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798647) (lf 1022435872735952918) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782145171) (lf 13691297868) (lf 846761396502233114) (lf 118209782145171)) (node (lf 1548349) (lf 14362001452) (lf 1548349) (lf 1548349)) (node (lf 15101321423) (lf 8265069188806141919290) (lf 15101321423) (lf 15101321423)) (node (lf 211114689265784) (lf 1130522266342981692) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 999887088542466190) (lf 112159112200268) (lf 846767993571999782) (lf 999887088542466190)) (node (lf 5436416069) (lf 138550143057966) (lf 5436416069) (lf 5436416069)) (node (lf 9076870067985174806694) (lf 9150548944137946316878) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178801) (lf 8191029985643268849676) (lf 3178801) (lf 3178801)))) (node (node (node (lf 139269) (lf 3260777) (lf 120955809169422) (lf 139269)) (node (lf 3959775267) (lf 1144052852743716988) (lf 3959775267) (lf 3959775267)) (node (lf 6107619411) (lf 125356808634426) (lf 6107619411) (lf 6107619411)) (node (lf 15973810352) (lf 124807858315334) (lf 15973810352) (lf 15973810352))) (node (node (lf 2214731789) (lf 138547525812252) (lf 972858889278570516) (lf 2214731789)) (node (lf 34638441930791) (lf 1035941170838618140) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117015867454455960) (lf 9297996782744185028662) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121032761) (lf 124805307678752) (lf 8121032761) (lf 8121032761))) (node (node (lf 12416393367) (lf 15435874309) (lf 828750296527601696) (lf 12416393367)) (node (lf 103366442483872) (lf 1116994970222805036) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510338129) (lf 9150566947541339553850) (lf 6510338129) (lf 6510338129)) (node (lf 3293449) (lf 1022425980218163268) (lf 3293449) (lf 3293449))) (node (node (lf 1843361) (lf 1117005965339246597) (lf 120958090723376) (lf 1843361)) (node (lf 6107537483) (lf 8043618181331607306286) (lf 6107537483) (lf 6107537483)) (node (lf 16712016073) (lf 9372081009808703979598) (lf 16712016073) (lf 16712016073)) (node (lf 3359035) (lf 720652910354235404) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384581) (lf 3539315) (lf 5903651739295679725588) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 12214255644) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48934106587159) (lf 117661569302606) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007219) (lf 124809334849548) (lf 2007219) (lf 2007219))) (node (node (lf 5570207763) (lf 119852807585797) (lf 990879889018322966) (lf 5570207763)) (node (lf 1107986675685179542) (lf 1144031961552699420) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224362949183415074970) (lf 1008906378532257846) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1024123) (lf 124805576261668) (lf 1024123) (lf 1024123))) (node (node (lf 10404369013426299748362) (lf 100064484294710) (lf 990900780410650656) (lf 10404369013426299748362)) (node (lf 97926090784102505085681668) (lf 123151745450028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827491) (lf 9150512914241415659596) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 127558583386192) (lf 3211543) (lf 3211543))) (node (node (lf 10773348921001831055364) (lf 136347495596037) (lf 882808885621538876) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 9150512897748741242926) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 1144039658134208596) (lf 1941707) (lf 1941707)) (node (lf 3342663) (lf 7231970430594467725324) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 999920072951316492) (lf 1138823)) (node (lf 6715398561535624495238) (lf 1008926172358901850) (lf 972886377069330494) (lf 6715398561535624495238)) (node (lf 44535523106831) (lf 8412724199592309817390) (lf 44535523106831) (lf 44535523106831)) (node (lf 2072813) (lf 9371981935014948159574) (lf 2072813) (lf 2072813))) (node (node (lf 11476885643) (lf 3441023) (lf 8560009907512451268628) (lf 11476885643)) (node (lf 1071953480082866318) (lf 1026920777309929500) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 122609976533143) (lf 138552827412566) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 124809334915092) (lf 16712114405) (lf 16712114405))) (node (node (lf 10000416900) (lf 1135002772535476270) (lf 720660608143589402) (lf 10000416900)) (node (lf 94905178124558541550665754) (lf 95663149137964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451415) (lf 9298194941127789690934) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523604031) (lf 138001057824824) (lf 8523604031) (lf 8523604031))) (node (node (lf 10478020867438799912972) (lf 963872583899070522) (lf 999889283538468900) (lf 10478020867438799912972)) (node (lf 127008023044291) (lf 1144052852273938476) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 9372081008709192351820) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227943) (lf 6051198665889813790732) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1220741) (lf 3514795) (lf 792711605111881742) (lf 1220741)) (node (lf 12416524455) (lf 1135032459483644004) (lf 120959567265862) (lf 12416524455)) (node (lf 1071978770998018190) (lf 123157516910646) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17114718439) (lf 8486529217773582450784) (lf 17114718439) (lf 17114718439))) (node (node (lf 96216999387275) (lf 112159246352412) (lf 7969822183543728963604) (lf 96216999387275)) (node (lf 3691405347) (lf 963882476215304220) (lf 3691405347) (lf 3691405347)) (node (lf 123709622509769) (lf 139653278580836) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130775) (lf 1022407285701640218) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910037) (lf 1089620) (lf 120956614328346) (lf 1677910037)) (node (lf 68723570745373) (lf 15435874348) (lf 68723570745373) (lf 68723570745373)) (node (lf 14967070935) (lf 963872580610719802) (lf 14967070935) (lf 14967070935)) (node (lf 3195139) (lf 1130525564877914172) (lf 3195139) (lf 3195139))) (node (node (lf 122056126677134) (lf 1008918475777507404) (lf 972868784883220518) (lf 122056126677134)) (node (lf 7047094345) (lf 819750795330633774) (lf 7047094345) (lf 7047094345)) (node (lf 13282196222757367775272) (lf 8486484171881704013902) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3309873) (lf 6789095450437302304780) (lf 3309873) (lf 3309873)))) (node (node (node (lf 204817) (lf 3391851) (lf 5903633724897170210836) (lf 204817)) (node (lf 11745452171) (lf 100059182366748) (lf 11745452171) (lf 11745452171)) (node (lf 14698569923) (lf 139650460008506) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 1022405085738827788) (lf 958515) (lf 958515))) (node (node (lf 5436088337) (lf 139647037456412) (lf 990900779605344276) (lf 5436088337)) (node (lf 30239992635415) (lf 117653516222492) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844702937114) (lf 8043699250522946633782) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 136905775456441) (lf 124805307826208) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563877013) (lf 16644087928) (lf 7305757417884556427296) (lf 14563877013)) (node (lf 12349472928) (lf 981896874993221676) (lf 12349472928) (lf 12349472928)) (node (lf 53332287299617) (lf 8486511182484352008250) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293453) (lf 1022439174357893188) (lf 3293453) (lf 3293453))) (node (node (lf 2617548835) (lf 1135020364855738446) (lf 990895284463042616) (lf 2617548835)) (node (lf 13893214411) (lf 9297996778346138517550) (lf 13893214411) (lf 13893214411)) (node (lf 893003) (lf 1135024762163740756) (lf 893003) (lf 893003)) (node (lf 3506491) (lf 8191075021639542636556) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646737) (lf 3424633) (lf 6936669407425293664276) (lf 1646737)) (node (lf 34637904994343) (lf 688156) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232641372183) (lf 126457662455886) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 1022413881966198798) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 138547525812268) (lf 8560036930209727168534) (lf 10403094675)) (node (lf 11511308765289750265880) (lf 1144034160575987740) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139103053766861) (lf 8265105215404137693238) (lf 139103053766861) (lf 139103053766861)) (node (lf 2072827) (lf 1022420480646676518) (lf 2072827) (lf 2072827))) (node (node (lf 14698111115) (lf 981884780365135877) (lf 999887084515360800) (lf 14698111115)) (node (lf 125907840344261) (lf 981902372551442476) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876195) (lf 1035940071327039564) (lf 1876195) (lf 1876195)) (node (lf 3162395) (lf 1022439175700070488) (lf 3162395) (lf 3162395))) (node (node (lf 1026913085091496068) (lf 139646433132549) (lf 120958896029756) (lf 1026913085091496068)) (node (lf 12249124496039062568972) (lf 981880382318870574) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958091) (lf 1135043453861691476) (lf 1958091) (lf 1958091)) (node (lf 3490125) (lf 8191201122429109239820) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155659) (lf 3211601) (lf 120955674804236) (lf 155659)) (node (lf 56628540203047) (lf 981902375571374166) (lf 972880879511273532) (lf 56628540203047)) (node (lf 121509793800333) (lf 1135002771931168814) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056363) (lf 9150566962934502342742) (lf 2056363) (lf 2056363))) (node (node (lf 1138699) (lf 3219847) (lf 8191048004439824875540) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 15435874332) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610110882003) (lf 14630469716) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 1022425976594284558) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 11678031918) (lf 990895282181341206) (lf 14161207443)) (node (lf 16711622839) (lf 1135032458745249820) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520908) (lf 8265123229802647207990) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 14020088513050675347516) (lf 1022425978204897318) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18143888236557) (lf 1035927978913873974) (lf 6789149506826970382372) (lf 18143888236557)) (node (lf 1026932878649892996) (lf 1008926169741606956) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731139018789) (lf 9150548943038434689100) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178785) (lf 138003609256030) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3277145) (lf 990873291411587086) (lf 1335435)) (node (lf 1384489) (lf 1135026961925505114) (lf 122052099571774) (lf 1384489)) (node (lf 100949364644900102929465414) (lf 9298194936729743179822) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 8486511200076538052698) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 3211649) (lf 6936723450620822208532) (lf 81000833945388945089052676)) (node (lf 11215841098488869093392) (lf 918836583665713180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076770979996205891734) (lf 136354072559706) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 1022418280549646358) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777027746147745798) (lf 12214902838) (lf 738675005445144602) (lf 10256777027746147745798)) (node (lf 103916399583387) (lf 1135002771930857516) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195735) (lf 7600977394952135344186) (lf 123710025195735) (lf 123710025195735)) (node (lf 140204511707358) (lf 138003474743352) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 14966595735) (lf 1035930177802911802) (lf 990888686185218086) (lf 14966595735)) (node (lf 8486466157489772093574) (lf 11677630510) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777063) (lf 1035941170838667342) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457325) (lf 666609714825691148) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3359079) (lf 120955809021966) (lf 319495)) (node (lf 12416589993) (lf 1135033558861054054) (lf 999917870841004112) (lf 12416589993)) (node (lf 12396576851988690042896) (lf 139650191573046) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040714415) (lf 9372081019704308629600) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 117656804573212) (lf 846758099175309332) (lf 13892968591)) (node (lf 12282388643) (lf 1135019264605519900) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930377) (lf 139654620758136) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577781975) (lf 1022424877887946778) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410069) (lf 15033171973) (lf 738678303980027936) (lf 3825410069)) (node (lf 69823216705583) (lf 927841584031383596) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587351) (lf 8043744288718243676218) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 118753900298302) (lf 3482023) (lf 3482023))) (node (node (lf 1297089471455658000) (lf 113258623828046) (lf 999920074696146982) (lf 1297089471455658000)) (node (lf 14564270277) (lf 8486322024702932336686) (lf 14564270277) (lf 14564270277)) (node (lf 15638257865) (lf 9371954909019137376334) (lf 15638257865) (lf 15638257865)) (node (lf 3506487) (lf 990876589812301836) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1106053) (lf 3285391) (lf 675621312126959636) (lf 1106053)) (node (lf 33538124898341) (lf 138546786959388) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308436063486623812) (lf 123158993305676) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 811059) (lf 1022420478901846028) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 100059182366725) (lf 8191327227616722354196) (lf 11879456909)) (node (lf 101717107957927) (lf 136347495596060) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 7896134305132256542774) (lf 122610379350171) (lf 122610379350171)) (node (lf 136904835801273) (lf 999887084851019808) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 17046683653) (lf 882793492458749984) (lf 1269787)) (node (lf 14161584323) (lf 963883575726948396) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179297) (lf 9371972912422530613306) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326223) (lf 1022439174492110918) (lf 3326223) (lf 3326223))) (node (node (lf 11476983971) (lf 119852807913477) (lf 990899682509619256) (lf 11476983971)) (node (lf 14698537163) (lf 9150503890549486485550) (lf 14698537163) (lf 14698537163)) (node (lf 811083) (lf 1144034160575987796) (lf 811083) (lf 811083)) (node (lf 3195205) (lf 792710504392294412) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 990899679556829196) (lf 548883)) (node (lf 88859811120685952419553286) (lf 1026938371845161046) (lf 999920076172542012) (lf 88859811120685952419553286)) (node (lf 990904631520952460) (lf 9150548926545760272430) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389501029) (lf 8486511197877514797142) (lf 8389501029) (lf 8389501029))) (node (node (lf 9597722763) (lf 3441021) (lf 6789122476433113088020) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 837769590141796380) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804653084887) (lf 16643981396) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389599349) (lf 1022405086275698708) (lf 8389599349) (lf 8389599349))) (node (node (lf 46731190509587) (lf 927837185984806917) (lf 7969885235038023893014) (lf 46731190509587)) (node (lf 1116994424628641944) (lf 1144040757645852700) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332690034775) (lf 8412724203990356328502) (lf 53332690034775) (lf 53332690034775)) (node (lf 1139548161054703804) (lf 1022435873809694758) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537051025421) (lf 1144014369970962486) (lf 8191183121224739258404) (lf 33537051025421)) (node (lf 98530627489893313900199942) (lf 1144037459110920236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132933) (lf 9298167931624653324364) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326241) (lf 6493893502061884063756) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597603) (lf 3440987) (lf 990876589946519566) (lf 1597603)) (node (lf 3288670245) (lf 1026943869403299936) (lf 122060555403326) (lf 3288670245)) (node (lf 113813078204559) (lf 9372080992216517935150) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735119) (lf 9298185953719744233562) (lf 8523735119) (lf 8523735119))) (node (node (lf 112159649513604) (lf 113258757996549) (lf 792714902438805524) (lf 112159649513604)) (node (lf 11879702673) (lf 981886979388424220) (lf 11879702673) (lf 11879702673)) (node (lf 53332287348821) (lf 126458870415456) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 137998776123414) (lf 8523800663) (lf 8523800663))) (node (node (lf 12282175639) (lf 12482723847) (lf 990888685379911706) (lf 12282175639)) (node (lf 1126003273486385306) (lf 13690830892) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123710025162959) (lf 9371864826031473524794) (lf 123710025162959) (lf 123710025162959)) (node (lf 8523817057) (lf 124807186874428) (lf 8523817057) (lf 8523817057))) (node (node (lf 14966546575) (lf 1144016568994218042) (lf 990893084231794726) (lf 14966546575)) (node (lf 5436416071) (lf 125356003328046) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394310) (lf 8043744299713359953998) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440943) (lf 8191020978444014092300) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1368199) (lf 3506535) (lf 8191237152325639897102) (lf 1368199)) (node (lf 3154485291) (lf 1135043453861691397) (lf 1044957174105440350) (lf 3154485291)) (node (lf 1728595) (lf 117660227125306) (lf 1728595) (lf 1728595)) (node (lf 130857723297968) (lf 9372063008604333998182) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 2214731791) (lf 126452763508764) (lf 882786895388983316) (lf 2214731791)) (node (lf 837769598262853778) (lf 981897974504865820) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1117015867454570648) (lf 8043618185729653817398) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121131113) (lf 1022407286104293408) (lf 8121131113) (lf 8121131113))) (node (node (lf 5973155865) (lf 15301640197) (lf 792721499508572192) (lf 5973155865)) (node (lf 12685090977) (lf 1144014369366392876) (lf 12685090977) (lf 12685090977)) (node (lf 53332690018385) (lf 9371909862027747311674) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211529) (lf 16846127166) (lf 3211529) (lf 3211529))) (node (node (lf 15100813465) (lf 981897977390645326) (lf 990895283926171696) (lf 15100813465)) (node (lf 1663051) (lf 7527109347266800336942) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 9298194954321929224270) (lf 15638241449) (lf 15638241449)) (node (lf 3277113) (lf 6493974566855176880140) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646727) (lf 3424627) (lf 7969669061156398088212) (lf 1646727)) (node (lf 33538124849165) (lf 1008901980485435420) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544308434414017740820) (lf 138552156323916) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056437) (lf 124803965648908) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 5637505029) (lf 6789122477532624715798) (lf 1543675923)) (node (lf 1107986675685277862) (lf 1008923970718318620) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029675210) (lf 9298086854736732602422) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531562716496056) (lf 1022424878559035428) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 50031738707987) (lf 927841587722567734) (lf 120957016981536) (lf 50031738707987)) (node (lf 55530505183301) (lf 1144027563506122796) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709958095008) (lf 7896134317226884448332) (lf 123709958095008) (lf 123709958095008)) (node (lf 3277077) (lf 16846127184) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 123151745449991) (lf 8191327247407931654200) (lf 1351717)) (node (lf 8043708269824413548682) (lf 7896134300734210031662) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958125) (lf 1144037459110920276) (lf 1958125) (lf 1958125)) (node (lf 3162439) (lf 990893082486964236) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 999876089399083020) (lf 1204357)) (node (lf 127005338427555) (lf 1144031962022789206) (lf 972885277557686334) (lf 127005338427555)) (node (lf 1062970472097415308) (lf 9150566940944269787182) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8389500973) (lf 9371972927815693402198) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403045515) (lf 3359103) (lf 7969714097152671875092) (lf 10403045515)) (node (lf 792729753094504590) (lf 963870381587218460) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 135804250415255) (lf 123159664394326) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566549) (lf 124804502372372) (lf 8389566549) (lf 8389566549))) (node (node (lf 10182981046451145187332) (lf 1008901983103090734) (lf 6789122479731647971354) (lf 10182981046451145187332)) (node (lf 33539064487963) (lf 11677319212) (lf 33539064487963) (lf 33539064487963)) (node (lf 69825498701911) (lf 9298185933928534933558) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523800687) (lf 1022424879364341808) (lf 8523800687) (lf 8523800687))) (node (node (lf 33537050976269) (lf 102263507550266) (lf 882795691482005540) (lf 33537050976269)) (node (lf 127008023060679) (lf 1144040757645852716) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229092) (lf 9298194953222417596492) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309861) (lf 5534689831825006821388) (lf 3309861) (lf 3309861)))) (node (node (node (lf 303109) (lf 3162463) (lf 720654011073822734) (lf 303109)) (node (lf 7046897705) (lf 1144037459580928096) (lf 8191246189211708604484) (lf 7046897705)) (node (lf 999912930287337614) (lf 12214501430) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2089199) (lf 9298276025712291807322) (lf 2089199) (lf 2089199))) (node (node (lf 9961593089371192508422) (lf 229383) (lf 7231952420594004721684) (lf 9961593089371192508422)) (node (lf 1450129) (lf 1144016568389681180) (lf 1450129) (lf 1450129)) (node (lf 103971162662587912732344344) (lf 126459138850916) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986667575) (lf 124809334931478) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 13691314252) (lf 846761397710192666) (lf 14429905047)) (node (lf 33539064438813) (lf 14630469676) (lf 33539064438813) (lf 33539064438813)) (node (lf 17114603743) (lf 9150512904345811009594) (lf 17114603743) (lf 17114603743)) (node (lf 211114689265760) (lf 120958896332860) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 122056529363094) (lf 963882476215304197) (lf 990895283255083046) (lf 122056529363094)) (node (lf 5973286981) (lf 139649654702126) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 9298122896727891165262) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 5903651734897633214476) (lf 3211569) (lf 3211569)))) (node (node (node (lf 204805) (lf 3309929) (lf 990910674807488526) (lf 204805)) (node (lf 3959775243) (lf 1144052852877934716) (lf 3959775243) (lf 3959775243)) (node (lf 14698602707) (lf 126456320278586) (lf 14698602707) (lf 14698602707)) (node (lf 15839592624) (lf 1022398488668962828) (lf 15839592624) (lf 15839592624))) (node (node (lf 3288473613) (lf 139646432673797) (lf 120956211675156) (lf 3288473613)) (node (lf 34638441930775) (lf 1117005965339246620) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 7600977392753112088630) (lf 1794139) (lf 1794139)) (node (lf 8120901689) (lf 137999447212064) (lf 8120901689) (lf 8120901689))) (node (node (lf 14563877015) (lf 15436128358) (lf 990893083829141536) (lf 14563877015)) (node (lf 12617973936) (lf 1135009369000722476) (lf 12617973936) (lf 12617973936)) (node (lf 53332689952801) (lf 9298140900131284402234) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326217) (lf 124807723745348) (lf 3326217) (lf 3326217))) (node (node (lf 15100813465) (lf 1117005966212005966) (lf 999895880608235568) (lf 15100813465)) (node (lf 5167996939) (lf 8264979110216524578862) (lf 5167996939) (lf 5167996939)) (node (lf 16712016041) (lf 981902372551442516) (lf 16712016041) (lf 16712016041)) (node (lf 3391803) (lf 720652911562194956) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646725) (lf 3252619) (lf 6125012668180596998164) (lf 1646725)) (node (lf 90673421238057828838834188) (lf 12482723868) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232775721031) (lf 119860592590926) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056439) (lf 138003474382860) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 123154362794028) (lf 738672806421889046) (lf 1812127763)) (node (lf 1107986125593821334) (lf 1008926169741606940) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956382669815962) (lf 1135007169977679926) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1040507) (lf 1022435873675477028) (lf 1040507) (lf 1040507))) (node (node (lf 12550627475) (lf 963870381587218437) (lf 8191246169420499304480) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 136347495596076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 9298086866831360507980) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 120960775381080) (lf 3227927) (lf 3227927))) (node (node (lf 10773348923201055662084) (lf 136348368306260) (lf 891816085010497596) (lf 10773348923201055662084)) (node (lf 12249124497688531386436) (lf 9298086850338686091310) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941675) (lf 1117019159478976596) (lf 1941675) (lf 1941675)) (node (lf 3375437) (lf 846753701128798220) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1044956069225103372) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1026940570734198874) (lf 120959567183934) (lf 8486285992611741450374)) (node (lf 52232238784527) (lf 9298167915131978907694) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941709) (lf 9298276023513268551766) (lf 1941709) (lf 1941709))) (node (node (lf 13624369291) (lf 3473791) (lf 6789140490831622602772) (lf 13624369291)) (node (lf 1071953480082833550) (lf 1035927976698888220) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 135804653068439) (lf 139652339056726) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549861) (lf 1022439171136667668) (lf 16980549861) (lf 16980549861))) (node (node (lf 10201768068) (lf 1135002772669693998) (lf 7969714100451206758426) (lf 10201768068)) (node (lf 94905178124558541550600218) (lf 963865983540641836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364451407) (lf 9371981917422762115126) (lf 69825364451407) (lf 69825364451407)) (node (lf 115457101795695841518534718) (lf 1022424879901212728) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805797015) (lf 1008908580172857402) (lf 1044925280483262500) (lf 10805797015)) (node (lf 127008023109831) (lf 100067235512366) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 963883575726997582) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260711) (lf 6124985642184786214924) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1351813) (lf 3375461) (lf 990888684574605326) (lf 1351813)) (node (lf 15637749927) (lf 1144039658134208517) (lf 8191327255104513048646) (lf 15637749927)) (node (lf 8781650092016033906830) (lf 125356540198966) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 9298185957018279116896) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 113254932381701) (lf 990893083023835156) (lf 11745239183)) (node (lf 3959840803) (lf 1008918473160097820) (lf 3959840803) (lf 3959840803)) (node (lf 136904298930391) (lf 136354877866086) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130743) (lf 1022408385213284378) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214797335) (lf 14362386518) (lf 999883785980330010) (lf 2214797335)) (node (lf 16980091067) (lf 16643981356) (lf 16980091067) (lf 16980091067)) (node (lf 140202699612367) (lf 981886979388637242) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260675) (lf 1044959920737026108) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 1135019265209892940) (lf 120957419634726) (lf 1318945)) (node (lf 7047159881) (lf 7896026214343152943150) (lf 7047159881) (lf 7047159881)) (node (lf 13282196222757233557544) (lf 9150566958536455831630) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3309875) (lf 6936669403027247153164) (lf 3309875) (lf 3309875)))) (node (node (node (lf 598033) (lf 3441003) (lf 6051207677487115059220) (lf 598033)) (node (lf 12550758563) (lf 113254932512796) (lf 12550758563) (lf 12550758563)) (node (lf 14698569875) (lf 113263388508236) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 747674510601535500) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 360453) (lf 8191246162823429537812) (lf 5436219409)) (node (lf 34638307581975) (lf 119852807913500) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388194831515674) (lf 8265060179407863906358) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905775325369) (lf 1022435873407041568) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416458905) (lf 16644104312) (lf 846764696245076000) (lf 12416458905)) (node (lf 103366442483872) (lf 1117004865827602476) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510288929) (lf 9298167921729048674362) (lf 6510288929) (lf 6510288929)) (node (lf 3326221) (lf 1044959921273897028) (lf 3326221) (lf 3326221))) (node (node (lf 3422904355) (lf 1144027563506122757) (lf 8191201146618365050936) (lf 3422904355)) (node (lf 13758980291) (lf 9371783754641110941742) (lf 13758980291) (lf 13758980291)) (node (lf 892971) (lf 1144031961552699476) (lf 892971) (lf 892971)) (node (lf 3522875) (lf 8560009903114404757516) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384601) (lf 3449251) (lf 693635710636474388) (lf 1384601)) (node (lf 26941189316623) (lf 14362001436) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038939215151174) (lf 136353267253326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 1130504671069667342) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 139646432804869) (lf 8191147084731138834454) (lf 12013707411)) (node (lf 11511308765289750265880) (lf 1026943867054456860) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139103322218701) (lf 8486466144289054965814) (lf 139103322218701) (lf 139103322218701)) (node (lf 2089211) (lf 1130506871703568422) (lf 2089211) (lf 2089211))) (node (node (lf 14698373275) (lf 981884783385329718) (lf 990910676015448096) (lf 14698373275)) (node (lf 918844288368394372) (lf 1008923970718318636) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 1117004865827668044) (lf 1892579) (lf 1892579)) (node (lf 3277083) (lf 999917872787210328) (lf 3277083) (lf 3277083))) (node (node (lf 1026913085091496068) (lf 139646903238740) (lf 999902477678002236) (lf 1026913085091496068)) (node (lf 12249124497688531337228) (lf 1008901980485746734) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958059) (lf 1144050653250650196) (lf 1958059) (lf 1958059)) (node (lf 3359055) (lf 882782497342472204) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p32883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x257498d932f198a1cb465886530c9a08ec15b821f043a171c042934183ae0c141ac532da65a17b299fc82b10b6136433285eca6374c6c59f533b8e96216c2f6531b8dee09ac4af86530c9a08ec99f821f0b8232e2964cca707b2147c59f86f726760cd49648cb90c264d0430e8cc50d2a1c1c444874b10564c6a9a1c5330ae14d06653862f07b22cfc9648cb926761bdc1358653267f184c2ba8335067e0ac46628bb30d2a093c99ec7070bda222444c885aa593329c31783d90a3e1bdc381820312be186c99e8cbf259215dc356833302ce4cfc2db859f10921d0c41684dca67f186c135864ca67b186c135933ca677329c1ec851f167e1c0c4af9337267e4cec65c832b259315f433a82c524d64b2411f8596a6774ccc6628703065e059c99d53378e061bdc30e861b198a32e499b832f02ce137299fcca707b2147c59f826b2666331499c8167267632e499ec5c10c994cee37b933709b94ce6381832ea66f1a54309882b0e9622249918706a66b0ac41ad53338e061c3c998c67506554cbe95c8cb90aea184c64785ed08a64cb643184d90e931d24419532b911a20b2994c3ed264d060604f8181264f0fac018532587c60f7c018529ba53620b2991c33d15114bd697a889ca6430b14199531f8b02160c018531d88ae14f427b47fb90d21fea93fc4ff24fd4c6e9348c8ea63315f434f86210b2d4c5e063931584b60a72989c6cb026e0bc2939c50d0a3e14846538c9b02fe49ca988c24f167d1f5e2bb85ed10ba1d0c3d6884911360a3c2d084250e3d10862bb87d70fb61d0c3a387ad1092218414784210b414c3e34484aa884310842f6530d858a2072135c26b047e08ec2f78656a617167c3d7c7af25eb21fc425527184a60a1a135c26b0c762eca40ec5ff0bf60cfc195426b84d618dc66346a3a4e217b2219c38d0b4109b64268869103909ae13c86a3194e4bd40f4895f12ba09ac286851f0a3a144c63f8c9b196218fc11181370d9607540dd82f10866030418284a9097a0212135c26b0c7231fa135c6a3194e0f6437c92f503d2078431382030c6a32fc2bb86ad167e093c135826d26123162977c71f25de0a1a984c6f90c4e17fc2fd833f066633140b3861709ba4c1e2f68831260721a4430426d866a4c0c544426b849e189c9828c59068e1c7c44d889f0e861d1c42e87b10bda0a1c136826b23214c162ff85fb06554c0e37c8253068e05b4947d28f0e3d1a8e3518635197d4bfe15d831aa5fb094c15d83228d474bf435186ad0d66331c64d853b0bf61c9297ec59b25ea00bc4af92fd0a1a18ec31b86390446331c63f852119361b2c22b8137260212941e183a2a5fb4bf466286f50b3615dc97a81e90c4e080c4af863b0c6e18e45d98223198e31fc97f871f113a1d1442585a107124c0a97ec5770406189c97a81e925fa16841c4859b12be18ec31c822318fe4c0e1c68c9b2603115c365853d026e12aa97fc5ff0bf64bfa97ec6270bfe17ec4258745113a18ec31b8bb3198e1bdc97e871f25ff0d1c62c817f06654bf631c8c7f0c6e331c2fe85fb0a1a14642908cb1193613ec22b84eea5eb18ec97a52fb88a6323a97cc4d907f620ac44c87f6a5ef15a40dd52f592be18d410f52f39056226444452f190d21ec2977c7b110d2227a976c21d0c820882975c04f043a190496452e98f9e1d4e4338752a5cf0d8c1d141fd807e08e40fe52e5828a03c408981c50ed6221c3c452e388ae13c2970c0d503814b7e08080ff0d15047e01e811ea4b31b2492c52dd8cfa1a2425052db890e123c34552d9807a056c04252d783c207ea0fec1e103f9495e028836907ba0e82216c42d24ae0e941b1840ca4af0f04206442d885a495a96ac16307964b4a005c63f07ba182a000c00b000211941ba52d3809e08f4042411981fa056c08c52d187c2182a967c051078a0212966c0fd02314b2e01d80aa8f27221c3c952c7809e4b1a964c239009e078411052c78442006404252c5809e08ec11147ef910a1fba961c6ff0d724af2960c74b11121c1a95fc6f50faa1f743a58749111220cc26d84dd0cb6177438352bd8c8a1c8a945c6fb07aa05b4945874b0faa20ac95dc3210cd2137a945c7810fee4a2c0cc52b98dfa188434f870ea56f0c2c1868084a56b0c1c1ac52b38d2e1bdc35784510bb7176c38388890e961f54435831b0bd219aa2edc5db0bbe4ac6335831b255f21bc43f87d8a55b03ec08e52ab86e61a6405185750b1a21043a287a58f4a1fe4954d2750bd60ff2953c07909994a9622884af08fd4a8e323843ea54305e40be8030a53f22643ea529d839a04bc0dd529b8e86226a94cc13703794a5e22183d107f54a5635e86eca5271a2427b529184be098492dd25b09ed49d630c9274a51f49e418f528d8e060cfc38785f706554a2e2b083faa513189428152878afa1652942c77710ee1d8a941c6cb0d154a0638083e109e949fe3128712a4fb1c0422b853907ce13ba93dc70108ae14e41f384f6a4f3226c93bc88d0fad49d60518276a4e7115c27b5271911a2172937c6ff0e4d49b615d8320a4d70b141658220a4d31be4933c45309b149961b183c10d3a0e0a44bc899112d498e3a488a0a4c30244057525f89ea1a24198525d89ea496e22e845f006149662bf8641043616d292bc369075149563628728a4a714541e8838d084d494612982511649) (ReplayFast.packedGroup 6 0x4a4c65380ab03021c0c4ae82e304d631b40519373201201e403d81d9015e0d74130809126420c3a135d1d70df2187c64786530d2e189c13586390c761c1c8e08c7f1766222413d83d90e964cfa171cb3f0c2e2a2419a86f905460d4415891711766093c64786970e0e2224448874b0e8e20ac3d382e3030e09d29b9c3f1014602c4804534d95124d34415874b11124a4c65384a9198a2cfc30b86f9067a4d94383534d83024a4c65384a9198a2cfc9b88cc70e060b8c5448167067a0cbc19691ff269a2eca9b8c70325f54d8633e832a85c71be417144a9a526329c055818126da13fc9b08a8918da323c41583d50e961fdc19f92b9197218441b984a907f94dbe31d8652a6db0cfc998536b90c217b2390c6370e414cc638187130e2217dc998529382fe4a4a9b4c2b10c760a629b3c4fb0e2219cc27752938e064d9c13083ed25254d9e4ae895f264e1c0c19987030c12097c92d53278e061a2416582cd264e13da9b2c697191d222e3a1888aa6c70b1498953618df213fc6368c8f07aa499a197c70304b60cba9afc25b0c154d76063843aa6b32264415532f873e4962988c61d25d318e4326529180ca4ba418040ab815618242fe8cb10e061c9c6639311196202ac2fe87030e4e331c2fa895f12ba05fc0bb872d198a0cfc38986090bea1c0c195867505961c3c9928506815732c4055826102f64a44663870326234d5419752918e060ccc33e8724815702ac3819291198e4bee31b8726a52332c43d89352a27f187430547b1867e0d56381832b0cea0ca630e870e85131c0c162832a815732c49488ca70e0609342fb85ff04b62cfc5d980ab02ce0c9c194835518864954663872d198a059c6589291194e1c0c92a8cc70c621d1437c8181265e0f646478c7f08a6136c41687430f5a20643d882030876194c05982a305111ec621b82f71936048435784af09011d16381866d0e1d0d565d9870306aa1c9c66343558df2060431886b106921c7c44d8743105a0b8e97d84da8157096c5d99291194e1be40c09311198e18c49ac935b18861ac41a4871f113a227c3a287470f861ec412d8bb32622331c9ad8c4306921ac4318824d03021c0c19682b923fe44fc4ae82e303a202ac544818f20110b8e0db81b9024202cc171828b05f20a8c1aa535b8e060b141965359a622331c9aa8cb0a62317fc9885355867e4d4e3968cc4a69b0b14267c3491885132e2658081099d4b9619f8504a5231c0c4af895d02fe13dc344929124e71c0c199418192be257428681810c12097c130934d198e49cc658851325ca329a939c181269a331c130825f0c1217fc286870312be257493981d518fe4b94653851d19364d540db813326a54d569a68cc712ba257c28681810c12097c13092e5194e147464d870324e631fc2ff817726a700c41cc8434a5cb1c0c972534d830217fc9a652e582fe496a0c0d2e50302331c9a6c50d26231c0c39352e5a5ca326c0c08cc70a1a1c0c2fe864318fe146c653817f25274a4c19952e58302331c28687030d861c92108c70302fe4c720c0c70303020ccc9a98c7f0c72084221bc6cb026e0bda108c2110e060604199895f12ba05ec0bb931f0c1610dc30f8c6c886f1c0c286818106664d4c63f821102fe329c1ea8437086912a60518b3e886f1c0c286818106664d5464d935318fe08440bd8177086e25744af931f0c1618341c48393073e32fc21d80c701822ecc2548c430d964c4c17b830525a512a631486ad0aee1bdc9a685a110921d0c42e93110bd910de0d5843a84231c0c0c0833326a631fc9aa8c9b0a1a0f9c6538513196208442548495086d12a6381818106664d4c63f850d26aa326c1f38ca70a2632c4108842f03761c0c0c0833326a631fc1f38ca70a2607546584437833e15c2108c703066617f41088437094712a433d84a284230f9c6538703066625744af817726ae18042fe83cf02ce1bdc26084bd191e114c26f882d0e861eb49ad92e5091610f405980c701822ecc04293591886084417b53598c6218042fe9358a6b71b1c3658cbf188618a421e80b3018e2ecc9acc349269a4c4414752e58bfa12ac21bc1ab087906064af895d05960b3421b818126ae329c28f8c7e886f1c0c21b927318fd10de972868926b2326c16682cb0cfa14344af895d02f600c41cc84ab035610da972c68926b2326c1628c43059a0b2c33e850d0e06257c4ae895b09ee329c2898cb126b600c41cc92dd0956130408d8437018e06945d98349086a09ac31f8cbf040e452c89490a9030a4b929adc7030a1a1a2427b8ca70a2632c406281d503714d6628687030a3a4d5427b8ca6a6af0fa41f28030a6a7147c9a953558a3a4d4e0bf8ca6a6a315dc2d0534d8406081c9a68cbea69f15fc31f934d873e1b1c2da418187d60fb4304870312be25740c08031059a0cca9a4c6c30e414c6e65386f726364d169a28cc4a6374c6c653933726914d2e32c85eca66f185c37b861b19721a5499f874b11121c1c19a9336a69309ac329861726364b2463f8ca70dee1c0c135895f054608ec15893470c160f74636933f0e961e8c991827501462a229a3c57f0b06087a9a2c33f265d4c6e9648c7f0c12096c12f85f70e0609ac4af931b0ca6193411d821f043a16b41628439086a06bc19652c9994e4b2412685f704b6097c31783d90a3e2cfc37b826b12be)) (q (ReplayFast.packedGroup 6 0x287e5168a2f01092466380891b0e06269448c8347097e3d3c28e8a0f141a4d5248dca21143e4d5248cc2b1123624649aa49a5934a26849aa4f4f9ea2158c7a7537f8bf64df61a68652a6f749dc3e0475380ca1d4c4135377a6ee1d429bcc44d104a4dde43b8808a6e70d3432746078c0e17ec969808526d3012c15053618ec61e5643b8794a66f29045218084a4c319dc2fd866f0b96193c1a686ea9d9b0d8c1d24ecb913e21349944ec582c60212717c2b106b92e463818d650e0238bc37f8e4b066a1bcc3418677160e05b45c88ec51c2a14744198ecd068a0d1c68b8c23060e0ac417881a706b93b165c887011c5e1c0c6b28b0702da1bfc72586831d8a0d1468b8307262520ce357851d08aa136c419883d0fba228418f85e50e3d2e46765926117221c0471786ff1c9618142fd8f510a3e10ec6e54b91972219dc2fd866f266e158c329834d0dd94cde3808504a4c31c0471786ff1c961a0433b81af03563d44289851d1c7e385425f84a49d971c0c6b286ff1c961a0c33b86070bf60d141a38d1718460c1c158829d03560bc25c8c7011c5e1c0c6b28b0702da1bfc72586070bf62e4471f85131f0e3b2c7a78347184606bc99b4b91947a28ec9b08b909cef147c6db4b918e0238bc3818d65160e05b46ca8ecb14762e4405192611ced4d8630285fb0ca6193420982490baa039c04284c903ae15ca9aac2b7056a02129a6c63b05394d2e18f932d09c14d1616682cb26494af637f92bca65b1f7c3f2883486671bfc360863d0e450956128825503e102ae055932c83034d8439140ab866631640c08cc701564d1429b8cb0903721fc40d5345a68a329c37c833318b20604663860d0bee17cc2f7861f0c3631b465c872307aa1a5433e86c30656326c19a932325e61c1a9a2c33318b20604663854301550cce199932d8c3a331295dc6fb02da4aea981c7e50fbd0cce1998b3e909b21a4426485b8a6e49ba199c3331132222419c86fb0c1a186c65c86950e0d1c9e2f693030fb50cce19c87d50666329c3938cc70622216c1a3932d17654cde158829ca65b1c143968cb125ff0ac40ea92c986820d6a42dc3390faa0ccc6538727198e4b243ea86fb04a20ce418f81670666329c18885f50be613dc22e8c8f0e0a257430f861b18da32e41c2834106e647d2415c6fb068a4bfa393c2510a864cdc9968c42866720ac37d85f30bde0ccc66387270a8e14dc2a48c9b196231fc1ec93228667094437d934510b6183438d861f0c3631b465c83d506654d1642d882b0faa094419c86fb0c1a0c6c33486670c3e31b41ea85ed0e32136299fc39f0b5d4cde37d85f50be617bc936816709ee19ec394532d8be617bc92a532388aa143c26c47ff91321ffa0c0c1812646331405592c98e5a14b465844338aee10ca0c0c1811766096c9968c7f25924da2996d323198a02ac396853519614ca61c6859ca64706045d987b184b61ec2990c1af05414a5e30c80a3252d4c6e051837307f94c263819320a4bb0b14982474387920212199c5750bd909ae31a860a830309ac31886f703020ccc62186b10e3e226c3a1882d24b9497e38187450662497c16582cd2651497637b925d19620604381872d198a0cfc1948675065a323c0b3817f194e114c26d525d8156060429a852d0a6631fc6538c9b07b2115426c477d910a1df23a5c78d0e8f1d4c03247458e06182412f826124b9168643b87cc866709ac31886f703020ccc144935b0c12059c0bf8747194e326c22a86af09b64a6c38f43338c620cfc6628b3f049e0cca135c349188618c437b80ab030209ac12685f70bfe182412f8261167e1d1c64d86af0e96329c22a85a10e8a32c429a8c7f07b20ccc9a24745858a02ac9aa935b035a0bdc3968745198916863a58ca70dee02ac0c0895f12ba080c964931b18fe179c29a8cb126aa4d6c0b38177035e136c0188439105a0e241cd8743197e21242d0474b815614b40bf8cb126aa4d6a3a3c2c50156084421b8545259231fa199c6f7015606043968617264632c429a852d0a6631fc6538c9b07b2115499f84d90e9620c444487470e0e21849a5426b8692310c16286310dee02ac0c0870305120ccc19f816702fe06b46628b3f194e1cb430b824f196214d463f83d92592137417b88310d921d1c65f88610aee17b2055c26b01564a4e0ea856e905320a43e8c83b0fa112a622a848084d74a4c38192fb198e09ac5d9825b0c760ac414c92c918fe1954329823f0bea186c21a83c505c716b42ec426b8e064bec663826b269a2cfc9498ca70302093c1a48c43058a0b8c31c863518fe32fc1ec857726110b8e055826b0e064bec66381d50692310c162934d09524a4c4af895d05c64cb499b8c6d0c3e194c1a682b5056e0bc40978084a66f1c0c97d8cc70c624d3459f824f0952331430b8a89066a4a4c653818107aa4ddc15186530bee4cda996c26b0e064bec6638349188618c459f824f0952331430b9293194e1be40c086cb0d92326c65f84550aee4dcc63683d526594dce135870325f6331c1a48c430d921b2c33c80ab252612a49a681d505c60b143188b3f049e09e40c0895f0c3e4dcc329823b2636087c1e781e70c154dde37c83d501464cfc13a93758e961e8a9b9c61f0ae2194c268834d02ae0bb2171c5710796142413dc61f0c9909ae2548cc5269a2cfc30b8a89066a) (ReplayFast.packedGroup 6 0xd72425c03f0082461c8d985872359210e31a85b08e43151c39047cd8d721eb631b87228de718ec158864e8d030c1c35f86ea8b2b15f42ca4605860e0b1417745958d3a172c2ca45fb90d2210a159c2b30076010451d85c50b6e24642ba87010dfe1bcc30285fb0e06194c20886810c1e1a543d6899711e226d44ff89f313d20ce4128862907aa4cf23d6c9350d2a183c01d803f008215d437983730b1239b4778884110fe223c383826f11c11a061518575144a29544d58a47137e1ab431482b10c220f5447d891d04a20d1c2f6885f10c2217443f8869111a212c44f87ad1cfe1c7c14583890a3e02cc21c89da856728ec2eb8919134a1c0433b85fb0cde0acc3298681122a1f3415b9355256e1bb42648e829d1714d42b84e838a0a3b9273fc6290b391d4643b875100c939ee40681c30fc61e3a4cac44b12e34ddc03247cd92e2246451d82b30d0217ec32985c50bae16dc4d286770cde1b3415b9355256e04ec37684ad098a13244ca87cd0e02141479349958b0a08023e6c701132a158406e87cd1cf6112c40588670f1a072273dc3af076a3bcc7668ef08f9b15d438086ff0f9a0ebc64b8cb5194232bc22a86290a3a09b23e6c23108961f344044db3908221fc4474a1582aa02124b8c419123228ec15986810bf6194c2e28585134a1c0437f86770c0a19bc15882b726aa4adc37684c509920e9c2a58f4f12e23dcc20e8e8b019200a40478383082214047c34a0f891a12540dd49dd829a157c1db899d8392285425c49159c7a2454376482190421dce4428772932b14147b74987899202124bdc84d106125c638086ff1ed124560af8db28d0317ec32985c50b6e15d4340834d12290b7631586b52652212416e886d911a21b433549158c0a012c2fd80510872013c02687010dfe1a0c33b866f0dda0bcc48a89711d523a9416a8eae92e3181402585fb00a210e437f870312e2278c4ca834512f60b6478e497b809e3c0a4b8c971009e012c4bd82d91e1a107473d497b9e46107473f497180a2013c79082d91e112456256898f12fe261c4b886290a3e4e0425f897b08aa0e3413646818c0a012c2fd80510872013c02686830cee1a0417989151e623c647418eff1e5a3aac16c8959883a25c248ac70313b91a062e286e70d0201340288677094e0c1c1588959122a283c4ce8f351e5a11ec7554a0f8e0624c24eec931133b0ce44724915809e1bfc3818a19133a25ec5078914904727743bb4115a70e0454411876b910e1daa412c82510ee1e2c0e44f698a963d3c7b45387876e12ea9c2c7590e9d4e0e3c581caa7032604396898ea6ff1ee43e6c8770f9a0c0299bc9250e5a245a933c0ef024d3d3e37f8f4f24c3498428785110a2636e2930d2611b8e146c70952618a3a147c6d84f4f8e021bfc7a78e2b1ea336ec2908e029e9f1c0437f8f3d1e8b382c28a8dc29e7b145c28c8dae856717ec15986529e73391c714851d1c211f0e43f87c290df21fc437866a9d9721dc4124e778f0e1d8644287609a1f070c50ac82513bb21dc3c546078c0e39dc70446078a3a14846e042b39476269433b866f13ba1bb418685d70cee19bc3768a150566181a50ac5c50cee19bc3768a150e060c1c9aa92c5135a292448f898d141f0d1c5074b91909a1f6a50ac6ff14ae0c349aa49dd9476175c4ee89a50dfe295c71e8a151c8e1c0c6b686e70d0619dc15b808502ae0ac46178b9105e228f61a18d2484db1acc23f826d0b3928564d286ff13ba295c264935493bb28ec37385c50bae16dc48c8575134a1c0430285fb147a132425f8f39142a4d5435786f30c0a17ec381804b009e01444d68a491a1e10e4314871f1d9627723acc8870eb1285650a93549e73143479c851d0a3e28546db808501c610ea79cc50d144e3824042852101c610ec6e04a3d8e021c0c51e8e291aae289c79c4a3d94761b9c2e289a5147a390c79e84c502ae384428e86ad0c521c0c6af82a30de61a0c33b82b1171a307c128834725de080c10382f31a253cf651a9354947b28ec37385c5134a1bcc34186770c0a17ec3818a3d26aa28ec2e287030bf6181433b86830de61b9c51e8f39134a175c71e81570e060ac45ee8b910d0619dc381834905e2335279cca3b134a1b9c2e286830cee3ce49aa815705e20ac49624f398bae38f43738d0f172138f60b08db381d20212687c6830cee0d141a382ef05622f2a60ec345068e2f2a5c8cf450ac23b5a51ec513009a012c0278051135a292417984390c521ab44c689dd068a0f6438f889b111a20b493389fa947717ec3264a2d925a0ce44704a0f840e3c0a48cc5fb123228362e5864c923324644d2c5fb12371754326491992322e4415b895312a24ada48cc9a5123228b433786770dd6175c2ea86ed1722246c51d8a3d26a9246e38086ff056e246c99b872d143e12fc79c85631e7a14745078a0d01092e462fd8652934b28b433786770dd617545c885fb0e0626943294b9199760cec5424a2d9722172c5164b918cee19bc37481630dd528b665d830d0cee19bc37684c90dfe32f43968cac923349845c8937f0cee19bc37686eb0b8a17542eb85fb0ca628b43968918945f144c7024a2d8dfe32f2510c51d0a3e36ca48cc3350de61a0c33b87030562246426484c502ae356c71e8c1d1c1a0bc46f486ad068e114468786970576176a48cc2b71232))) (q (q (ReplayFast.packedGroup 6 0xc7e37d831e8b1315d42c44113806a044a2cec5770b3907ce01b81f283eb00dc0fa41f1806e07c21bbc03906ed0dd601c8374815300cc05440a580660292053c033014d04a60228128824f0114093412b808a04aa092c045024902d602180b48173010c05c40b7808602da05dc0430175082e023820a841b011c1064209808e082208bc035022d07de01b81f6841f011c10748558df649b21c7c049071d167e2bb859e8f7f22643df48479132211a40bc899102d004e43380128fd7219c3f5479f90ce1e7a41ec86710a91eee43387ba8ecb219c3b2480b90ce202a3f9c8670fe51fa643b87e88f3b21dc3ce477790ee1dda3b6c8770ed91fc643b87f0903f20f440f4815907a20523fec83d0ff91e1641e878490cb21a49b5484190fe21f2408c87f10211fb643f88408fc71f8c3f648598fc62162406c7e3101920ee3f188ac8feb1f8c3fa42c390760b0a42bc83b10ad1f8641d87e08f7b20ec3de47a190761e823cbc83b0f2d1cf6443873c8fcf221c3f3473b910a1cea41bc885106d1e6644287988cd721d4335486390e619aa42fc8710cd51efe435866a8bdb21942f6475790c617b23aac85f0bd90b0e3df82c280cb1d5c032474f8eaa01923a6c74f00c91cfe3a6806480271cfc00947418e82004a39ec73d00251f961a386310dee05b4129928e8fbf1f7c3f288a30e3d20b644d888d105a138218dc6fb06350c8e37d8322863b1bec18e43218df60c8238fc6f70e3d137637c84dc89c31be427044d98df2136226dc6f909b5137e37c84de8b1715d42c5458d8aea16321b4c05106d1437e2c090de8f9b1bfc3e647ad8dfe1eb2421c57f10854e1e30f8eae9e33187c78c42b38dfa0aca97dc6ff25f50ca637e8328a6931bfc9a452eb84724baa976c04f25d94e1607392caa5cf014497353178c8e4c5a93fc6fd24fd4c76380931ca5c71c049714119807a0462966c03d25994dde04892ca843b013c10e421f809e087a110c04f044108960278224874b01441d243a980a20ea21d1c05107450e8602883a0874f01441d347258dfe1c92391c6ff0e451ca637f8728a4ab1bfc92a4223809e088a279c70109e513c638084f089ef1c0427b44ef8e0213ba27ac70109e91c4637e8710815f00ec05741ed8b0607b21b5c58106d5047601e811c8193012c06445b58afe16d2956c03d255904e60268138815b00ec05640b1807602c208dc03d0235165e2be85968b6715fc2d945b18afe16c22d7c57f0b5d07ee01f81fa840300fc10041ff807e07fa1c0c04107010dfe020837e870b01041c2438380820e0a1c3c041070d0cae381832a865b1c0c19643318e060cc22ccc57d0b311c4e37e87128e1f1bf4387470d8dfa1c32960c6f52581489e37a92269ee700fc7b945958c3616529a3c04f268d499602092648e771cec0095375875e265204dc09b0c154cfe301826104be1a2c931c45908b600c2903d20722be156c8b052078ac2157c9034115829200e408a48058c52167a214c6f70c5e10a438f926310090da61b483a2a61719c433c86e88537012c027829a9dcb15fc10d8ee4a5831be437d8d56a55f1a742e586e8a4d70b1421b52278df21bdc71d51b38d7a18e42bf85c5267d46b602884a2887b0214967804b0879461e92791a10b0e48ea88ac6bd094a19cc37646f18a32144c6e046ef8dde19b43785113930e15ca871d00721ae06448b750df87860f1c1b54987898e261a846c18503223f1a845c15702aa1bb2814c4c90ae13f4e31c8fcd87ba10ea7dfc4c509453e1e874819120390c2635f85d706121baa7b9c06d004207fa7b7d02521a610748684a2da1c640a420e90de90c34124913841d24411f56026804f05ed09ae31c891a80cf01dc03a806700e201cc4b1826b0de617144308a2d0fa93cd637a8f6e8fab09ac4b18f3500e201d403986f30b8a01dc9638067056218ec43092c3053209344968969124e20ac3ea889911123dca79ac07700ea019c038807304d60ac437985c510c20c1c7b44861856218ec12d8299258e49ac35f830726120bc40cf835c8f5f15dc31686b51e6909ae15989630f5e1bd40208595002a006451687cd120e254449689690aea183c12983470c62098c7b98891111221a444c88610faa17b418d83cf057209ac415892711e31afc478426b80ce006403a934704d6087a7b9c0410b2a3cb44a84f6fa5821f527b4c34106ad3d3e0ea835c9e6b081c2cf4f31a6ea1f52791c67309161bb23d7c06700ea0064791821d1e4e01042ca87cd124e019c03a8019043a00ec01f804111c225a4358890712a2255c318824f069215d410391b923123f8c2c382690b3e1ebc1434f2d8d2a183c383c6f50e0d3c9e2bf8ee49e471afc16288f1043e3c862e28f1d8c6a19323d3c8690f4d3c6601d8041082d3c361ec92689e13062c75d4f03a22a42340c58fce9dff18e421e4ef38c5a1ad410384209de3444c7e6818b21153b962e286bb10853b36755820305460a1a757c6390ca53aae2e28ea98c6a193a752c4550a3a136a741ce832401200e43488029d07161c8fa4e6d807a00ec02090cf22ce06447ff4a4794763f4c0c59118947706140c88fbe822b119408a49ff859e1a2a4dfc6fb04a60d0c18d49b58bfe194a4d2d2f10fb52476957866a851b18b435a820726160a323d5c8990f5524669c2806491e30c1c177485d860e) (ReplayFast.packedGroup 6 0x18c2c2859129020fc4054875b0ebe1e5440681f303b6003400881dd2296014c2a6916b04161112029d47922da1cec1d58ed51dae014c26690f109160baaa40c3ab06fe51fe1b185c3a2d20ebc8b542eb899a135424b85c30d160bac110547d8d9a1b9c180915480a751e48b6873b00c2018c1d584cd09aa11cc36686e70b86014c8aa82210f920b4417f547b8b260e0a39dc73b22da51e61dd916aa8eb0244056473b80c60eac0ab816321e24554a3a947922d60ebc1da83bd22d2459c8b99253073616b42cd914b05b20e0c2c28593228e07740fa820d0f321e42029c06100b6014c3b9873b025207741688221229551e6a3a916b28ef0eac1d783b522d24f4c8b35475875651d48b583af076a45a48b3836306fd51d68b5947507ba51bc8b3815700d601cc1d58ed51dae0ebc1de916922e61224249848d06c651c430f868b0c723f4c305809903d600c408481b6a8eb51bc8b3847302ae43c40ae909301de058c8aa806100c60eac8b583af077a45a48b9836325ce0e0c2d685850b26452c8a382d903ba04a40fa87970ef551ce0fd8596a8df0ed48b545a98112018402f8473092a43c405b87630eee049c43980ed28dd1106373835c84170eac20c8ed51dae0ebc22083bb077a45a48b6917300a24b9c1b183a10b5211cc2448495091a43c48b8841f206a51c4345820b28e606da2c7c58f070551ce020806100be025c08480c9006201e407180e103ca453c7ea914704d202a43ad877710e651be08d909284173b5c76a83af22d20eec8b683ab06c60e8424483bd22e64b9c2d494710d16125487884730b4a16b4028804100c2018c13c946f2236025c084803103b6096410582990f42038c124877b010a21cc0ae9092a8e316441c1546f875e45a41dd916d07560d8c1d0848d092a059c0db420b87560ebc1de916922e64b9c2cd85ad0416452aa36c6870cf20bcaa35c3e70a8213daa34c24103fd519e12181fe8e8701043a154658776157406e8994a8c714743f254618d5212cc287847e9c4b145c28e8e24a8bf0aec2ed545d81a2033c8a8444981ba034c818420f8456083a222c44500be1122a2dc74f10ae16faa2cc45508a2379aa2bccc70d26324aa2ad2630949514e35385daa8a31a24252428b84a60a2a929c3c124a5513e0ee81f0945f385c5178e0ca89b4a1c9e19252a5071c0c1629282a897057408f544984b64c22a23c0e501615116089876b0ee9510e31f860aa88303840585289a5121c3aa1fc6310e3d21f6221929710fa1ffc3fb543d84661d1aa1dc33f26b550e612d92bd0cfa49caa1bc33d274f1a5c9d35435865a4ce433e85ff0e45505e3089416a8670f541fe5431a6b21e02a17d33f065550b610d82f6a8570b1434554298ab60fdaa13c1ef06da166251dc6311475509631f86c7073e16ba9f7c6630e3d060619f93ef03021c3aa11c6c525795086183869b0dd9507e353886ea83b0b1c10f541b89ae1412a0cc45309b5505e1b9858ca82b0f64319842aa8274a6c26e5411a6ae182a982c72524de19f498253e187ba18fc9f0540f8bce1362a06c6b90e49502e1a2833b106705b4419540989621202a03c4b108cd501630a93a8a8071b1c2d854018aee1ad4437525b8c66496a3a5c261267107063a581c0a7ff020c03f84d4a7fb15dc35a93c0a7f717a49e053f985760c729fbd2bf06394fd60728410a7e708f411153f18b6e165a0c0c5ef0bee06029f7c66d0cea4c1439153c988a24f229f6c62307054fae128831ea7d31144233497192e2111a9f3c09325954f960af8084a6530f8499453e38f0a06629f0c39f08694f7e345836706fd4f76360863d8c7a1ca29edc5fb0b114f6601382cea7af1d2426d53d583ca07ea9e9c36307414f4630884af0d3211441b9846707ee1fec40953cf8d22115425893bea74313fc9d053cd879616ba05ec25d017a0a729e5c23f04394f26258847ea78f188434f870ca78b222c40c53c38c460df494353c18e92218a9d1c62127454efe1b992d6a77b1a6c97c83cb0dd94eee1e89322a77300b41d153b7853a0a7c12c8220a4d311542589269276b11fc40d882ea767056c08d53b184b60caa9d7c5b924db184493652d7a5ae3c8a9d6c4ff0add4eae44d932b1e454ea69798706a74f185c38353a5846e08b440253a38d3e4a1a9d0c6250e194e7e2fa870ca73b15a4377539b87ba10d29ccc6b90e510abe15782ad010921a61ea8868a72f191493753958b124e4e233881510894e46281870ca71f189427e870ca71b110c43e538b8d864af29c4c33f25714dd61f384fb09dd4dae312870ea6cf1894389534b88aa4cf61ea84d8a65313e427753238dea094c19d933ca5fb090410052f98d361baa977c3d909b14b5e23392bb902220ba955c74f0f7a0aaa947c45709dd49b61b98588a4cf094c191525b849e2192929c36307493c8e1ea92688faf18cc3eb42dd8aee0b72210c63308413a9602493749cff1bec9a54a3b8dee4bba456c6f925f1176e37a85da84db15dc136489987aa4aea419c6fb10652236380925a910f00fc96b428d8aee0a32442c6b326511bfe380936683031bfc0c0442d80a210b243fc619255521f63159252900b15dc40248778cf63c8a43ac193147521ce022926690e315dc73f47218dfe1c82435c6f71d49095601b825490d31be4991486786864bf2000c3b70001)) (q (ReplayFast.packedGroup 6 0x21249a855318d7a1aec1d2552f84961762a96c63f0b6154ae11880370296037475248298126025430544bb897620a418048878472221aa94c41d016d549e07092caaa4b00ec0728084aa47186c97455218a8213baa8fc0f102255476017839b043d50f601b8143008a0efca1e551b82ba046a953c07d254d546611481dd03e91fce12582430b2d000e3f9874700060e3aa8bc61f08290a4e04c82930191545614a821f004e0322a89c039076e1d1a7ccc08d016921d643a8f9903123e92a87d50f032a062472d546d809a013ca364e89819e3a22a88ce8f02923b7aa83c13d01de04927bad5071ebe0ed47ba4e9b829a051474d550f9d86061c733550d8afa160ca34550b878e0e0aa84c039006e3bbaa83c3bd07723d5aa6ad4d50326062474654d59d2a06147614e6f81aa03747374ac1958616e45604f71811e0322774c3c329a9154e2a98edf1dd2153c76e4553aa0e3dac2a98f70aa0f15742ab8f7caa0b058c1e184d4aa073b640c28ec6aa0306140788114a9ff21943ed83209d3f119474f54fd9d2e11947a054fb82b2047aa7cc127104212daa7bc0fd023953d63b080b4a9e715f42c19466a9e304fc09354ef809201147594ae395ca16e457154ed87961762a75c0c10875535e7718f6d0aba3de2a69d4d329ad53a619094e78bd6137aa72c57d0b06538e12281fea72b18441b99394a9c3536c76c54df9db2119476f54dd8a1e115426d54db8ac23d5aa6cc57d0b020e0aa6bcedd0ab63b7a42bc8570e9d53562bf8581091a0e92a69c55f0ac23daa45ac8b511720212a66c03d2999534633c868705e1533e0ad811e9ecf39d40c88e9c9ea31c549308f509d733d9c7be847b1d71533607e8091263d532e338870ca99320d4981831ca98f0f6426e54c58a3a144c6a454c39a8e145c6a842e3878a0b8a3a9c753096d53062f785f7053952fe1e184d085c708fc17154bd86c60e0aa5dc7eb104d52e61f3843aa96f08f4110546188aa5182a5ac695175d52ce165825f065552c62da93cb0b5d52be2cc8245250d47460ae92cca32b3ff48ca826923a152b6073841086f3187c1bc8410a957013402581bca95305fca52d3272949529e1f084f909e552960bf94a524e54c9e3449326a94b182412f82611119528e2b881d703b2527c2ea94a18caa0d4c377549fa56e02142eb86eea93b0f84277549b8b8a1932a4cc6c30f59525e35f82f0a80b50149a54657a6aa195632b85ef0ca922162bb8884a92b1a6c19447458d12138c276874524e5524e4238888a64f13dc1f6932685e7086417953838ea24e0a213c3d1084d5246108817f0c1249caa47c091267152360bf832ca9170cfc144400b8afe002aa44c5c50d0150ae381942aa90f0f8498e548587ce10d2a41c5272651520630e871288c3042c230547f8b823c72a3ec63710b551ee0e784c10ae151e631b9348a8ef1b4c233546f90ca217aa10c6bf2841510e0e98570a6c317ec418530f8ffa211292bc2450401453e1e48386a1ff0e3491050f19006109a81ac25114b13b5e364868a9cdb078410e47f58bae019c04247e38dc21b6c345412d8056009409694548f7b0a141044795874a0e8492b94428f2304e4083c107020a1a2a3b3c7f50ecd1db632082988ebf17bc2fe8410882f105c2fa840e880b102c202860a8ebb1f443b8475b82b2046a39dc155047a0ba418745c38066036439f45a98bee182420940018002029a2d2c6e70b27186c2ec458f88e611ec09c90fe85eb11941b0837485db119464542a78e9e1ef415342eb86ea1f8c3af420b824a003410441f38bde17f420940a98d9604dc987843680c71b24320821b0b61018617a867d05d900461d5916b075e0ed48b4916706c60dfc008914f00c245ac1da916701ce3f5407190350112082c1d7916928f245b439d80a903e6158c03141f3875651e48b68011229e01848b583b522ce0ef48b983af22d20d8c054858f01ce104c92b848d0add02a68b583af22d251e48b6873b075602a424684cc815300448a7806122d60ed48b380e71faa038c81a808904160ebc8b4947922da1cec031c0630b5251da031c011229e01848b583b522ce039c7ea80e3206a022410583bd22e60ebc8b4947922da1cec1ee843b0b4a16a4929406185d600448a7873b008245ac1d783bd22d245cc12492ce8023170c0088fd528f245b4054848d092a018c03041e58212024419281828173213442f406180223f5476b873b00760182054ced7054651e48b6873b07561104268406381c206ea030d2cf04960a8c1ae40119dae00448a383ab048a51bc8b3859328f600bc0ff405f82121a2a029c1e503fd004600881f32125004676b801104d201843ae914b03ba51bc8b38053206a022413f805f00c645ac10581f126c202e2029c73b00be018c1d5804b0e8607c43c887950ee61d6c8b583af22d20d8c1c1837f0ba60fc4029800701511d7639d83ab009e08fc042946f1cd90186134806100be1d74004800d014a1d6c3b681128ebb09a4030805f00c607c43cb87710eba044c00380a48023004476bd173077a45aa008c01105d751bc8b341f38e76047a008c26900c60eac0088007001245ac1d7916906c60e0c2c281f30f221e4c3b987cb28f245b4030806328fa014e1d5947922da1cec03084d108e6125409390f0802300441d5947f0705004603d826900be) (q (ReplayFast.packedGroup 6 0x13cab18c4512c6158f633984f4ac77062c7ed54fda9fa3d22b1cc6bb0b5d58de28d8f0cac6b0f4443253bb8c2a18cc9dd56338c662192b18c6b70bb558be0b695f4ac174a7c9ac845302da582ab16c18508d516d602780510b691e7e104879f0ef1517e355945e9cef39dc0e15445a88a0492b15c035007211baafdc5772bf527fe016802f13fd58a61f3935cac4f02fc075562580261de2987d30f2865588e12895f0ac43119c40a8862ac3f15dc3158864ac3b05b4b04961ba65a0c7ab0cc4570d15585e315933aac2b14b4a535613993e520c65556118a6604dc0db437b805e0deca57560f859200c2b06c887058e10dab05c4df0bd60c7aa03c451280d1e5e3498796ac1305b4af354e9a6b24a7ca74560780be060aa18d5e72862066a3f0d1cf2bc63fea3bdc7e10ef558168ee94cf2195580ead395e6ac031f6426f85e710dd57fe229816d2bfb57dcaf355fb8d6621ba3cbc5770d4e53123a0c7970e8157e6258846aabef1bec417883510de4c0c2f4832286ff0f1c1bf55f588a60f6426f50af87aa42ba92ac64524a950263549408abe70f7420952d18c3e4b42af8c0a30c3209d2896c3d107f942be98395e69fcf42bc896818b1fcd57be8658ffb0322458aaf6c61910c957ae0cb9162abd30f642704409a16244bc0c58fec8807100c204860aabcf114caf25131a262455c0c38feeabcb0f5426f40ad905202b2af1c0e7016157862f795df8bfa1032aeec8292709576e8a990b1030a44baaecd0bf2262062c7f755d780a20e7401855d5858a4c4c93595d3847a087a9e6c4d1297e4f32ae8d30709bd1db610d876ca85b1b24a164217842e00c2ae7c45309bd38e6026804b0375374e71c8dd30a363882ae6c689064a13d22d5c8870b56165aae5c4d102ae058c0305473a95e020c1e49472a98b1be4229886ca94b05fc29694a4890b1adc2bb838d298a218c16f881f0909572629a80c7037152be2cc94af03f5571e35286af1bb5571630f863907ba3f4c21a8e6d1ee210429aec64726b9570e12d927291330f7430f8fd31cda104a2f6c3d50bda219498188311131570604880ae8f8b094c15d820705c20a1c97887c4ab7f030477f55bd95ce35fc0518b76ab7716dcadcc2a30ca9117e27884f308be0fb4018445d88ba0fac27755b78c7214a421d55b58c3a1eb4ad9c66d0e1d53fe37d94feab6316e43d74ecd9d9a3c9aacdd25900c60f141d0548388ae520a37fc7130bea1bfaa47c6f70c62094c1a388650fb620c4191866909bd024e0578093291d564e64383d518c154ce0ea835a8faf1bdc3eb54c58aee54ca25dc14f09751fd62ea87f48b1f11dc2c7542f8e0650baa5dc3b72975000e0248002a8cb0534a3252698d5249a299fc703267d22b61ea88aca8ff188ca3f53e98d2e4fa276bd3471dad530ea6294c2825b01cc096544d8c46513296bc45325ad4efe34c93beaab30aecad84117828e045aa8fc1472a3d54a606995288b4f08fc2d3544f8452513aa8ac0e32a290bd61d882f48b4b0f2c2d2547b8a6651eaa21c535288518f6360863caaaf055cacd5527878a564aa90c24b2ab153d611f9556a97b0f9ca90437987be0de2442c62b110951c630d947ea8bb0f24a3853d381a65172224c0df08914e9635693a4a6eb14a49ba48058d5a2012439c13d10e521c635688708c0b1afc30248678df6219a3dac0d1055253d43da4e6d811e549a11cc2391cd905660ac92cc8527038c1494f71878252f2070c0e11ee14bae1e394d88be70f049e942b38be60aca0f0c1e125d54b9e1e092e6ab6309441a2831aab5f17349e155ad82da1372ad5d54b0b5d56a628f84dcab4f4cb419055a5a5361c7aad1c5cb0d3a1a02ad0c6c90b6918f62a3863cab3f0f2c26a4ec5848e3b12acec24103f5566e24b8138ab3321b43e082e0ab2f01140a18750ab2b1a742cb409b81c60324149809aab2716b41d155918bea10eaaadd55b0235563e0739376ab1b17fc304843eab171b9c1af558980460e0aac3c6bd09555616387850aab07027c04e860aab0318e41ee861f0c154dee15d82e526f60c6aa5dd4bb06e955fe1e883f6aafb1a6c9d0557b8ce619ec376487789461af443b84a0853f1d843b980b7000e049214bc29f0bfe0a5aabcc5370a8e36c2abbc5491a6955d62e286eea7db4fb4209440f881e104c31194bca47f0b1491f5573858a4ec2ab8c2b1269904060ac811b259a040427a556f81ca4dda91fc30705e1416682c9247083a48faab6c6350b5d55ae33d86730dd155a627a81a309dd559e1c685b904d94a3e29e928eaa770ed41b0841b2a7555963a3882709710d961bf954b06ca10d2a96c08300fe1332085c3a12a5a0e9202fc10b00bd029e04480cd014d558e3118596aac30f0c0425529811a54a20e0c1870066037409f81c0a5bf1b7c37292deaabf15a40b084d4aabb139c2824ed78056087410f82c91dad169e2d3863b043d556e01292caa97752ec25b555982c61b9c18755578b5a0882aaac8230391554e1e48382aaa30f141d2554f82c61b9c1e584d0aa9b0394965554b86c60f041bf5549878e1332aa3c0d907ea029aaa2c141046e0494aa1c2ff0fa31f443bd55418112033405b553f8b96186c327553d8ac2070aa9dc47d071d54e6321926eaa6f005c00f8084802b005400e8084aa6b01e403e84d4838301140e0553390da) (ReplayFast.packedGroup 6 0x55da6ddc3330d561a4c713949925f615dc701850d08a212c4431881f0a9211fc1c68dbaa64f02643669327295e0aec6af872b1ac252642658d4929cf12c4b5954af9a262a6c668833b2c162224a1b8b48a75f05b49b7d4e706454c9e6a882bb1a0d4016a7b811d059a0cb27a3c6fb04a21cf24a5c3e109fa4a3a39ec3d12bd91c8622884b11e8e21ba362c62f0e3e226c99596868b331a4c9d744a9847e088a235c2db10dd0f6e0bf853d264e524212bc6430a9249ba04cd6b90132522c19f85f72b660264b5c943b02ee0b143ea81672916097c130860904ae5adc352900508a61a4c4a48c97006212c428e886b105e204440d846708fe0db41c4928d0ce60daa12bd6b90d9a1b2c04c948b261a50ec162833f2762098412f87d5026e05dc98995d5060a2524090d2632bae129cacf85ae81330264629410f8d3e1664b0694ae81334014541816d0132114cb5c82d10d261b1465a86a5192e12c4435851d106220bc3a4884d1022206c2358467095211fc08783ad02420e241b095070eea1f9c420894712961a9437c84d70e4215d443782b9057e1cf41ed825726de1b246578b390c52598e3098756a6df1a9417882f705f2080c36c96ad0b6e55b46574721995a0ddc9e383f10a051b168028a8302da026422986c50e4a0ccc286854909b620bc40d8caf0d4e325cb318c7884bb0ac49c34099a00a2a0c0b684530df25ae43498721196a1a944a48099195a15d49b783351672094409b96c7106220bc41a884d10de4c0c15c831f086e0d1c1018bad2d5a097465756c782da114cafa960909b631e4b658c66a6df1a940b686cb0d9a0ca43398675026e4c4c21b96a5040614342a284db18f220c43a4862f109a2284b56871f195e0d1c10d8bac8133401437c8a830e4232d4229816d2d8e0cd4b5c8b3904a2188434f857d09ae1bf434993c70a0651fc1bd8caf013220bc41a883926060ae418f9313068e0d349b78bac813325344a484532bea136c63c850d2b024e1c7e98099069a583c98947218d961c82b6bc86f0e925b562f384deada3560c0c156cb8a1a5712b49d263094d401680296b719425a4cb5c96cb18a55b3e31c96811ee21032b49d6b90c3a5b3ca40870d066a19d454196d50d261b3459c8c6704a20dccb6488132d265b42b6ad6b90c3a1c3433983e109de143427a86750ce219b418886fd251e325c22884b1297a05f40d68c7905ee18bcab38caf0c6a50b410c826325a15b3e54196cf066e2ce2b67d6b909fa161434986cd1672319c12883732d92204cb6796d1a80e325ab64c5fb0f4e49b4add95f0a00b5b24b5b8ca12d720cfc62996b9066a5b5427e8709200a32b2b67d6a1260214f409b969307865414163955f09aa01841ae81b7037601fc03c82e3056205f40649425043d4016b5c861d0d4a1a4c3668a832da2132c64b84b108a22ce4633825101465b3cb6b8bad068e18c4802871f2b82511ca20850d03715b5e31d941f0de65a7465785b7200a18a438e901b04da15041c68c78ada35ae430e857d0dfa5b42b6ad6b9278e32b2b69c2b126dd5b4636584570d160b1ca57954b26015b3e44f889d0f4e204493a942708cd5b360bc8030ad9705fca1d56c9ad8e32b23aac61107aa15d437b86930c62094c3aa933b0da620fc93652bb88d64aec26c547786e651dc93656c58dee5b12b63d2b92d715b162bb862928dd5b0e05982a0ad8349f49c3850aad7f18bc38f56b9ad7232cab5ed3072be95aee31983d126754ac67a392b0ac670f64b1956b98e565adeb378cb484bb50b41589259058e0b2412e876cad6b1c1c2ee95cead67141491456b18c364a1ab57c12103655ab62dc8804ac2f15dcb0b56ab8c524d42b54d5732966087ab53d25b11215a96252950509555a8e1298320a4d30e34934551584765452a39d473007e0212b50c6cb08ae04dc29e84a4ac1f0b1cb07569f8d3e165ab4ed5e30ca55a6e0bf9694ad2f0f9cb4b4aff957e0dcc57f56998c3a1c32b4bc54109e55a5629e92e2ac973cccb258ff8ad27115c29e86cb026e4c4c9809505094956ae31a95aaad231704a12568f8a3a4f3aad5c5c12b564a1ab46d14f0c995a2e2ba891ca6cf13f49b3568982fe570ab43c51f1e1959ae37d92772cd55a160638fd2ad071b244215681ac9a57cab3ec6312cf94a6e94d92eeacff06ec0db8097019159f63178bf2acf7328465a96798a3e31e29afc63b26bd59de1e384d4aceb0f1425156738ce612aab38c4a5094611641d1425d84ba575a29dc6c30a761c9273fc16d1cfd59be36287acacdb0c9c305566bac8221b2b34c5c10ca155e62868e031e1a55e2af9c61f2be555e62a49578accf0f74208566586e650caa22c0ef027a5112b31c4b12cb1581eac196069f6f065c7db5661abae52c2b2ac8312cbd0e1e1e383868eab0f5422985750c220dccb2a8754abfb114cafe403f808200fc2cc565f8a223c329dfc453277d59761e8961eacb701a401855f988a257e2b2cc38d08fd595e2289408acab204423356538aee18ac1ec8864826b04d422d810caca31b24177541f8b82018a41cc577283d149641c8524ac9f19e4162930902f61f540bb931eac9b39b421c564b905202ba8e4d1c904d24632b24d54b250d591e0519006ac8b1804345563185761a5cb18561582fe5852b21c6970dea1144afd56418bd2199c18d563f87ce))))) (q (q (q (ReplayFast.packedGroup 6 0x14ee33984ee813b0cdcaac405d813230f429d805d0c3a314c04e92b9066a5b4c15d86ab196a2eb4a4c834310f10276629858b013a1a4c15d86fb195e32842299401150620bcb63458b8a7614fc65a453b813230f429d86a500ba027462986930b164ae419a82bb0df632bc6508b390aee114c48e95588b17314c15d853b0d4a0274349858b195e32846568c671672114c30983d504a25b122c5cc530a76027415d86a50e2a32bc65086c5195a1e5c9c38849056256c45d6453b813230f4352805d18a60aec1a2853b0b161c8495c833510f31b3426586fb0d26325c59c8451096209449584721813a1b342658c97195e32b443c84b10b72453c916458b8d9a14ec2658c53068a0aec352809d00ba1bec1f084fd271e5204339833509ea13bc0b3850d063a1f6498187211146383c314871e8a77314c02e809d0b164ae419a8345057632bc59c95590fb61f6442687c31aba14ea2d9c2070fb21f0c170458b80ba252c04e8caf195a319c2dc8599107e211c3d7853b842e2eb204ec333013a32d20e3c5b70de5027604c8c3d00ba02740e393c728fe140a0e3c1c7013a0ccc29d8c53068a0aec37d8ca1192e32b42c5968f05624e1c63345ab88a61144701458b8d9a132c3528c9719422eb4390851d0c62227438f453b8d9a132c62983450d4a152c7a8922b0962380c2118db0813b071c31a857f00ba187437e853b07ce182c126858b12921a7c2e0809d0b5659242d949498d9a132c629834505761a9402e861d0df61a4cb4689490fb61f642fd87211b0a38341b9926d0da6485a4a4cc53068a0aec02e882b06460cd40b383290ce651aa43cc6cd0996325c6338cad09620dcc90b458b89fa4e1caf982b727cd14ee0e3805d0c3a314c2c594710a760ac4b3e82bb0d4a1a4c64b8c7908a221e22c5c6cd038e132c629834505761a9431a857f00ba1bec37e83e109fa4e3c96894810ce6093419a84ef105614343ec93030e42228cb5f8db0838f314c0e3858b129250942a285c127c22eb46508c670eaa32b24a4c58b0d4a0ccc62986c5868a59ec63c86c51941162e0e386350d8e16d402e861d0d9a162c29e839f072e14ec15b8ceb12924d52675c131039a59fa43cc6fb175a2ce46568c6704a6184c2ba83d128dd14ee31a8652838f071c02e4423868a0e7628f86c4842f1874b6941c78c3a58320e2c07b017e4eda04ec61d0d3e56aa02ec423042e02740e281c70132341c97d8333293214346888cfd0a9233ac1ec92688027004c02e41c78846085c15d86ab038a027437d86930d9a4bec6dd83332932143422984cb038e12c42a4839c890b223c444886f26b2503a1cec4530df614147bb886f105e3c3426d816d15a1071e70793fd2af1071604c8463013a1a4c35583451c8e0e74715405d8f1a071402e81c6873b0e7424293a7171d121619d8b02873b114c15d86fb111e222443793590bce573c0b68b02813b14fc04e42d38c56121204ec09908c602741a28e471c2611441a2834318420aec35586fb0d260e7472295fb111e0b4a1cec6fb05a6223c43785751c82186c2e086f285a7539c581409d8132027468983450686391c9c58c1e813b14ec04c93270d9a0aec1a28343146e28e461082b1013a39142bb944d16065b0419d8dc70c56210c6c8861507a253fc1288b8e84b31cec14c409d8562027210bc42301321a4c6af8cd10dea1aac10b853f1aa2114c31b92fb1c4e526428682db05a63524a0484b11032205c99588791e461b6469485b704f5085ea578d5e813b18ec29e84570afe162c1ce809d0a1613bc971860907da05e410b8298813b18ec38083e125a24c7404e82592d99162e363853d08ae12ac25085af0262567a211d2c1084614fe2a192fa884714fc04c84230b164dbc689458b8d9a132c37d86ab0576162c5808e471c221c843ec95ed2ab22e322c5c72b1ab5108e04c842308c74c9c68944238a7e4b0415d95771c8e51342118e430aee18a42c5831d0fb61f6442687c31aba307c15896c11b8a210c2318d8e908718ec4214d5d8d5656ca421c61f2c15162eaf68b0088474b0429f9577289a391c58082bb0d561a4caf6831d0fb6108c6c7850b1e9649f46e2862f08c73d1c5c644239c8e35746e2862f171a391c1f087010afe18d4968824d0c3e0c7498188a30fba1e143ed92f10bf61f6436384570df61c7c28693e109ee3714ac19637183e098c0f388430b6e170471f85750c2616242c5886f10ca118c211819b04d20a2ab1bc61f2c1b18d4b05c2b10ca557b619b8b8caaef0aec3958b0306765134abb831cab67081c3d786d505c155de981889529cf50dc5c7544d82ce4c74b4a83e10a15357629c93e09ab72c0c7098d35867658c229fd2c10d9a539c6ae95771ac214ec2658d4908a212c4914850b0f5a4bec336850d0a7e34d4315838d2ace09b490e8d5b0b6e5132abbc72b1abd539e6af8333295d517e14b823f276d514e30d9668a6df026499347218d261c82993c72b1a294b06960932726de357cabb8d50a6df14147a580990d26514c6898e2916021aac229816d10de57dc3ec936ea8a70264349872b28a62c0c68a8e2b0676114ca2f54538d261b3419994531b76114ca2f833b2932132ca738aeea8a702643498d0715363444229833b28a555de71394af8e563582713c4530d260ccc6ae8839105e526497d8d492c6e) (ReplayFast.packedGroup 6 0x360437d82512ab2352430c809d01461f6c6d582a30f4e0f9c294863924ea56dc21a81ef1cda552c8ca8e651fee3fd438c83f310c927e66f28c0708461f946d5850d13f1217e6dd8c188eab0a8c71345ed8e5e4e7c12c85ed290213ec93f92b914fa321cac98c61191605b43088575291e36ec5d345ed84b20d1435582bb0bda520427d83290d1a49fc95c86fb0eaa15d47238d2908a621bc42f8863105e17ec40a93af0bce29e2694d48109f62cda3aaca85194657fc63445ed84b2520427d861d24fe17b495c833714f22a14540875516eb5b4c53545ed8e5e17b4694805d16e934a62f68b3304b249fc2f6937525720d1435582bb0df61a4c6948e4727f220ac1298a5b02da36ec5d54e478fb221bc2298b369a5315d47238a848bdb1cbc9cf937504b24ae493f95590fba1d246948c8b14fa318464385750bd934a6aac87d910221f6c2fd8d29150a2a0453c84530bcd34a6aac8d290fb14dd612c872f26ea4e7e02e8c88a6eb14b437fc4fb0dfd4dbe0ea95c8a5830ac47a744e1a606228c3ee874908aa147438f85e309c1391656c842315f537ce29a89f995d237940b68de513f227ec0ea856f0a1221ac9c38dc71bb93526aac930311461f6c1a2862f24d23774a418d811e8e02742ba8577054637cc04c8df884b3096472247278c3a3aba12cc72f04b20cd437d92c10d1a1964b4c870b25c632249d08a7d16663184ac98d4904a2556430c86270e4d4b8e27d8c888bdb05b412886fb07aa18642f652c184b21cbc97192c1191117b62f6871909b94b0696082590d56187419a834514fa2ccc643955908aa4c0c64288a326de3abc29782a306a24eb404e8c60a583096439792c119114dc60b695e4a583096419a86ab0c3a4dc475782a314fa2ccc960809d0d3e4e846305371866a0aec1a286ab2cd6226c12c936f98e6108c64352e3a5c6113c332872f04b2322412c833526ea1bec5998c7304a2556431787db0e7a3184993c1d50a5a15ea971c72f04b2322419a86ab04b213ec9e392c185761bec5998c8b2d165562958c85f0da64f6a590c39f0955096612c872f00b9298631c827a887b1874379425984b23912211c62f0a3e1c7a12cd2b1066a0d14355861d04b23abc97496d305460d4415a82b70b6e108c535863104a620ac3ed93030bf64bc442688a305161ebc38f80b30a1a3f4c9609471150d108e30e92e90c721a4c53087d90fba1d24211869f007e17349d0936f164214bc2b884c108792c8664a960918c5108e30e8345084613fc6944a61868a4fe4aac882b02da094c59044238c7215cc657944b2d3a438a12cd2b10d56096453d84231501096619a92b114c218741a286cd25c61c2427f932726e24fe4aac882b02ce05b41268253164214cc0ea863b05623d3c12c81b6a6e31aac3ed87dd0ff61e9c3a493710846582462f5371966e31dc63282510146186493a83d1284e0ff2993c3451a521f649fc9559105605b412996d3164134a634986ab1a514b8e30e834505a24b8c9fc9559105605b41298b210a66075415886f30ada54847a752e3a78e1a4c1a286ab05761bec3ec930311464b8c2ba886f08a631dc317871f0a1a4a4a971cca3084631ea694c34505761bec723886f08a62cdc6518d2918c9391e2ba85e9194658746344a618d260d1435582bb0df6391c97184512cd6226c53095590fb221bc2f0871f0a3a14845674a6194c2108c52f52e395da108c5664e478c3a1a4c35593270fb2391c34f93a125c64dbe1a282bb0df6114441995fb166e319465286351a914c9e1a293f92ab205b459b4e478d260d1435582bb0df61f6498188a31c8e4b8e63a842319294ac69588e4489e713c42798673273d4ac619a84fb2562149c94952c18d2629e49368a84a56313ec30e870d0ce64dd49e38693068a1aac15d86fb0a5a4ca42788167063a1f6498188a31c8e29fc59a8c631a523262723c45110de15d42f08e4718f549a63178e478a421c7a722c311068102761288e47013938fe3188e4484eb1cac71f805d03aa54cc151852d04ea15ee27c856e84eb2a2c6378b410c32028c12882750af548b62fa85fd0c9d453e9f187dc9e6b01ec03c830e9c8f3cc4af84275866e3cc413a4e458c5e2fda71fc72b1951389e30d8eae9c1b15dc05c87ae9b8f14cca3d8571097a4d522d7c5c70d8e18d41cb85ae9b770ac4a994d5b8aea0dccb10457b813a2a2a15ec57b057a1efa6a8c17f0422182499c4ceb80f233aa0a8c1510271352604e82510fb61e9caf882a30ca534a604e82512d921f6a657c3dd2d9d2526afb9601275d21e630785aa8a7714ec38645e78d2651da2d5cf350635026631a945280bb026402e8c3c88d71a4cafc405d80ba179c0c08cb300ba179c9b886f500ba179c0c086ab0d261b3428689490a0a151c26585ab10f2223c444881b26b255e425894092d663ddc23549498a86179a43ccb39286e2a0a2f3ccb500ba1e5c19f86ab0d264cc495c861d06524ccc33a824d0bfe096c1968bad0692179cae0968d15062ce46568c6706e6028c7ff45e78c620d2419f83290cea0cb40b384fd1942114c43c85e711361c7c286851f2b8a31e243cc63106921bdc33388790e3e1434ae2967a90f32ce46568613113e226cb19932b18f25b2c26d45e7a656114c26f85e729891e5e65a87218e5632ca362c04d009606ca2c5c4d5094d)) (q (ReplayFast.packedGroup 6 0x33242a6809d0e6e229441b801309f616cc9e3854d09ae1694349809d0d560aec37d852d03aa13cc70d94f72b822004291845115d120067c391828b6702745464579857616cc4df401390021cc402e947d00250af636092bc8027004c04e8caa80272004398805d28fa1aac34988010576004c19d8f3116c5004e15d86ab013a1a4c2d2880108a61cc402e87050a121bec564861503aa3fdc383888f111221bc9ac82bd0af23b8400995e690032de441c8d5b100251f45bc4d5b9e3a2de241ccb790d261aac15d86fb08a620e46ad816d25f6143479b94189ab72de46ad8637206a3c762d2863710b61eb4281866d2d31356e2d28a789073114c5bc85a50d260aec37d83350c6e3c740b6833329324becada850d283220bc41c8d5b1b2d3c765bc8637066a16947fa8f1d206b52646adc85b1ab53fd65638f1d8c3a1c4c38785030cda38d629b872496f3027465585a5013a0aec5bc84530b4a027435582bb0df60cd478e88d71c6a3dde19b8b429e63114c37d816d2c124fecb014b6388a61694349809d0d560aec37d8b63159209440b68f309e3b2d8c19b8ac89c6b2c5495c8b089c1304e46e0c025019136360128103019206e2400c6cd0d56169402e84b52932132c34982bb0df63634704850108a23ddc437880106664bec71a8549271a3702694cd9d0d26184469487f90fda49b42cc85b71e3a394270dc4ad096215b4299852d1c15356e02e84b509ae169428084530d261aac36682bb0df6132c6ad8e1a91af1a4c46b4d5b9eee4f0443448d78aea356c1b98611256121b6392926f0cda17bc387485584a640d213dc413082e07cc1ef955304f519ae2968e648b4b1694951866a8b4b19ac398805d013a1aac15d8a8d0676210c5db83430b4a58c4b09466b8d261aac15d86fb11ae19ac42a805d096a526429f886c9ccb0f843128e6490db0ccc6528c950aee114497d886d0a1a152440c965918ed399627e853a90ab14dc392866d0cf64e849948ca88cd7235c349809d0d560aec37d8cc9195613f49b3894b271e4f1c19a8c9f0ce632f422892810aea059c335930310aa09445a148d78d261aac36682bb0df6114c9ba93ab00ba12d4732816d2932132c46b92fb2b6a143419a8ff49ccb114c15d86fb06664bec54385492802399453d53aba6ea114c35582bb0a6e4f749cb93ab0b4a0d0c3928bb50cda4e829d5c6930d560aec37d8a8714d615dc1038e0d06861b54acc5375813a1aac15d8a8d02da16941a18bb705622d0c9c38251066e320c190932d2c5d4a8e398947d00b94a6e1a19630a32b39b492996669fef0ce453445e9905e20d443793030bd20c8246bd49905761bec26b84530a0a3ddc437882f2cbe18dc97d8e1b0a92235c56c4ff589b63cde417883510de4c0c2f488549e6321543ec96d70fb9386e15d86fb08a60ccc9378e1b0a9250046db8e65905e597a295c52b2651391e322885a9c8b0a8caf848db8afe18d4aee865091af143c0b6941882e301240228482802705b40b8816f11b6235c0094e278c4200fa694c3731a5137ce30e8b4304a24ae419a86f32d3e2edc0f789bf1e6249d26aec0c7254534a6221957e98330d0c5db4b79951a31c45a1816d04a2580a590cdc70ca926fe15d89be95d332f46ad8c708a6314c4a3c4a7184a60c6a533c6c716410e061b1838093f318e421c49498a165a5a39ec62f0e79109e221842691fb18e4a0848fb828653e23a0c0370e82546242fc047008a0b923e0c6152c691c662ba86110d471bec318825310c916960b685a48bdb14d42b745a58df61a4c229894887e7134430f83cb078e577c13d428da7561c7a13ac4230a3e4a6a12cc24b0b4902762f6872b0e5e027402e8dec813b17b43958345013a096413a861f2da629c41f98639270e4ba415185b70a6a3f34059828d2b8a170458643f384a618c439585ed15f60d1435582bb0df6391456c889f113a226c1ec884d0f8635745869471160e299c2ba86130d4509d62f6825904ea075429a85090add09d639585ed013a096457d8ac7068a1aac7228ad91136147c9958f2315d1096604e85ed0e561cbc12c84d704ea2ba204ec09d066e17b439583450d560aec1f98c1902da1c6447d88fd16f21a4c22995fd2bee2d8443581d5270e371c5c1471987e630640b685ed0e560d1435582bb0f82187cb69871910ce301c5fb869308a657dcb174719983205b438c47c1983217b439583450d560aec38c83230bd61f04211851f28251f066bb8dab0d2657f238ccc190fba1c643a48df287e7027419b85ed0e561cbc12c84d704ea2de204ec09d0bda1cac3978259068a1aac15d8ae90d2609d422984d72cd61f04424889b03aa36ec7228a710a6a35742b78b0d0a1251c4ae2409d9a52187cb6982590e5617b404e885f2606228c3ee87490fb20d143558c1913f205b41f984532da937ce33296d49a9314bc2b5485f868a4fe4415816d04a6217a694c09d0bda1cac12c83450576142479b8c1902da0c743ec87dd0e320fcc3a48df2983317b4395872f04b209d46f247198bda1cac1a286ab0fb24c0c45183f31bca108c6d543f38bda1cbc12c86ab05761bec349827508a621ba04ec72f0bda096426b82750e560d14355809d09f2520c30f8ddd2da6301c318825310564c0c45192690e3e36ac2868898813b1cac2f6872f04b2135c13a86ab16f2) (ReplayFast.packedGroup 6 0x87a528c02f04320e8a12fc17702f618f49359363047a0c9c12f95d72d5128ce37292da91a717bcac8463da6c60c1c469863d271625a4511c72b12b9234e511863d2ae64e2c01e803b26c60b14a488a25067e0d341a78a5511a6294498b872f13b628cc28f88430a6614244004a25860e4d8a511c63d2ae64e2c9b182c5292228a4511833f1449288e3958307144518f600c926b26c608f410f863d00e20b14a4881372d72294cb488a550e62500451b569180e204dc395872f280228ca529d6b926c60c1c00c926b047a087c31e8071058a524409b8a5114a61cb465894018a660754b61969128015ae69b18307003249ac11e821f0c7a01c409b86cb2d7e5ae41cf96c312d25b1e4ae96c58e5e01744f656c38a660754b3f56c1867a22d2b5fc2c525195af6a3d8830ad7319cc0398077094e4fbc26a56b7819206cab59c1d12c4d5ab62ea85d701095aae27d8ff4ad4f492482d841d2481527622b949cad3f01bc03584ccad2f18e4028804b07ba10e2b1cc6390bea1932424c3c30869117e22e92a108bd1b462e296388d9f21249958f1c85a71b3c36882d28d9f18ac1c6826d0d9e0b4ab45c23d04391bfe19f86fea01f0dcc807567b8a8a06daab0c0512ac159a68fe9007032e435a8a7c3370146453c9f554e788ae0f9ca7353eb866e4faab31c2032d85596697384a2abcb18b4af244e18d5e1382b27c617067a1c1ab24c2511c8959161a29630ac6f19ec3449348ac6b06447f956218bca1c7ab0cc7db0cba29c2af4c4552bd1584e12885aa88671acc219560d8e02591427b45db8d5a1c7a2bcc6b50af10ffe33286590cbe199c2ed43f987fe17741fc560b8afe15f42ec560186725562affc3390c2e09443ee889302da1c1c32e8320abfb15d437d82512cc557e60e6835ca8d7185ca3555ed8aea18441e88756abd70f643ab55e5868626fc10389a5050d577e33a832cabab092c18742cb8596097c93955c98cea0ca2219c62b086556de1589316ab530f64ad44121858a04dc36595d526920482ad9c091006156c638096188fbf19a433083470fbe499aad5c1b7012e06ea7a2d2611e89559e31595668b77340c0098d4c86e30dc42dd8588a96318d4a5855a5878a0e8aaccc62d0b3951ee2ba947a83c7078c13155938c3e0f8427c840caaff1c1cb538b58aaf31824206557787b25af2414c829259554ce29986730cda130409884a4a7931aa49e443cf9ada0f3c6925519901622aaa7cc5f50bfa1932a73c63f073e299c0d5843e90e316e443854c7813a342a7c3c61101463e1aa62cd41013a33d2940c17f250152f61f092a1263932be30f8505195d52be69c809d19dd33ce04e8cf2a8ff12d402e547b8c26496aa3cc62f0c622f42a3bc3e72b6d51be60880631a055136a1b944d112151ae19c8706a8a72f241a28bdaa89b0cf4b64500f8146403aa14c4652189509e304842f0541505e12996329e1b4ea4786541386da29caa08c5d90ca93a0e7419190a7df19cc336853309554eae37b862f07a221943ed889f27de0c6a2dec50b29790fde1ea84530c220dcc37b857527563c8c9df8831105e17ec3fd8865102220dc1fe83f70c5211bc11983bd01b205242de530f86e64c3c5b1540f8dee0aec48e882aa81320dc6d98706a80317b4ae28508a7fb0a8c51d4d298c7634a29fdc3e109ed4fe601a803908e14f8e1cc84aaa7bb1474ad2886aa7b73dc421c53d1912e2de29e0c5cb0ca94ede22183d127a14ebe31b8a0c90af3c8c41887fb07aa0dcc3089429277d16f642b85bca7573c8c9b08b62a6eb10d49b3c3c30749283630d8a0ca6bf0f9c6ae48ad8c32028c4565349825e0c1417853298a5a4ca2968c34904e94ac60c181b6a547058404283c31dfd49b622d81828cdf151c9a445b1804e00ac0c1400b8c7e19b433785b100160a4611d81e705220872105c7770f3a082a934c089016940d6345805f09d2060a7fbd2211ee2486a7fac61d0d361c327c3c83706e64c3a3d2c0a30c321e9279bc0af2b8209841984f318b824e8a6adc61f2b861a1c9a28d5a9e3b115428d92ee9dc305b428894c69c37187c3294df387aa21926adc70326bd188e0c895ea86f7188c1bd4d298e024b42096c06b02592de6357926896c71a64a0b4ae98d5a5aaa539c61f2ccd235e301964e906f1a6493647378a8258a22d9d2cf010a012c77f45a58c3e193a009c0130b66027434985a506761cdc41b86150e0e222494f89bf176d1cde2d9873100ba1c1418892fe8b4b16cc04e85a50d262b2430a87371612186c7fb87071122222494f89bf14e60ac404c8eaf161e2b6c2bb862b10733d1c53447378b6602742d28ac90c2a1cc402e869305761cdc539834304a63fdc2d547378c2a1a4c1588dbb066a1c1c44885fb24da16dc32a45b3879e004e29f80128a4759fc07181ba879f004c2d2809d0d9a0aec188852300ba12d42d98d9d0a161cdc41c8e4b173a094430c83cf09960d0490543cfa8e249f494796951ca237541e781670aee18aca7f483985761aac04e80130a4601742d985a51b3a142c37d88d708a2388c93e8dd51a5217d49474737962a0cdc5ce45b3813a16942d98f770e6e31c46f985b70b82330c57487db109a1ebc41c4737813a32f441b85b30e6e094404e8f770d265b243ed8ae9937e20e610b8bb6906f169404e8c708e6f02745a14523813a))) (q (q (ReplayFast.packedGroup 6 0x1f243cc9565132a08361c6820c9e93092407485f10ce23d24b054f53849203a433c85f10ce20eacb0586ed02c23d5c1d78f5500a23d263fa8efb86a21c3a3e4c0d91ead082677d8f011e9239f4116857d0b060bfc3e4879904120774a348eee9e93052c0a08ed91d6203ec3ad4f3b9cd639547424efbaa1a3c0477d4f138b723d7a529ca531ea93c0616a8f409df73a640a3822d1dde077410487990f920bea753c3511e5139f673e8ea38d9a3a041e586d71eb139f636a8f5e9cab023c9c24e0182323c7a6e6cf5d131f1ca438e81c6924715fc2c18279050a089478248d7819e036c73e42598bf217c46e6825911ae193a12cc5f12da508161838a4c838f15fc2c18259131e380410281c7044201d450c8c5c840b38044c78e55124608142fc86030d0e080c16f82d50542317475381ab24e538064c78f3b1ca9071e4c782591e02071c789498f9d462edc2bf8259131e395449186030d0e3804103927314961cca751c57f0b0609641128e551246081430186871df60b5c751804d05ba49cc4b487329e7719c410282590cf23c043758cc70026324a780c5f90c063d22756c4110a15248e4918e5584b2311a491c2051caa3d4c4918ead056230b2756cf1b0daa3cea491c2591ea64da472a82050cf219c4a04892512463c6c78086eb05b217549aa908b1d5950261588f52a6d315fc2c1823b0441286650c804f0bf2180c9b48a18a6c702343da4a198d0e28627a9d36304b2071c2fc860305323b047a941c78be2071a9b1ce55176d49ae15d9612a48b0574a9b951a9e9350bc760c57f0b0608fc1104ebf8bf25192750cebf1d420b647604e5584f239541038f489cab15fc2c182591ca93d262bf8cc29e773c6c7a986d71d020f2c7a44e55844a3c02700c34318ae081c5ef4c199e7629a21e7c3cf1c0108161028de4949b15fc2c194b6948715fc2c083a50a720e8a50cc7332b85263e4c78a4d040e24924f1d4df1d1d1cce0bb817b263d11d634c924485bb306462e4205a6c6153493586e70d9a15fc12c8583049608842db85f10ce22e74102830d056e3cfca04420584b219e42fc86010d0a15f42bf804d00960144458898f1486293421c84a713c628641c68e551ec23c1c7438f631d660eec10280d308ea565c16e88a90d2a1ccaa32c603053150be1588298a6c74d8c65a54098e1e1fd29bec24b0cf219c448a8b9ca6c749ac37386030d0e17c433894d3069e1c3c19593ef1e66156c797526b8afe15f412582590bb202041874f3b9e7635b419e8ab69e770ce419b8b1484b319c412c83291e7e096433883291e7619e43438a2506ba0bbc2d388d69e7717e42f8864f27e22892795c0e71dfb00549654eeb87963a02728ce511d1b06440c38e8c9d030924b054de58be217e432642599bca096412586790bf2180c343857d0be215fc18385d924d653cc1e283cb2a123cfc1448cc926c63bac7978f331e560124b69865311ae0d4c77e82f71da608a4a32841d08363a040d88f3a9e7f17e42f8937c84b333246f282590c064fc479f828926c54fc62fc85f126e54fbe664936396860ce462e526b8afa15fc125926a9ccf399c79483f51e5d49ae1e485d8a48b183ca044f098b061604038965a9df308fc10f4e519e123a3a719c3cb2c1538c611d93469bef01f403d960a9bcb28945ce4dcd8afe160c15a82b1043d2e762fc85f10ca52c8633c86710dd9294e2bf8581092a0e92512c6790d0e0ad4158934705dd09662be857f04b216dc5124a51806e08c49c14a258ce21a024bdc0c50875235e11f9346910715fc2c095a4900b143c71845a78bf2180c2d394d08ef73be42c38f5a8b4f069414e459f8ef632c22c8c5910ac2157c9224591a2fe156c8bd4259998e32f42dc8cc282b717dc2ff864e82431b2c1628703026e49ac9b194910faa08f431e88d7144a0864a4c81210a660754b0881bb02ce05dc0ad96a9066a0c9c19f834d14a609621a5c34b0255096673681d50a66221c17c8203026e1b2c59085710ade16dc96a8259095a12f428486532d660304a9786270b4e1d7c528836d0b2212ac227859f173a220c2338df91bca36ac402897b2b51220e4098815109a220c4028e4d0d4a1b625cec72b1b9a119c4098b9d109a20147194dcd9bee2b9c5bb88052926593a5cec813101e21349ac88052b5237322cfc59f173a32ac26f83d919052e7641787491022224c23387070c2e2dea2cfd2271ca62e7471d8e01185e394412786a70b3d048610c8a250c7a1b2c16287d526c6533c9f795c3059649cc09a85ff02414fbe9b1949904322894935823d02ee056cb54833f14a94d96acf865494ab2954663877b25071cc46644a5594aa392e397872094ab4d4c658477b80ba37ba2cfd5810c3e3754afa93651062184c4268e4b27e2167a10cc26102f64c220adc63d11ae49ac10c86cb058a1f549319283026e575c9f7803114aa056ca168a25024213542fe90de84bf49ac10c82c5026e50b4512863d0d961f54a1d833f29164c340bd8177285e097c9f7812082b718f436582c50faa4d8c935813702c6056c0bd817714a90d2e3bd834aa6cb15dc315957694a728945299365198a294e349868f1921056e9b1815b02c618f4935823d0d960b143ea813724e6294c09a826114a956468a4915304d23f6aa00c05d1961295636582192bae5a4a529d5c30596) (ReplayFast.packedGroup 6 0x3474c85f90be21b5c25c92ad1d62070c32640f1807a153441240a79eba029c0df85710079029e076803d0a9a003474c951b1eae029c06e955481db00340788e98811b19e4342804d00a2129a01ec03d0afe160407984d702023d6c2738ec701da3b640f885410352069c1d48e851d623d5404680f70b4205ca0f8c03d0a7a03ca0bac54107520f32080c00d1d3203b476c81f1007a03cc08084e71d8e003474c80ed1db205d4735818f1e52512c1a78b208203003474c80ed1db203cc300810081db3d6c7ab80f3007a003474c84e71d8e536c076944b1eb103b60ba800d1d3212b41dd930b01da053407b81c3008a2084a7841c38afe1604239847b2aa23d520bac1751db2070ca6d8cb08a9f0a043da41c382ea3b64079803d03863d5429e84cb1eb251fc0068e99255a3ac423d94db1bb1070e079803d0bf217c452183c50c9905d60e180f30a9e135c01e857f0b0215040d481a3034e14f41d48e851d8e3d047588f55011a03dc2ab8f29062a05d42d0c77f0eca54a47ab4557807a3d040d48e85038e17e430183511e2e0a74397828100ba2ffa2a7c0f3007a17e430186870be215fc2c08541034614f41d48ec724e63d047aa82fd062a3ca425bc3510ca50bf662b8d4b071a34da0e1c0f30a8600f2079c7a101e6071c0e181ff8e5e017457041c381e6071c0e1800d1d3207fc39782fd1d8e47447ac800d1d321b5c70042fd80ba1a1c338816d251a3502106c72f0e562c02104c57d0afe2b02079cf5b0a0608240068e990cf217e430086850be219c41068de5110603cc65885d70baa194ca569245094e1bb402692d881e73d6c0068e9901e65382106c545007908267ad803d0bf218042bf85810a96140c5308a732aa259320ffc5051eb5070e0e194db1db20034a7d8e9883e3039496580250eb5070e0068e990cf219c46f094cf00ba32c4a2586ec825317c4a65403d807a3d6a08bcb7f0146361201ec03d1eae3d740068e990cf21a1434386710aae153c76c8f5923a2045a01ec00d1d3200f476c812902b23b1a094c00d1d3219e434286870ce2059c08bd60d01e718042f8875b0a06009420893f5259500f60068e99007a03c609f80eda55a3ac201ecf5d1eae03740068e9903921e1c3c587731d9600f47ac951b014f003474c80ed01f63ac44ac94f0807b3d5c7ae800d1d320eec0228959007a03ec7584045896e51fc25c403d9eba003474c803d0bf218042bf858108e6256423b8eb11eaa01341d4897b263d00365ce8045001a029c7358191032e3a9c76c40a7814e3c7c0a386790bf215fc2c180f1041a3c1411d82211e8253440d38dcc81e30114006958f2a0501160538f1f046a08c44ca400d814e3c7c0a3800d1d6203bc089877901de01147ab80a71e3e051c01a857f0b021da43b787730e8e0eac7ba83af1eaa0e94239812905a20b647608f04801b3d5c0538f1f028e00d42bf804d01e203cc3e7876f022e070c74280430e9a1e4c0ff8eef2a3e044c76380ed001a07c40fa83711cd609a478b8a8704120bf47518f1286e3160c2c0803b2b6507fe2fc857d0be2160ca8694e30ca1070e079876f014e3c7ca8f81ab1d8d045e06980dd1d0a069476c40f38ef203ca07ac23b052a4d1a079c0351eae03c40538f1f028e22dc3a340f187560eec1d78a531eb1029604580d7014900163c585a10f121e4c3b58147006a08c408b811306020bec002800d01ea03cc35586930ea207c40fa87bf0c2620fc1b840a7973a029c3a740b78aca1ef2053c1ff1d0a03c473580890b861dd47828779008e1e6c7ab8759006a0514a8681911dde029c11487510f161d8c05b8443038503c61a685c30ed63ca49c280911d8e03c40c68113028a1d3a0ffce550eea3c142e1879303fe3bbc7358799069a3ca20ffc2470afa160c0ff479984de513a3bccf5701be034c06c8f3b1e2d1dd63cd8f57047a4d1c3ba80df01a63c5c14a8e848eeb1dd452682e91d6204f411e934704f21e6401a87510e8e1ee43bc891505523c5a3bac23d268e09e42be85830f6e1de43b287751e2e0a5474280bb08321074a348f551dde220c1198f5e8eeb08f42be8583045e07fc77745c38eea170c3dbc7c91499170e01a8f05008e170c758813d1cfa1e6c3a68f5701be03743a78f168f370eac2be857f0f363d5a2e1c5c31e811e6e1dd8f751eb21b9ca9745c38f36170c4918e850f42071c38e81b11eb91e8633c85f90e450aa606f82a88b873c142e18f17045617e43db86790e46071c38e8f5d03623a1406882a88b871e241a9834d1db23ca40a281931eae03742e1479b9e0a19e42fc87a11e821e6c6e647bd9eba3d0433c85f9131d1e6e7a082d10f3615f42c18e7d0f7a0774a338eee8f7b1ef40d88e849cfb08a411589959dde543478b47a185a21dd43d0495988e615fc2c0847908fa3d649b38f54922b091c2bf858304421f2617482d10f43541c7584799808e011478282e91d611d3e1a98ed88b8706fca7081ca84130b449b48f050afe08241038a86841b3c0473e8de5049219e4338820d010201cc03589152c15083617c85f90c0208347a4804b00a251b47ab8e85087225647aa420d85f23d4ca868eef03ba5424074820904f208b42fc8601078a0f2c7ab8f551eb2156c2e18e6b041a034c742808f019206a421a420d808e1d3cab289950f4208322e1c0470b86)) (q (ReplayFast.packedGroup 6 0x184c2ba824f2c66105649a8415128501c6039807100ea01dc45a88e90f921f8c1a38951014600ec020893d06e63ffa3f1c8e90f9224544a1893d125a1f8c19f84fb292a5b1a48ac6310f921bdc4a883d50146186412785750eae24f43fe966492031a6c38748f989d6060a033c06712791b4631a86d080cf288c020859512a223e4511870500ce187c49a48fb8d2e147c78648f991d201d434b807300e201dc470824f289a22d2474c01b120d236634b861527523c8a46bc2b106ad0996158885c803701cc038807500ee210c45a82b10082006c2ca893d11ae1a5c0398071007601d403b88e112a224d4b60837310fe513405182651fd1235e10b8962919f04dc03048bb8c3a194a3d8c345067249aa2ccc6192635018e34c83f68037006c51180628b131ac4a0744158c4a00ec020841480c7018c2c4441587c213f420a4589908624d2031c96312ba018c493858900261ec4496458980c627dc4ba801b013a1ec44cb4199ab924ec2031c93d117625744a187c912a201d4039807100ee066479188310bf61a4c1b986110b3216242db806312ad22ee45d84fb12ba5b1400d48bb8f921f8e03980710076010403a807711c2254480788b48f6f1b5c36a924c8f3f1474a02476d9ffe161c80546c3a12e3f640c5911e8037006c96189688c8b532426d463da13258ec89042d385ae41ba00dc01b12d10af67d29091030e41f200dc63d00e6006c03b9423057a27dc4cb89750df60aec72384d513da4e2c9cb854313ca0ccc286854913d212cc4f983a5138e11541c682d324390af615e86451c8e32c2322c2bd1c8e017215ed42300e601dc2a684d50d861e7c3b687b7002625bc32282bd1309191628a8451096a19123dbc451096a508c4c985150666269c322d5670e6219123b6c76d2716266a3b6d42300261db23cfc549272d1b0ea11898900e601c400b801b00ea01dc9cb92bd06661b0c9638a45074a04e450884af0a92275c1c691c5221e0b7c90e476da71625e2322c645002626843e489aa8c8b260c3e4898a8c7b25a4a1c89692846096c322807300e201d403b833324de4b1c99045a78c2e584a10dd4c12da506660cc87b7127a02120ccc7b7010a006c2869255002a54dc46b8137033223ec2d384d504360e8c980863d13c228dc2888a288c7b240450d8519139d169e28681370c7a07540db85a70305191e34c93948b4f18f400d93010746169c94784fb25fd169e30481bf85621db20ccc7b7010a235c31e850d002a54dc063929903321e7c0c1419991ae1434063929911b21edc042863d002a54dc48a89231aba0e240cc928f030506662869255018e4a6409b81bb12d206fc0b3932f0c8e18f4281850b0e025a8422b861d0d360ac421e83070e1e0a7414b85a70fc60cd41268203057222ec0cc88cf014624d2467c8e9127e23e20ccc1990f024a7c190892c9177233c45d893f95d22e44190492387ce060a46cc7b7010a00ec0208a7311b1245626a96a103052366a9b80150a1a1edc04288d911ad086e031821b0dce0182480c5130a3e274246cc8fb0d9618f409b801b008218ec30f88d91202135477283a309561a2498986e70c99240678c8569256123ee3658137094a59c4344942c91b34c04ac996a107463b9426a48d78f6e021401d80410a1a495446b88d9120229cc47d891513c228a428a9593146d245601d804114e6145c29089cf2b262742480c9c30a3a14844dd87371365236628692551372285c01d804114e623ec4e58a050a32564c50448d78f6e021428688d711b258a43e480410a1a49544808a17142616543958a109203143492a89690f92010429089db0b2a1cac4eb48d98a1a495446c88fb1452281429089ce91f723ec28e851b13c123ee48a8a1691b31434a0f80c700360e9477f48d78f6e021400d88d7074a2364063850d1dfd2366480850d24aa1edc04288d711b223ec50289158a3e272a480c50d0f6e021446b801b074a4d7c49f88fb8a1a49543db808511ae2364290893891b3006c1d2803b0082143450b8a4b14820dcc47d8a2926be27841c6900d1202028c46c48fb8a1a146c4f080c71dfd235e00d850d0c82496410d959b284e4d72412c4b10db11f2634f8e268f7b013c02686890cf60bda150c04f009618242fe82a08f6f013c025804d0a1a0a5c030835303750e061e083808f4305dc16695c28f3f49f429c81372d42031c97b479ba8022b823ccc09d15451e2635a8e0c8eff075430d8dc71d5d1de6aee8e1a8eeb142c9fd85048edf1dbc91c841d246d1dbe212841f24691da616c95448ecb19e42fc8729038e00341b694fd0e3a3a7c7be45a18be219c477d44799cde168472a8478871f0d841c7474f8f3e04922d0c5a11cda235a3a6c3b30e8d040633c867102010dc62ab837129dd1aae12587428ca32b74572838d1595170e76481851d39168606d80d51cc5155e02480471e0d07c60f88f64896f39dc7cc447981ba3a22237cdeb0b7237a21d4c0f711f50dc61748a4c83e33de423d8eb68387114423741018dda03c2079c5f90be212da078c5f90be23a0432940ed85ae551205bcf3d1ea1029e75c80a708ee11e475940a79ec611f475a403d809a040c1b8400d801a53641e48de4801b3d6c01e800d016e3b62006c0ed007a029c2b18f5701ba03c40798f1f001a533c74c40f39eb23d5c1dd803d0a9a) (q (ReplayFast.packedGroup 6 0x20440ea8a250f7e223c4c882bb0e0e25b419a92b4889f22bc23b43fd92aa000c4ad8055129e18a435683fd115e113c4d884778d3a172c32a95af13ee13245c8444f806600dc30a95a30b96186c4b686f311da243c1a4824f0e3e227c3d38277067a22fa1fec95b0006253c02dc5cb2a4501660ea857080ab000c4a7895b0b96256c34e868112aa113c290838d07fa000c2bb85950c361bcc929805500b2015c48240598dea25f4473890b07b2185c92d88311e39015e1a489c680ab153402a805700b601640ea852d248645dc2df81c910b21e3a227c3fd0d5a1bd4ad185cb0c3625dc47986f30c2e244c1a48207049e1d0421083d107b258044db8a032c2a26621fec4bf0d7a4aba0e1c64310b5000e2c6844f0c22000c52786951232211440a83fd038627d21fec6110b1a293c48c8845102a1ff434a854d006600e44fa83f91a1e11da001c44f12aa230c00183fd0c22246442287fd102a1a542a6803300720fe4687893b08ef015402b805b27f212e4413880b08950ff63088919108a1ff468786950c2224644228815038625cc34a86111232211440a81c307fa271434a86111232211440a81c30ffa11dc39b89e688ef00cc01c943287fb1a543088919108a20540e189110d2a184448c8845102a070c4aa80670d6620fc42388970c5a081c9a8838907fa27f41a480710e3e14744f341c3807200d40e143fd8c5a1acc01c89df06921c7c23b93e91389000e46186950c22246442287fd102a20fc4238039006a000c0e1893a80071984183854d1276015402b805b00b200cc01c83fd1a1e4fe42f184ad09721bbc41385b700061672330c6610d5a59bcb1589fc918716344b0444f8b1a256c4b08039006a183c34a8919108a205449988c31ab623ac25684bf08da113c2289329140523ae30786951232211440a88eb03aa15ca475cd5b09f22502461c8c30c1e24643f6888f0d2a593c47748c9866a36ea2c6c95b2d5625042c68dc7006600d44a788b312764ae419a833f286205b4495458daafa1634308861311d51636b558033006e371c2c688f5131623ba2c6cdc72d5600dca4a8335067e232443f89e7006e00e43d287ed0b1a1e0449548c9806600dc464898b1185371eabe89329b670cfc62b4d5d8cd20c823c1c78308a62044b1547818cba196c019803502da066ca7487809ab7114cb154d419b662462687c033007244b25c8c30d0ddd2db634b84532c56204c3fd803300721854a194919806e00e434a858c814b035c115891901491dfe0a1814920e1005e00b877e9433005c50c4733802e1cca5a8c01726f92c0600b96ac9583005cab0445f802e117a52fc0172979195e00b865694a7005c6ad4a4b802e4a8a2d9c0170b6523f600b88fc948b005cb304a43802e371a520c017295128de00b960e9453005c95043db802e0f6a512c0172949288e00b94a29437005ca4f4745802e1d1250bc01728a9285600b9262855f005c1574a13802e4cfa508c0172225261e00b89869413005c71e4a05802e4d124fbc01726a927ce00b925e93db005c9ab49e9802e4c92446c0171119279600b92d293c3005c96a49db802e4b3a018c0170061021600b808493af18c44d049d18cfa1bb24e3c207138d273e5a88b6d0676297a4e5d45306920d1c66943ef813e0fba4e3c43313874bd45bc49bb84464fcc11f86ee9373073c81449b3828204923d8c6170f6126ae2a68f44934f0174a6249a18d5e4f724cdc6f9282d265e34b8f0c83bb011c0ee49898c72262200cc343003126561a68a248a7314e4a7347df8c621f7a4c9c693280d263e1ee94ea931718449874579868615e24c1c13d13050e3e1d6838e8faf15049af42c9819a49a209ac2c90269188634c96c8821f188408747418d5a1f5a0eec1dd0e8109ee30f827a890b1be4242498987ba5a023e0c6f50f811cf637b873c930b005c1e582491c79260e077811292f70cf4546458b8d3601ac028804d00de19b4339858a92f317bc2fa843892eb008403681fb0f8925be028804d08ae561a4b4cf2326c220da4b1d25314e52576a1b93c5254925660c2951e92af343c0224951801a39a41fa8f42815314cc0544943802e583c21b493f8c3e3c8249ec5c91d5124e600b92b6896f033c25b4005828e03540c8800525c10bb62c382ec8e7f00cc066873e926b18640b68251215d24b63658137094d249e00b867b0dd255ec12593e492470184a0e82f085ff189434d86ef069a1c3a095c22d05b20bfc3e8812a922b0a0413f91be920f40fc81d827d208d23a630f86f291c300a4016818288e30edc1ba41278286049a234c4710cb611a2425c017010a3b1412486ea8f8b186c2e595948edf005c0268a148b8f062ca8f45b985ae541a03bc6972752573a03accab2c66320a039c61f007f18d42e3864c80770d441a991da80370ccc62b40198d6a1f1200bc07500e600ec4b4966f0ede0c3c4ae89270036006410e8907002e2384199949912ae04e4103807712a2186c01f407780ea01dc2c285b90bb243f442582d723852386336803b0f5a25a23f1c191030a3eea3e4c2532bc91dbe3e6803b12d114a61038432882b1dbc826904f0836412a033c6b91c6900ee033803b12c501c631c8529290901061a382531cfd00ee47087c912a224f447480710076010420a8a731269105649c86f70fc620c4b4384148fc7) (ReplayFast.packedGroup 6 0x49ea175d54707ea0baa18ec1990a264f5a105c51304165064646420b82da36ca004c22b04161d8c05a800700121d3a170c15d2a9107f61a3943e83331cb4330862d0332228428981fd05c21d5c18e8e3f17ee1c7c5bc86b10e262f2a18ec1990c5a19840fe82e10a261d5c36883890b8a106453083fd17d21abc22a8869105e206c912855b08fd0b8631685131142176c66041fd85c2198431681990a2622842ed86310e3e1ac43578cc10da21714793831d0bc236dc6818a612b4607f4918919b070238542c392188bc346cc67781211a710c7679385130e2a1bdc18e84190da2153426b83072aea48bc2d2c48d0a950c761ec8279047233dc3e2965f1a2e5af45a642e18cc218b428988a10bb61ecc37b831d05c218c4129871f0cbe1ac43578d1d1a063b348d9860d2bd633ba170c5e50c6a198479385c5063a18b44508513110e1f14170871f0d622f2c68b82b119ee169442b8ce085c318bc2f086610bca3c9c10185c50d760c7431687c70dee1c5c3c083fd1796115415d82e110c60be434686ea8f0319843abc5c50cc70ac432a45e5863a18b428988a10bb61f7468e86b10e3e17941918b0c863b198431681990a2622842ed831d07b22de431786630e26568c72495fd17291c4e16886d10b8a3c9c772946f2912568c1839265184655d40fe848d230d198e450831d0846197c31783d90cc21ecc37b82530e263b343068756863b0c74330862d0a2622842ed87b31b9e18d42e28f271dca080c5fb8e3f24e20a8ca9f85a51b9635dc42b8daa863b198445087b30fba144c18e863104a61c4c38f8f270cc6080c5388287066a0c1c1518356863b19843168513063a17147728a6117d2568c6118857180d0c76330862d0a2622842ed8c27060e0ac41ab8335063a2c32389c62d0a2622842ed87dd0c621c7c331926702da2c32330c72f0c5a4d4a191c2bb02da0c8a316c61d03321c4c19a8ff50a261cbc19f8a8918b20c760b6831c837f05b49f54199837e0664289862c8c874024137919c863b22843ee831c8c5b22842ed87dd292a0cd419f825f18ae1e1418ec31d0cd2190a12fd4950c3a19820ccc72f0332323a0dfc72f037e06643968dfc837f066426b825f0c5a06fc35d854d0e5a18d42e285b50a02377467b80730b4a0c1c4fb84c52ae906fe28988a10bb6153426b86af16f21c7c318872d037d18b628988a10bb6135c358871f084618c4316470b8d761b442e283890dd212b423f462d8e5a15340df43fd97ee46cc608425f8e5a066428988a10bb637e20dfc5010c3e1e042e2862d14c22fda0ccc54d09ae14141aa92b9292a06fc0b3851311421cbc2ed825f0e160664a1d8d6307fa215c69543fd82ce0ff2385c4530a261cbc358880f04ea0cbc3c1419986aa52543978cd30332209a1fec61d0e1e19d433694952876315c4d4807307fa4d24139808503a20d6a12fc355292a06fc397825e86ab06fc28988a10e5e176c2a687a906aa135c282870b02da1e147908a8886ab144c450872f0bb6135c62b83550e16198462c478598ae05b4543425f82da2a220dfc54d09ae141412f84d70a2606fc19f87848f53153426b92e48f0b0d5438588a10e5e31642ed8c570cc31aec2e28eab069a4be2316c64129350d562a685011142176c62b872f0e5a24fc6b4425f837e1cbc2a684d706aa1cb412f878504be06fc39787a884bf1cbc1aa86610c5a209c39794951766275ca4a825f1935209e289872f292a310c407c8a10d621c7c3d2c631176519860df872f06aa1cb4229854d09ae198413a86b10f4a55cc0cc85011a42171447447a58e5a1e943d4d49518b11e966b48ee519a919860df872f06aa1cb42a684d70cc21e0c3c2cd69127e14023c1c5132572525469b8d630562215c9c38d2a8cc30664316c54d28350d560df83550a9a135ca4a850486ab144c45085db18ae0d5431889d70e3e1ac43168d1a86ab144c2ed8c57184a096c39683551c99176e31485da837f144c22988a10fba153426b8643066a06fc31886290c5e1cb439786610f02525465f4781984e140412e8dce8cc31cbc2a684d70cc214043c085c514c232023c0c61f2da630aa330c72f0c3a5254b698bb2837f114c28988a10fba190c19a854d09ae1c7c33186ad0d4a1ac41919267049a09443308505292a2c940df8b4a8cc31414a4a8b928c87191418f86632c4118b60908e188bc70cfc93f45dfac3657d203bc3d900ee57d42ef95a68b3b03040e881ba8b1b1bf431a913e8abb4d2494e80c5146d11a6ad58a36889f4a14aa043fd842a1724b414273a69227da136c9f70ca5074e0e881cd0109073e30d8652833b18643d387fb01464aa20cdc6f91be5000e001819b066a25840e7894f128e4ebc396896683370cd419f819b127624ac0198037007200d449988b311be251c3d28251102249d423487a90f0a1ff40ce855d07f1066e34d938f128224ec459819b1255073e3078d411e59066e019803502da1e043c1819a80cf073c0e9808480ab18a41c6852104d9000e2c6896112b6000c02a89550aee019c37a8033006e28fc45885cb0c36016c379847711fe277c49089c10c2e093cb5d87a32b7209ca02ac95b000601544a783fd00b6113c4d8859d139a2db44e2459d889e26c42ce850d00b1167630a88af12aa1ab437a8577007212b425f89c513921a5c22893e9101e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43040a491ee829f051c0a790e682df097c30e82710582508417285d5074e0fc418486cd02de53ec90d91c121b248848f2922b045a0d84180846508e21fac3e7416f84be187413882c128420b942ea83a706121b340b792ad243647048b890d924424794915822d075a157c23284ba85cb175cb69822282df0b0412f949506120d540df957d1fea13f4138940d2842161492b85d702dd0b0613885d52afa133403582652afa3fd413885d5099a055c09d949504be50340df858524ae175c27e8355061205be366861d2da60cd4111919d02de0b94655416fa3ca0cd4118910d23820b64aa182d90256049422a82c102de1912138cff509fa55f40df8309292a1f34138837f11624be437786bd0a964984a96858504020eca1fbd537002a060c36243b3a43648cc2c3919c86ff1f3434d86811fea13f4abe83550612525419a825f19560b9435e88b125f10b9605b837f0bb60b946de437f913649dc59b82ff84a220ac61d42e58c5e1c7c5bc85db0d6233fa05bc0b7135638aa152c34d06a24be4b3f8d8d2aad09c63e6861d0de61a6c3408ff509fa55f40df8585292a195415b834d06a20bfc97c950b0d7a00b42a595572cfd06fe1aa8309292a097c19a861d0d360fdcad187c50b9607bc37987cd054a0ecc172825107f205b40df87db0fba1e9c3a4837f2afa56bc5308975278227dc15182ff04e213142ee926109b90dfea4a83f70b964e8c2e5837f0f890fe661d9495066a2eac65288af0f910b961fb83b3166e0d541fc8253054a0fdcad18309292a0cd40b6831f05ca2caa1fcc3f70c3a172c3798b168767172c45987c485cb0d541fb85cb0c3a1bcc1728253162d0b963e68b430c3a0fdc2e586f3162e0c243ec87c306aa0aec358885f0fb61b34a4a825f00060cd459e86310d62213497882070af21f243d7937b051e2ba411b814101a20ecc95542a587ee172c3e6861d0de6568c1aa8309292a0cd412f8855054a297452c8a6914c61ac44df8631040e15e43e487db26064dec17c82a325e2213445192f92a7e0a3c57485db0d7a18e4212847d16cd0a9630e83f70b961bcca4a835510aa568c1848335054a0c6c15d8a74854b0fdc2e587cd0c3a1bccad1835506121b34a4a825f00060cd43ed87d9109a1f0c5468a7514d62a1c45b82bb0d62081c2bc87c90f5e2ba417293a5054a0ecc0a0945a87ef0fdc3e68cbc87ef322c542825f196e097ca4a83351fea0c241aa8b3b0d360fdc1fc861d1946254c9c787fd0fb655641328c3e8ffb2cec63486290aee09443d38f472be231ec1518eae87f3114c0b6831d19590fde12893a109f60fdc716961d1b250fde37d85770c52328c49a8c6886ab525419f83f70b9631541fb85b71042525419f825f18ae0c247fa869b12622cb453b87cd18ba216462983f9189213f4628826506a90fe631486ad106e0dcc051883f108a225c3fe83f90e3d0d5662986ad09ae114c13a83550a26140c625874909b209749c385eb1742218c9fe4859a74213ec6248f8718a10fdea4a833f0f9a317445f8821292a0cfc12f8c5706121ab41fb8859066a2cb453b8c5110fe114c624827514c2312a42cc6ad18aa314422982752a46312a1fbd495067e07bc98c8c550d361a0441088bf10b2525419f825f18ae1ab430e86f306121b3400188c325f21af434c892f17422cb46288c4f049e015c28e83f71896298462448c3869a193c31c8c51073a312a45fc61d0de61a6c3409495067e097c62b88b310c622fa459c61d0d3622cc9438ff509f63dcc100808300f601fc1858a1b099a1af497c48bf8c3a1a6c4599287271e1bcc34083090d9a525412f8003067e1954af1834d06a24b148d591892296470c7f191b9046e03540a585870772268ca2d48b38d364e3ca4a837f26320e1c37788b1869a19521bfc655069a5674377802f06fd0fe62aa83f8915f0a8c9e048639742081c6184821a92a0cfc62643098c3a097c34d88210d7e0c1c18496d310af248c02682649043215c4108345068e1874b698b9e9043525419f882118612166a4a833f186120863e69495067e097c498882105b9215e3e68c470f9a525419f861d2da60b72423cb01127257e2413cb4f06862ca2411c347068a2c62410c63b087a0ac42ea87ed038a24e41ae480f860e1afcb69892289b749dc995816d2b5a136c2f58d5c8ff318e4a5c42658d7e0c1c9de869b0d02508412f83090fda099442e8923056e04bc42547ed839a074458041d9ac6a43120ebc1d903ae1fb458084c70cad1fb60ec81d7160252823e3c1eb0c151b3e10386cf08651ece34b96b48bcf094c1a3831e80eb18740c08b43030201d42f18c710cc232ac649845307aa0cfc95c8cbd0e1e1a6c5468cc70b321fe43f688110bcd01d619f92b9030232f42ba896b0cc232d43d98c7126d6324c33a93b1176e52cc3c2832b103a0cb44f48b43049a184c03a93872b8a563c0d793db14e501d665586f9190601d4b2a47b38cc20fc43d4c33f0a0652023c2c2cd02ee0cb23c1d093032a3e9a3c0d0c521660b54853474f86e64e4c5b14717867e577c19447138df25742330c33f065219d4a46462da6f611f49a8460d8c7607122f2c3890da11786139885c8a731704b58436787920d9c1c142dd85ba0d141a48ba08973050c1d8847b008911fe16b81c9104626ca093c1430972208409343fd8a72) (ReplayFast.packedGroup 6 0x2cc21441c180065084595825f167a1ad400c8b39037e0c2434d86ef0dda16dc35c86bd16862cd431485170e3e227c2fd88371665032e1a68eae8033000ca1081bf06aa0c247fa9495066a187412f84fb0032032c5998b3714b62cf4595869908a658240b682bb0d6a57da065c6fb04a2032c3ed883106360aec61b8a752c1230ea065c7a70042032c6398a7d1c8a3aba065c5fb106e18842db92e914f500667fa84fb0006508405281bf0aea0d5437d825f165e09446358c611866319400c869905761ad4229891c8043184c2ba83d10e7a587ca3d8cc325862ec200cc0a5126e52541aa8309066a0c6c15d820a80234b8c65040038006097ca4a861d1fea029419f869b0dfa00441a886530bf205842b486db0baa175c3f6804d0042007400f880f059e40d4a5580190999004600186db0baa525413880110d360d7415882b7019638e4b3f908b13ed032e37e94950c3a3fd418480a504e20d74a2595e300060ac406580110c92026c3e685d50ac600642a584e7099a011e0ab81b28033158c29e8502800752547fa8655056e0ad41a880030ac638e44c340038c3a029432a864d0c4e06fc2c282b50402097c379869b0d024b14a4a95e306a20a8c1848271070e512c2ba83550d9a000c0e083ab0032467c8c49147231642848cc8fe1046e011c0a2856101ba06449c141c18c3a3fd405280110caa0adc3268627037e161415a820104be1bcc34d8681292a578c1a882a3061209c497c86bd070e512c1aa8503099a055c152857509ce070400cc25504ca1db437d8191000a2a1c53a801914d507068cf91472316465c8cc8fe121ee449c1dc8237038102de93080b684e30c1ca9088b084cb45cc2c3916684ab436c2c390ce80231874a4a863900220c1ca90937280230044988420b84ca30ca080c16d063900460df858524ae175c30e9495014a18e4b4e826b0832512c1aa83090d9a097c00196d30ca60a8c15b8351020245540089147212645ac7ea81470462036418087cb0f9e1dac40587470b8e111c45b914f11c5040636d858524ae0cd436687050202082c12a9003032222d45358a8702ae1f244918a7484ab1584382873901ba05142c288ab1076202c3c7844b03960dbc1d781911ffe0e04800420ba16a42847d390d30ac20fd4a9590cf07024342080c6cd14f204048698561088a546439c41018322400c2b08937130e319a065ced512a23a5c734819114f102960df858506121b34a4a825f00060cfc30e86fd07e2029420c826b2d2e4e1c53095c504ba0d341a889f724ae04ec065800d1e363bb476a8e3102023d0c23c8ee90aae08c41da8970819718e4ac095dd14e6554c014802f04c50296184949504e202941839521069e032c0a7c14f0abe1584911414fa2da156c8b540cb8dfa1a6c12f9495067e09c42ea80a5060e1b7438286cd1fea000c18481bf0b0a495ca90834f069a1874abe82e5066a0d5427e96d30f9a053c105854b04aa11cc06591bd229646ec8d283b1029a036c4ce40cb84e202941839521292a0d343e6957d1fea13f438286cd04be000c18481bf0b0a495c1a786fd0c3a0b9419a83552da6053c105854b173a1a6c19f85d50dba0954a6785d705ea11cc1f886890556129c017876f03620e0c06582c105fe0eb41b08739114a229c45587ef0fce202c1c78375089a3dbc232922285ff011c17f42f58dfa1a6c12f9495067e09c42ea80a5060e1b7438286cd1fea000c18481bf0b0a495ca90834f069a1874abe82e5066a0d5427e96d30f9a053c105854b04aa11cca67830d0bae0fc4345849b06ce0bd40658939002a40d436242f5808e0b0417a82ffa32e433c90b822902920ec4ab242f58e720bfc453909322da1f9c17a42ff8e72277445290d522121dcc07794f08583487490a89dd22d10aae34482cf0266129a12ac4990746220c4ff420ba45645c48ce91d72382053406d855f045e011c39c88a911561d44a8983b11fed029630e96d304be525419a830906aa06fcabe8ff509fa09c4052850d281a175c0a786bf10ad053e0a7820b04aa2e1c28c8b6884ab144c28f8b6a841732ac5b78511171d053e309814f195632d42888c82829f053c2899678829f094437d8bab194a31dc17f8ef318750296abe8ff509fa09c4052869b029e525419f85d70baa097c1aa82170416053c2ea85d7066a1f342a581a703a21af44918085116a2514484892912d61ac43f2420b86ba0adc1fb89f682df0054a9b8182829f1f342a586bd098a1bb2052c1bf0b0a09c492b85d51fea13f418486cd292a097c001833f0c3a1bf40a795531ee2101c20094d9005200b401788e12da6098c08e8ef90c1605bc32480a5233a475c118820b202e404c06f8049075e4a42105c23104d2035c9bf82aa814b463c86091e923d63fc489991b1239601241d78269031602920a7c30923ca5254184869b029e1af4376944b02de13140df858504e2495c2ea85d70d9a082c1a8919d23ae08c418087cf0f76095413490092a4a0074aa6420b8d36053c35e86ed0612512c0b782c1041645c212ac8e50556032c042420b837e161413892571fea13f4184919d06aa0c24366949504be0cd411883010f961f4c3b587931076256412a831f0fba4c0c3a488a30e0a1ce439a85db194a082c54342c1a8960c2486c416fa3ca051c86c414f858205bc09d811f029e)) (q (ReplayFast.packedGroup 6 0xd640d98163060e04e20cac195116a458a425c0e710951e3e001850a8c7b1e3c31e48b19162241c47491d49213400c0c890d2810705040414905a5d623b247fc41700520f8c9f64195832a3fec0c3913a832b06240ca48f5a1d6064480f48ef91de454a46fd5cd0681041e083942b027122fe45f88f521111f8e46f87e3030e3e8247ac1911f9523ce0c281911f8504f609e902691df3fb40c890b091db17c4300840c8e9752cc3c2874a91d7098401848e9850a469a473c4e70a0d05460c6912081f703ec0a8408385b2002203fc08300fd239603e807909a101fe03f84d089d313a428248e382ae203a3c7d08d210a061c7d642eb82c60c3a15ec78f057a0bac7db907491bf1f8c83c48c39f7a064483d48bf830a061c7d848b79ca239747468e57030a396a0cac1951f8d22d67ed818f224122ce7d9819120e122c648a89068d5b3ba435648af83224042455d0c7030a44da311c8ab0c464262455d5ef032a064c7d646238c463f6a09fd145030a43aa06bc13f01ad229684e8fdf0316449242fd07305ae430a1d3c3c3074d0b360c58fd6827b06447ca40df859a00c2029d10123b60b7c8d4403783f6014c4524035806e00d206bc13d20ba0504847403781b6217a01ac85f01be035c7eb4033806a00dc0198f9c90ff21fc1188237234522a616b82df235d229e2fb9578910700e406e88828893036c224485590aa112209fc145027d215606f8854914b160c345476981ee1da2441c3b5270521fe8c6823323e521d6027823b0109218e43190c30466427a431c231046e428a17ac55905e904f60a38145027a43ba1dcc04b0771217e42f80d501ba3faa42fcfcf01b2454242cc859206203347e7414b8296217c06c80d31f15217e7eb80cd206d052e06a80dd019e3e4a09fc14b027e418a224d3d3089240f242cc0d5019e3e3a269c3cb09a5215e1e894fe90470514411485581a240da1e0c0510782021241dc2691675209e06880d71f15208e0a4813d21e5208609f814d20dd1d36024874c901f040c09c47fd84fa0a0481047ef8de60ac4a60431f8a2e143c57e431b863e0c6a3f5c1612a911f4e14093628fa30d141a38bc08ecf17c43008410871f1074a948767071d1f2e0a58a508f93055c56047c384620c023ddc23b04390bee09e82d70b721f4417d474b8e9600c218ec45306391e3e15e819510e91e0e051943285d706340c78f9a857b291c15e400984fe0022095c1410255045614082df0011003e08a8465000e003c175476f8492276a3b6c51315d91dae09881648ea31fb41ae47478e622c4a39cc13903651cd6551872d15491c5622a93b51e391ad625f93428753506497993a6824f03dc1dd83a928fe049a356c6010bf210e2322c161099907ae0f5860a8c53131c314464383da00c2314c4c9055e3d3a306d625024917ee27d84f28bbb41fc88d81911f81176e28e8f22880345bc86b818522790b3e01382ce814b0294200447183d208821b7c71508e20dba2e3c2bb188d0dbe1b78b868b0b2bbc28e8af68977303428e8c1488e311c4289851716f911c65c5850f1709111e35886ad0d5e33fa222c343068e338a214c5771a3d10060658b5887f356fc2d943f78316061c8494165839a05921dcc0e301090ece1d98fa901ba3e6a1d9c0d901aa42521d7d01d2286062c8744263809a013c0304201868e08020f5c1eb04c60b3e01282ce870f013c11f80848703017c34593d903050dfe44b871e86eb065c0ca909a861343648ff9009032e0c221b7c51d16fd0d560d0835a863f0c7c289851719290c7e650851d192d0c6e65a8cab0a1e327a184d1ff0c86296a17fc51d0a3e2b320ecc1d91faa45640cb909283b307640c9878285eb15842af924685cb0d2453542c19ffa43340c8916485572bf4557834515310a9607780ec84e32cac1a48b1684cb0b74618420b834e067c27b4201868a2ef20e0c0c7298106fea9b8015030652aa0cdc6bd2cea1ba2065cb1b06922d12052c823104d00860108d611a2a0d0c610402180422f5c1a48cd080430d1c1a28bc280330064904855922bd00662aa856122c900460b695a880071a6c12f94950c3a0c241aa80a50006508400c80110f9a0cd45978c6b1866319c638955924f2176c28c851718be318c065929480230d540e082510032000ca1081bf06123fd4a4a833504be1a6c3e680210dde1bb435e826500222a1c62095590fb6188464640118b6e0cd410085db002230f428b8c38802318a42db82510c2215d419a95590fb617ec0cd8837002216dc19a95590fb621343d786290aea3d1c10085db0416145c1a88ba918ea18ec063945e84cb09446238a8d05760c6c3ed8621192500863e681c1037e184400c8003284215d41aa8309292a0cd430e825f05f20d34010827104ca1bcc3278639054a311c2bc8bb6854b09441528c350a324eaa152c2510df615e4aac8ba52cba1f6a138c335187a32d4aac862901961f6c7a38c788043094437d83351882330c065955918fa00843ed42658b6e52541a6834f061a0be43e681c1000650840df835506120cd412f820b188e25ac2bc8b010c1a2eda105c2010bb615642a8916c8403227c44d85fb24ee20dcaac8c3683830064001942106aa0c24a4a83350c3a097c59e8b2b16721ad40e082f9069a032c2bc87cd16622c5c5a183d10886146431d843d28be) (ReplayFast.packedGroup 6 0x1c010827901760b2420c95c12b1e17cc45395e10539001e52f91632416053482180cf03921e1c3b9876123fa06b488382d1024a001c05a8281239e563c5574aed99660cf459c443188622e3419b8d5e95d30d244eb4a45a416458c0a69163220e410c0678a45039110c619d8c52824f10c4912913d2452442c90f847b024d2b3e6108acd8e56307a55ac34714dd2abe1ac83070232188c3cd4a938d7e48fa531d58f06b5297e6598c5306722ce252cc4b509662b72076c0f701d905560aa8307101d295e06a80cf1f29294635786b1152d293e58a897b14d1291e62e833b199128de35f892285e728dc1794a45853e1e1a51fcddf1a0a004c7104a3d860e1bba51dc25b2ae128ce49c8358879f0f3c7294a2f860a0c0c0424a2b867a2cb2513c33914ed0b267fd82c92085287e6cc809d19c11e6655a87991621286e35786b119f9280ea7b95c10c4528060bf89f293ff327c65e8c8318e24edc64949fd8e5e326a4fdcb010dd127d64fa85510ab245fa4fad24b0abe460a416c82d084527c6a618d60936f3e144db49e798560d1c6b448eb91d62c4a4efc6030d0e1ccc93949dd985e28f46b649cd9cda02bc04a843a916722cc87a49c98d4a28ea09ec13d2071271e3979282938b3f948558191229926f686b913d0316401a3ccc799162924be36394b08ffb26f484d8fdd0316448a13fc27f0ffa09f41408f8c8ffb24bc7c8427f8ffa062c13f827d050240aa13fd02d04fe44a23fec7fd215209fc81249bd937a421c0c38fae937b06440c28fc891d726f4575420d841a2c0a086c10d059623ac93949c1933650424decab700262a924dbd1a1230647c4874901d1f0200124d8c5f90be203c432649a98c76517c327443f8c7210fa4cdc3cb0ca91d461e3841689230c0c1ae43a98c3e1d4200ac003002908467b685611dc5005600a86010b0616041088505002a23dc79282591e22131426186cd08e60ea409584911d6d23de37393f0875317e42f889a90ca5084629e899b0a7a25bc52f4015802a084426284c30a7a26a200ac003002a084426284c3066a0d444fb89a90d8a23dc51a8a1d13e214340b383a89357012c0288efe93530d4471c89f6802b000c10884c5098600544d489f6863b114c95d4015802a084426286bd0986048418e49038ebe193218ec33506a21eb44fb82b10d8a38e40b3850d12061cb44fd8a27131a247c1a4831c920728ac52b8a010752240a4d2c16d0bbd005610884c509860d4415b89f7056a38e400a95370d8a14f40c1446988d20bc24cdc4570a1613ba474c5f50bfa194a3f9c36d0b291d463af86528ba73cb4307899b11210846a4c82110ba626dc4d842118caa174c10884c31362131419a86e70e5a26ac3f945d38422130c35e89a70ba6000c28589b10ea248b44748c910006269465948e988ae13d447484ee934b000c25689a4936f1cb464442118caa000c26286bd09861b8410889b707c2237cad849b78dce175c30f80030ca607cc77e80e506b926cea1b8f2d1675268e0018a8a8ea31b9c00189650ea108464d3800304221412080c45302011fce2e585d70b6e2c0450f84751379174e159869d0c36268c3f985d293631954373896b0ea108461f08210935701a43a849a98a7a25ba4d3c003068126966378ca91976144c9df49a38f8a1a742ca93d527bd26662e595891601264673681b293171904b03497d87c603224bcc69b09a925de2888bf292eb000c4acc9590a1525ce10a806092e32b6c56b8aa9013a2a4a4b6d31d24f6259e1f680c892c3000c282495b9cda4ddc0de4959a90e1412341cbc10a262f320f5c68303d5255651b82f092a71be4b2947c3828e1f0a2e3c5c718b923e604f88f88e7f18e4a7546ad80861cfa24bc6ad092d20860a288208b1b15fc2c649518c724e6a4a7c24303f5251e34c944c92831b1c52248e98e02573451988e8927706ec71c81030061174e34e85d30dd50d961e38364926f06cc24881b8926719b4b3948739962269c2cf444fa072426487a8fdb089e21ca24bc6010bf210ea247c48f092e06ea3cac703064a1ccc34545118a2214642898bf08a23306c2888bf883cf079c3ca8adb0a262b3a3cac5110a322bf20f3cb0315a2147c57b410b8f2a079c085493185ae0b5487d492f84fe3f8a495c061070e1a02402d18d23ce47c48f98587100924a6924901d07ea48ea490c9cb124235ac1a18d229243272c61648af915e437217fc92105fe2b3c2908aec92432bd457e851b15b520165178e25100a390248ecdd3123a147c28e8db4923b36fc2908e068edb16042bf86010bf24dd22f7cd911b1614746c242998bde17dc14c42ef910e4f541774585946e594218fc58516060c7c57a45858b0a0c7c3b64151923a054484c81892109054648e819302a124768659163030a44ea48cd14321d206148c14915a7ce49ca489c3dd12f21032488d58f0c45243e8bd90e10322405206fc3410596037a485c785023524268138f95031640ba47ad3e7267123ce479923c827f04fc8c2485991ea461206dc0db10b123ce21290549187230c0c381851f450b36166908111e64472166c2cd11e6061c7d442cd859a4252483c9a50515220e1109423043d0eb6006938311060eb47b048e983460d7242ad58f06b9209e484916a8fc71f8c78141f38a0a07ca06dc0db104d11262248854916b))) (q (q (ReplayFast.packedGroup 6 0x18205dc72b0e362b347088d8f171a38a430c80a3049e11541ea8e730e2500ee3e68a8300061774066803b254e041c05d863d05c2105c2dc40bb819a1774083952d254e5a7c05d80b12596187c5298027012a086410e8f27085a2624257854a820f02ec01d85050a161394083969f14a6187c2a0952d254e0b2c0fd87c508220f1ca8584cd0052055cb5b410781761414b4f84e3254e00ec7368703122a06cc4ef86750cfa041a2eec0030d5a141401d80cd0bb9170e2e18ee28d5b000c35646dda9aa3b4a356d2a701761504066803b28960d0499a82bd01c24b2c01288b4820f055c08345dda8960d040a845b98006142c058944b0c79033654180bb035e00ecb4f92a70d5a152c20c91d1035a000c2ee955d12220d34ac780d721c604f445986dd2a8203343b187610eee1e1c0e490990b72455a36ecfad1fb63fbc0778a5708fd1ab68e892a72d3e02ec01d84e702fe3fd42ee8341122117761ae899b127113c62788b788177503405d45ad8a06578c31e43f78bba0fdc7ea81851f4d13d68478fd10316445a160c50328ea20020aac155058113c693c85e686eb02dc48c80fb036d0bbe4d98f2d1bd1035668980d51b8906567968cac82ab0dd47ee81931f5d02ee001803b1c7213c405d86e10db60f2c373824906b20ac415985cb0b8a192c4fb8157036e148c17a876d00be0d04193832524ae07b447e414b8b5a54749b340bb807613c405d829f14c2000c0b185cd0b7a142c0ae82b7016218e4326861b25fa0c6c4db40bb89e200ec05d8163060e055407182b11c1259fa05dc4f1007602ec0a581b70372055c09c80e3004a0ac4064414b817613c401d88e30562148a05dc4f1000600ec05d81b905264c241a0835881771afc278803b1c72000c05d929d056e0ad44fb95a306b221541a082ef15820eac1e3811f0296290405b85052342065440091830f96201205dc09701c606ac05d80c889e300ec220865482ab06e40aa81ba88d338e4234403b8076132a1ded35b061d00ee01d81d106a6266c4a68938854b41248f291d7221a4704041c0d10105034e11a87d2817b4bb405e403b807605840e892fb01a60a7c26983cb0bae16ca14fc639135653e4424865681a7074401d816101a60a7c0d0819f14760a9426985c516022a4c27a42a589960584069803b053e05fc05b82a4853f0584a55829f0fda134a14fc1610caa53e432b83510e961b7419640d381a6132a11bd2130daa477a111c7b520b5034e0e8803b02c213c40d0819f01a61b841e587ed1256014450589811472274c4cf83450a422182069c00302c219543f78351056a297c9bb8ac10da228dc1118021240247e48ed91ff220a41048da8ff3077a08dc0a082d901a6107c14f86ac89e3000c0e8803b02c252ac58086550b9a0d443ba8a5f09e21d9e05b920e854b067c00186cd259a1414917924f23e2444415290e88dbb1a2486f45cd8ce619ec3754295852a47322a4d135218a062c7f9403b8076132a076d63913f100ee01d85490a8217341ab81d1034606a40d3816101da4ce4196890b0bfe182433e86890dba1dbc21c40ed80060d5c0b080ed0dc20f2c4c2892b143a28d45058981119628e4a05899e81db000c36687670a0e297c0764767800619143f585050786244a3a2d13523b644149008769236903b690891fd2276477407691068077132c2e683570352069c00187cd0a9619143f583c30796235c3a286eb0cea5234a4b803a8e8b000c2a583570352069c33e86bf291a00ee0108a5f240200ec82091f923ea47dc88282370282034c01c841d1d49102e20588288dbb1bac322969f0cea437c08645cd86a2266c322459da4e60d0227aca311416260451c89d300ae245a25dc26312a912e6b458358896f20844119096896b00341b687668143098405044af8e8a13d217ac92304450b2616484b5095e326a164cc850966323a07bc2c905ea03da164c2f5230215548bc42959d06464441d8ff284f3173c2e68084832b01240219052824f1b8c36e868a81ef156c2a8917c819f32442578c9c800f520400380cf024e065407b94b3016e05dc4f6900502f60c7c05b862304f24b2c03c880f0b3909e692e8e6d087506564f9935b036e0c7c07d8150824f001c2c8820d241d03de50080ce81ab015c72140cf800e164406780d501ee02dc4f88f39063e0cec0dc80c7024e44ec0b68e2b068e47f207bd63f01ee05440b9d2ad036d03de07b8b02819f033c18d80d4824f12ec61040d5800e164452f920e819f1644003845d019e0f8406a84ee81ef2bbc2908ad081ab19ec33983e10c3e02d437492af2aa61032067ca03150502ee14a8060816b1e5c6584007a902164400380b513e60cbc9ad854b017639b40d88127032a2c0c5378349153502ee0d980fb02a22a0a05aca5f2276482c8b1814d016a39b40ca8ffb16062ac406a808b03961e1c3be80bb0a9606c40638ab5024d02ee89d84d7036205cc07b9106816b06cc9568a5f02a2432c89d920b22c6410c8fe8b03156205241a384b6800f06bc2c881ad000e2804a59854b083202d4106920b22c6441c82191fd148a053406782df05ae07248db91dd0f0e08f43b0821d04f202ea106caed150504965a48ae9164502d61688a93148a32c4576820c800f06b452f920b22c6441c82191fd029a033c0e487870f161d8476584b9240a) (ReplayFast.packedGroup 6 0x350c34b8707112221343e0828308650e9e3958d3685c31cac6954107a5fe041a100cd9b1b06004c671410784020b840838c130e56303a083c52d03aa15ec1d38db91b123884347810727760d0c2bb8d05084238721d3c52d03aa15ec1a38327074e041c34b868f1bb50e9e3958d86864f1cac6da42e184020b846098bfb0d2e04945df87b1163d0b86100852d03aa04942bd81171bbe36e46828d890d2e163a08bc25306760d1c08b82e10c2a0f4408383ff0d465862170cd7919b61a5c3d88b5a822f0cec6738d9f1ade0aec34b811684030b841008bb70a5a07542bd833b0dea0c9c3178521074e10841b784290c2a0f443958c05184a1a5c2288577071a1c1c9108891111e219418c95fa88531cac5f343a786761cac602964517910c9e3958bf484030b8419d852d03aa15ec092840504022f344928c0917d60aec34b86150e0e223c51190292c86131c61485c50cad08062bd833b0dea0c9c30a83d1074e0dbc10086972c8a1c1c5e38891111e2224b0f9643112e0c645bc42018a42300c10090fe874f0cec31a8a0d074e591458c8bc504a2251a1d3cbbd163a0e9c600432797720c9c5f1440586762fe45f6964517750fee1a384f085c3101429681d50af610a4218844506de31c419d861507a20b8434b845127761c1c2bb86671122223c4448e4f0ff6204494f84b108d65a8c0c5962d07f63b6c20d8ee685c337fc1708dfa888b108422285ab0d2e041c9dd83430aea51c468c45ab9bfe33e4347858f8686041a222c4451b0510860ea842100f204bcb3f44218c6a1b2421044318c6614b40ea857b04a60cec1a38b79113e226c3959277111629c4b20865d0f8251ac5af442999061cac63f4421a79a15c2202c33b0a5a07542bd8405024a10c42c784210d2e111408393bb068610a2222c4451a6a338a210c2530dea33e46fd8d830d6e0d0c4df82070c2a10822c7c33b068e2de444d9277137e29c4b20865d277630ca218c33b08620cec2c796451869163e1a386310d5e094c6d38ce5040e20ac3ed9303109a228c31681fc880b094c19d8635024a2834202858f0b5626cc444929f137e2d3c68c894719c516ae67c8d831bea0d0c34a81068b1f0cec1a38b79113649dc44589bf14e259044d98cd90cba4eea202c25306761014218ccf1253636b2202c33b080a591466b8ced128e2d1a202cce516ca36941d3c6950f61041e19d810686eb0cdc4e7436f874e15c2193c3451a690bbe6798dda85431a5c639426b8a3610c20e0c5750ba506566f3929b183504960ea8341256902ee539925312a100ee01d80bb0d7215e208bc6150b5502ee3d6803a816f1154354851b071a4bbc38a8831109a1b4c442403b950632d42dc82a1038202ec16580b70d5a045c01d80b481ab0f649838f1c807700ec38980d4822f096c31d82b10536294a06ac03b09ea32cc5d68b3900761da41b740b7838202ec165820d00760a8428380b701aa1e8451d82b128924c5ca20854b06ea1d6c1d740d581aa1c8465840d58ed213d438980d5181a305460f8be5296a1e7a06accb30c6206544449359112e1c7c1a48cdf1a0e4d2c67e40b78a1a02dc1778639139902ee05d861f2da602d4150803b0382059c05d8117024a1ab40bb8769127e26ec13580d5175909ae30f87030c725a5c1ee8a61270e09ac4ef860b0fda0adc1938a3281ab093c49f854b01aa38447018db119fa383c30b83d90692081c3a040d5927e03541b787130b2a172c28294b30be61bbc925922f238e4904186834d04fa163a1b7c631080a593c44488970e361c7a08bc03b09ea02d205dc03b038205dc0b382a10a0e570417780bb14760ac40d781a106ba4ecc40040bb975a18c459c8117187a13d4658872b01760dbc70841178c620d24803811706df401c4d080a31b1504965c3812516fd0bbe38e85ef2c8e0dba150c1c102fe1c5c0e0803b041a0a847258cb10bd205fc3b484f505961c4c2ee85410a1a0bbc2f08e1085df59f43ab82ee86ff0d241bf8888854307040bf89490d76083401d82cb0ed21d8c3d09689065e0a8428588de8ed31a9450d84f519611d8e659967d0e5632c427a8713032a1d5e44488970e3e2eb438dc34918791c4e2e587c5129e1bba35dc50d0bb91ab628680b70a0a22622f4ca1904b634a22f0cdc5183e37b4a00893f1c8613d402b8d1285ef574c17b42a187da0fac15080308bbb05fca558a40838307042dcc0030af34e7c65844e38df617a2218c16d2bd10bb622a9370838332cc62984310f2e32c42dc82ed196a0ac43ab81c1192e138c1a28c3c89c7138c61e82bb2566368c4e1820285db10c43cb8cb10b7200841768e131bde58c468a42ed80760bb2271cdeb1a220aec95942ed85da177467e8c0d1c1e26fc2bc87db05f2213437785b709c5177661e964519110bb679386d10b8a1aecaba893f0472552c95782f90a160d04b02920b2326480c17692108b7300ec27ac6bf060e1bb437782630cea17543f685e089cb187c7e9919512a1138e67e8c0d0f5e383a0e0c0c7038226a2101c2b10866221410185b705321bca266c5d5108d12ee31d82b12a7d02e622880b8880b1a54656403b8076132a201c8c309e9025605892cb080a100c30f8095081912be4579174885b15fcad0956d2b06278425d42e18d1e15dc9dd410787fe4eea066c34d05622654b6881031dae)) (q (ReplayFast.packedGroup 6 0x75401d8011032a3a2c29a812f00fe0f9c29a863900e221249b3951d2b9504be1f389ab0c7e1b249e694b9086a04bc0b180c507360bcc13541c1983a27720cac03b002206540ea85350ade0704284419580760754008803b050e01ec0ca42878076004429a857107ce26ac39f898685070cdc5a042778376203c0dc426b94522232100c2771c6d01061ca8a2f008101de1008c2f00ee1082100c20104a601dc13b82831c4634944ee826b06450a0e04e821484ef531c71d426b8fba1d240b684e105da367210acd031a4a2f2c685834703dd080670f8e53185638dc4f381ef82da275a091c03b0022070c0918c5d0246004401d853503aa01dc2b885ed02961424a3b80710e6e03041e1819509a208040b18a3f0c2a0cec0f7868f0e0e22443d38215014a59247a742158676085415d8d350b4e2dea10ac33b169e171c2d341ef9a4637fc4908d348247004401d81230a6a07542f6814b0a1251dc39b80c1032a1cac6a18d2b17b62d54a1b824f067a22444a387a71ac61d54af841dd8a6a13e444c41c18c7214d44c7861f135626e43fa8a608247004401d853503aa17b42b884ad00ee052c284947700e202cc0608389032a1cdc39589cb024634045c08ddb0d2e1ec2091c33b07fe494437a86af1886591441595bd1afe30145bb87db0fb2185431887b10f4e4bc4432881b0cb61a5413b828f07ae0f4c241812303b9065629a81d50ae226ac4dc8b01053d052e4a895c51fa651c4736896280ef14d40ea857125fe0e9c03f807712a229841e1814b2b9501de1d3853503aa15c403f85ed135618e4284836500e20f0ca5f95cb00ee54741d241078d4a1abc6a540778d920c142ae9637253a01041f2836a8083030406286c907360e542ae8585042a0212008c03b28fa00ec97f803b020e489c00880411ada355c3038d4d17ba34e403b8cd506922de444d932b038101de6a6845517ba34e403b819518ae0e340f788311006213408b41ef9a720706b438d44832b26b431a81951a5a01cc70d89f706824d020cac3d9267a0654a388d64832b0a0c418407788aa1abc13a4041802200ec0838cc90076181c654816d008201dc6db8c111c3e0f641a387df0d4a20b203bc6070d5e01dc13587491142032e0fe8bb4808305b430380cb1b6e30441ec87df05c20102065c6af00ee09ac3a488a116f207f41a283a7179501de5fb83750fc9004601d810700ee00440658d591a9e34ec6b58f1d0d1e1d24449964f16b1032e06584290d5e115428e872b1a6e2f6c78e827510621d24401884d112628ac7968d6328e2315c17e811788660a14a0a40cb8e563552008c33b0022032c08b8c131b72388431983d90382065470b419d8cca197c33384e309bd065634794711c3a15dc99186171709045e6418f1d0a3620c43a4884d2bfe045c5cd86a928e22e5c1c688850da61c5208bc33b1e3a1d244498f2d2bfe2cea065c011020e32aa008c33b019605b408b851f00221cac95f87490bce57fc5924117864e0cec357851d0e561f945fa40cb820e032c08b872b1c0d045e08b872b182d045e29086af06760d1c0fe889b24ee29c432e888b0e5651ac5c440cb8e5636fa03bc03b020e01dc0658d591a9e34ec78e88310e92224c08b833d16b1045e4d78f2d1ace16543e2847716b20db40f7819d1a5d032e03b81070196351c6988bd3074e3334358834904ea114c69e40cb80ee041c35783a7022e065422a8f1d04ea20c43a487fb11260a1c2028bd90d2a593c0654405921a165423b8b1b06da2f3c30b8782850f0d246184195999e2f541a48b791136222c5a994371a7d045e35794791a662f4466584550a3a0d2438f889f11364bc4426932b2696136469385eb127e315c10387af2b760a1a03bc1070676045c0ca8db91c1605b41d38d05057601dc6ef4195880a0cec1d3819502da146c13592bf0e9257fc5a789bf1651065619d81951a1910166e18bf902da101443383a719e110160b6833b0fba4c0c3a488950f6636b208bc3a70676041c202857b088a0cec1298347022e24fc22384f10a3e281c6eb8cfb08ee1a5c15d88791c0915ee5f78daf1b3e339c12983470d2e114c1ff8588880b0cec35784050a4213c42bd826b10661d24aff80a48af71f445e08d3517f913c6317833b04a60d1c3f281fd113e226c93b888b137e59044bf87c119ba3cb423b8d08880b0cec2028347106633a469a8da0888b302c5df816d0a3e0aec1a293f6874f075427a830710ba1324263826313ed0dbe3578d7128c62f82177c3730c42204c4c94107a5fe041a092c3732bda20544c94107820e3324083812518b50a0ea3d8b56824b38fc993828306de0e9c50f812505de16ec70f41258842049419b8b4d013a2e62092c5210d5e07f444d9277113e0d1cb208f47024910865e5809d18550dbe64e81d50a5a0a0c210836f190214842229221071a3302222c347176910c604e8e1e874f52bc6e842e1866e2e0a092c9bf1699041e97f9327024a041c62e828308520a0c1708615074e10c434b8445067a1cac5aa44458e561c1c49093d1111110c63958d42850714b40ea8e39144626e426389f70cae553c7a74125820e14b40ea81250af6108462b836f14560a0c6a784298e56352a141c5770dea0a0c5ef8d3b1a5e35ac1e886150d1e55fa141c2e10c2a51e42bb83a70a420e34395922117b6) (q (ReplayFast.packedGroup 6 0x1660088195020e00ec02c8c83193e3c743a4889302d22d0c0ce8cc6822350dc6494059820e0654008803b03820164088872b02d22e0430b88fb1bb5044619e8b3480b3147c22a86af0e563c74418882f0e92213440d889311923cb402c82b1040632fc04c8cb880b3224c4648f2d04b6016444981c32c9e1a3431d82b125821c2c0e2829b0221070e25d8b3a8383041c0ca801118ea1cac63f81c116620cf479684bb18f501661628059009e23c20e0c51d0d5e1154444935910d6059cae182b9054212120cec68f2c9d0656083819d193e1be45db8c8316860f6478e861710621d244498194833b041c01d819d18ea147c59a833d0c2e265c642419d8df21154357872b03820f6478e827510621d2444981c3074e06720e1c2710c2e593ca1b865924b62e9a08bc38d022d07063958c7f0a3a1abc1d382a1174a2cc461a863106fe593a0cecb3f1766185c0cad64f0cb2496a083c0110076041c0ca4111861a04420cac0cd195101ce36480730c6a09cc70d41718c3e104a0b5c62b071a200c426842b2cc610ca083c0110076041c0668caa820f004401d810702e21cac0668945175605ac653416984b60ac431d92c114760a6c0b44059a8922a4c0d6805882e303340ca8c95019a1cac0b88c3b194e015c49f8ca4832b033464a80cd02e22cdc37a8c6518760f4402b8349194a2de4a38889f28f6328a0b8c72b019a0e9c6534059860e18a402c416ba58228ec1588169861a02fc088cb010ca9041e01d801118ee033629685dc81670cf459b4079815e02c47368025043201e439c407f8c820a72008c06304ae01fc62e807f189e00ec008806300fe14d40ea8003275a187431c872725d217b42b8969d020e0ad41e5954f09f6512c2d9813b02ae312459680a318a2115428e88ad1f6a3fc47ee8faf01ba03bc23f900880ff018c12b8063002200ec059853503aa4eb430e86390e4e17b4b6985712d3a0a8ca25807f1eee324c638960910621e9cb118b4280ff000c0b4816b0026033459a8c6300fe2ea2066c2b50c3a05b426b86fd0a3a21ac3fe8155106a044419a8709260603342f38b9e82d704bc5c08c0f00fe361a097c7a5025d05a60018c8f013a05a46bc8b7117f601fe19b861900fd05a615a861d02da135c37e851d10d61ff40aa883502220cd43849303019a179c5de412f82da26841a38bb2816704bc091853503aa4eb430e872725d226acb69857105460f2c4fb8cab00062eac1298631068e329c0098b37066e3194af887a30f560a2c059929d187504be64381238a6a13ec1f3861d0a7504464708460820f2394a214063807651f40318c5d00c6313c01d801100c6000c0888c4d08a6041c28e8c4b2d0e20bc40d812309fe4f1c13d81d5108615cc07084ad11ca12049bb96ae82475a1c417881b10221474091869f18b2264c9e4836d071a14e462b412398b23124b478c548223313c62586fd0a42048c228861d022213fc33593c70252355413d8d530962559c62b86350ef104462908c5109f614b427994f70221048e69f84fb0a5a13cc7328179023a04460ea95c11001018e01d947d00c501de6df801319d1018e008803b042e04bc0318bb7174e07540018ba517565a1c417881110362ecc088809d09fe4e8403b8b9e8223147c5d98ba91746264c9e4968f06da0e345d793a30b822ec203bc66d0cea15cc9a483f280c704bc0318c9300ee13fcabe927f278e515c19a8c830c66094c37d8cab02da58bc1ec8831033a21945a18613197901de6498253190618cc37d8cab2c5e1d2403b8335257231c4af68cbc80ef32ac0b686fb18e2580c33389351685018e09780632afa49fc19a834704a6048c03b89a5194e044464a4123868e31dc4198c7480ef571c0e14063825e18c41a382530df6000c0b48335066e4ae4091816b00c605c43528077073a325203bc077024a328a0b8c003194e01dc64d4063800618c41a3825300c61a9463b816d07aa579c1468a210e3220c2031c91d1b7e27644ea80631b9105ae1a395c703822dcc0b682750a3e1f7a0b4c1950d4a07740f7811102d205b464a4169868e094c2ef8c9482231a4c352809d068e11441fd852109622de40b58169113a226c408881b2cd611acb1593c92cae05c415f8111071618320f7c631068e094c0f7836f00ee31da0f7cdaf2c3a35ba0eec1c10387070c0b68c8683870d1c2f383fb2606375c451842283830d1c6d081ef1b3d0656001834704a624740ca81c1038605b465341c3868e094c2ef83fb1c0d0706ae387e51bc506566df8da92c3a35d2097c52d09f64a4a091c34716ba05b44eb8c6280ff05b41ea948f0cb20672008c1230022316a03bc6af0a3a0a32008c03b00ee070c0084077802200ec03b80c70a6a4d7439b83e507d207549b785b1127501de0ca812300fe01dc10081c1079e05b42108631042a268421840778076075403f819500760044091853500ee15bc272850880ef14d44d5863f0a6a01dc7e6939b131e010203fc19500760044091807f03aa0f3c21081c107ce14d44d5812f28ee01c40ee80c5288215c4a259367297e00bc0b18287111904be1e7842103820f9c29a89ab0c7e52e421a80c501820e6c1ca826b005604bca208571297e546c0b1853529720a1c1a082bc850f02cc318816703b23d3c19a82a3120e179a097c4f9294e4ddc207407f8076) (ReplayFast.packedGroup 6 0x32fc31a96d320b2026c45d40cb80b2033c00180790146323c065800318da4edc65c9471197e21f459f40cf80f2028c28a805909661aa4067811103020cccb3781170e2a0e346468c570026310208bcc8718a2004c61d411180f2033c02c80030a9a132c30e86a90966028c28a86fd0016152c9258f7d1ef63dfc397807518ba32aca2c8c9328ae004c0b68f1d016e311c8a0882f19861b24437863524560c4cb0387092419033e065853f00b201e4051800b00061cbc0cc8c7113fe4a5c30c83d128e21fdc66180cf00ea3172067c2510df6585a065c059000601e42a684cb07c213f49c786732ad21642051c05901460604001800b18fe31cc62580132cde30d2051c05900f2002c0018c830e5e31fa049d0e522fe064480c407980b2002c01d801100f206740ca927f2572028c0ea800300ea0d6437b862f0a424db4049900505f2055415e856302ce032c1ec84dd106220bc3a487fb1082033c5978c6928f636ec5d140cf87b201d431786af0dee000c95c80cf0c3a0ca4999868d049a17fcaf6864d191616dc41240cf967e323c2cc8cb881972cdc10b8c8718ca329c65184510d3212c4092874f04ce3fe2051cc8318ee317c6398c7b00065a3c63f40798022060402cc00b00b201e40518c9d0f9a1cc464d40a380f2002c02c80a3190214541998cc10d660e3429f8ca9019e1c52051c07900160164051833301963c74418884d0f9a59bc3988107997e310c10185291765032e3e6853f0e62329a051c00b00b201e43e6873118fd01e6005805900f232743968c9e80f3002c02c810719923204088807918b6031430f893f19820e3428b86af019e324422892a500aa206c2db889d0de6032a03cccc90c5e145c357854d018a24fc660838d014601e465440a3927e33040bf85e905962ed40518057188904460058107190201646378cc90c5e145c0628b41252e1fdc3ff938d084e1794660410780160164396800b00b2041c06280590222145449f8b4319861acc1c6895d1925041e00580590e5a045c02c8c7116864a5c3fd8106822f0164088c72d1905031e1588f68814713d4302952d043d01e61ec8f1d0e2a20c42ad90f08017095c0888079001627f464f400b8222066406381c10e5e145c4af86390016329c05183dd04ba4e1c0a5812f18b20cfc38b94b30f0a05ec0d7958f006210e41b18a728147329c2a687a918da316419b81c2801715342a0800b022e132c1648c6d0146406a0e0c1110332031c2a68075198e31742598f7704a2070418d8cab08aa05b426d94dd103220bc41a946110224c0c1c483210cba070c63883dd192627e42338e6d2825070e12880a30c324a2a0e0c0c70222331c30e8639033201d462e82511eee12cc4b586fd0a9a0f9c2a0800b022e1cfc2658c9318e20bbc0518cbd2c96406c2ac8fd9039a0d4413c864e83332cfc3978b42818f0444062c0c70e5a1cbc6624041a70e0adcb4b870313be0854ac0400b8a82045c1f3873f038618e42ee87010c3e25447e99685096a02ecae2860b018a01040f185c10132002c2cb410b867628aa063ccc90e62331a03cc1110a9a01e431c80c7141a000c65740c78c3e5a5c1ee87010a821fe44a895c5018a15f434e95af06f6172c1359531021501e60ee811100f2000c3968c9c80f3000c08881dd0382153428380790682031c3968ca904020662063c0c70562530475741998e5a145c357821903321f847fd82a3288e0d6a10ccd2d0fca2fa20ccc86901461d245938b57068e066203cc54d0a0e1bdcadb80790e5a32a46378bb5168221a41ea86310c32028c12788311ce6219210bcc6501462cda03cd5c1288e01e20e0c0030a9a25240bf81c10e5a08061418c5a83bb04442a681c703ba000c1598201270e560415b8215a7ce1414af94201993e04440f7854d063633246558b4318e218640518869280a20c434a87fb197a1fcca1941ef999225ec5a141dd8222150400185dd27de070600185410bba0d0408b814b0c72000c2a083e70a9a25240e088490ff2068490341c18a9a0f9c2a081c30381073e4fb83568383000c4a4850b0b7a53dc0e08622838b1a742e893c28387012c028843e838319cc0e88645124d0676039833f0021065629686fe82d342fc8ab81911fdd044601d8073002214d40ea8075067e178c80280930221045e31c8e6d1fa62732088c1550e3a0762039c059002201cc01d410791220442039c0cd0a6a07542f6814b0a11016601d947d002200ec083805900e605a46ea8e230a36045a0b4c059020e135c303801100e600ec08bc4d7108614243d081d514764b0473693b3100206bc31e407380b2332402c8c9d0076004408380591c7e135c3038c81176a3c74418884d10061d24357845504ea0f6437c8349022e01cc0b48195188a075419a835b056e1be4144925d268209342fb864d2bda259413c8cba80e73c7441883d90df201cc5a68d1d28f651c468b4073858a01cc02780510faa2924b4185a32b4101ce0398cc0832b1abc22a82751e3a20c4401884d022e0d243d383d90df205a40ca8b4d1a3a093ca3d95f10c6a345c15181ce832b1be41ec8f1d10621abc22a82751006213408b8169043202bc5a08f1d1062200c3d386af08aa09d412780a30e7a57c47398e79054609f414085631e9e397ca0a8e7105d211ec72c416996c2365ca3d94711b29))))) (q (q (q (ReplayFast.packedGroup 6 0x6a40d280c30e1a140c030861d00160d740ea81cd009e06a40d2800303a2033c06996d30645034e005835d06f601840ea8003009e06940e681a9270e39b4044c2bf0751013e1ae804f288e034ca7d808881a7013c005835d03aa0cec281404f84360d7403094fb001603fc09a80d3009e4c4c16389e903a204dc0e681d50006033c30e819927ce163477c865481ff002c1ae80610c3a03fc21e863b059226a207fc35d00c2002c38b8003270e0cec005949903aa21cc1ab833501be031c07f8c05185a2f6c0808c1681ff093462c8c8f18fe329c12789a481a7002c467835d00c2002ca4c81d50e2e000c43982970676034c06fc0c71241034e0638c59191e331c0808ca6818f1cbc6498c4700263172061c279012b266c4bc406186ba07440e681d500160d5c04a804b035206941bf8061018e0d0409082cb01a6570c061867d0d12037c14184ab07221352069d3cb0ca90186005835d03aa074404a804b06fe06940d4835706c60734a4c80d328820d0407f8061075e57644de871d1262349469187311a2903fe1658061023603fc939815b02da0314658833d044a0a34134c93108c508968cd91d504d2401a069d38701a60d0430f804b05dd034e15d80e0812b0d5c005835d03a2034c12c809500160d740e680d3018e0d8c04440c786ae046c06380ff0bee1672063c11b05fa1e8406340898112576204ac2ed06824f9c38181210596025431a822486cb0dbc05a42fd823600ac07f931304470bf410e40d38016034c2a2836481a70a5c1b1800b06ba075419d94990446034c0de92ad075e22c413843758bee26d2069c35d06c6088c0d394fb01a65762111c00b06ba0d5c1b181d503a20cec0e6949906ea52ac0de813306820b2ca23954d13d2187c0438655081a1d0c1138297116209c411191d886ff0d5c00a84cd0ddd0dee31a82c928050dd61ae81a700160d740ea836306ae0da41b7829711622eb21b7c00b293203121b4c1d50d7a0054abd84a70dde01443f643658c72234c329436380160d740ea8958864f0d8c1938c2a86c71cbc3988c2e867b2e3c3958b8c867723a498e43278e5a30b2191c6530caa18d425443218ab21544361431381ee21ca17ec93d04490bee27484a48157039c0554201826e1b2c09082011246148c1fe88e0808b4de402240ad80a60b5c16a90f8815702ac05642f3915224c48814289a1d2065c80e427192ee144460a851f184109865ff834919e9041e35e8106846b0cb433e933904c20cbca5581bd05120322044c9bd0812242411a87d30a9e02247e340d3937a102448480d304e10bbe2d48413140a49ca176d3e726990ba683190a505be42d2170c7030cee091216ec53d24f64c744b381bc85931b1c2d785b50b92074a15fd6772cb10aee736829685431b2c491429d826e06ca0f7c7032cd9050e4108142816708340f786f10a2602ca086c6bd0d9a4a3c2fe86092d3614f4a4e969508ae11ccb5084a5094227d40d58449053a552c0109219245245bc1db810c85374ffca82930105d50a3e16e8c350a32311a0e1c1c31de10a368e48fee80ff570c12d829700fe11c2144d4b30f0a0a22145d4ab0e964ce41cc958c851300c450a93e2850f432c8ee82fb220d0a0e2518051142d09e633686730949028e7fd80a3227509c6876902f225e020c895400981261dfc459813d001227120fcc37b006207e4ab14187a27a45bc0c39006822332c402e89eb13de0442135c8f30836107c8284267826e06ea132d3ff05d5080609b86cb08d1064671c81370d9608020a1c823096e050c82e4185830a3eac0c39082830b06440c28fc48387070c7cf818720ed070e0c881851f71049609281c283c74b9c0f1841100fa0da2110c39307710806ad582208217042c100426392421d1212eccc728fe324a126cb2d16662cfc0098b2a83c7599c4be8410814b029419b8264819f1b2c98981e30d12033a10ac33704290916048822083c308e40f09314825b04b48b042218b62285c09981828407080c62e4219898a130c04242178afe262a10acb431672144c59b42038a2631420f1c13728a24c4a0eed1391ff2062c8644145828a42440a49160828b05340a290c8838722ac8af41c1aa1e3b4a0cec06d00d60c3a086c14d1339037e1a080df0219028605080308333151429986cb026a4c4c16382630d1227a42089677094e4b9c4b983c083274464819915b071e45720c4c9db094d05b612281fa82970a5c072954d27ce009c03f8220825f3b5c4a1412da19206447fc4125824a06240c99080824b44740c69094822f46dc8fe82852085017e2bf958300be40d44a088f90f8d04461dd8752820f047c08e944b0259033e25580cba7fe2b02055c0e70815028e0c590ca80f31414b028ffb031644ea031c54b0ecd01662a085dc80170164051803b033a49fc00580630c3a1c3c33a8f37257202ac03c807503aa207480281d90e3a19342db8c85192a318c4b48c9881470164065966f0c3a01e40058003030214fcada83352da6028c6da8d011a96381c60789bf265a3b82051c181190a028c62740cb80f201640018c9b00f21cbc64f40ab80b2002c01d819500c5028e0098c3880f3016400580790146153400180cf0196329c78e8831109a132c16480ab066659bc08340ab8006329c05585150a9a1bf4663854b0d5e3df438a8389071a) (ReplayFast.packedGroup 6 0x2c020804f00be0ac429186390c3a24cc4a8870d0a0613ac21a408389460594110405f80e2000c30e804f00160d747a781cd01861c3402f899b2abd017e020835700e218740058f4f009e0d740e680c30e1a000c19f81d126ee033c02f850308ae526443981a1094a1b1c4d480a101be0a942a89109208a47848de808323a5028630e8322811307440e689db0ca9017e30e80c30e1a06844a58fd30112187437e86c70c6a085c02f4071809e010400580a100e2014424984890786028c15a82b1056e27dc504821919d60d640dd8639085e0d044d881ef0f2a186c3504071809e002c05182b1056e02ac0ea96c30bda01c44a885088157028c020958f056e0ac405091d1009e002c23980ab03420d6406b852306822544188817f0a060b04871816911661c7416b834a8157028c020958f056e0284027800b03760734055850b0166115c94784ab29f21af4acf40b3809e06ec05080a306a20104ac791d100160adc0e680ab0a1659a415882b51266526408086bd0da2086437584c305ea0a841fc811723e202cc8ee4101809e06ec05080a306a20104ac791d100160adc0e680ab0a1659a4499949909aa567c1e3829f2d624bf443f828701660a22055c9330c3e02ac28284eb08ae12ac35e9677082102ae3a884d50d7a1bac4cc84168147002c050835d1e9e0d5c4cd81cd06d21352050c00b009e445402094f702ca128c05081d529320d92050c05106ba0ac4291839313ed013e020800b293211cc29e8533035a06bc0d1885506b2013c001833f014602848e88a0f0a065a644878675262621cc09e84af0ac2107422740a3801614f402081a306b2013c19f88e10b62187437e835d056e0ac415a8855035e06b4a7b80ab0142123c051821d043e18d421640a3801601040d781a30142123c24381ad10aa0d7415a82b7009e53dc055853d06b20cfc2d880030dfa0ac4a4c88cf125e12d41c087090d3e438c0b487510bb2248436a8858814301040d6800b03460d7415a82b7009e53dc29e8359067e000c1588533293205940b785af054221cc06f814e809f01040d1835d056e0ac415a835910aa06bc0d6800b0a8a14cc29e83410242013c12c8239258a087436385af0c6a00bc43a813b0142239c1f781ef0c9655b424695750b2232c40518a5703921e343db918d220647cca1e91ec814745fc3699184809f002c02081a306b20d741a08121056221540d781ad0a6611cc02780a111ce438c0b4813d11662714498828502562f2c3988bc28143013c02081a306b20d7415b82b510aa06b40058533293202ac05180a1002a02d2050c00b008206b40d1885506ba0ad415b80ab0a66526405080b48157187c24681650782276c48140a38082068c1ac834110aa002c299853d0146187c192870303e612d40f7864d25b655741ef945d082d028e020800b035a0dbc050c6bd2af6129a04dc96f0431013ea7b80418016013c15a82b1056e02840258e6d12da01041a881d5035206940e982350b5e53ec15080a30c3a4ae4a4083290a0657140f189328083013c050804b0016290c02780a1056e0ac400580410dfa1874055825901a659eca8a8635013502ae02087170006013c050800b05620adc736949901550106027835905620ad4005834100820484165821c8157002c46788730156070c20183f705aa24843978c4681574ab408e967b1b810106005804f0142233c1ac8e6d009652641a083db0082141c31e9131030e4ab4b3d829324e619d433e944b0dda16441348cb08083012c4ef83db0e0639b4158861f008207cc04d40a1809e0adc15882b5001602840e680ab01a621d42d792c50d960bd2055c04f014207541a882b70562002c05581012572520419492fd0a0619d42c582dd263a0fac099860907da190a080c04f0156578c00580a1119e07340ea8351056e0ac415a949902023544165890b26720cb428385f70bfe182433a86892bb226f408b81d30e9651cc1c8968d06d5045e026893102d9040600588cf29f6028a055c00b009e0284467837b03aa0d4415882a32932521c08080030e2e21cca7d81170156037c2a440ab8016526402782a3056202840ea837b119e521c08080030e2e045c1a888732902168437e861f056e4f9c05595810c9206640d381b512420a3c11b41b5a3fe15548fc411790e6045c10a82028333002c467949910e606f42868117018e098a08bc0a5049a0cdc62b8ba118ba30c462c824f040e2722080c00b009e028446781d506a20ac4080811701464ce44ac85a882db4e044c64135818a0832051c1d50016526408585490042271c49089750145045e0059487009e02840ea8351056e0ac4a4c88f5021604d40d38fd312b2483c08b8270826b013c0508351056e23d4085800b119e0754158895923ba045c8fe8931173d0406a7d80a1809e002c0508533036a03fe0268a428143013c15b82b1001602840d980d3826e04c496285af10e90286027800b014206e40d9853d255a16b2050c04f001652640dc81b306b224dc46792ad0936127c05086fd00061c5c439859129a61c2434582cf270a0b342ad85610d850286362804f056a002c0d98131056e02140dc849d026624dc1ac949906820b2c4ef89e901a60de405040d38e06187caee86490dde0f342038591016901864ac8150809f002c1ae81d5039a0cec030861d009e)) (q (ReplayFast.packedGroup 6 0x17c1908cb1036e1b4c09b81312baa013a03fc00902e5018609b86cb02425a840304079801215c4736800b29320024020803500fe4ddcac795c100d23cd435e8087021a0b84122873306b6079403c4087800614142ee92c880ff00240dc40618b620a0a022c6bd05f500d6090829d2d420642004c00b00c204843818035035e06b40d18041023214cc29e847300fe011436680030a0a188c871813d002a0c941a680430286024c06d800911de29340f082810066021c1df83b110b212bc24c8126810f021c2af899c810f56448a4822f054d011603f800b00c2048401a81af0346010408c85330a7a151c0228075067e4cc40ec850326d619d49d880871962017413040878e5e133c5d940458a0a188c871813d069a23bc51d8281008901fe01a806102f605dc00581210e06068c02085330a7a4ddcac795c11e6a3c241ad86bd002a07940418079a55e1954474861f024e0d9c20640618016018401a81a300820464299853d00060d041ad89611221018600585330a7a01840208163006a068c08c84d52a6a567c9bb83c7133653e41a689110a0a140c30e841080c3010403c834d0682002c29e85330a8a00d40d181af00c2238430e807f09220c1404385030e1a19cc056892c810f03ac0b7806f0caa1aac1d4407f80f20d0430e86fd00820d34005853d006a16c40d781ad034614cc2a3887329a601fc31d89a9052e1fbcb6886c729ea116c253400981b60024871407f8016151c299887300fe021c4904009801223ba043c00b0a8e031a03fc0350016151c29988730346053a03cc00b0082151c29e85330a8a00d40d1806106b604640ec86230a0a16c40d68329266a19b433986750b16129c03c843704e60e5cae94079814a00844908087025901862d888e126ee563c04895c100fa01a479a835b142a250c49683410746549c37e862511b500d600585330082018401a8079299e01fc00a86e7057a0d4c0ad933880ff002c0208035299e0184299807f00060d3c055407f8016010401a8079299e1af403082bd02be069c196830b03a219d434481890dd101e601a8061001614cc29e804105f2000c1a08078806b002c2998041006a01fc0908264812b0254194407f806a01fc005853300820d4c0b1936480ff010401a816300c2002c299944b057a18f445b83412cee1c241a686fd07ee4b6c3f1807f05a2124408782e703860b34115827d05521ee43ce820f0b36270203fc00b0a6609940204035808200d40af8353069e01fc1de93390496056a03fc035001601041a7835300fe0c0c05a8329011219cc49640b5801614cc0208035069e018429e82f900f3042c03c407f8016151c0308035008214cc1a780c303520d4c0af830f047a0a5c439807f014a24840ee80878e5e097203fc2970a923f9c126827f066e2e8201ac061001614cc29e85470082030c15e863d006a04840ce833f069a0fdc16585070fc6187c5298223038609f4022c327159e32c201ac06101860af402f800b0a6614f42a38041069a01fc0d881430c7a017c239850307e20b3401a855b0776011203fc3f7057a01041a6800b03660a74098873b061e0a5c12589210da6013a030c00b00820184072954d003a021c03f84c3127101fe04380610082002c299834f06a6511c0af807f012a4daa043c06101ca01040058533069e23d41a9954d004e069c736853d05f2021c18380030616042c0a5821d0a0a58148db91fd2416410c88391cf02920342043c04100c25534005834f06a600a4a2381a70a8a01fc9b586250cda19cc05684a680ff0104030954d01ca002c299834f11ea0d4ca2383e3003a00a47368547021625648fe861f05da01c4517840d0caa0df4aa9407181a60082030c0c3001614cc020808700fe0054372807100c101fe0438003001602d40908087018639b4299853d0082032c1a6830b00fe0b2c10e85051cda01041a688b1001614cc2c88bac819714cc03040b5810e000c061800b0a660d0403040878016010405a80cb010e048479a833f11e9032e7368936810f02d40618e6d001614cc2a38041132204dc098849b093e1cec79a830f2596089c1258247010e0b3c1ad829710e6032caed813f0802153c49086d320ad032e37e870929a61a2a05ace6d001614cc29e85470082035c0908f3511ea06cc1a6873b0a0a032c05a40d7818639b400585450a6614f42a384730682042c0a88507080e049414e8873240e15842d28192801322cc00482df1389034e490872f0e622772068c0d10229033e99b891e81970a5c45883268187533c02040ad8caa194c1e286350745014e0568053220a0b648da40b390ee276c37740ab92b218f2051c19f0659028613c80cb1265020e0bf92e480e34dac38787110a0617d498e405f830a1b0a027c8bf11490106020805f033e0d640059499009e21541ae82b505620adc07f8071067e000c956813710e6037c41385610aaa45c2038c00b01a6067c0d592ad026204dc1a0817f00e212544ed86ef01ee02d2038c071002a21da038c5051002438c0b489c5027a1c7416a82850d06167a02fc04f001601c402f82b5056e020c0e68351065209e456089328107017c15882b500e2013c020800b06b206ec71c852304020cfca7b80830146290c05040a38c72000c30e86fd092612241e1842f073e26c498881eb0bb21a7c34540a180e2) (ReplayFast.packedGroup 6 0x19e42fc88cb00061c8c46a872d038d02fe25f80be815b030c00786790ce202b45ce89850dd5030e33c86710dda19e433886e9001e17545a840bf801e00242fc856727321db406340b5801a15f45428a7d06e629e2007c00f0137002445c400f8196003c006836d11da026a007c0cb018619e433880b50dd609242db80bf0be21c3c0078009001a0db430086030d0e15f42bf80d1295a10443fa821902ae53449b48a85150e2a2c53e8a7f150629d434c86f508a25b4cac78a6b06623a843c48a77062e033a068c0cb0ce202fc2f89584819f3b4c2b08f2e8197030c33c8671016a1bac00783cb099227da061c5f10bf2193c05f958b001d02fe061800f120a02fa063c6010d0a13bc17f8f82817f030c05f809b8012084404d40bf801e02fc26380c6812f00342be8096802b12fc00a40bf817e0d72061c0bf0cf219c4375800f0796030c5ce800d06da18042f8958f0822032c001800d06da18042f8958f1d59032e00780c7801200342be84c9012e27da061c0030183180c343859c817f23dc00740b5801e02b63738de4801f003c5904043808603d42ab40ab845a08ac78a4093812629f2052c75d0f850126006836d0c0217c42088abf14be399a007d4cf001e00341b6804911da535c004809a8093003c0248003014a55742a940a580060024570955d0ec9012600786cd0c061a1c5ce8003069a0cc4a698a5f0091026e006857d15fe2b8204bc8cd118a0dcc45e400f8cf219c400786ec812b3b3c1148ed0801f533c985854d014a17c404a89010ae615c400780a3013600341b686010822028400480390afe1604284852709ce55441b883ad29ca1b3400780a3001a081404b82291dee3a44a808ebc814b4c2c1258b9d061a039c2f885f912363bf2024c00d1da63ccc74a95011d85003e05180090d9a003476f8edd001e3a3a021c04900863a1a051c00d076a0edc7b540a19d36544204dc0090d9a003423c83b31dbe3b74007c00f1cb9025e00486cd001a39847878f0b001e3a4a04ac6790ce23cfc3764093801a0db44f14091a882125a044c54d00e501fe78582291de901e6ac7865280c31b74a6a8ebb031a3a3a02fd50f038239740c78eba802315342998010809f3b2473a818b1d390116658805d08dd007e00f8044806b00d401e92ad0b8500d69568034808b01ac08d404185ee0bc201acf671dc50066b1e870c801719542c986528013002c00480350d7a010400c815f2932000c0ea81d106a60c2c022806100be013c22b9695033e129202fc30b03a20d3c35e815f00be1b8c4ed84a325ba01340cf8a1324e50186261821913ca012c4588297019d017e35e956b0dd2129433a80a2809f010400c800b001200d40e8830b02be017c02789db094601343f6405f898606fc10c404f808200640058009006a0c2c1a986bd2ad60224250404592b214140cf809b008900d6020801902be0024005834f03aa074401a804f0e22018409b80a0809f0064020835303aa002c004804f026e1b2c18196a50f7a074c4cd80890945013e01a8019008207541a7800b293201e40af8009061e092ca6793ff2cd204d4905920f24221b4c0274035803207440ea8041069e057c004800b006a018409b86cb01425a949b584570a0500d600c81d50082002c03f805f006901fe00c804106a607440ea834f0016526403c815f00120674187824b047a090c9ff89590a1614140cf835502fa17740bc80a109460a5c0fc810b1ee201fa041c74b02f600c203fc071052901e600c80e50012002c030813712b5018600c804102be0c3c12583530ca900d6b5085048033002400c856f00fd00660058041001200d400c800300c21bf40b1807f097a13ec27f808300f204dc09083032c2256ac0b78e3906b623842d88183142a589c384812e80f3002c0208009006a006400180788107000ca2082671e6a02c203fc035001601040048019000601fc19f8083026e1b2c0db95ab053649b4b524083803200d4020800304c901fe0058041001200d400c800300c2058c04a4019801600d403f84c300821b9425f80150012041c35e81630032188c0418e391095006603f8041060e002ca4c8009020e00d425f801509861b9435e81630a0a17744b7808310960abc0ec810b00320082041c03500fe0104373865480ff01fc0058009008200d40308121259101fe02080350016002403cc0612a421952030c163048e0bac09b86cb024206dc0dd95ab01c62b04980926d0955017e14d8504806b00242b88034809f1c7466340358082013c08c800b293201e40048035009606ac13c84a300be1af418680030616066c25286e9008a02141dc845708b2200487180c1017e23bca93827104fa271202fc04f00820464005949900f2002402f80090016013c01a8041023201e403f8083001600240278035012e0184a4c831280ff025c030949903b20244043807e812306ac13c832880ff4cd403840358082013c08c800b293201e4004803513ea2004871871d196900d603f804f010601fc4d3803480ff013c0058041001201e408c8035000652640ec862302aa01fc043c5dd0a0901fe38e8003148e04b42a88cb480bf27d440090e30e3a167a01ac0410016002401a805f02620c3c12582470ca9017e00481ba809f00242b88079001600240278107000602aa027c07900120104005807f0ffa))) (q (q (ReplayFast.packedGroup 6 0x172026c04d2359028e0048ae081430024050407ba74213fc70d869f04f6578432a86352aa60f2401485d900f64b2a03ec61d0dfa4e8427f8e1b0d3e01f413d40a194fa000c5448a7f2712178c03a8a85117229e4b478a251501006e2bb86b301722212009c0132cde000c00d83330141006e00981810035004e31b80030026216c3cd4013830229dc00180131511022e29f8af8802759bc00980a31529004e009808b0a7e2b7a045c0130116095c565408b80061064353859b0c6e59bc337808a8147004c53a40a196162a7c0098ae481170c4452c808b001a0e343288013153d025e2618015098a073a04ac4bf00e215b202ec05d1515024e2b18038812318e421d408d8caa553c1af407785ca2a3c1a38a6c80e300e426484c713ee110432b4061867211d201ec0771a6500e6004804309f62a04a3e804309f613fc00480612686024c001807108a63a2c046803914ee00f40488ac515722af425880b704ea003456183470712496453540918072023430e8f230e922284032c1fd16e900f601c845300ca022c4b88f2304ea20bc01e834510225a3c05b8993153a2a7c1b68f3080e33a2c5558ae7012201c43528acb0c3a2b7422a8275068e2dd2049ce8b156e2b24575809311d62c4c038869315b62bd417f86a9279e12c458492d7001a1a7c1b6838d0a722c3a049ce8b15b6097c35a8b0f15ea15dc3158f1d107220c2038c53300e101960328aa681232aac54a809d15cd018602184ff00c20b1430e9389067e4c34a45835b251a1e149a080492d1a182415a82b70ce60dac4ed864c80c3010c00484ff00ea000c0308a91067e1c5c1ad8359065236ec0b382b5061e29ac172953313ae2af2030c0430012000c1ea8061067e1c5c6dd816714d618c404684dd0e92228438f82e514e90236286857081172bc454b8add00262ab2041c009151901fe57a8aa515b614a4587400180021e4203ec0012bb901e60009580808b000496f4043811a011402184f91501010e02180451516011403c807d151901e627a8045011a01e42b885331086114c29a8a8d14a229d4172827514f501f63958a8880f315c457585350a662b2c56e86af08aa1cac13a8ae710860e9c1728a9480e30644b0840659522027456240618d4a1ac4550405f8bee17fc326405d944e296a027cf2d15090126a598082808b15349a18072808714dc2b8403d95660d1455040378162578c03d803680731a943578af0806f510405780b1052e009c05e40358cea2742008c91102a1003e06e953c801b146c38a4001801e00e46f280110002003401a8161001e19e4343857d0afe010c77583cb09a654bc1c3812913be1eb49898ebf0022003c0388f4c801b00dc006836d002223b201bc011006a00dca7d8e9c806f004401b8e75001a00f40088f79001a11940048aba800300046f2403d87ea3db2000c011001a0db402488ed0a9a00d4008800d1ef20edc01b8e751eda0fd406c844d1012201c3f48759007a0004aa38e9d01160564764403d806e00d4a7d80111cea3de40068e9d009e11940a48197002219c4007857f0afa5a642a685811afa35ec6bf8d810d22183c3838891109a00f41c4955110e214c40e3403d80223de401a800d1eca0d84a5d819f03e100dea238035802200d4006836d006e23b401e800f0afe15f400893ff00be3e240228f6d001a0174004820906e6110c1fa8ad3012239d202ec009001e00342be8ac506e62c1201bc035006e00f4007801127fe017c7c4800900b900de0088035007a003c9ff805f1f1215f4006836d0cf21a1433f86711be200dc3bd405f801e38ca02ec57d0afe2b8a01ac011007a003c2bf857d006a535c0224035806a00447c44035807a003c00894d7014615fc2be85811dc63de47b68479029a00d4aa883c505c611cc740952f1e2202ac0884035802200f40078cb100ba3b8c7bc814d08f219e4342805f1bb2129c01a895680bf00f40078cb100ba00447718f79029a3d9423c857f1bd607c41c680351cf6112a01ecde5007a012600785f90be23bac329403d8ae600460078011007301bc4d84011802217e401c86790e52071c004803c8087003c6fb403d83fe003c54440399bca2e743018687007a00e41a981a7065600240564039973a003c2f88671007a1c3c740808100fa3bac00886030d0e534c02180390662556c02f80488087003caae80610f3500f65ce800f1dd60044004835129a61e6a01cc011299a12d44734011802217c42fc800f173a3bac32640118be219c401c801101e61c3a008c0390be219c4387857109fe0cfc00880b48073075404b80390bf217c4326800f01e2020408f403980f21534053803d00c20284051800f0afa15fc2c18b9d28d237940788249078a010c04980b515162a2423c83f10e5600e444181c6807300e404a81cb0f1a202c226807e8073003401c8065270620342268edc814f01e453180790c061a1c03083310bf217c45ce80ad0c9a003c0788081014d02b600794d114ee29f453a80131511029e124800f0afe19e434385f10b060c3cb69804080f301e404bc4b5011901e62fc85f100f20302046c5710a5a1422007c00f001a0db447680ad0096023424b8009017e232c46088bd08863db2007c00f011a15a4061408d815a0234028804d001e0024006836d118e029c061856511da025a061c0ad0012) (ReplayFast.packedGroup 6 0x3a400f82ad14d60b941a18a77260a2a3201ed0ad05aa430200fca8305a2054c03581a7033e007c01e85dd00ce024443687250cf61dd2048c8eb00063062033c2d100ee0d1428c8517155229fc1c987d6807b0b4403385050d36004c02088eb068a29da00fca83034a069c0cf8153012204e40158785015629fc18d850f0a2a54e4a06803d003d024654194992d2a079c1458095055602cc28988ea811f00dc0d390d900120754541855521a5022e1688037033e0d441a982912672002404590c5216a023c014800300b9022e01b82d1033e02261a8829126720ac4962807714d60ccc039c343156d00de1a98089001202441a8808b110e025c04d86cd006e0b4c85e4037811208ec1688073015e0f1c1e183ab0126218c42f809920be41a4835858706c216fc42987930fce07dc0fa837704de076c1f88f97006e1eea04cc2d7213e42dc85c8587013216fc860885103461d8483d95290352408a04dc09706a6026c831906f005202bc36a90728137025c168835301120024048835101160a4411d82d7217a01cc1e383c3217642dc85c80992182068c99c907b062a29da04cc71d2a76155420d847d0fe2149204bc353011200240488093001207542ad8a82812742ec16b906c812308ec0ea8353216a419c0a08887214208c404783010f9e20f404890d51506156c869409180e602bc1e383ab21b609542df408f8daa1b5c86d80af21a9022e85990c505ae4192044c2e9011242a416c906681130b5c16a906081030bcc0404085aade23d2040d1bf05e6442c16c91e280e3023c47f4067a5121412030d42923e9002e00596a08073021401c808880a329fc02887310f350146532861704a2014404586f50e0e196412b87ad15ae1b0406a862b1615014612886171122095c29f833315ae2be44a98b0a8083002402085e300ea000c3cd872f00062a22020c0410f524db4004804d8016075401c404181421ea2018c5650125005e30e872725d209249e38d49002e53b2017c0970986131437380a6804f4ab4a25811f023a129c04093b8804702d4038401f80122b7a005c4c1097a01bc00581211e9e548405340178a5e009a005c4c1097a01bc00586351c3602642988a7d097e195445d85b7002e007c564872b158d007e25f8a7d098212f4037800b013218d470d88bb0caa16dc00b85311516008c00f872b156d008e3958a68803f0ce423a872b1611005e5598b05158a29940308b108017130425e84bf0a6201bc02880170c76002c01188eb0c7622ec00f40238c76084c14c8652802f130425e80a7002e130425e806f1e9d005e0118017069e5844a904023898212f4037835706b6092c033401f8e561e6200bc1d5098212f4037835d003e16c477c88e1097a12fca978017074602a4a90401f94fa014434984c1097a01bc29884ad0046149ca4184570b6e00c4048861b002e173c033801f017629ac474862709ee059c1ad833506ba0be4a9086cb260204dc1c483a3005e010415c809b156e2c3c0268ac915b6094c2bb861510ad026e35286d9110221ec42692772b32179c62b40918046130425e806f097e54bc048856906b9024622b8527098212f403788e909dd00c622b85270046130425e806f097e1c9c27d85fb2d324f1c22e84ef0cda19d4a7692570746182404f823f095607b4081803080a312fc014404d8a622c52013c39f009900565498015058a067c939832d06a20dd200aca930c0a0c1c001835906ba221c11d809b017e28f434080150d3a59bc71782b729f201bc0428ac1078e1b4410f8027059600240bf81ab270a06b4282831f012201448c39517125235ca05fc30706ba026c05ec2b70159026e35f82c52691008e04d80228127026c049401f8136007a04bc09b012d01c604d80708177026c1364039813600e2024c09b009102e604d821880cf026c03340b7813627ea003c09b000d02d604d81d6802f026c00b40af81362612056c09b160102ae04d845e814f026c32b40958136292a044c09b1421021604d898680e7026c504406f813627da036c09b111900c604d803080d7026c0424069813624e202ac74d0f1900361c684b30019014613596a6809b01340288a6702ae50948d9959e80a3509402885c52b3d014624586730d8e18fc1fe8fbf086a4f842fa872927222952026d42507964d3c11f84c107f1012e398802980122a22011c4c1097a195a00fc63b055e194a00ec533003a075c04a801d897e14cc026401b803600a42ea85d72afa007c26486db0dc21b9c00e884b1e9d007e00e80670085007600e80692595006eabe801b0086075c01485cb04f655f427c801b0f9a010c2b2854d00465a5c026955300e6013400f805100960bfc462806b1181006e01485cb04f624fcabe84ad097e1b6c2b485630e4a02ec04484f92afa489c01485cb0b6e24fc038801b118e234446088dd0cd2015202bcaa3162a2bcc56c80571619006e46a88c711a2233446288c10d2a006a021c0430ae501ae20a8a2d08ca4162014c02903ae1954a7c80a702e201ac036806f1e5500a632a94f9014e05c42b984c9098e00a40368f2a805319540538573098e53e40b8861f081a039c4c382412b2a0e0c0149384814f029c30f864d0caa12fc26484c70ac615a432b82b50096008c795875f0706568c13b40a78caa029cabe8042814f0d4c9ce405d8216)) (q (ReplayFast.packedGroup 6 0x2a3428e809d0e562a2c27f8a7914fa0f542ed8693096220bc18e881b288a595a00cc00b0002005e0208a8a8027003454686a50d6200a400a8a7480030034546872d00022a0a003c0071505003e31c800b150200345468007150600045458ff5002e01f49e3802914fe29e453e968f150900060058a81001a2a34382872b0052006c02d801d000202d453c8a8514fe010c34a879f066a0232003c00d151a1cb439780071515002e0068a8d001e1cac0058a8b0246003454681ff001f00a44d1800d151a002c00980290e0a150453e800f0ad600340088a8c802700a40068a8d00062a2c01180108017004c5458007001a2a340ff80131516006453c861d001a2a3427d96990cda1a3434f8a7d150a007c1f58021004a29dc04e800b14e900960098195151500861b986110aea003454686a514f60f4431786f714fe148422884b12ace2a1c01f83a12ada16dc41b883f108a225c40b933b0f7e20545bc965706320b6c07c81df058611b43b88982803f004c54584fb0c3a14b429d401980262a2c0108a832afa00a427e83e10c4a5a64732801f003100860098a8b000e00343978a8c80270034546801114fa0034546872b0052001453a8697001a2a340668a770f62296a006c01314fe59bc53a86b70042095c53d802514d64af49cb86b90d82150c0148a87001a2a02012c021002629fc12b8a7b0a2a59bc53a86b706662a1c1c68529109e207c9528a7c804318dc42d8a82802714c4541801315161f34025401f8042007c545402189ce1b341f08013151a1cbc54181712b1e01ea00fc6730e562a3429587311505003e0078a7f151612b4228872d1506131c264801b00b629e454286470b6e029a008c72d1505003e545872d003a2a0a003c003005100160178307001d00063e6800500060d0400040058012007c15b8035056a00e400082b114d60cd40038027127e0014001802500122a0c282801100b20b2c02b81fb0f8a0082012c003010d00860278891109a1cb403f4017803a005a008c0312ab9003e1ab801f06b1001e00f82b7056a00e43c78005800a000600f800106b100160038027006a000c00288e302ae02f409c805f020a1672002c2b7056a007c01a80010072009c001803b000a00240408734800b0044010800f066a0adc15a801f006a000401c80270562000c11c87bb052207a41a0800924e605fc5358a8d244e0c7c0028349152a2a8c54888d91531004601082b7056a001c00f8039004e0ac400187512be600440ab80250366148c2a584ed25020d02012c07101910086003801f00022154af18e6d008e004630f806f078e578448d4005a3c645bc8cd8f4b200e001486b400f800e007c15b82b5006a000401c8027056203ec0ae8ac10da24b1404080030079001e00f8591056e0ad401c80270075000615a82b7003e00e415b80690baa017ca7c830d069a000419593390cea19f43448109016e437c0244001856e01a4186834d004e00d41588003003e004400780b10baa017c159807901c2001c36f86e50002563c0d94007800e017420392070146008403091fa802301a42ea805f29f20c34159800302360114016802b004a03f425c87131e4e004403c80c9006d00460038501070a05d4036400f856e01a42ea834d004e00d41588003003e003c0038011078e0174541859525fa2a3403b872d1d062c1a007c2b700d21754a7c830d069a00d415a82b10006007c28581c50c3e104497e83c7078200cc02e9207004247e48ac9191240207648fb8145001e03741198054806f046495681b2804f1af415b82b50172009c18680b70cea01a42ea834d003a000c00f805f0656002402e92071505009e15a82b701721bbc05695752af61af401b8545004e1daa01bc131222900d6183801f06b200be00a89a6803f0d4c074835103aa0ad401b80030f9a00d400f8015292e054c0d280bd0dde1734a7c802f1582067c4fc81a700ba082c3ba8062803f00dc3e68003003e075401ec009154a2a6c3968aa2806f007c0ea8037007a59bc0048a9b15461cc45504037806e1984020403d83aa295201bc1d50af20d4401b80290e5e56d40414037803e075452a966f29320024547803700a22a8a01bca8f15460ce452e401fa9f6075401e81a300122a0c00f83332932503401b8a7e803f002401e81a3033e0b441a88353003e01aca59817f00820ac417287bb149e014a00fc1d500122a0c01e81a306a203a400f94b302fe0ad404281fb06122a042898a8c807b002401e81d51506019c00f8333293229fc3e6803784ae00dc29f873115f20ac45858ad70d9e29aa01bc01304ae2c3456c82b10a7e29ac3678afa803f075454182d1003e000c014872f11d5007e0ea8a83039a0b441a880e906a60ac415a8a6b00e61b3405e803700ba1bbc962801f236a1f240d381a5040e47dc07691ff2082109456a40738f321cb43a3406786a20d4c0339339065a17dc33a80350e1e031201ec1d506a20d4c0048a8300e600f4033832f065a0b9401a80750e8e2c5201ec35306a201ac01e81a700260174029407380120b44044403d856200f2035c2b125f600f2033d305034650d201eca6b05ca01ca00fc01f06a20d4c8ed814700a6441444380ef232202940894037aaea1b440b08ac0806b00d433a867d015e1baa00fc00906a6022c0478037034e00f41a8878103aa) (q (ReplayFast.packedGroup 3 0x13643a488a1000e003c53b800315161cac0148005003a29d453f834516f1000e0068a8d00162a040008a7b0a3e114c1ec84d90e9222840078a770c3a000c01486a500c9003e0098029001e0044545957d000d00460098029001e0034546801b0021003e00780290027002c0068a8d0e56005a007c00f14fe0074003400f94f2002c540800d151a003c53580010c76096c53d851f07b24d2c418866302d61714543400f800229ec0058a81001a2a340078a8b0e5a1cac54180290026007400a8a7f14ea1154968400f80160102000c007000229fc026800e8003003c00c8a77003e00a400180011515007e0058a81001a) (ReplayFast.packedGroup 0 0x48a7d001a2a340058a81000229ec28f845307b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32883 : (runProg 6 (evenMask 217) (s32883,get4 s32883 0) p32883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 46] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h26 h46 h64 h78 h79 h86 h90 h95 h96 h104 h106 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32883 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,(R Z6849 u95 95),(R u1 Z4 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z4588 u106 106),(R Z7739 u95 95),(R (R Z916 u86 86) u90 90)⟩,⟨Z1955,(R Z5271 u106 106),Z1955,Z1955⟩,⟨(R u117 Z2747 117),(R Z5788 u106 106),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3862,(R Z7062 u104 104),(R u68 Z172 68)⟩,⟨Z1137,(R (R (R Z4791 u26 26) u78 78) u90 90),Z1137,Z1137⟩,⟨Z2212,(R (R Z5371 u26 26) u90 90),Z2212,Z2212⟩,⟨(R u121 Z2940 121),Z6062,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4186 u86 86),Z7238,(R u65 Z422 65)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z4887 u78 78),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R Z2395 u106 106),Z5478,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6414 u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z644,Z4344,Z7480,Z644⟩,⟨Z1761,(R Z5162 u86 86),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5670 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3451,(R Z6689 u46 46),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,Z6888,(R u65 Z26 65)⟩,⟨Z967,Z4628,(R Z7779 u95 95),Z967⟩,⟨Z1990,Z5297,Z1990,Z1990⟩,⟨(R u117 Z2784 117),Z5815,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z225,Z3885,(R Z7086 u95 95),Z225⟩,⟨(R Z1181 u95 95),(R Z4810 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2236,(R (R Z5390 u26 26) u90 90),Z2236,Z2236⟩,⟨(R (R Z2998 u90 90) u106 106),Z6170,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨Z493,Z4249,(R Z7303 u46 46),Z493⟩,⟨Z1472,(R Z5065 u86 86),Z1472,Z1472⟩,⟨Z2418,Z5506,Z2418,Z2418⟩,⟨(R Z3258 u128 128),Z6508,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u79 Z733 79),Z4398,(R Z7561 u46 46),(R u79 Z733 79)⟩,⟨Z1813,(R (R Z5194 u26 26) u90 90),Z1813,Z1813⟩,⟨Z2639,(R Z5709 u106 106),Z2639,Z2639⟩,⟨Z3505,Z6736,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3778,(R Z6992 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z4690,(R Z7827 u46 46),(R u68 Z1008 68)⟩,⟨Z2031,(R (R Z5322 u26 26) u90 90),Z2031,Z2031⟩,⟨(R u117 Z2845 117),Z5842,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4008 u78 78),Z7125,(R u79 Z316 79)⟩,⟨(R u57 Z1254 57),(R Z4843 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2275,(R (R Z5410 u26 26) u90 90),Z2275,Z2275⟩,⟨(R u121 Z3036 121),Z6250,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4281 u26 26) u90 90),Z7389,(R u4 Z554 4)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z5086 u26 26) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u79 Z2442 79),(R Z5544 u106 106),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3325,(R Z6570 u95 95),Z3325,Z3325⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4509,(R Z7602 u95 95),(R (R Z779 u15 15) u32 32)⟩,⟨(R u68 Z1848 68),Z5214,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2693 120),Z5730,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3574,(R Z6770 u95 95),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3806,Z7040,(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R (R Z4760 u78 78) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2131 u106 106),(R (R (R Z5353 u26 26) u90 90) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2921 57),Z5978,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4126 u26 26) u86 86) u90 90),(R (R Z7159 u46 46) u104 104),(R u68 Z361 68)⟩,⟨Z1363,(R (R Z4861 u78 78) u106 106),Z1363,Z1363⟩,⟨Z2321,Z5452,Z2321,Z2321⟩,⟨Z3092,(R Z6333 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4305 u26 26) u90 90),Z7448,(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),(R Z5136 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2474 64),Z5571,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3382,(R Z6630 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),Z4550,(R Z7700 u95 95),(R u65 Z840 65)⟩,⟨(R u117 Z1905 117),Z5247,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2726 53),(R Z5761 u106 106),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3611,(R Z6797 u95 95),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R Z6853 u95 95),(R u1 Z13 1)⟩,⟨Z938,Z4594,(R Z7756 u104 104),Z938⟩,⟨Z1969,(R Z5276 u106 106),Z1969,Z1969⟩,⟨(R u117 Z2751 117),Z5794,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3873,Z7066,(R u1 Z176 1)⟩,⟨Z1152,(R (R (R Z4796 u26 26) u78 78) u90 90),Z1152,Z1152⟩,⟨Z2217,(R (R (R Z5375 u26 26) u90 90) u106 106),Z2217,Z2217⟩,⟨(R u121 Z2944 121),(R Z6078 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4192 u26 26) u90 90),(R Z7260 u95 95),(R u65 Z430 65)⟩,⟨Z1429,(R Z4893 u78 78),Z1429,Z1429⟩,⟨(R (R Z2399 u78 78) u106 106),Z5482,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3203,Z6424,Z3203,Z3203⟩⟩,⟨⟨Z655,Z4358,(R Z7492 u95 95),Z655⟩,⟨Z1765,(R Z5169 u86 86),Z1765,Z1765⟩,⟨Z2581,Z5679,Z2581,Z2581⟩,⟨Z3470,(R Z6694 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3730,Z6898,(R u65 Z30 65)⟩,⟨(R u4 Z973 4),Z4646,(R (R Z7787 u46 46) u95 95),(R u4 Z973 4)⟩,⟨Z2001,Z5306,Z2001,Z2001⟩,⟨(R u53 Z2817 53),Z5821,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z251,Z3889,(R Z7098 u95 95),Z251⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4815 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2240,(R (R Z5395 u26 26) u90 90),Z2240,Z2240⟩,⟨(R u57 Z3002 57),Z6192,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z517,(R (R Z4256 u26 26) u90 90),(R Z7323 u95 95),Z517⟩,⟨Z1490,(R Z5072 u86 86),Z1490,Z1490⟩,⟨Z2429,Z5525,Z2429,Z2429⟩,⟨(R Z3263 u95 95),Z6538,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u79 Z740 79),Z4412,Z7578,(R u79 Z740 79)⟩,⟨Z1817,(R (R Z5199 u26 26) u90 90),Z1817,Z1817⟩,⟨Z2647,(R Z5714 u106 106),Z2647,Z2647⟩,⟨Z3533,(R Z6742 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3786,(R Z7006 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),Z4704,(R (R Z7837 u46 46) u104 104),(R u68 Z1015 68)⟩,⟨(R Z2054 u56 56),(R (R Z5328 u26 26) u90 90),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u120 Z2892 120),Z5855,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z330,(R Z4017 u78 78),Z7132,Z330⟩,⟨(R u121 Z1277 121),(R Z4848 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2287,(R (R Z5417 u26 26) u90 90),Z2287,Z2287⟩,⟨(R u121 Z3040 121),(R Z6278 u46 46),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4286 u26 26) u90 90),(R Z7407 u46 46),(R u4 Z561 4)⟩,⟨Z1571,(R Z5095 u86 86),Z1571,Z1571⟩,⟨(R u79 Z2447 79),Z5552,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3337,(R Z6582 u95 95),Z3337,Z3337⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4517,(R Z7639 u46 46),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1860 68),Z5219,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2699 120),Z5740,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3581,Z6776,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3830,Z7045,(R u68 Z160 68)⟩,⟨Z1088,(R (R Z4767 u78 78) u86 86),Z1088,Z1088⟩,⟨(R Z2158 u46 46),(R (R Z5357 u26 26) u90 90),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2928 57),(R Z5994 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4134 u86 86),(R Z7167 u46 46),(R u68 Z377 68)⟩,⟨Z1375,(R (R Z4866 u78 78) u106 106),Z1375,Z1375⟩,⟨Z2328,Z5456,Z2328,Z2328⟩,⟨(R Z3099 u128 128),Z6338,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z605,(R (R Z4310 u26 26) u90 90),(R Z7454 u95 95),Z605⟩,⟨(R u65 Z1698 65),(R Z5140 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,Z5584,Z2493,Z2493⟩,⟨Z3412,Z6644,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z851 65),(R Z4558 u106 106),Z7715,(R u65 Z851 65)⟩,⟨(R u117 Z1913 117),Z5256,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),(R Z5768 u106 106),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3635,Z6821,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R Z6865 u46 46),(R u1 Z17 1)⟩,⟨Z945,Z4610,(R Z7764 u46 46),Z945⟩,⟨(R Z1973 u104 104),Z5283,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2759 53),Z5800,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3877,Z7072,(R u65 Z206 65)⟩,⟨Z1156,(R Z4801 u78 78),Z1156,Z1156⟩,⟨Z2222,(R (R (R Z5380 u26 26) u90 90) u106 106),Z2222,Z2222⟩,⟨(R u57 Z2948 57),Z6114,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z453,(R Z4213 u106 106),(R Z7287 u46 46),Z453⟩,⟨Z1447,(R Z4901 u78 78),Z1447,Z1447⟩,⟨Z2403,Z5489,Z2403,Z2403⟩,⟨(R Z3207 u128 128),(R Z6434 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z663,Z4377,(R Z7522 u95 95),Z663⟩,⟨Z1793,(R Z5181 u86 86),Z1793,Z1793⟩,⟨Z2600,Z5692,Z2600,Z2600⟩,⟨Z3488,(R Z6722 u95 95),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,Z6934,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4656,(R (R Z7792 u46 46) u95 95),(R u4 Z984 4)⟩,⟨Z2021,(R (R Z5313 u26 26) u90 90),Z2021,Z2021⟩,⟨(R u53 Z2821 53),Z5827,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3970,(R Z7114 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z4819 u78 78),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2245,(R (R Z5400 u26 26) u90 90),Z2245,Z2245⟩,⟨(R u57 Z3012 57),Z6202,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4260 u26 26) u90 90),(R Z7349 u46 46),(R u79 Z526 79)⟩,⟨Z1498,(R (R (R Z5077 u26 26) u86 86) u90 90),Z1498,Z1498⟩,⟨Z2433,Z5533,Z2433,Z2433⟩,⟨(R u64 Z3276 64),(R Z6548 u104 104),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u79 Z749 79),Z4469,Z7585,(R u79 Z749 79)⟩,⟨(R u4 Z1827 4),(R (R Z5203 u26 26) u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2661,Z5718,Z2661,Z2661⟩,⟨Z3540,Z6746,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3793,(R Z7018 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),Z4722,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2086 57),(R (R Z5332 u26 26) u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z5868,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4032 u78 78),(R Z7138 u95 95),(R u4 Z340 4)⟩,⟨Z1341,(R Z4852 u78 78),Z1341,Z1341⟩,⟨(R Z2292 u106 106),Z5424,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u64 Z3064 64),Z6298,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4290 u26 26) u90 90),(R Z7428 u104 104),(R u68 Z574 68)⟩,⟨(R u96 Z1646 96),(R Z5104 u86 86),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u64 Z2460 64),Z5559,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3353,(R Z6592 u95 95),Z3353,Z3353⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4526,Z7649,(R u96 (R u79 Z792 79) 96)⟩,⟨(R u53 Z1874 53),Z5224,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2706,Z5750,Z2706,Z2706⟩,⟨Z3586,Z6782,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3839,(R Z7049 u46 46),(R u68 Z164 68)⟩,⟨Z1098,(R Z4782 u78 78),Z1098,Z1098⟩,⟨(R Z2162 u46 46),(R (R Z5362 u26 26) u90 90),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2932 121),Z6009,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4150 u86 86) u106 106),(R Z7193 u95 95),(R u1 Z392 1)⟩,⟨(R Z1390 u95 95),(R Z4873 u78 78),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2344,Z5463,Z2344,Z2344⟩,⟨(R Z3104 u128 128),Z6372,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z619,Z4328,(R Z7458 u95 95),Z619⟩,⟨Z1726,(R (R Z5148 u86 86) u106 106),Z1726,Z1726⟩,⟨(R (R Z2505 u104 104) u128 128),Z5655,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3418,(R Z6662 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R Z885 u26 26),(R Z4564 u106 106),(R Z7727 u46 46),(R Z885 u26 26)⟩,⟨Z1924,Z5260,Z1924,Z1924⟩,⟨(R u117 Z2738 117),(R Z5776 u106 106),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3645,Z6836,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R Z6874 u46 46),(R u65 Z22 65)⟩,⟨Z958,Z4620,(R (R Z7772 u46 46) u95 95),Z958⟩,⟨Z1977,Z5290,Z1977,Z1977⟩,⟨(R u53 Z2763 53),Z5808,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3881,(R Z7078 u46 46),(R u65 Z213 65)⟩,⟨(R Z1177 u95 95),(R Z4805 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2226,(R (R Z5384 u26 26) u90 90),Z2226,Z2226⟩,⟨(R u57 Z2954 57),Z6138,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4230,Z7297,(R (R Z487 u78 78) u90 90)⟩,⟨Z1458,(R Z5058 u86 86),Z1458,Z1458⟩,⟨Z2409,Z5498,Z2409,Z2409⟩,⟨(R u64 Z3219 64),Z6496,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z676 u46 46),Z4385,(R (R Z7533 u95 95) u104 104),(R Z676 u46 46)⟩,⟨Z1802,(R Z5190 u86 86),Z1802,Z1802⟩,⟨Z2611,Z5705,Z2611,Z2611⟩,⟨Z3498,Z6732,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3753,(R Z6942 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z4672,(R Z7805 u104 104),(R u68 Z999 68)⟩,⟨(R Z2026 u104 104),(R (R Z5318 u26 26) u90 90),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z5836,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z304,(R (R (R Z3988 u26 26) u78 78) u90 90),Z7121,Z304⟩,⟨Z1235,(R Z4838 u78 78),Z1235,Z1235⟩,⟨Z2267,(R (R Z5405 u26 26) u90 90),Z2267,Z2267⟩,⟨(R u121 Z3026 121),Z6222,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z543,(R (R Z4270 u26 26) u90 90),Z7357,Z543⟩,⟨Z1509,(R (R (R Z5081 u26 26) u86 86) u90 90),Z1509,Z1509⟩,⟨Z2438,Z5540,Z2438,Z2438⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),(R Z6556 u46 46),(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4478,(R Z7597 u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u4 Z1834 4),Z5210,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,Z5724,Z2668,Z2668⟩,⟨Z3547,Z6766,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3800,Z7028,(R u4 Z150 4)⟩,⟨(R u117 Z1062 117),(R (R Z4751 u78 78) u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2123 121),(R (R Z5337 u26 26) u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2916 57),Z5961,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4046 u78 78),(R Z7142 u95 95),(R u4 Z347 4)⟩,⟨Z1349,(R Z4857 u78 78),Z1349,Z1349⟩,⟨(R Z2316 u46 46),(R Z5444 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3076,Z6318,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4296 u26 26) u90 90),(R Z7444 u95 95),(R u68 Z583 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5114 u86 86),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u64 Z2464 64),Z5565,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3373,Z6610,Z3373,Z3373⟩⟩,⟨⟨(R u96 Z804 96),Z4543,(R Z7682 u46 46),(R u96 Z804 96)⟩,⟨(R u53 Z1885 53),Z5229,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2716,(R Z5754 u106 106),Z2716,Z2716⟩,⟨Z3593,Z6788,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3858,Z7056,(R u68 Z168 68)⟩,⟨Z1129,(R (R (R Z4787 u26 26) u78 78) u90 90),Z1129,Z1129⟩,⟨Z2196,(R (R Z5366 u26 26) u90 90),Z2196,Z2196⟩,⟨(R u121 Z2936 121),Z6017,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4170 u86 86),Z7217,(R u1 Z401 1)⟩,⟨Z1394,(R Z4880 u78 78),Z1394,Z1394⟩,⟨Z2376,(R Z5472 u106 106),Z2376,Z2376⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6386 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4334,(R Z7474 u104 104),(R u79 Z638 79)⟩,⟨Z1739,(R (R Z5155 u86 86) u106 106),Z1739,Z1739⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5663 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3427,(R Z6674 u46 46),Z3427,Z3427⟩⟩,⟨⟨Z894,(R Z4582 u106 106),(R (R Z7735 u95 95) u104 104),Z894⟩,⟨(R Z1946 u46 46),Z5267,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2742 117),(R Z5781 u106 106),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3674,Z6843,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3684,(R (R Z6850 u95 95) u104 104),(R u1 Z7 1)⟩,⟨Z917,Z4589,(R Z7744 u46 46),Z917⟩,⟨Z1957,(R Z5272 u106 106),Z1957,Z1957⟩,⟨(R u117 Z2748 117),Z5789,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3863,Z7063,(R u68 Z173 68)⟩,⟨Z1140,(R (R (R Z4792 u26 26) u78 78) u90 90),Z1140,Z1140⟩,⟨Z2213,(R (R Z5372 u26 26) u90 90),Z2213,Z2213⟩,⟨(R u121 Z2941 121),Z6064,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4188 u86 86),(R Z7244 u46 46),(R u65 Z424 65)⟩,⟨(R u96 Z1425 96),(R Z4888 u78 78),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5479,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6416 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4346,(R Z7483 u46 46),(R Z650 u78 78)⟩,⟨(R Z1762 u106 106),(R Z5163 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5671 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3454,(R Z6690 u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,Z6890,(R u65 Z27 65)⟩,⟨Z968,Z4638,(R (R Z7782 u95 95) u104 104),Z968⟩,⟨Z1992,Z5301,Z1992,Z1992⟩,⟨(R u117 Z2785 117),Z5816,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z248,Z3886,Z7093,Z248⟩,⟨Z1182,(R Z4811 u78 78),Z1182,Z1182⟩,⟨Z2237,(R (R Z5391 u26 26) u90 90),Z2237,Z2237⟩,⟨Z2999,Z6182,Z2999,Z2999⟩⟩,⟨⟨Z509,Z4250,Z7304,Z509⟩,⟨Z1473,(R Z5066 u86 86),Z1473,Z1473⟩,⟨(R Z2424 u15 15),Z5507,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z6512 u104 104),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z735 79),Z4399,(R Z7562 u46 46),(R u79 Z735 79)⟩,⟨Z1814,(R (R Z5196 u26 26) u90 90),Z1814,Z1814⟩,⟨Z2644,(R Z5710 u106 106),Z2644,Z2644⟩,⟨Z3527,Z6737,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3780,(R Z6997 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),Z4692,Z7830,(R u68 Z1010 68)⟩,⟨Z2032,(R (R Z5324 u26 26) u90 90),Z2032,Z2032⟩,⟨(R u117 Z2846 117),Z5845,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4009 u78 78) u106 106),Z7126,(R u79 Z321 79)⟩,⟨(R Z1256 u26 26),(R Z4844 u78 78),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2276,(R (R Z5411 u26 26) u90 90),Z2276,Z2276⟩,⟨(R u121 Z3037 121),Z6254,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4282 u26 26) u90 90),(R Z7392 u46 46),(R u4 Z555 4)⟩,⟨Z1564,(R (R (R Z5087 u26 26) u86 86) u90 90),Z1564,Z1564⟩,⟨(R u79 Z2443 79),(R Z5548 u106 106),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3331,(R (R Z6578 u95 95) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R Z780 u15 15),Z4510,(R Z7603 u95 95),(R Z780 u15 15)⟩,⟨(R u68 Z1853 68),Z5215,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2694,Z5731,Z2694,Z2694⟩,⟨Z3575,(R Z6773 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3808,Z7042,(R u4 Z157 4)⟩,⟨(R Z1070 u86 86),(R (R Z4763 u78 78) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2145,(R (R Z5354 u26 26) u90 90),Z2145,Z2145⟩,⟨(R u57 Z2922 57),Z5982,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4127 u26 26) u86 86) u90 90),(R Z7160 u104 104),(R u68 Z366 68)⟩,⟨Z1364,(R (R Z4862 u78 78) u106 106),Z1364,Z1364⟩,⟨Z2322,Z5453,Z2322,Z2322⟩,⟨Z3093,(R Z6334 u46 46),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4306 u26 26) u90 90),(R Z7449 u46 46),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),(R Z5137 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2481,Z5574,Z2481,Z2481⟩,⟨Z3385,Z6634,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z843 65),Z4552,(R (R Z7701 u46 46) u95 95),(R u65 Z843 65)⟩,⟨(R u117 Z1907 117),(R Z5248 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2728 53),(R Z5765 u106 106),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3613,(R Z6809 u95 95),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R Z6854 u95 95),(R u1 Z14 1)⟩,⟨Z940,Z4596,(R Z7759 u46 46),Z940⟩,⟨Z1970,Z5277,Z1970,Z1970⟩,⟨(R u117 Z2752 117),Z5795,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3874,Z7069,(R u1 Z180 1)⟩,⟨Z1153,(R (R (R Z4797 u26 26) u78 78) u90 90),Z1153,Z1153⟩,⟨Z2219,(R (R (R Z5376 u26 26) u90 90) u106 106),Z2219,Z2219⟩,⟨(R u121 Z2945 121),Z6092,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4193,(R (R Z7261 u46 46) u95 95),(R u65 Z431 65)⟩,⟨(R u96 Z1438 96),(R Z4895 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5486,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3204,(R Z6426 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z657,Z4362,(R Z7513 u95 95),Z657⟩,⟨Z1776,(R Z5171 u86 86),Z1776,Z1776⟩,⟨Z2582,Z5680,Z2582,Z2582⟩,⟨Z3471,Z6716,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z6919,(R u65 Z31 65)⟩,⟨(R u4 Z976 4),Z4648,(R Z7788 u95 95),(R u4 Z976 4)⟩,⟨Z2003,Z5310,Z2003,Z2003⟩,⟨(R u53 Z2818 53),Z5822,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3890,(R Z7103 u46 46),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4816 u78 78) u106 106),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2241,(R (R Z5396 u26 26) u90 90),Z2241,Z2241⟩,⟨(R u57 Z3003 57),Z6196,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4257 u26 26) u90 90),(R Z7328 u46 46),(R Z518 u15 15)⟩,⟨(R Z1495 u95 95),(R (R (R Z5073 u26 26) u86 86) u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2430,Z5529,Z2430,Z2430⟩,⟨(R u64 Z3265 64),Z6542,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4414,(R Z7579 u95 95),(R u79 Z742 79)⟩,⟨Z1818,(R (R Z5200 u26 26) u90 90),Z1818,Z1818⟩,⟨Z2648,(R Z5715 u106 106),Z2648,Z2648⟩,⟨Z3536,Z6743,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3787,Z7009,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),Z4706,(R Z7843 u46 46),(R u68 Z1016 68)⟩,⟨(R Z2055 u56 56),(R (R Z5329 u26 26) u90 90),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 Z2898 120),Z5862,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z334,(R Z4024 u78 78),(R Z7133 u46 46),Z334⟩,⟨(R u121 Z1279 121),(R (R Z4849 u78 78) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2289 u106 106),Z5420,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3041 121),(R Z6280 u46 46),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4287 u26 26) u90 90),(R Z7414 u95 95),(R u4 Z563 4)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5099 u86 86),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2448,Z5556,Z2448,Z2448⟩,⟨Z3341,(R (R Z6585 u46 46) u95 95),Z3341,Z3341⟩⟩,⟨⟨(R Z784 u32 32),Z4518,Z7640,(R Z784 u32 32)⟩,⟨(R u68 Z1864 68),Z5220,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2703 120),Z5741,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3582,Z6777,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,Z7046,(R u68 Z161 68)⟩,⟨Z1089,(R (R (R Z4768 u26 26) u78 78) u90 90),Z1089,Z1089⟩,⟨(R Z2159 u46 46),(R (R Z5358 u26 26) u90 90),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2929 57),Z5998,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4141 u86 86),(R Z7168 u46 46),(R Z384 u104 104)⟩,⟨Z1381,(R (R Z4867 u78 78) u106 106),Z1381,Z1381⟩,⟨Z2330,Z5457,Z2330,Z2330⟩,⟨(R Z3100 u128 128),Z6362,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z607,(R (R Z4312 u26 26) u90 90),(R (R Z7455 u95 95) u104 104),Z607⟩,⟨Z1706,(R Z5141 u86 86),Z1706,Z1706⟩,⟨(R (R Z2501 u104 104) u128 128),Z5585,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3413,(R Z6654 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z854 65),(R Z4561 u106 106),(R Z7720 u104 104),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),Z5257,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2735 53),(R Z5769 u106 106),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3637,(R Z6823 u104 104),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,Z6866,(R u1 Z18 1)⟩,⟨Z948,Z4614,Z7766,Z948⟩,⟨(R Z1974 u104 104),Z5284,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2760 53),Z5801,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3878,(R Z7073 u95 95),(R u65 Z207 65)⟩,⟨Z1158,(R Z4802 u78 78),Z1158,Z1158⟩,⟨Z2223,(R (R (R Z5381 u26 26) u90 90) u106 106),Z2223,Z2223⟩,⟨(R u57 Z2949 57),Z6118,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4217,Z7294,(R Z461 u26 26)⟩,⟨Z1448,(R Z4902 u78 78),Z1448,Z1448⟩,⟨Z2404,Z5492,Z2404,Z2404⟩,⟨(R Z3208 u128 128),Z6442,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z664,Z4378,(R Z7527 u46 46),Z664⟩,⟨Z1796,(R Z5184 u86 86),Z1796,Z1796⟩,⟨Z2602,Z5693,Z2602,Z2602⟩,⟨Z3489,(R Z6725 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3739,Z6936,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z4666,(R Z7794 u95 95),(R u4 Z986 4)⟩,⟨Z2022,(R (R Z5315 u26 26) u90 90),Z2022,Z2022⟩,⟨(R u53 Z2822 53),Z5829,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z281,(R (R (R Z3985 u26 26) u78 78) u90 90),Z7118,Z281⟩,⟨(R u120 Z1218 120),(R Z4823 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2248,(R (R Z5401 u26 26) u90 90),Z2248,Z2248⟩,⟨(R u57 Z3013 57),Z6206,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4265 u26 26) u90 90),Z7350,(R u79 Z532 79)⟩,⟨(R Z1499 u95 95),(R (R (R (R Z5078 u26 26) u86 86) u90 90) u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u79 Z2434 79),Z5534,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u64 (R Z3285 u56 56) 64),Z6550,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4470,Z7586,(R (R u79 Z752 79) u95 95)⟩,⟨(R u4 Z1828 4),(R (R Z5205 u26 26) u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2662,Z5719,Z2662,Z2662⟩,⟨Z3542,(R Z6760 u46 46),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3794,Z7019,(R u4 Z147 4)⟩,⟨(R u53 Z1038 53),Z4726,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2089 57),(R (R Z5333 u26 26) u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z5872,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4042 u78 78),(R (R Z7139 u95 95) u104 104),(R u4 Z341 4)⟩,⟨Z1342,(R Z4853 u78 78),Z1342,Z1342⟩,⟨Z2293,Z5428,Z2293,Z2293⟩,⟨(R u64 Z3069 64),Z6310,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4292 u26 26) u90 90),(R Z7430 u46 46),(R u68 Z577 68)⟩,⟨(R u96 Z1649 96),(R Z5107 u86 86),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2461,Z5560,Z2461,Z2461⟩,⟨Z3355,(R Z6594 u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z793 79),Z4528,(R Z7655 u95 95),(R u79 Z793 79)⟩,⟨(R u53 Z1877 53),Z5226,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2707,Z5751,Z2707,Z2707⟩,⟨Z3587,Z6783,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3840,Z7051,(R u68 Z165 68)⟩,⟨Z1099,(R Z4783 u78 78),Z1099,Z1099⟩,⟨Z2189,(R (R (R Z5363 u26 26) u90 90) u106 106),Z2189,Z2189⟩,⟨(R u121 Z2933 121),(R Z6013 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4153 u86 86),Z7197,(R u1 Z395 1)⟩,⟨Z1391,(R Z4874 u78 78),Z1391,Z1391⟩,⟨Z2345,(R Z5464 u106 106),Z2345,Z2345⟩,⟨Z3105,Z6376,Z3105,Z3105⟩⟩,⟨⟨(R Z621 u15 15),(R Z4329 u106 106),(R Z7459 u95 95),(R Z621 u15 15)⟩,⟨Z1729,(R (R Z5149 u86 86) u106 106),Z1729,Z1729⟩,⟨(R (R Z2506 u104 104) u128 128),Z5657,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3422,(R Z6664 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z887,(R Z4570 u106 106),(R Z7728 u46 46),Z887⟩,⟨Z1925,Z5261,Z1925,Z1925⟩,⟨(R u117 Z2739 117),(R Z5777 u106 106),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3647,(R Z6839 u95 95),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z6875,(R u65 Z23 65)⟩,⟨Z961,Z4622,(R Z7773 u95 95),Z961⟩,⟨Z1982,Z5291,Z1982,Z1982⟩,⟨(R u120 (R u117 Z2780 117) 120),Z5809,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3882,Z7079,(R u65 Z214 65)⟩,⟨Z1178,(R Z4806 u78 78),Z1178,Z1178⟩,⟨Z2228,(R (R Z5387 u26 26) u90 90),Z2228,Z2228⟩,⟨(R u121 Z2973 121),Z6150,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4232,(R Z7298 u95 95),(R (R Z490 u90 90) u106 106)⟩,⟨Z1469,(R Z5059 u86 86),Z1469,Z1469⟩,⟨Z2412,Z5500,Z2412,Z2412⟩,⟨(R u64 Z3220 64),(R Z6498 u95 95),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4386,(R (R Z7535 u46 46) u95 95),(R Z677 u46 46)⟩,⟨Z1803,(R Z5191 u86 86),Z1803,Z1803⟩,⟨Z2613,Z5706,Z2613,Z2613⟩,⟨Z3500,Z6733,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R Z6967 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z4686,(R Z7812 u46 46),(R u68 Z1002 68)⟩,⟨(R Z2027 u104 104),(R (R Z5319 u26 26) u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z5837,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z306 u15 15),(R Z3994 u78 78),(R Z7122 u104 104),(R Z306 u15 15)⟩,⟨(R u57 Z1248 57),(R (R Z4839 u78 78) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2268,(R (R Z5406 u26 26) u90 90),Z2268,Z2268⟩,⟨(R u121 Z3027 121),Z6234,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z546,(R (R (R Z4273 u26 26) u90 90) u106 106),(R Z7358 u46 46),Z546⟩,⟨Z1510,(R (R (R Z5082 u26 26) u86 86) u90 90),Z1510,Z1510⟩,⟨Z2439,Z5541,Z2439,Z2439⟩,⟨Z3317,Z6558,Z3317,Z3317⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4482,(R Z7598 u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u4 Z1836 4),Z5211,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2680,Z5725,Z2680,Z2680⟩,⟨Z3548,Z6767,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3801,(R Z7031 u46 46),(R u4 Z151 4)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z4752 u26 26) u78 78) u86 86) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2125 121),(R (R Z5338 u26 26) u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),Z5966,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4047 u78 78),(R Z7143 u95 95),(R u4 Z351 4)⟩,⟨Z1353,(R Z4858 u78 78),Z1353,Z1353⟩,⟨(R Z2318 u46 46),Z5445,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3086,Z6321,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4301 u26 26) u90 90),Z7445,(R u68 Z586 68)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5129 u86 86),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u64 Z2471 64),Z5566,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3375,(R Z6614 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z811,Z4546,(R Z7688 u95 95),Z811⟩,⟨(R u53 Z1891 53),Z5232,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2722 53),(R Z5758 u106 106),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3594,(R Z6789 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3859,Z7057,(R u68 Z169 68)⟩,⟨Z1130,(R (R (R Z4788 u26 26) u78 78) u90 90),Z1130,Z1130⟩,⟨Z2198,(R (R Z5367 u26 26) u90 90),Z2198,Z2198⟩,⟨(R u121 Z2937 121),Z6052,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4182 u86 86),(R Z7223 u46 46),(R u65 Z415 65)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z4881 u78 78),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2377,Z5473,Z2377,Z2377⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6406,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4336,(R (R Z7475 u46 46) u104 104),(R u79 Z639 79)⟩,⟨Z1744,(R (R Z5156 u86 86) u106 106),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5666 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3428,Z6677,Z3428,Z3428⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4584 u106 106),(R Z7736 u95 95),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z1948 u46 46),(R Z5268 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2743 117),(R Z5782 u106 106),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3675,(R Z6844 u46 46),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3686,(R Z6851 u95 95),(R u1 Z9 1)⟩,⟨Z926,Z4590,(R Z7750 u46 46),Z926⟩,⟨Z1959,(R Z5274 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2749 117),Z5790,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3866,(R Z7064 u46 46),(R u68 Z174 68)⟩,⟨Z1146,(R (R (R Z4793 u26 26) u78 78) u90 90),Z1146,Z1146⟩,⟨Z2215,(R (R (R Z5373 u26 26) u90 90) u106 106),Z2215,Z2215⟩,⟨(R u121 Z2942 121),Z6070,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4189 u26 26) u90 90),(R Z7248 u95 95),(R u65 Z427 65)⟩,⟨(R u96 Z1426 96),(R Z4891 u78 78),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5480,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3158,Z6418,Z3158,Z3158⟩⟩,⟨⟨Z653,Z4350,(R Z7484 u46 46),Z653⟩,⟨(R Z1763 u106 106),(R Z5164 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2560,Z5673,Z2560,Z2560⟩,⟨Z3456,(R Z6691 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R Z6892 u95 95),(R u65 Z28 65)⟩,⟨Z969,Z4642,(R (R (R Z7783 u46 46) u95 95) u104 104),Z969⟩,⟨Z1995,Z5304,Z1995,Z1995⟩,⟨(R u117 Z2787 117),Z5817,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z249,Z3887,Z7096,Z249⟩,⟨Z1185,(R Z4812 u78 78),Z1185,Z1185⟩,⟨Z2238,(R (R Z5392 u26 26) u90 90),Z2238,Z2238⟩,⟨(R u57 Z3000 57),Z6184,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4252,Z7305,(R Z514 u15 15)⟩,⟨Z1479,(R Z5070 u86 86),Z1479,Z1479⟩,⟨(R Z2426 u15 15),Z5508,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z6518 u46 46),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z736 79),Z4400,(R Z7569 u95 95),(R u79 Z736 79)⟩,⟨Z1815,(R (R Z5197 u26 26) u90 90),Z1815,Z1815⟩,⟨Z2645,(R Z5711 u106 106),Z2645,Z2645⟩,⟨Z3530,Z6738,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3782,(R Z7004 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),Z4698,(R (R Z7833 u46 46) u104 104),(R u68 Z1012 68)⟩,⟨(R Z2051 u56 56),(R (R Z5325 u26 26) u90 90),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u117 Z2847 117),Z5846,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4012 u78 78) u106 106),(R Z7128 u95 95),(R u79 Z322 79)⟩,⟨(R u121 Z1274 121),(R Z4846 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2278,(R (R Z5415 u26 26) u90 90),Z2278,Z2278⟩,⟨(R u121 Z3038 121),(R Z6260 u95 95),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4284 u26 26) u90 90),(R Z7393 u46 46),(R u4 Z557 4)⟩,⟨Z1566,(R Z5088 u86 86),Z1566,Z1566⟩,⟨(R u79 Z2445 79),(R Z5549 u106 106),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3333,(R (R Z6580 u95 95) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4513 u106 106),Z7613,(R (R Z781 u15 15) u32 32)⟩,⟨(R u68 Z1854 68),Z5216,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2697 120),Z5736,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3577,Z6774,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3809,Z7043,(R u4 Z158 4)⟩,⟨Z1077,(R (R Z4765 u78 78) u86 86),Z1077,Z1077⟩,⟨Z2151,(R (R Z5355 u26 26) u90 90),Z2151,Z2151⟩,⟨(R u57 Z2926 57),Z5989,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4128 u26 26) u86 86) u90 90),(R Z7163 u46 46),(R u68 Z371 68)⟩,⟨Z1367,(R (R Z4863 u78 78) u106 106),Z1367,Z1367⟩,⟨Z2323,(R Z5454 u106 106),Z2323,Z2323⟩,⟨Z3094,(R Z6336 u46 46),Z3094,Z3094⟩⟩,⟨⟨Z595,(R (R Z4308 u26 26) u90 90),Z7450,Z595⟩,⟨(R u65 Z1692 65),(R (R Z5138 u86 86) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2484,Z5575,Z2484,Z2484⟩,⟨Z3386,(R Z6638 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z845 65),(R Z4554 u106 106),(R Z7702 u95 95),(R u65 Z845 65)⟩,⟨(R u117 Z1909 117),Z5251,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2729 53),(R Z5766 u106 106),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3620,(R Z6814 u46 46),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,Z6856,(R u1 Z15 1)⟩,⟨Z941,Z4598,Z7760,Z941⟩,⟨(R Z1971 u104 104),Z5278,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2753,Z5796,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z186 1),Z3875,Z7070,(R u1 Z186 1)⟩,⟨Z1154,(R (R (R Z4798 u26 26) u78 78) u90 90),Z1154,Z1154⟩,⟨Z2220,(R (R (R Z5377 u26 26) u90 90) u106 106),Z2220,Z2220⟩,⟨Z2946,Z6106,Z2946,Z2946⟩⟩,⟨⟨Z436,Z4200,(R Z7262 u95 95),Z436⟩,⟨(R u96 Z1439 96),(R Z4896 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2401,Z5487,Z2401,Z2401⟩,⟨(R Z3205 u128 128),(R Z6428 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z658,Z4364,(R Z7518 u46 46),Z658⟩,⟨Z1782,(R Z5176 u86 86),Z1782,Z1782⟩,⟨Z2585,Z5685,Z2585,Z2585⟩,⟨Z3472,Z6718,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z6923 u95 95),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),Z4650,(R Z7789 u95 95),(R u4 Z978 4)⟩,⟨Z2014,Z5311,Z2014,Z2014⟩,⟨(R u53 Z2819 53),Z5823,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3892,Z7104,(R Z277 u86 86)⟩,⟨(R u96 Z1213 96),(R Z4817 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2242,(R (R Z5397 u26 26) u90 90),Z2242,Z2242⟩,⟨(R u57 Z3010 57),(R Z6198 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z523,(R (R Z4258 u26 26) u90 90),(R Z7334 u95 95),Z523⟩,⟨(R Z1496 u95 95),(R (R (R Z5074 u26 26) u86 86) u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u79 Z2431 79),Z5530,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u64 Z3267 64),Z6544,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4416,Z7580,(R u79 Z744 79)⟩,⟨(R u4 Z1822 4),(R (R Z5201 u26 26) u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2649,(R Z5716 u106 106),Z2649,Z2649⟩,⟨Z3538,(R Z6744 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3789,(R Z7010 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,Z4708,(R Z7844 u46 46),Z1023⟩,⟨(R Z2056 u56 56),(R (R (R Z5330 u26 26) u90 90) u106 106),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z5866,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4028 u78 78),Z7134,(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R Z4850 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2290 u106 106),Z5422,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3052,Z6284,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4288 u26 26) u90 90),(R Z7419 u46 46),(R u4 Z564 4)⟩,⟨(R u96 Z1643 96),(R Z5100 u86 86),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2454,Z5557,Z2454,Z2454⟩,⟨Z3351,(R (R Z6586 u46 46) u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4521,(R Z7643 u95 95),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1865 u104 104),Z5221,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2704 120),Z5744,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3583,Z6780,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,(R Z7047 u104 104),(R u68 Z162 68)⟩,⟨Z1091,(R Z4769 u78 78),Z1091,Z1091⟩,⟨Z2160,(R (R Z5360 u26 26) u90 90),Z2160,Z2160⟩,⟨(R u121 Z2930 121),Z6000,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z387,(R Z4145 u86 86),(R Z7184 u46 46),Z387⟩,⟨(R Z1388 u95 95),(R Z4868 u78 78),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2334,Z5458,Z2334,Z2334⟩,⟨(R Z3101 u128 128),(R Z6366 u95 95),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z609,Z4325,(R Z7456 u95 95),Z609⟩,⟨Z1712,(R Z5146 u86 86),Z1712,Z1712⟩,⟨(R Z2503 u128 128),Z5586,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3415,(R (R Z6658 u46 46) u104 104),Z3415,Z3415⟩⟩,⟨⟨Z859,(R Z4562 u106 106),(R Z7723 u46 46),Z859⟩,⟨(R u117 Z1917 117),(R Z5258 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2736 53),(R Z5772 u106 106),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3641,(R Z6825 u46 46),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R (R Z6870 u46 46) u104 104),(R u65 Z20 65)⟩,⟨Z952,Z4616,(R Z7769 u95 95),Z952⟩,⟨Z1975,Z5285,Z1975,Z1975⟩,⟨(R u53 Z2761 53),Z5805,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3879,(R Z7076 u104 104),(R u65 Z208 65)⟩,⟨Z1161,(R (R Z4803 u78 78) u106 106),Z1161,Z1161⟩,⟨Z2224,(R (R Z5382 u26 26) u90 90),Z2224,Z2224⟩,⟨(R u57 Z2951 57),Z6130,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z462,Z4220,Z7295,Z462⟩,⟨Z1450,(R Z4903 u78 78),Z1450,Z1450⟩,⟨Z2406,Z5493,Z2406,Z2406⟩,⟨Z3211,Z6450,Z3211,Z3211⟩⟩,⟨⟨Z666,Z4380,Z7528,Z666⟩,⟨Z1797,(R Z5185 u86 86),Z1797,Z1797⟩,⟨Z2607,Z5696,Z2607,Z2607⟩,⟨Z3491,(R Z6727 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3741,(R Z6937 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z4668,(R Z7797 u104 104),(R u4 Z987 4)⟩,⟨(R Z2024 u104 104),(R (R Z5316 u26 26) u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z5830,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z302 u15 15),(R (R (R Z3986 u26 26) u78 78) u90 90),(R Z7119 u95 95),(R Z302 u15 15)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z4824 u78 78),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2254,(R (R Z5402 u26 26) u90 90),Z2254,Z2254⟩,⟨(R u57 Z3014 57),Z6214,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z535,(R (R Z4266 u26 26) u90 90),(R Z7353 u95 95),Z535⟩,⟨Z1500,(R (R (R Z5079 u26 26) u86 86) u90 90),Z1500,Z1500⟩,⟨(R u79 Z2436 79),Z5535,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z6552,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4474 u106 106),(R Z7588 u95 95),(R u79 Z753 79)⟩,⟨(R u4 Z1831 4),(R (R Z5206 u26 26) u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2665,Z5722,Z2665,Z2665⟩,⟨Z3545,Z6761,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3797,(R (R Z7023 u46 46) u104 104),(R u4 Z148 4)⟩,⟨(R u53 Z1041 53),Z4730,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2095 57),(R (R Z5334 u26 26) u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),Z5927,(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4044 u78 78),(R Z7140 u95 95),(R u4 Z345 4)⟩,⟨Z1346,(R Z4854 u78 78),Z1346,Z1346⟩,⟨(R Z2294 u106 106),Z5429,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u64 Z3070 64),(R Z6314 u95 95),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4293 u26 26) u90 90),(R Z7435 u95 95),(R u68 Z580 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5112 u86 86),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u64 Z2462 64),Z5563,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3357,Z6602,Z3357,Z3357⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4541,(R (R Z7656 u46 46) u95 95),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u53 Z1879 53),Z5227,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2709 120),Z5752,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3589,(R Z6784 u95 95),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3841,Z7053,(R u68 Z166 68)⟩,⟨Z1100,(R (R (R Z4784 u26 26) u78 78) u90 90),Z1100,Z1100⟩,⟨Z2193,(R (R Z5364 u26 26) u90 90),Z2193,Z2193⟩,⟨(R u121 Z2934 121),(R Z6014 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4157 u86 86),(R Z7198 u46 46),(R u1 Z396 1)⟩,⟨(R Z1392 u95 95),(R Z4875 u78 78),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2346,(R Z5466 u106 106),Z2346,Z2346⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6378 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4330 u106 106),(R Z7470 u46 46),(R Z625 u15 15)⟩,⟨Z1734,(R (R Z5150 u86 86) u106 106),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5660,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,(R Z6666 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R Z888 u26 26),(R Z4577 u106 106),(R Z7733 u95 95),(R Z888 u26 26)⟩,⟨Z1937,Z5265,Z1937,Z1937⟩,⟨(R u117 Z2740 117),(R Z5778 u106 106),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3651,Z6840,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R Z6878 u46 46),(R u65 Z24 65)⟩,⟨Z964,Z4624,(R Z7777 u95 95),Z964⟩,⟨Z1984,Z5292,Z1984,Z1984⟩,⟨(R u120 (R u117 Z2781 117) 120),Z5810,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3883,Z7080,(R u65 Z218 65)⟩,⟨(R Z1179 u95 95),(R Z4807 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2233,(R (R Z5388 u26 26) u90 90),Z2233,Z2233⟩,⟨(R u121 Z2974 121),(R Z6154 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4246,(R Z7301 u104 104),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1470,(R (R Z5063 u86 86) u106 106),Z1470,Z1470⟩,⟨Z2413,Z5501,Z2413,Z2413⟩,⟨(R u64 Z3221 64),(R Z6500 u95 95),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z678 u46 46),Z4388,(R Z7536 u95 95),(R Z678 u46 46)⟩,⟨Z1805,(R Z5192 u86 86),Z1805,Z1805⟩,⟨Z2634,Z5707,Z2634,Z2634⟩,⟨Z3501,Z6734,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3763,(R Z6976 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z4688,(R (R Z7819 u46 46) u104 104),(R u68 Z1004 68)⟩,⟨(R Z2028 u104 104),(R (R Z5320 u26 26) u90 90),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u117 Z2843 117),Z5838,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z310,(R Z4004 u78 78),Z7123,Z310⟩,⟨(R u57 Z1250 57),(R Z4840 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2273,(R (R Z5407 u26 26) u90 90),Z2273,Z2273⟩,⟨(R u121 Z3028 121),Z6238,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4274 u26 26) u90 90) u106 106),(R (R Z7366 u46 46) u95 95),(R u4 Z548 4)⟩,⟨Z1520,(R (R (R Z5083 u26 26) u86 86) u90 90),Z1520,Z1520⟩,⟨(R u79 Z2440 79),(R Z5542 u106 106),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3319,Z6560,Z3319,Z3319⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4488,(R Z7600 u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u4 Z1837 4),(R Z5212 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2691 u56 56),Z5727,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3550,Z6768,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3803,Z7038,(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),(R (R Z4753 u78 78) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2126 121),(R (R Z5339 u26 26) u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2918 57),Z5970,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4048 u78 78),(R Z7154 u46 46),(R u4 Z352 4)⟩,⟨Z1355,(R (R Z4859 u78 78) u106 106),Z1355,Z1355⟩,⟨(R Z2319 u46 46),Z5446,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3087,(R Z6326 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4302 u26 26) u90 90),Z7446,(R u68 Z587 68)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5130 u86 86),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2472,Z5567,Z2472,Z2472⟩,⟨Z3378,Z6618,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z814 1),Z4548,(R Z7693 u46 46),(R u1 Z814 1)⟩,⟨(R u117 Z1900 117),Z5233,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2724 53),(R Z5759 u106 106),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3595,Z6790,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3860,Z7058,(R u68 Z170 68)⟩,⟨Z1134,(R (R (R (R Z4789 u26 26) u78 78) u90 90) u106 106),Z1134,Z1134⟩,⟨Z2207,(R (R Z5368 u26 26) u90 90),Z2207,Z2207⟩,⟨(R u121 Z2938 121),Z6054,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4184 u86 86),Z7225,(R u65 Z418 65)⟩,⟨(R Z1418 u26 26),(R Z4882 u78 78),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2382,Z5474,Z2382,Z2382⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6410,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4337,(R Z7476 u104 104),(R u79 Z640 79)⟩,⟨Z1750,(R Z5157 u86 86),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5667 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3441,Z6678,Z3441,Z3441⟩⟩,⟨⟨(R Z913 u86 86),(R Z4585 u106 106),(R (R Z7737 u46 46) u95 95),(R Z913 u86 86)⟩,⟨(R Z1949 u46 46),(R Z5269 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2744 117),(R Z5786 u106 106),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3677,Z6845,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R (R Z6852 u46 46) u95 95),(R u1 Z12 1)⟩,⟨Z935,Z4592,(R Z7754 u104 104),Z935⟩,⟨Z1968,(R Z5275 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2750 117),Z5793,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z175,Z3868,Z7065,Z175⟩,⟨Z1151,(R (R (R Z4794 u26 26) u78 78) u90 90),Z1151,Z1151⟩,⟨Z2216,(R (R (R Z5374 u26 26) u90 90) u106 106),Z2216,Z2216⟩,⟨(R u121 Z2943 121),Z6074,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4190 u26 26) u90 90),(R Z7253 u46 46),(R u65 Z428 65)⟩,⟨(R u96 Z1427 96),(R Z4892 u78 78),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2398 u78 78),Z5481,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3183 u46 46),Z6422,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z654,Z4352,Z7490,Z654⟩,⟨(R Z1764 u106 106),(R Z5165 u86 86),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2576,Z5677,Z2576,Z2576⟩,⟨Z3469,(R Z6692 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R Z6897 u46 46),(R u65 Z29 65)⟩,⟨Z970,Z4644,(R (R Z7784 u95 95) u104 104),Z970⟩,⟨Z1998,Z5305,Z1998,Z1998⟩,⟨Z2806,Z5818,Z2806,Z2806⟩⟩,⟨⟨Z250,Z3888,Z7097,Z250⟩,⟨(R Z1205 u56 56),(R Z4814 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2239,(R (R Z5394 u26 26) u90 90),Z2239,Z2239⟩,⟨(R u57 Z3001 57),Z6190,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4254 u26 26) u90 90),(R Z7311 u95 95),(R Z515 u15 15)⟩,⟨Z1481,(R Z5071 u86 86),Z1481,Z1481⟩,⟨Z2428,Z5521,Z2428,Z2428⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z6520 u46 46),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z738 79),Z4402,(R Z7574 u46 46),(R u79 Z738 79)⟩,⟨Z1816,(R (R (R Z5198 u26 26) u90 90) u106 106),Z1816,Z1816⟩,⟨Z2646,(R Z5712 u106 106),Z2646,Z2646⟩,⟨Z3531,(R Z6739 u95 95),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3784,(R (R Z7005 u46 46) u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),Z4702,(R Z7834 u104 104),(R u68 Z1013 68)⟩,⟨(R Z2053 u56 56),(R (R Z5326 u26 26) u90 90),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2848 117),Z5852,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4016 u78 78),(R Z7131 u104 104),(R u79 Z327 79)⟩,⟨(R u121 Z1276 121),(R Z4847 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2285,(R (R Z5416 u26 26) u90 90),Z2285,Z2285⟩,⟨(R u121 Z3039 121),Z6262,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4285 u26 26) u90 90),(R Z7402 u95 95),(R u4 Z560 4)⟩,⟨Z1568,(R Z5091 u86 86),Z1568,Z1568⟩,⟨(R u79 Z2446 79),Z5551,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3335,(R Z6581 u95 95),Z3335,Z3335⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4514 u106 106),(R Z7627 u46 46),(R (R Z782 u15 15) u32 32)⟩,⟨(R u68 Z1859 68),Z5217,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2698 120),Z5737,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3578,(R Z6775 u46 46),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3823,(R Z7044 u95 95),(R u68 Z159 68)⟩,⟨Z1081,(R (R Z4766 u78 78) u86 86),Z1081,Z1081⟩,⟨(R Z2157 u46 46),(R (R Z5356 u26 26) u90 90),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2927 57),Z5990,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4129 u86 86),Z7164,(R u68 Z372 68)⟩,⟨Z1369,(R (R Z4865 u78 78) u106 106),Z1369,Z1369⟩,⟨Z2325,Z5455,Z2325,Z2325⟩,⟨Z3098,Z6337,Z3098,Z3098⟩⟩,⟨⟨Z599,(R (R Z4309 u26 26) u90 90),(R Z7453 u95 95),Z599⟩,⟨(R u65 Z1694 65),(R Z5139 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2487,Z5576,Z2487,Z2487⟩,⟨Z3390,Z6642,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z849 65),(R Z4557 u106 106),(R Z7708 u46 46),(R u65 Z849 65)⟩,⟨(R u117 Z1911 117),Z5255,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2731 53),(R Z5767 u106 106),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3633,(R Z6820 u95 95),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R Z6859 u46 46),(R u1 Z16 1)⟩,⟨Z942,Z4600,(R Z7763 u46 46),Z942⟩,⟨(R Z1972 u104 104),Z5282,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2758 53),Z5797,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3876,Z7071,(R u65 Z202 65)⟩,⟨Z1155,(R Z4799 u78 78),Z1155,Z1155⟩,⟨Z2221,(R (R (R Z5379 u26 26) u90 90) u106 106),Z2221,Z2221⟩,⟨(R u57 Z2947 57),Z6110,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z447,Z4209,Z7273,Z447⟩,⟨(R Z1444 u90 90),(R Z4897 u78 78),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2402,Z5488,Z2402,Z2402⟩,⟨(R Z3206 u128 128),Z6430,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z660,Z4368,Z7519,Z660⟩,⟨Z1787,(R Z5177 u86 86),Z1787,Z1787⟩,⟨Z2598,Z5691,Z2598,Z2598⟩,⟨Z3475,Z6719,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R Z6928 u46 46),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4652,(R (R Z7791 u46 46) u95 95),(R u4 Z982 4)⟩,⟨Z2016,Z5312,Z2016,Z2016⟩,⟨(R u53 Z2820 53),Z5826,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3930,(R Z7109 u95 95),(R (R Z279 u78 78) u86 86)⟩,⟨(R u96 Z1216 96),(R Z4818 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2243,(R (R Z5398 u26 26) u90 90),Z2243,Z2243⟩,⟨(R u57 Z3011 57),(R Z6200 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4259 u26 26) u90 90),(R Z7339 u46 46),(R u79 Z525 79)⟩,⟨(R Z1497 u95 95),(R (R (R Z5076 u26 26) u86 86) u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2432,Z5531,Z2432,Z2432⟩,⟨(R u64 Z3270 64),(R Z6546 u104 104),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u79 Z746 79),Z4420,(R Z7584 u46 46),(R u79 Z746 79)⟩,⟨(R u4 Z1825 4),(R (R Z5202 u26 26) u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2660,Z5717,Z2660,Z2660⟩,⟨Z3539,Z6745,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3791,Z7013,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),Z4721,(R Z7849 u46 46),(R u53 Z1027 53)⟩,⟨Z2083,(R (R Z5331 u26 26) u90 90),Z2083,Z2083⟩,⟨(R (R u120 Z2907 120) u128 128),Z5867,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4030 u78 78),(R Z7137 u95 95),(R u4 Z339 4)⟩,⟨(R Z1282 u90 90),(R Z4851 u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2291 u106 106),Z5423,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u64 Z3063 64),Z6294,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4289 u26 26) u90 90),(R Z7425 u95 95),(R u4 Z566 4)⟩,⟨(R u96 Z1644 96),(R Z5101 u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2459,Z5558,Z2459,Z2459⟩,⟨Z3352,(R (R Z6588 u46 46) u95 95),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z791 79),Z4522,(R Z7648 u46 46),(R u79 Z791 79)⟩,⟨Z1871,Z5223,Z1871,Z1871⟩,⟨(R u120 Z2705 120),Z5745,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3585,Z6781,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,Z7048,(R u68 Z163 68)⟩,⟨Z1093,(R Z4777 u78 78),Z1093,Z1093⟩,⟨(R Z2161 u46 46),(R (R Z5361 u26 26) u90 90),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2931 121),(R Z6006 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4149 u86 86) u106 106),Z7191,(R u1 Z389 1)⟩,⟨(R Z1389 u95 95),(R Z4869 u78 78),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2342,Z5462,Z2342,Z2342⟩,⟨(R Z3103 u128 128),Z6370,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z618,Z4326,(R (R Z7457 u46 46) u95 95),Z618⟩,⟨Z1724,(R Z5147 u86 86),Z1724,Z1724⟩,⟨(R (R Z2504 u104 104) u128 128),Z5654,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3417,(R (R Z6660 u46 46) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z864,(R Z4563 u106 106),Z7724,Z864⟩,⟨Z1919,Z5259,Z1919,Z1919⟩,⟨(R u117 Z2737 117),(R Z5773 u106 106),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3642,(R Z6835 u46 46),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R Z6871 u104 104),(R u65 Z21 65)⟩,⟨Z956,Z4618,(R Z7771 u95 95),Z956⟩,⟨(R Z1976 u104 104),Z5289,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2762 53),Z5806,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3880,Z7077,(R u65 Z212 65)⟩,⟨(R Z1176 u95 95),(R Z4804 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2225,(R (R Z5383 u26 26) u90 90),Z2225,Z2225⟩,⟨(R u57 Z2952 57),(R Z6134 u95 95),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z466 u26 26),Z4228,Z7296,(R Z466 u26 26)⟩,⟨Z1453,(R (R (R Z5057 u26 26) u86 86) u90 90),Z1453,Z1453⟩,⟨Z2407,Z5497,Z2407,Z2407⟩,⟨(R u64 Z3216 64),Z6462,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z669,(R Z4382 u106 106),(R Z7531 u95 95),Z669⟩,⟨Z1799,(R Z5186 u86 86),Z1799,Z1799⟩,⟨Z2608,Z5700,Z2608,Z2608⟩,⟨Z3495,Z6731,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3750,(R Z6940 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),Z4670,Z7800,(R u4 Z990 4)⟩,⟨(R Z2025 u104 104),(R (R (R Z5317 u26 26) u90 90) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z5835,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z3987 u26 26) u78 78) u90 90),Z7120,(R Z303 u15 15)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z4825 u78 78),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2264,(R (R Z5403 u26 26) u90 90),Z2264,Z2264⟩,⟨(R u57 Z3015 57),(R Z6218 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4268 u26 26) u90 90),(R Z7356 u104 104),(R u79 Z538 79)⟩,⟨Z1508,(R (R (R Z5080 u26 26) u86 86) u90 90),Z1508,Z1508⟩,⟨(R u79 Z2437 79),Z5539,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u64 (R (R Z3288 u32 32) u56 56) 64),(R Z6553 u46 46),(R u64 (R (R Z3288 u32 32) u56 56) 64),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4477,(R Z7593 u46 46),(R (R u79 Z754 79) u95 95)⟩,⟨(R u4 Z1833 4),(R (R Z5207 u26 26) u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2666,Z5723,Z2666,Z2666⟩,⟨Z3546,Z6764,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3799,(R Z7027 u46 46),(R u4 Z149 4)⟩,⟨(R u53 Z1043 53),Z4732,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 Z2121 121),(R (R Z5335 u26 26) u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),Z5958,(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4045 u78 78),(R (R Z7141 u46 46) u95 95),(R u4 Z346 4)⟩,⟨Z1347,(R Z4856 u78 78),Z1347,Z1347⟩,⟨Z2295,Z5443,Z2295,Z2295⟩,⟨(R u64 Z3071 64),(R Z6316 u95 95),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4294 u26 26) u90 90),(R Z7440 u46 46),(R u68 Z581 68)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5113 u86 86),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2463,Z5564,Z2463,Z2463⟩,⟨Z3359,(R Z6606 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u96 Z803 96),Z4542,(R Z7657 u95 95),(R u96 Z803 96)⟩,⟨(R u53 Z1881 53),Z5228,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 Z2710 120),(R Z5753 u106 106),(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3591,(R Z6787 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3854,Z7055,(R u68 Z167 68)⟩,⟨Z1101,(R (R (R Z4785 u26 26) u78 78) u90 90),Z1101,Z1101⟩,⟨Z2194,(R (R Z5365 u26 26) u90 90),Z2194,Z2194⟩,⟨(R u121 Z2935 121),(R Z6016 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4164 u86 86),(R Z7206 u95 95),(R u1 Z398 1)⟩,⟨(R Z1393 u95 95),(R Z4876 u78 78),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2347,(R Z5471 u106 106),Z2347,Z2347⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6382,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4333,Z7471,(R u79 Z637 79)⟩,⟨Z1735,(R (R Z5154 u86 86) u106 106),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5661,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,(R Z6673 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R Z890 u26 26),(R Z4578 u106 106),(R Z7734 u95 95),(R Z890 u26 26)⟩,⟨(R Z1945 u46 46),Z5266,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2741 117),(R Z5780 u106 106),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3671,(R Z6842 u104 104),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R Z6879 u46 46),(R u65 Z25 65)⟩,⟨Z966,Z4626,(R (R Z7778 u46 46) u95 95),Z966⟩,⟨Z1986,Z5296,Z1986,Z1986⟩,⟨(R u120 (R u117 Z2782 117) 120),Z5814,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3884,Z7084,(R u65 Z219 65)⟩,⟨(R Z1180 u95 95),(R Z4808 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2234,(R (R Z5389 u26 26) u90 90),Z2234,Z2234⟩,⟨(R u121 Z2977 121),Z6158,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4248,Z7302,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1471,(R Z5064 u86 86),Z1471,Z1471⟩,⟨Z2415,Z5502,Z2415,Z2415⟩,⟨Z3237,Z6502,Z3237,Z3237⟩⟩,⟨⟨(R u79 Z732 79),Z4396,(R Z7537 u95 95),(R u79 Z732 79)⟩,⟨Z1808,(R (R Z5193 u26 26) u90 90),Z1808,Z1808⟩,⟨Z2635,(R Z5708 u106 106),Z2635,Z2635⟩,⟨Z3503,Z6735,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3775,(R Z6978 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z4689,Z7824,(R u68 Z1006 68)⟩,⟨Z2029,(R (R Z5321 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u117 Z2844 117),Z5841,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4005 u78 78),(R Z7124 u46 46),(R u79 Z315 79)⟩,⟨(R u57 Z1253 57),(R Z4842 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2274,(R (R Z5409 u26 26) u90 90),Z2274,Z2274⟩,⟨(R u121 Z3029 121),Z6242,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4278 u26 26) u90 90),(R Z7367 u95 95),(R u4 Z551 4)⟩,⟨(R u96 Z1530 96),(R (R (R Z5085 u26 26) u86 86) u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2441,(R Z5543 u106 106),Z2441,Z2441⟩,⟨Z3323,Z6562,Z3323,Z3323⟩⟩,⟨⟨Z758,Z4506,(R (R Z7601 u46 46) u95 95),Z758⟩,⟨(R u4 Z1838 4),Z5213,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2692 u56 56),Z5729,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3560,Z6769,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3805,Z7039,(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R (R Z4757 u78 78) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2128 121),(R (R Z5352 u26 26) u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),Z5977,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4125 u26 26) u86 86) u90 90),Z7155,(R u4 Z353 4)⟩,⟨Z1358,(R (R Z4860 u78 78) u106 106),Z1358,Z1358⟩,⟨(R Z2320 u46 46),Z5447,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3088,Z6330,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4304 u26 26) u90 90),(R Z7447 u104 104),(R u68 Z589 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5135 u86 86),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u64 Z2473 64),Z5570,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3380,Z6622,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z828 1),Z4549,Z7694,(R u1 Z828 1)⟩,⟨(R u117 Z1903 117),Z5234,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2725 53),(R Z5760 u106 106),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3596,Z6791,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3861,(R Z7059 u95 95),(R u68 Z171 68)⟩,⟨Z1135,(R (R (R Z4790 u26 26) u78 78) u90 90),Z1135,Z1135⟩,⟨Z2210,(R (R Z5370 u26 26) u90 90),Z2210,Z2210⟩,⟨(R u121 Z2939 121),Z6060,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4185 u86 86),Z7235,(R u65 Z421 65)⟩,⟨(R Z1419 u32 32),(R Z4883 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2388,Z5476,Z2388,Z2388⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6412,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4340,(R Z7479 u46 46),(R u79 Z641 79)⟩,⟨(R Z1760 u106 106),(R Z5158 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5669 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3446,Z6679,Z3446,Z3446⟩⟩,⟨⟨(R Z914 u90 90),(R Z4586 u106 106),(R Z7738 u95 95),(R Z914 u90 90)⟩,⟨(R Z1950 u46 46),(R Z5270 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2745 117),(R Z5787 u106 106),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3680,(R Z6848 u95 95),Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32883 ok32883)
