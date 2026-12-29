import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30634 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207141) (lf 7331843665856572) (lf 3589)) (node (lf 30644978820) (lf 17474107488272) (lf 30644978820) (lf 30644978820)) (node (lf 30791799493) (lf 13768878748712) (lf 30791799493) (lf 30791799493)) (node (lf 52803) (lf 8313288797461516) (lf 52803) (lf 52803))) (node (node (lf 27015844485) (lf 214359) (lf 27015844485) (lf 27015844485)) (node (lf 14645746189) (lf 28476192792) (lf 14645746189) (lf 14645746189)) (node (lf 31864494795) (lf 8458841213675566) (lf 31864494795) (lf 31864494795)) (node (lf 120427) (lf 12940773718030) (lf 120427) (lf 120427))) (node (node (lf 7259959083474566) (lf 51145752) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 32123999887) (lf 14596199980056) (lf 32123999887) (lf 32123999887)) (node (lf 28105872017) (lf 8951426453121100) (lf 28105872017) (lf 28105872017)) (node (lf 8953285932850350) (lf 15965240741926) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 41758355) (lf 53577292) (lf 41758355) (lf 41758355)) (node (lf 25684698795) (lf 16521157978140) (lf 25684698795) (lf 25684698795)) (node (lf 56994505) (lf 8594763239398408) (lf 56994505) (lf 56994505)) (node (lf 65922747) (lf 8386959298296868) (lf 65922747) (lf 65922747)))) (node (node (node (lf 75403) (lf 201009) (lf 8390126299830352) (lf 75403)) (node (lf 5513169417) (lf 16512031150096) (lf 5513169417) (lf 5513169417)) (node (lf 9816541705) (lf 17483234322472) (lf 9816541705) (lf 9816541705)) (node (lf 8530729332999330) (lf 13490529011724) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 44906123) (lf 201065) (lf 44906123) (lf 44906123)) (node (lf 31856089741) (lf 24979722264) (lf 31856089741) (lf 31856089741)) (node (lf 8317833031813260) (lf 32261070906) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 29678157) (lf 6697969033705486) (lf 29678157) (lf 29678157))) (node (node (lf 9575653213215752) (lf 27431573532) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 15179472401) (lf 14176284) (lf 15179472401) (lf 15179472401)) (node (lf 8459670569719952) (lf 15349712975884) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 29676113) (lf 15966582919216) (lf 29676113) (lf 29676113))) (node (node (lf 49100435) (lf 13770116599866) (lf 49100435) (lf 49100435)) (node (lf 49641133) (lf 23395327006) (lf 49641133) (lf 49641133)) (node (lf 113307) (lf 6203737748031496) (lf 113307) (lf 113307)) (node (lf 34291441343) (lf 8175715893671974) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 18106885) (lf 197951) (lf 18106885) (lf 18106885)) (node (lf 25144679083) (lf 25002275856) (lf 25144679083) (lf 25144679083)) (node (lf 31329718981) (lf 7191378906877996) (lf 31329718981) (lf 31329718981)) (node (lf 62245573) (lf 6626363069977612) (lf 62245573) (lf 62245573))) (node (node (lf 14038137640068) (lf 215971) (lf 14038137640068) (lf 14038137640068)) (node (lf 8468586023) (lf 12805191785496) (lf 8468586023) (lf 8468586023)) (node (lf 8389164252632262) (lf 32267886676) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 16317982808236) (lf 12940775290900) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 28097979021) (lf 26218093608) (lf 28097979021) (lf 28097979021)) (node (lf 63267501) (lf 13767268129820) (lf 63267501) (lf 63267501)) (node (lf 7755433910044820) (lf 14525360274492) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 16593399685296) (lf 16380778830910) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 21650812559) (lf 17482178690124) (lf 21650812559) (lf 21650812559)) (node (lf 50165423) (lf 8457052359783454) (lf 50165423) (lf 50165423)) (node (lf 47701) (lf 8315212405953544) (lf 47701) (lf 47701)) (node (lf 206089) (lf 7331291494119466) (lf 206089) (lf 206089)))) (node (node (node (lf 37556871) (lf 212301) (lf 37556871) (lf 37556871)) (node (lf 14642600491) (lf 8458424870280208) (lf 14642600491) (lf 14642600491)) (node (lf 54368971) (lf 12805191789614) (lf 54368971) (lf 54368971)) (node (lf 64868007) (lf 7331287467587596) (lf 64868007) (lf 64868007))) (node (node (lf 23526186635) (lf 21915258896) (lf 23526186635) (lf 23526186635)) (node (lf 5444222897855681550) (lf 27400367128) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 13040392777) (lf 8950599403475002) (lf 13040392777) (lf 13040392777)) (node (lf 34288819943) (lf 8316450967156756) (lf 34288819943) (lf 34288819943))) (node (node (lf 76309) (lf 51207214) (lf 76309) (lf 76309)) (node (lf 15988452903) (lf 24979729436) (lf 15988452903) (lf 15988452903)) (node (lf 108231) (lf 6202088480577544) (lf 108231) (lf 108231)) (node (lf 126695) (lf 8385584908751908) (lf 126695) (lf 126695))) (node (node (lf 22051) (lf 14587878453264) (lf 22051) (lf 22051)) (node (lf 96945) (lf 13767268129832) (lf 96945) (lf 96945)) (node (lf 114335) (lf 6909211901459464) (lf 114335) (lf 114335)) (node (lf 214297) (lf 8597929704060976) (lf 214297) (lf 214297))))) (node (node (node (node (lf 9739) (lf 202023) (lf 8598481070491708) (lf 9739)) (node (lf 5298136284355380230) (lf 10877018848272) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 7473132551373956) (lf 14045636759592) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 120549) (lf 6624851241478156) (lf 120549) (lf 120549))) (node (node (lf 26879528068) (lf 215387) (lf 26879528068) (lf 26879528068)) (node (lf 23801976461) (lf 21216902168) (lf 23801976461) (lf 23801976461)) (node (lf 31863445133) (lf 8953346571952174) (lf 31863445133) (lf 31863445133)) (node (lf 62773995) (lf 6625951021549582) (lf 62773995) (lf 62773995))) (node (node (lf 6581132813) (lf 28505319448) (lf 6581132813) (lf 6581132813)) (node (lf 32128196239) (lf 17486992433176) (lf 32128196239) (lf 32128196239)) (node (lf 30253882057) (lf 8951426721556558) (lf 30253882057) (lf 30253882057)) (node (lf 15195757137) (lf 12117486886954) (lf 15195757137) (lf 15195757137))) (node (node (lf 9857674860046344) (lf 58803808) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 33737762475) (lf 11978407432222) (lf 33737762475) (lf 33737762475)) (node (lf 111305) (lf 7328538151626760) (lf 111305) (lf 111305)) (node (lf 63037) (lf 6204154091426854) (lf 63037) (lf 63037)))) (node (node (node (lf 99987) (lf 199987) (lf 99987) (lf 99987)) (node (lf 14103629321) (lf 7048713514014736) (lf 14103629321) (lf 14103629321)) (node (lf 14112033289) (lf 23398997036) (lf 14112033289) (lf 14112033289)) (node (lf 27576901) (lf 6203738284902412) (lf 27576901) (lf 27576901))) (node (node (lf 10342375949) (lf 199021) (lf 10342375949) (lf 10342375949)) (node (lf 31859235469) (lf 32241635352) (lf 31859235469) (lf 31859235469)) (node (lf 106063) (lf 30117249096) (lf 106063) (lf 106063)) (node (lf 28613165) (lf 8316450161850382) (lf 28613165) (lf 28613165))) (node (node (lf 23794622093) (lf 30115938332) (lf 23794622093) (lf 23794622093)) (node (lf 15179469329) (lf 30089957404) (lf 15179469329) (lf 15179469329)) (node (lf 58963) (lf 14523474927652) (lf 58963) (lf 58963)) (node (lf 32409246417) (lf 12943194355762) (lf 32409246417) (lf 32409246417))) (node (node (lf 9996488740972556) (lf 15419384053818) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8471211551) (lf 25005945886) (lf 8471211551) (lf 8471211551)) (node (lf 128723) (lf 8174062599686152) (lf 128723) (lf 128723)) (node (lf 17556546632894) (lf 8386959566732326) (lf 17556546632894) (lf 17556546632894)))) (node (node (node (lf 51712645) (lf 209815) (lf 51712645) (lf 51712645)) (node (lf 31590275755) (lf 28491950096) (lf 31590275755) (lf 31590275755)) (node (lf 31327621769) (lf 8951009841290284) (lf 31327621769) (lf 31327621769)) (node (lf 60132005) (lf 8385581687526412) (lf 60132005) (lf 60132005))) (node (node (lf 14041896524420) (lf 212349) (lf 14041896524420) (lf 14041896524420)) (node (lf 14914708015) (lf 16516057685016) (lf 14914708015) (lf 14914708015)) (node (lf 8389164117101710) (lf 34154282096) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17075330607) (lf 16239310198804) (lf 17075330607) (lf 17075330607))) (node (node (lf 6203464102779016) (lf 26894700584) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 91699) (lf 15416541862940) (lf 91699) (lf 91699)) (node (lf 45639) (lf 15972898492476) (lf 45639) (lf 45639)) (node (lf 64349875) (lf 16386952846444) (lf 64349875) (lf 64349875))) (node (node (lf 7821947101064334) (lf 17484863044704) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 66944687) (lf 8950595645378590) (lf 66944687) (lf 66944687)) (node (lf 47645) (lf 7330462296989704) (lf 47645) (lf 47645)) (node (lf 206093) (lf 8597928898754602) (lf 206093) (lf 206093)))) (node (node (node (lf 39657095) (lf 213327) (lf 39657095) (lf 39657095)) (node (lf 8199099917) (lf 8952243033784336) (lf 8199099917) (lf 8199099917)) (node (lf 54367883) (lf 7894104549651502) (lf 54367883) (lf 54367883)) (node (lf 15194165801) (lf 8597924872222732) (lf 15194165801) (lf 15194165801))) (node (node (lf 27821153927) (lf 51191824) (lf 27821153927) (lf 27821153927)) (node (lf 32124526251) (lf 14181197181976) (lf 32124526251) (lf 32124526251)) (node (lf 13040392721) (lf 8458842824288314) (lf 13040392721) (lf 13040392721)) (node (lf 34288819887) (lf 11704364717092) (lf 34288819887) (lf 34288819887))) (node (node (lf 9716662896174084) (lf 14044991363118) (lf 9716662896174084) (lf 9716662896174084)) (node (lf 10915272581729302) (lf 16517668303900) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 126663) (lf 8383519566338056) (lf 126663) (lf 126663)) (node (lf 126697) (lf 8174890991509540) (lf 126697) (lf 126697))) (node (node (lf 87715) (lf 10877012555792) (lf 87715) (lf 87715)) (node (lf 25550741664) (lf 16516057685032) (lf 25550741664) (lf 25550741664)) (node (lf 30257029793) (lf 8317823746088968) (lf 30257029793) (lf 30257029793)) (node (lf 217373) (lf 8319478382252080) (lf 217373) (lf 217373))))) (node (node (node (node (lf 71301) (lf 199979) (lf 8319479992864828) (lf 71301)) (node (lf 5299825684776764422) (lf 11976528384016) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 101959) (lf 16519547359272) (lf 101959) (lf 101959)) (node (lf 120551) (lf 8384069859026956) (lf 120551) (lf 120551))) (node (node (lf 11278859) (lf 213345) (lf 11278859) (lf 11278859)) (node (lf 31855040165) (lf 21220572184) (lf 31855040165) (lf 31855040165)) (node (lf 29717011085) (lf 58769462) (lf 29717011085) (lf 29717011085)) (node (lf 65920747) (lf 6626088460504078) (lf 65920747) (lf 65920747))) (node (node (lf 10884489743) (lf 26213891100) (lf 10884489743) (lf 10884489743)) (node (lf 8386960926004366) (lf 41434140) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 30253882001) (lf 12937537026056) (lf 30253882001) (lf 30253882001)) (node (lf 15195755057) (lf 15965777612842) (lf 15195755057) (lf 15195755057))) (node (node (lf 19253271209992) (lf 66649123) (lf 19253271209992) (lf 19253271209992)) (node (lf 8809175004828826) (lf 14177439076382) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 42523) (lf 11703821554696) (lf 42523) (lf 42523)) (node (lf 55869) (lf 6626778876502054) (lf 55869) (lf 55869)))) (node (node (node (lf 5509637) (lf 210231) (lf 5509637) (lf 5509637)) (node (lf 14105727497) (lf 6556269740055568) (lf 14105727497) (lf 14105727497)) (node (lf 5912387943877872648) (lf 27425544236) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 30722629) (lf 8174063136557068) (lf 30722629) (lf 30722629))) (node (node (lf 4830535840238408708) (lf 209261) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 8316454742348940) (lf 12804923349016) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 14918913551) (lf 30118297676) (lf 14918913551) (lf 14918913551)) (node (lf 32408718029) (lf 7331837491841038) (lf 32408718029) (lf 32408718029))) (node (node (lf 28089589385) (lf 51199006) (lf 28089589385) (lf 28089589385)) (node (lf 10703752285149200) (lf 23099627548) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 108179) (lf 16246159497252) (lf 108179) (lf 108179)) (node (lf 32409232049) (lf 14318926078012) (lf 32409232049) (lf 32409232049))) (node (node (lf 9998691925764108) (lf 14183106911304) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 17062196767) (lf 28495620126) (lf 17062196767) (lf 17062196767)) (node (lf 128667) (lf 6696456399899656) (lf 128667) (lf 128667)) (node (lf 57953) (lf 6626779413372970) (lf 57953) (lf 57953)))) (node (node (node (lf 43330181) (lf 202053) (lf 43330181) (lf 43330181)) (node (lf 8245948290520738) (lf 12801165257744) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 8177095005538440) (lf 25010140206) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 27577895) (lf 7330462833860620) (lf 27577895) (lf 27577895))) (node (node (lf 6316368399) (lf 211867) (lf 6316368399) (lf 6316368399)) (node (lf 14910510631) (lf 52465688) (lf 14910510631) (lf 14910510631)) (node (lf 15187877453) (lf 15420568410166) (lf 15187877453) (lf 15187877453)) (node (lf 17074789935) (lf 6626089265810452) (lf 17074789935) (lf 17074789935))) (node (node (lf 7330465535301768) (lf 34142485544) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 10774259677545490) (lf 48788508) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 48711) (lf 16247776401468) (lf 48711) (lf 48711)) (node (lf 125557) (lf 8174203796737060) (lf 125557) (lf 125557))) (node (node (lf 7824008685366414) (lf 11839088898064) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 34275686047) (lf 8951007962242078) (lf 34275686047) (lf 34275686047)) (node (lf 30122813644) (lf 7330599735944200) (lf 30122813644) (lf 30122813644)) (node (lf 211217) (lf 8390121199556650) (lf 211217) (lf 211217)))) (node (node (node (lf 52252295) (lf 203089) (lf 52252295) (lf 52252295)) (node (lf 6588484109) (lf 23096997912) (lf 6588484109) (lf 6588484109)) (node (lf 10891856397) (lf 8458016579948590) (lf 10891856397) (lf 10891856397)) (node (lf 12674084652486696) (lf 8319473550413836) (lf 12674084652486696) (lf 12674084652486696))) (node (node (lf 23529856651) (lf 14044983498768) (lf 23529856651) (lf 23529856651)) (node (lf 25682075279) (lf 17479744648216) (lf 25682075279) (lf 25682075279)) (node (lf 15192072721) (lf 7895344989902920) (lf 15192072721) (lf 15192072721)) (node (lf 34288291535) (lf 13078754262052) (lf 34288291535) (lf 34288291535))) (node (node (lf 28493292676) (lf 17480965225518) (lf 28493292676) (lf 28493292676)) (node (lf 8202774059) (lf 14183613110300) (lf 8202774059) (lf 8202774059)) (node (lf 111193) (lf 5850382196022280) (lf 111193) (lf 111193)) (node (lf 33081643224) (lf 6697971986495524) (lf 33081643224) (lf 33081643224))) (node (node (lf 10276865685341188) (lf 37763088) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 104131) (lf 52465704) (lf 104131) (lf 104131)) (node (lf 15491736383648) (lf 8390116636153864) (lf 15491736383648) (lf 15491736383648)) (node (lf 215327) (lf 8316454993688626) (lf 215327) (lf 215327))))) (node (node (node (node (lf 71303) (lf 208171) (lf 8601229849581628) (lf 71303)) (node (lf 15828877395078) (lf 14038120550416) (lf 15828877395078) (lf 15828877395078)) (node (lf 60661447) (lf 17482160576552) (lf 60661447) (lf 60661447)) (node (lf 120515) (lf 12116139466764) (lf 120515) (lf 120515))) (node (node (lf 44898955) (lf 197987) (lf 44898955) (lf 44898955)) (node (lf 25413638821) (lf 17475986537496) (lf 25413638821) (lf 25413638821)) (node (lf 31863442061) (lf 27429214266) (lf 31863442061) (lf 31863442061)) (node (lf 61707947) (lf 6626775655276558) (lf 61707947) (lf 61707947))) (node (node (lf 10884489737) (lf 42757148) (lf 10884489737) (lf 10884489737)) (node (lf 6589012521) (lf 15414394371100) (lf 6589012521) (lf 6589012521)) (node (lf 32401363601) (lf 21511579148) (lf 32401363601) (lf 32401363601)) (node (lf 15195230801) (lf 12255731147824) (lf 15195230801) (lf 15195230801))) (node (node (lf 15482395) (lf 28505319478) (lf 15482395) (lf 15482395)) (node (lf 16021037) (lf 11840970577950) (lf 16021037) (lf 16021037)) (node (lf 114397) (lf 13490527963144) (lf 114397) (lf 114397)) (node (lf 33355375) (lf 6697285060158502) (lf 33355375) (lf 33355375)))) (node (node (node (lf 9705989) (lf 210235) (lf 9705989) (lf 9705989)) (node (lf 5372024291182269986) (lf 7893275889392656) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 31327621831) (lf 34136456236) (lf 31327621831) (lf 31327621831)) (node (lf 64344805) (lf 6203875723856908) (lf 64344805) (lf 64344805))) (node (node (lf 27552717445) (lf 205711) (lf 27552717445) (lf 27552717445)) (node (lf 6589011495) (lf 14591636559896) (lf 6589011495) (lf 6589011495)) (node (lf 6020685853485730830) (lf 30118821966) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 16524545476812) (lf 11291507836948) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 23794621065) (lf 14594742986782) (lf 23794621065) (lf 23794621065)) (node (lf 23802501777) (lf 16515789248540) (lf 23802501777) (lf 23802501777)) (node (lf 6128138514200037396) (lf 14525088692272) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32407659185) (lf 16792827258940) (lf 32407659185) (lf 32407659185))) (node (node (lf 10069198377858062) (lf 14183643782220) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 17062190623) (lf 13765120650270) (lf 17062190623) (lf 17062190623)) (node (lf 25475661) (lf 6204150064894984) (lf 25475661) (lf 25475661)) (node (lf 203659) (lf 6626916852327466) (lf 203659) (lf 203659)))) (node (node (node (lf 69127) (lf 213321) (lf 69127) (lf 69127)) (node (lf 88621) (lf 8457050480735248) (lf 88621) (lf 88621)) (node (lf 104011) (lf 28499814446) (lf 104011) (lf 104011)) (node (lf 64869095) (lf 8597100238495756) (lf 64869095) (lf 64869095))) (node (node (lf 4865508142411944966) (lf 26210218000) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8468057615) (lf 58769432) (lf 8468057615) (lf 8468057615)) (node (lf 10892382737) (lf 17484844941366) (lf 10892382737) (lf 10892382737)) (node (lf 6597710796859939886) (lf 6697969839011860) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 40708755) (lf 13425307579436) (lf 40708755) (lf 40708755)) (node (lf 32527697042) (lf 55617564) (lf 32527697042) (lf 32527697042)) (node (lf 111315) (lf 16797532219452) (lf 111315) (lf 111315)) (node (lf 31254071) (lf 6696735035905060) (lf 31254071) (lf 31254071))) (node (node (lf 59064977) (lf 12801165242384) (lf 59064977) (lf 59064977)) (node (lf 50166433) (lf 45111336) (lf 50166433) (lf 50166433)) (node (lf 48671) (lf 8175711867140104) (lf 48671) (lf 48671)) (node (lf 220433) (lf 7331292299425840) (lf 220433) (lf 220433)))) (node (node (node (lf 9804456457) (lf 217429) (lf 9804456457) (lf 9804456457)) (node (lf 14642600461) (lf 24979716120) (lf 14642600461) (lf 14642600461)) (node (lf 5984022775292528652) (lf 8950872670771246) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 32407669449) (lf 8384070127462414) (lf 32407669449) (lf 32407669449))) (node (node (lf 6132957785691270) (lf 51138584) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 23533014671) (lf 16519547359256) (lf 23533014671) (lf 23533014671)) (node (lf 32401366733) (lf 8458432386473032) (lf 32401366733) (lf 32401366733)) (node (lf 8953355324476590) (lf 12116950016038) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 8139287) (lf 48842298) (lf 8139287) (lf 8139287)) (node (lf 25685227179) (lf 15420836846620) (lf 25685227179) (lf 25685227179)) (node (lf 25473609) (lf 6905913366551560) (lf 25473609) (lf 25473609)) (node (lf 33355323) (lf 8316453114640420) (lf 33355323) (lf 33355323))) (node (node (lf 10280714512909316) (lf 14038120544272) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 5840189336398889988) (lf 58769448) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 54885) (lf 5991120222297100) (lf 54885) (lf 54885)) (node (lf 198949) (lf 8175856285416508) (lf 198949) (lf 198949)))))) (node (node (node (node (node (lf 9733) (lf 208165) (lf 8176268602279996) (lf 9733)) (node (lf 15691169481860) (lf 6062589015505936) (lf 15691169481860) (lf 15691169481860)) (node (lf 30791801541) (lf 14043757704232) (lf 30791801541) (lf 30791801541)) (node (lf 58987) (lf 11015017211916) (lf 58987) (lf 58987))) (node (node (lf 19363335300) (lf 217431) (lf 19363335300) (lf 19363335300)) (node (lf 5408123594653062156) (lf 30089951256) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 28105348749) (lf 8951422426589230) (lf 28105348749) (lf 28105348749)) (node (lf 29153899) (lf 13078212672526) (lf 29153899) (lf 29153899))) (node (node (lf 7259959083209862) (lf 26221245464) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 25681546895) (lf 16520352668696) (lf 25681546895) (lf 25681546895)) (node (lf 32405562063) (lf 8459669873934412) (lf 32405562063) (lf 32405562063)) (node (lf 123505) (lf 16240118650918) (lf 123505) (lf 123505))) (node (node (lf 41758343) (lf 54101582) (lf 41758343) (lf 41758343)) (node (lf 25684694683) (lf 16522768597020) (lf 25684694683) (lf 25684694683)) (node (lf 111317) (lf 11015016163336) (lf 111317) (lf 111317)) (node (lf 65918651) (lf 8317827504185380) (lf 65918651) (lf 65918651)))) (node (node (node (lf 83595) (lf 203057) (lf 83595) (lf 83595)) (node (lf 14103629349) (lf 17474107494416) (lf 14103629349) (lf 14103629349)) (node (lf 14114132549) (lf 16522768597032) (lf 14114132549) (lf 14114132549)) (node (lf 117349) (lf 16239308101644) (lf 117349) (lf 117349))) (node (node (lf 53302923) (lf 202089) (lf 53302923) (lf 53302923)) (node (lf 25412586125) (lf 27400359960) (lf 25412586125) (lf 25412586125)) (node (lf 8318658068976780) (lf 34140126266) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 29678125) (lf 6909075267811342) (lf 29678125) (lf 29678125))) (node (node (lf 9575653213214728) (lf 28496930844) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 6588486161) (lf 26862440476) (lf 6588486161) (lf 6588486161)) (node (lf 8459670569717904) (lf 14525081352212) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 29676081) (lf 16241460828208) (lf 29676081) (lf 29676081))) (node (node (lf 49100427) (lf 14044994508858) (lf 49100427) (lf 49100427)) (node (lf 49640620) (lf 7471065300229150) (lf 49640620) (lf 49640620)) (node (lf 114379) (lf 6625950216243208) (lf 114379) (lf 114379)) (node (lf 17557085609182) (lf 8316453383075878) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 37032581) (lf 201023) (lf 37032581) (lf 37032581)) (node (lf 23533541003) (lf 26881331216) (lf 23533541003) (lf 23533541003)) (node (lf 31325522569) (lf 7261747651579948) (lf 31325522569) (lf 31325522569)) (node (lf 62245541) (lf 6696731814679564) (lf 62245541) (lf 62245541))) (node (node (lf 7189451020506244) (lf 199555) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 6589009423) (lf 13767268129816) (lf 6589009423) (lf 6589009423)) (node (lf 7825252091006094) (lf 34146942036) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16524543891628) (lf 13078214245396) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 28093784713) (lf 83496) (lf 28093784713) (lf 28093784713)) (node (lf 32392960657) (lf 14042147085340) (lf 32392960657) (lf 32392960657)) (node (lf 8600134121530516) (lf 14526165583932) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 16593398636720) (lf 16244145182788) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 25677872783) (lf 16521157978147) (lf 25677872783) (lf 25677872783)) (node (lf 50165407) (lf 8949633572697118) (lf 50165407) (lf 50165407)) (node (lf 24422941) (lf 6626774849970184) (lf 24422941) (lf 24422941)) (node (lf 198925) (lf 8175716430542890) (lf 198925) (lf 198925)))) (node (node (node (lf 39654023) (lf 216397) (lf 39654023) (lf 39654023)) (node (lf 8199099941) (lf 8951006083193872) (lf 8199099941) (lf 8199099941)) (node (lf 61709003) (lf 7049679613228078) (lf 61709003) (lf 61709003)) (node (lf 60657319) (lf 8175712404011020) (lf 60657319) (lf 60657319))) (node (node (lf 27821153931) (lf 26210226192) (lf 27821153931) (lf 27821153931)) (node (lf 23802500775) (lf 28476206104) (lf 23802500775) (lf 23802500775)) (node (lf 15187876425) (lf 7895343110854714) (lf 15187876425) (lf 15187876425)) (node (lf 32409243343) (lf 8386819711858708) (lf 32409243343) (lf 32409243343))) (node (node (lf 3898878483) (lf 26218097710) (lf 3898878483) (lf 3898878483)) (node (lf 10911423350197270) (lf 30089964572) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 126675) (lf 6624300948789256) (lf 126675) (lf 126675)) (node (lf 66973427) (lf 6626778608066596) (lf 66973427) (lf 66973427))) (node (node (lf 26147) (lf 15412515319824) (lf 26147) (lf 26147)) (node (lf 96929) (lf 14179586563112) (lf 96929) (lf 96929)) (node (lf 115297) (lf 7331424369671176) (lf 115297) (lf 115297)) (node (lf 211229) (lf 8316592164207664) (lf 211229) (lf 211229))))) (node (node (node (node (lf 34323) (lf 204071) (lf 8177093236006972) (lf 34323)) (node (lf 5299825684777029154) (lf 6555170228419600) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8036082504795268) (lf 14183076237352) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 124645) (lf 6695219986180108) (lf 124645) (lf 124645))) (node (node (lf 26881364614) (lf 221531) (lf 26881364614) (lf 26881364614)) (node (lf 31856089771) (lf 11840967949336) (lf 31856089771) (lf 31856089771)) (node (lf 31864494789) (lf 48788534) (lf 31864494789) (lf 31864494789)) (node (lf 65919723) (lf 6696319766251534) (lf 65919723) (lf 65919723))) (node (node (lf 10876100109) (lf 30115938328) (lf 10876100109) (lf 10876100109)) (node (lf 6697148857535630) (lf 21216902172) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 32401365705) (lf 8459670947676244) (lf 32401365705) (lf 32401365705)) (node (lf 15195757105) (lf 12942120613930) (lf 15195757105) (lf 15195757105))) (node (node (lf 19253271211028) (lf 58820192) (lf 19253271211028) (lf 19253271211028)) (node (lf 6697975103968410) (lf 41439262) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 47691) (lf 8384069322156040) (lf 47691) (lf 47691)) (node (lf 32299581) (lf 6626366559638566) (lf 32299581) (lf 32299581)))) (node (node (node (lf 6836920372497540) (lf 202035) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6587435529) (lf 8948669620967440) (lf 6587435529) (lf 6587435529)) (node (lf 14114132489) (lf 45116460) (lf 14114132489) (lf 14114132489)) (node (lf 27576869) (lf 6274107029604364) (lf 27576869) (lf 27576869))) (node (node (lf 10346570253) (lf 200045) (lf 10346570253) (lf 10346570253)) (node (lf 6626779844921484) (lf 34124353560) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 10892383759) (lf 32264740936) (lf 10892383759) (lf 10892383759)) (node (lf 6561189211801688108) (lf 8386818906552334) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 28089589389) (lf 32263430172) (lf 28089589389) (lf 28089589389)) (node (lf 10699422554935312) (lf 32241635356) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 109267) (lf 15348108648484) (lf 109267) (lf 109267)) (node (lf 32409246385) (lf 16241729263666) (lf 32409246385) (lf 32409246385))) (node (node (lf 9998687764228108) (lf 16518895689786) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 17062196791) (lf 26885001246) (lf 17062196791) (lf 17062196791)) (node (lf 108187) (lf 5992768952880136) (lf 108187) (lf 108187)) (node (lf 65137) (lf 8598065800838182) (lf 65137) (lf 65137)))) (node (node (node (lf 39131781) (lf 222127) (lf 39131781) (lf 39131781)) (node (lf 31590276779) (lf 30102568976) (lf 31590276779) (lf 31590276779)) (node (lf 31329718921) (lf 8951422158153772) (lf 31329718921) (lf 31329718921)) (node (lf 8601235784829092) (lf 6626775386841100) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 73231) (lf 213919) (lf 73231) (lf 73231)) (node (lf 14911036943) (lf 17478134029336) (lf 14911036943) (lf 14911036943)) (node (lf 107089) (lf 15418152481846) (lf 107089) (lf 107089)) (node (lf 15195741743) (lf 16376749153300) (lf 15195741743) (lf 15195741743))) (node (node (lf 7330463521249416) (lf 30107549736) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 10770410849977362) (lf 16516057685020) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 45591) (lf 16243057796668) (lf 45591) (lf 45591)) (node (lf 64874163) (lf 6203878945082404) (lf 64874163) (lf 64874163))) (node (node (lf 7824008820896918) (lf 17487010528368) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 66944671) (lf 8458289310373918) (lf 66944671) (lf 66944671)) (node (lf 59095765) (lf 8174887233413128) (lf 59095765) (lf 59095765)) (node (lf 197903) (lf 8316591358901290) (lf 197903) (lf 197903)))) (node (node (node (lf 43851399) (lf 215375) (lf 43851399) (lf 43851399)) (node (lf 14645746219) (lf 8953342545420304) (lf 14645746219) (lf 14645746219)) (node (lf 8247326714725514) (lf 8457054507267118) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 12674084653025320) (lf 8316587332369420) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 23529857679) (lf 26210233360) (lf 23529857679) (lf 23529857679)) (node (lf 25682075303) (lf 14593515615256) (lf 25682075303) (lf 25682075303)) (node (lf 15187876369) (lf 8951424037201978) (lf 15187876369) (lf 15187876369)) (node (lf 32409231023) (lf 12116681580580) (lf 32409231023) (lf 32409231023))) (node (node (lf 39134340) (lf 14594747181102) (lf 39134340) (lf 39134340)) (node (lf 95803) (lf 14045636759580) (lf 95803) (lf 95803)) (node (lf 102039) (lf 8594625800443912) (lf 102039) (lf 102039)) (node (lf 125673) (lf 8315628480913444) (lf 125673) (lf 125673))) (node (node (lf 91811) (lf 19337852944) (lf 91811) (lf 91811)) (node (lf 35395) (lf 17478134029352) (lf 35395) (lf 35395)) (node (lf 30255981217) (lf 8388192490790920) (lf 30255981217) (lf 30255981217)) (node (lf 220445) (lf 8389847126954032) (lf 220445) (lf 220445))))) (node (node (node (node (lf 75397) (lf 203051) (lf 8389848737566780) (lf 75397)) (node (lf 31050256007) (lf 37769232) (lf 31050256007) (lf 31050256007)) (node (lf 20746823) (lf 17481623703592) (lf 20746823) (lf 20746823)) (node (lf 124647) (lf 11291505739788) (lf 124647) (lf 124647))) (node (node (lf 11279883) (lf 215393) (lf 11279883) (lf 11279883)) (node (lf 25412589197) (lf 13765120637976) (lf 25412589197) (lf 25412589197)) (node (lf 31864494733) (lf 62971958) (lf 31864494733) (lf 31864494733)) (node (lf 62772939) (lf 8174200843947022) (lf 62772939) (lf 62772939))) (node (node (lf 6581131785) (lf 26218093596) (lf 6581131785) (lf 6581131785)) (node (lf 8386960926002318) (lf 21220572188) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 32401365649) (lf 15349711927304) (lf 32401365649) (lf 32401365649)) (node (lf 29679185) (lf 16240655521834) (lf 29679185) (lf 29679185))) (node (node (lf 79387) (lf 66668158) (lf 79387) (lf 79387)) (node (lf 8809174868251802) (lf 16513910198302) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 38427) (lf 12116138418184) (lf 38427) (lf 38427)) (node (lf 30726717) (lf 6697147621204006) (lf 30726717) (lf 30726717)))) (node (node (node (lf 9703941) (lf 213303) (lf 9703941) (lf 9703941)) (node (lf 87595) (lf 7048850952969232) (lf 87595) (lf 87595)) (node (lf 5912387943877871624) (lf 28499290156) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 30722597) (lf 8314800625960972) (lf 30722597) (lf 30722597))) (node (node (lf 23257750155) (lf 197999) (lf 23257750155) (lf 23257750155)) (node (lf 8316454338906252) (lf 13766999693336) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 6020685853485732934) (lf 32265789516) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32408717997) (lf 8387368662370318) (lf 32408717997) (lf 32408717997))) (node (node (lf 23798817423) (lf 13425303909406) (lf 23798817423) (lf 23798817423)) (node (lf 10703752285147152) (lf 13766999693340) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 109141) (lf 16247770109988) (lf 109141) (lf 109141)) (node (lf 32408720081) (lf 15968193531964) (lf 32408720081) (lf 32408720081))) (node (node (lf 81439) (lf 14595423774792) (lf 81439) (lf 81439)) (node (lf 8470158879) (lf 30106239006) (lf 8470158879) (lf 8470158879)) (node (lf 8811378329097370) (lf 7329775102217224) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 197891) (lf 6697148158074922) (lf 197891) (lf 197891)))) (node (node (node (lf 51718789) (lf 206149) (lf 51718789) (lf 51718789)) (node (lf 8245123388097674) (lf 14175560035344) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8177644761352328) (lf 26889195566) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 31252071) (lf 8174887770284044) (lf 31252071) (lf 31252071))) (node (node (lf 10611335695) (lf 215423) (lf 10611335695) (lf 10611335695)) (node (lf 8468059663) (lf 53516312) (lf 8468059663) (lf 8468059663)) (node (lf 10892384785) (lf 17482160576566) (lf 10892384785) (lf 10892384785)) (node (lf 6597710796861000750) (lf 6626364143719444) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 75283) (lf 45172268) (lf 75283) (lf 75283)) (node (lf 32664020627) (lf 52465692) (lf 32664020627) (lf 32664020627)) (node (lf 36375) (lf 16383604743228) (lf 36375) (lf 36375)) (node (lf 64349909) (lf 6204153822991396) (lf 64349909) (lf 64349909))) (node (node (lf 42286737) (lf 11976528375824) (lf 42286737) (lf 42286737)) (node (lf 17480431525022) (lf 8458839066191902) (lf 17480431525022) (lf 17480431525022)) (node (lf 49759) (lf 6697968228399112) (lf 49759) (lf 49759)) (node (lf 215313) (lf 6626917657633840) (lf 215313) (lf 215313)))) (node (node (node (lf 70153) (lf 211285) (lf 70153) (lf 70153)) (node (lf 14642600485) (lf 23365957656) (lf 14642600485) (lf 14642600485)) (node (lf 14651005453) (lf 8950597792862254) (lf 14651005453) (lf 14651005453)) (node (lf 63296231) (lf 8390117173024780) (lf 63296231) (lf 63296231))) (node (node (lf 23529856647) (lf 16518884679696) (lf 23529856647) (lf 23529856647)) (node (lf 32128197295) (lf 14045636759576) (lf 32128197295) (lf 32128197295)) (node (lf 6056784125626454032) (lf 8458294947518536) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 34288291503) (lf 16239850215460) (lf 34288291503) (lf 34288291503))) (node (node (lf 28493292676) (lf 83510) (lf 28493292676) (lf 28493292676)) (node (lf 8471209515) (lf 15420568410140) (lf 8471209515) (lf 8471209515)) (node (lf 25473621) (lf 5991119685426184) (lf 25473621) (lf 25473621)) (node (lf 128635) (lf 6909078220601380) (lf 128635) (lf 128635))) (node (node (lf 10280714513697314) (lf 19341522960) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 100933) (lf 53516328) (lf 100933) (lf 100933)) (node (lf 15491736379552) (lf 8601222870259720) (lf 15491736379552) (lf 15491736379552)) (node (lf 217375) (lf 8316592432643122) (lf 217375) (lf 217375))))) (node (node (node (node (lf 75399) (lf 219437) (lf 8390123883911230) (lf 75399)) (node (lf 30913938566) (lf 14175560028176) (lf 30913938566) (lf 30913938566)) (node (lf 54365831) (lf 14596199980072) (lf 54365831) (lf 54365831)) (node (lf 120483) (lf 12253578421260) (lf 120483) (lf 120483))) (node (node (lf 53287563) (lf 202083) (lf 53287563) (lf 53287563)) (node (lf 23801973389) (lf 23365963800) (lf 23801973389) (lf 23801973389)) (node (lf 31867640461) (lf 27697650746) (lf 31867640461) (lf 31867640461)) (node (lf 121453) (lf 6697144399978510) (lf 121453) (lf 121453))) (node (node (lf 9573450028423176) (lf 51145756) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 6589012497) (lf 16513910193180) (lf 6589012497) (lf 6589012497)) (node (lf 32405562001) (lf 15346491738124) (lf 32405562001) (lf 32405562001)) (node (lf 15195230769) (lf 12942925920304) (lf 15195230769) (lf 15195230769))) (node (node (lf 41760403) (lf 30115938358) (lf 41760403) (lf 41760403)) (node (lf 16021021) (lf 7048715393062942) (lf 16021021) (lf 16021021)) (node (lf 113363) (lf 14315161690120) (lf 113363) (lf 113363)) (node (lf 33353327) (lf 6697972254930982) (lf 33353327) (lf 33353327)))) (node (node (node (lf 18094597) (lf 212283) (lf 18094597) (lf 18094597)) (node (lf 5372023466279846922) (lf 8456225847008272) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 31325523593) (lf 14041878653996) (lf 31325523593) (lf 31325523593)) (node (lf 61196997) (lf 6626088192068620) (lf 61196997) (lf 61196997))) (node (node (lf 27560059533) (lf 209263) (lf 27560059533) (lf 27560059533)) (node (lf 8468586027) (lf 16515789248536) (lf 8468586027) (lf 8468586027)) (node (lf 28105870991) (lf 32266313806) (lf 28105870991) (lf 28105870991)) (node (lf 16524545476780) (lf 11428946791444) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 28089588361) (lf 15419376713758) (lf 28089588361) (lf 28089588361)) (node (lf 46489233) (lf 17477865592860) (lf 46489233) (lf 46489233)) (node (lf 6128983214411523092) (lf 15349722413104) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16593399697616) (lf 14319194513470) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 10069198377856014) (lf 14595952257100) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 11197297449266222) (lf 14589757516830) (lf 11197297449266222) (lf 11197297449266222)) (node (lf 49757) (lf 6626362533106696) (lf 49757) (lf 49757)) (node (lf 206083) (lf 8315766725174314) (lf 206083) (lf 206083)))) (node (node (node (lf 3936775) (lf 214345) (lf 3936775) (lf 3936775)) (node (lf 6588487205) (lf 8949631693648912) (lf 6588487205) (lf 6588487205)) (node (lf 20748875) (lf 30110433326) (lf 20748875) (lf 20748875)) (node (lf 61198023) (lf 6626912825795596) (lf 61198023) (lf 61198023))) (node (node (lf 4866635141830415366) (lf 26210220048) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 14914706983) (lf 62971928) (lf 14914706983) (lf 14914706983)) (node (lf 15192072783) (lf 7472855764734010) (lf 15192072783) (lf 15192072783)) (node (lf 34288819947) (lf 6909076073117716) (lf 34288819947) (lf 34288819947))) (node (node (lf 47000211) (lf 14044990838828) (lf 47000211) (lf 47000211)) (node (lf 16655124874386) (lf 58769436) (lf 16655124874386) (lf 16655124874386)) (node (lf 111303) (lf 5005819820644360) (lf 111303) (lf 111303)) (node (lf 33353271) (lf 7330053738222628) (lf 33353271) (lf 33353271))) (node (node (lf 30107057296) (lf 13763241586704) (lf 30107057296) (lf 30107057296)) (node (lf 97969) (lf 45636648) (lf 97969) (lf 97969)) (node (lf 115423) (lf 8316449356544008) (lf 115423) (lf 115423)) (node (lf 205077) (lf 8175717235849264) (lf 205077) (lf 205077)))) (node (node (node (lf 9808650761) (lf 221525) (lf 9808650761) (lf 9808650761)) (node (lf 8199096845) (lf 26862434328) (lf 8199096845) (lf 8199096845)) (node (lf 5984585725245949964) (lf 7473266470984750) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 61197001) (lf 11291506264078) (lf 61197001) (lf 61197001))) (node (node (lf 7258857692533894) (lf 26218093592) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32123999911) (lf 17481623703576) (lf 32123999911) (lf 32123999911)) (node (lf 28105874065) (lf 8458844703336520) (lf 28105874065) (lf 28105874065)) (node (lf 8460704723606702) (lf 12941583743014) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 14430743) (lf 51213370) (lf 14430743) (lf 14430743)) (node (lf 25416263339) (lf 16520352668700) (lf 25416263339) (lf 25416263339)) (node (lf 25473561) (lf 7328125834763272) (lf 25473561) (lf 25473561)) (node (lf 66975475) (lf 8386821859342372) (lf 66975475) (lf 66975475))) (node (node (lf 23128786052) (lf 14175560022032) (lf 23128786052) (lf 23128786052)) (node (lf 5840189336935760900) (lf 62971944) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 58981) (lf 6202226456402956) (lf 58981) (lf 58981)) (node (lf 199973) (lf 8316593774820412) (lf 199973) (lf 199973)))))) (node (node (node (node (node (lf 5639) (lf 197927) (lf 8317006091683900) (lf 5639)) (node (lf 85543) (lf 6132957760207888) (lf 85543) (lf 85543)) (node (lf 28642216581) (lf 14181197181992) (lf 28642216581) (lf 28642216581)) (node (lf 6381115388755739682) (lf 5780426305054732) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 13763258682500) (lf 210267) (lf 13763258682500) (lf 13763258682500)) (node (lf 23801976485) (lf 32241629208) (lf 23801976485) (lf 23801976485)) (node (lf 31863445189) (lf 8459665847402542) (lf 31863445189) (lf 31863445189)) (node (lf 28628523) (lf 16376747580430) (lf 28628523) (lf 28628523))) (node (node (lf 74257) (lf 26894700568) (lf 74257) (lf 74257)) (node (lf 32128196263) (lf 16521157978136) (lf 32128196263) (lf 32128196263)) (node (lf 30253883025) (lf 8953350598484044) (lf 30253883025) (lf 30253883025)) (node (lf 15195757161) (lf 16377557605414) (lf 15195757161) (lf 15195757161))) (node (node (lf 21246059654) (lf 55658068) (lf 21246059654) (lf 21246059654)) (node (lf 33738815147) (lf 17484844941340) (lf 33738815147) (lf 33738815147)) (node (lf 59093705) (lf 6202638236395528) (lf 59093705) (lf 59093705)) (node (lf 17488499299514) (lf 8319476771639332) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 99979) (lf 208177) (lf 99979) (lf 99979)) (node (lf 6587436553) (lf 11839091529744) (lf 6587436553) (lf 6587436553)) (node (lf 10890807817) (lf 17484844941352) (lf 10890807817) (lf 10890807817)) (node (lf 28627557) (lf 16376747056140) (lf 28627557) (lf 28627557))) (node (node (lf 72205) (lf 207209) (lf 72205) (lf 72205)) (node (lf 31859235493) (lf 28476198936) (lf 31859235493) (lf 31859235493)) (node (lf 8318657665534092) (lf 27432884296) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 15195216429) (lf 7331287736023054) (lf 15195216429) (lf 15195216429))) (node (node (lf 19499129481) (lf 28505319452) (lf 19499129481) (lf 19499129481)) (node (lf 15179471401) (lf 27400359964) (lf 15179471401) (lf 15179471401)) (node (lf 8459670569193616) (lf 15349715073044) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 29663793) (lf 16378899782704) (lf 29663793) (lf 29663793))) (node (node (lf 12803069781130) (lf 14594750326842) (lf 12803069781130) (lf 12803069781130)) (node (lf 97855) (lf 8948808938970142) (lf 97855) (lf 97855)) (node (lf 128735) (lf 6696318960945160) (lf 128735) (lf 128735)) (node (lf 17557085600958) (lf 8386822127777830) (lf 17557085600958) (lf 17557085600958)))) (node (node (node (lf 39129733) (lf 205119) (lf 39129733) (lf 39129733)) (node (lf 31587130027) (lf 27418204176) (lf 31587130027) (lf 31587130027)) (node (lf 31329723081) (lf 8950597524426796) (lf 31329723081) (lf 31329723081)) (node (lf 64342725) (lf 8174475453420556) (lf 64342725) (lf 64342725))) (node (node (lf 14041896524426) (lf 201607) (lf 14041896524426) (lf 14041896524426)) (node (lf 14911036967) (lf 14591904996376) (lf 14911036967) (lf 14911036967)) (node (lf 8389164252632206) (lf 32271032416) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 122479) (lf 14315164835860) (lf 122479) (lf 122479))) (node (node (lf 28097979017) (lf 26221245480) (lf 28097979017) (lf 28097979017)) (node (lf 63267473) (lf 14179586563100) (lf 63267473) (lf 63267473)) (node (lf 8599858840176788) (lf 15350799304764) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 16593130201264) (lf 16381584137284) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 25677346447) (lf 16521179750484) (lf 25677346447) (lf 25677346447)) (node (lf 66944699) (lf 7472852006637598) (lf 66944699) (lf 66944699)) (node (lf 47693) (lf 6697143594672136) (lf 47693) (lf 47693)) (node (lf 199949) (lf 8316453919946794) (lf 199949) (lf 199949)))) (node (node (node (lf 43848327) (lf 221517) (lf 43848327) (lf 43848327)) (node (lf 6051088909) (lf 8951418400057360) (lf 6051088909) (lf 6051088909)) (node (lf 53843595) (lf 7190417102631982) (lf 53843595) (lf 53843595)) (node (lf 8671741968485542) (lf 8316449893414924) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 21378702983) (lf 13423689620496) (lf 21378702983) (lf 21378702983)) (node (lf 25682075307) (lf 13768878748696) (lf 25682075307) (lf 25682075307)) (node (lf 10891858449) (lf 7473268081597498) (lf 10891858449) (lf 10891858449)) (node (lf 32409243311) (lf 8597925945964564) (lf 32409243311) (lf 32409243311))) (node (node (lf 3898878469) (lf 13425308103726) (lf 3898878469) (lf 3898878469)) (node (lf 10915272581735462) (lf 34124360732) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 108183) (lf 6694669693491208) (lf 108183) (lf 108183)) (node (lf 66973415) (lf 6697147352768548) (lf 66973415) (lf 66973415))) (node (node (lf 84643) (lf 16512031141904) (lf 84643) (lf 84643)) (node (lf 49636001) (lf 14591904996392) (lf 49636001) (lf 49636001)) (node (lf 12391577405141072) (lf 7331836686534664) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 212253) (lf 8386960908909616) (lf 212253) (lf 212253))))) (node (node (node (node (lf 4650039322884967428) (lf 208167) (lf 8317830725410876) (lf 4650039322884967428)) (node (lf 5299825134215644166) (lf 8455126335372304) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8036632260609156) (lf 14595394670632) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 117443) (lf 7328538688497676) (lf 117443) (lf 117443))) (node (node (lf 26881364612) (lf 207763) (lf 26881364612) (lf 26881364612)) (node (lf 25412589221) (lf 11978407427096) (lf 25412589221) (lf 25412589221)) (node (lf 28105345677) (lf 54041654) (lf 28105345677) (lf 28105345677)) (node (lf 62248651) (lf 8314800894396430) (lf 62248651) (lf 62248651))) (node (node (lf 6581132809) (lf 32263430168) (lf 6581132809) (lf 6581132809)) (node (lf 8386960926004390) (lf 11840967949340) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 28105347729) (lf 8953351672225876) (lf 28105347729) (lf 28105347729)) (node (lf 29679209) (lf 13079559568426) (lf 29679209) (lf 29679209))) (node (node (lf 9857674860046344) (lf 62998128) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8809175004832938) (lf 21220577310) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 47643) (lf 11291504691208) (lf 47643) (lf 47643)) (node (lf 60013) (lf 6696735304340518) (lf 60013) (lf 60013)))) (node (node (node (lf 68101) (lf 205107) (lf 68101) (lf 68101)) (node (lf 14105727525) (lf 23391656976) (lf 14105727525) (lf 14105727525)) (node (lf 5912387943877872708) (lf 25009615916) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 28625477) (lf 6625950753114124) (lf 28625477) (lf 28625477))) (node (node (lf 10346576397) (lf 203117) (lf 10346576397) (lf 10346576397)) (node (lf 8316454742348964) (lf 45111320) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 14919441935) (lf 34143796296) (lf 14919441935) (lf 14919441935)) (node (lf 32408721101) (lf 8597925140658190) (lf 32408721101) (lf 32408721101))) (node (node (lf 21647138441) (lf 34142485532) (lf 21647138441) (lf 21647138441)) (node (lf 10703752285149224) (lf 34124353564) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 108227) (lf 14525085546532) (lf 108227) (lf 108227)) (node (lf 32409244369) (lf 13081975487548) (lf 32409244369) (lf 32409244369))) (node (node (lf 9998691925767188) (lf 17480968371258) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8471207455) (lf 27421874206) (lf 8471207455) (lf 8471207455)) (node (lf 128715) (lf 6203875186985992) (lf 128715) (lf 128715)) (node (lf 65121) (lf 8388196517322790) (lf 65121) (lf 65121)))) (node (node (node (lf 43326085) (lf 198981) (lf 43326085) (lf 43326085)) (node (lf 31590274699) (lf 32250060816) (lf 31590274699) (lf 31590274699)) (node (lf 8177645701663940) (lf 8953346303516716) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 118375) (lf 6697144131543052) (lf 118375) (lf 118375))) (node (node (lf 10607664651) (lf 221565) (lf 10607664651) (lf 10607664651)) (node (lf 8468059687) (lf 27672) (lf 8468059687) (lf 8468059687)) (node (lf 10892384841) (lf 14183076237366) (lf 10892384841) (lf 10892384841)) (node (lf 17074804303) (lf 16789066016788) (lf 17074804303) (lf 17074804303))) (node (node (lf 7330465535302796) (lf 30115938344) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 10774259678340642) (lf 17478134029340) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 42567) (lf 16246165788732) (lf 42567) (lf 42567)) (node (lf 65922739) (lf 6626091413294116) (lf 65922739) (lf 65922739))) (node (node (lf 7824008820896910) (lf 19334705168) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 25684696735) (lf 8950870523287582) (lf 25684696735) (lf 25684696735)) (node (lf 59095757) (lf 8597099701624840) (lf 59095757) (lf 59095757)) (node (lf 203023) (lf 8317828309491754) (lf 203023) (lf 203023)))) (node (node (node (lf 52240007) (lf 216399) (lf 52240007) (lf 52240007)) (node (lf 14641550861) (lf 21214279704) (lf 14641550861) (lf 14641550861)) (node (lf 105037) (lf 8949635720180782) (lf 105037) (lf 105037)) (node (lf 6489131342348980264) (lf 8316999649232908) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 27824824975) (lf 13425300239376) (lf 27824824975) (lf 27824824975)) (node (lf 23802498703) (lf 15418152481816) (lf 23802498703) (lf 23802498703)) (node (lf 13040390673) (lf 8459667458015290) (lf 13040390673) (lf 13040390673)) (node (lf 34288293583) (lf 12254120535076) (lf 34288293583) (lf 34288293583))) (node (node (lf 28493292676) (lf 15419380908078) (lf 28493292676) (lf 28493292676)) (node (lf 8471737907) (lf 16519547359260) (lf 8471737907) (lf 8471737907)) (node (lf 126615) (lf 5217063493704712) (lf 126615) (lf 126615)) (node (lf 125657) (lf 8597103459721252) (lf 125657) (lf 125657))) (node (node (lf 84517) (lf 11839088900112) (lf 84517) (lf 84517)) (node (lf 101059) (lf 27688) (lf 101059) (lf 101059)) (node (lf 15491736383696) (lf 8599298724896776) (lf 15491736383696) (lf 15491736383696)) (node (lf 210207) (lf 8390122004863024) (lf 210207) (lf 210207))))) (node (node (node (node (lf 83589) (lf 204075) (lf 8600954971672636) (lf 83589)) (node (lf 23397745798) (lf 12801165250576) (lf 23397745798) (lf 23397745798)) (node (lf 54366919) (lf 15420568410152) (lf 54366919) (lf 54366919)) (node (lf 118467) (lf 11428944694284) (lf 118467) (lf 118467))) (node (node (lf 37558923) (lf 217441) (lf 37558923) (lf 37558923)) (node (lf 31859235499) (lf 14589757504536) (lf 31859235499) (lf 31859235499)) (node (lf 31867640517) (lf 66649142) (lf 31867640517) (lf 31867640517)) (node (lf 62772907) (lf 6626363338413070) (lf 62772907) (lf 62772907))) (node (node (lf 10876099081) (lf 83484) (lf 10876099081) (lf 10876099081)) (node (lf 8386960790473870) (lf 14039999593500) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 32405562057) (lf 14527762571272) (lf 32405562057) (lf 32405562057)) (node (lf 29679153) (lf 16378094476330) (lf 29679153) (lf 29679153))) (node (node (lf 8141339) (lf 66649155) (lf 8141339) (lf 8141339)) (node (lf 96829) (lf 17475986542622) (lf 96829) (lf 96829)) (node (lf 63003) (lf 12940772145160) (lf 63003) (lf 63003)) (node (lf 13378460767533116) (lf 8174891259944998) (lf 13378460767533116) (lf 13378460767533116)))) (node (node (node (lf 18092549) (lf 214327) (lf 18092549) (lf 18092549)) (node (lf 7931189803) (lf 7189588442373136) (lf 7931189803) (lf 7931189803)) (node (lf 28104298181) (lf 30109909036) (lf 28104298181) (lf 28104298181)) (node (lf 26511909) (lf 8385169370662924) (lf 26511909) (lf 26511909))) (node (node (lf 27552717451) (lf 201071) (lf 27552717451) (lf 27552717451)) (node (lf 8316454742345868) (lf 14041878648856) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 6020121941324106766) (lf 34144844876) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32408705709) (lf 8177087061991438) (lf 32408705709) (lf 32408705709))) (node (node (lf 28093784719) (lf 13770109259806) (lf 28093784719) (lf 28093784719)) (node (lf 10703752284622864) (lf 14041878648860) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 15725791765) (lf 14525086070822) (lf 15725791765) (lf 15725791765)) (node (lf 32408720049) (lf 16243071440956) (lf 32408720049) (lf 32408720049))) (node (node (lf 10069194215795726) (lf 16519569137736) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17062194735) (lf 32253730846) (lf 17062194735) (lf 17062194735)) (node (lf 113245) (lf 8174200038640648) (lf 113245) (lf 113245)) (node (lf 199555) (lf 7330466860392490) (lf 199555) (lf 199555)))) (node (node (node (lf 51726981) (lf 209221) (lf 51726981) (lf 51726981)) (node (lf 8245948021818506) (lf 15412515335184) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8177645701663880) (lf 27426068526) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 29150759) (lf 8315625259687948) (lf 29150759) (lf 29150759))) (node (node (lf 10615529999) (lf 217471) (lf 10615529999) (lf 10615529999)) (node (lf 14914706987) (lf 54041624) (lf 14914706987) (lf 14914706987)) (node (lf 13040393801) (lf 14596199980086) (lf 13040393801) (lf 13040393801)) (node (lf 6597218146260130862) (lf 6626776460582932) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 13380115) (lf 51206188) (lf 13380115) (lf 13380115)) (node (lf 25011504274) (lf 53516316) (lf 25011504274) (lf 25011504274)) (node (lf 60951) (lf 16385215355964) (lf 60951) (lf 60951)) (node (lf 64342741) (lf 6274522567693348) (lf 64342741) (lf 64342741))) (node (node (lf 30241275537) (lf 37761040) (lf 30241275537) (lf 30241275537)) (node (lf 97981) (lf 8951420279105566) (lf 97981) (lf 97981)) (node (lf 48719) (lf 6909074462504968) (lf 48719) (lf 48719)) (node (lf 216337) (lf 6697973597108272) (lf 216337) (lf 216337)))) (node (node (node (lf 5509485063) (lf 212309) (lf 5509485063) (lf 5509485063)) (node (lf 8200149517) (lf 14360) (lf 8200149517) (lf 8200149517)) (node (lf 14649952781) (lf 7895341500241966) (lf 14649952781) (lf 14649952781)) (node (lf 61198025) (lf 8601223407130636) (lf 61198025) (lf 61198025))) (node (node (lf 27829018247) (lf 17480957361168) (lf 27829018247) (lf 27829018247)) (node (lf 32124526223) (lf 14183076237336) (lf 32124526223) (lf 32124526223)) (node (lf 28105874121) (lf 8950876160432200) (lf 28105874121) (lf 28105874121)) (node (lf 34288279215) (lf 16377289169956) (lf 34288279215) (lf 34288279215))) (node (node (lf 55650948) (lf 34358) (lf 55650948) (lf 55650948)) (node (lf 5660817894048293914) (lf 16520084232220) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 23374409) (lf 6202225919532040) (lf 23374409) (lf 23374409)) (node (lf 65147) (lf 7331290688813092) (lf 65147) (lf 65147))) (node (node (lf 5263725831013024772) (lf 12801165244432) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 11428729413) (lf 54041640) (lf 11428729413) (lf 11428729413)) (node (lf 15491735330976) (lf 11014211902476) (lf 15491735330976) (lf 15491735330976)) (node (lf 218399) (lf 6909218880781372) (lf 218399) (lf 218399))))) (node (node (node (node (lf 83591) (lf 216367) (lf 8317831799152708) (lf 83591)) (node (lf 15828877395078) (lf 14587878461456) (lf 15828877395078) (lf 15828877395078)) (node (lf 8106588688450694) (lf 15420836846632) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 124611) (lf 12940773193740) (lf 124611) (lf 124611))) (node (node (lf 40705675) (lf 209251) (lf 40705675) (lf 40705675)) (node (lf 31856089765) (lf 20504) (lf 31856089765) (lf 31856089765)) (node (lf 8318658068976836) (lf 28502960186) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 29678187) (lf 7330463102296078) (lf 29678187) (lf 29678187))) (node (node (lf 9575649051678728) (lf 26221245468) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 6589010449) (lf 23365963804) (lf 6589010449) (lf 6589010449)) (node (lf 7895689420968080) (lf 15348102357004) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 29678161) (lf 13080364874800) (lf 29678161) (lf 29678161))) (node (node (lf 41760395) (lf 32263430198) (lf 41760395) (lf 41760395)) (node (lf 16013853) (lf 7189452882466846) (lf 16013853) (lf 16013853)) (node (lf 113355) (lf 16239307053064) (lf 113355) (lf 113355)) (node (lf 33349183) (lf 6909078489036838) (lf 33349183) (lf 33349183)))) (node (node (node (lf 9710085) (lf 198973) (lf 9710085) (lf 9710085)) (node (lf 5372024290913567754) (lf 8948807059921936) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31327621829) (lf 14179318131756) (lf 31327621829) (lf 31327621829)) (node (lf 61196965) (lf 6204150601765900) (lf 61196965) (lf 61196965))) (node (node (lf 27560057477) (lf 218023) (lf 27560057477) (lf 27560057477)) (node (lf 6589011471) (lf 17477865592856) (lf 6589011471) (lf 6589011471)) (node (lf 32132931215) (lf 34145369166) (lf 32132931215) (lf 32132931215)) (node (lf 8460567284127916) (lf 11703824700436) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 23798817421) (lf 16518888349726) (lf 23798817421) (lf 23798817421)) (node (lf 63267503) (lf 45636636) (lf 63267503) (lf 63267503)) (node (lf 32939281045) (lf 16246162642992) (lf 32939281045) (lf 32939281045)) (node (lf 16593399697584) (lf 15968461967422) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 5155429569463331854) (lf 14595960645708) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 11197297449262110) (lf 17475986549790) (lf 11197297449262110) (lf 11197297449262110)) (node (lf 25475613) (lf 6696731277808648) (lf 25475613) (lf 25475613)) (node (lf 209815) (lf 6697972791801898) (lf 209815) (lf 209815)))) (node (node (node (lf 10228231) (lf 216393) (lf 10228231) (lf 10228231)) (node (lf 8200149547) (lf 7472850127589392) (lf 8200149547) (lf 8200149547)) (node (lf 20223499) (lf 32257925166) (lf 20223499) (lf 20223499)) (node (lf 61197991) (lf 6697968765270028) (lf 61197991) (lf 61197991))) (node (node (lf 4866635143709728266) (lf 11222518873104) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 14910508559) (lf 66649112) (lf 14910508559) (lf 14910508559)) (node (lf 13040393745) (lf 7895068232945722) (lf 13040393745) (lf 13040393745)) (node (lf 32409245391) (lf 7331288541329428) (lf 32409245391) (lf 32409245391))) (node (node (lf 47001235) (lf 16518892019756) (lf 47001235) (lf 47001235)) (node (lf 16655124874386) (lf 62971932) (lf 16655124874386) (lf 16655124874386)) (node (lf 126681) (lf 11013942417416) (lf 126681) (lf 126681)) (node (lf 126707) (lf 8174478674646052) (lf 126707) (lf 126707))) (node (node (lf 18979) (lf 14038120542224) (lf 18979) (lf 18979)) (node (lf 97953) (lf 23368064040) (lf 97953) (lf 97953)) (node (lf 114383) (lf 8386818101245960) (lf 114383) (lf 114383)) (node (lf 211225) (lf 8316454725253168) (lf 211225) (lf 211225)))) (node (node (node (lf 9808654857) (lf 210263) (lf 9808654857) (lf 9808654857)) (node (lf 14645746213) (lf 27400353816) (lf 14645746213) (lf 14645746213)) (node (lf 5984586550283113484) (lf 8458428896812078) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 63296201) (lf 11428945218574) (lf 63296201) (lf 63296201))) (node (node (lf 7259957204161670) (lf 83480) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 25681548943) (lf 16520084232216) (lf 25681548943) (lf 25681548943)) (node (lf 30253883081) (lf 8951425916250184) (lf 30253883081) (lf 30253883081)) (node (lf 8953355324464302) (lf 13079022697510) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 14429715) (lf 52512328) (lf 14429715) (lf 14429715)) (node (lf 25416259227) (lf 17482429013020) (lf 25416259227) (lf 25416259227)) (node (lf 23368217) (lf 8172550771186696) (lf 23368217) (lf 23368217)) (node (lf 66975467) (lf 8597928093448228) (lf 66975467) (lf 66975467))) (node (node (lf 30646815394) (lf 15412515321872) (lf 30646815394) (lf 30646815394)) (node (lf 28642218693) (lf 66649128) (lf 28642218693) (lf 28642218693)) (node (lf 51779) (lf 6624438924614668) (lf 51779) (lf 51779)) (node (lf 202021) (lf 8386962519522364) (lf 202021) (lf 202021)))))) (node (node (node (node (node (lf 9735) (lf 200999) (lf 8387374836385852) (lf 9735)) (node (lf 7394316839) (lf 21244165136) (lf 7394316839) (lf 7394316839)) (node (lf 8036632798268098) (lf 16517668303912) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 118501) (lf 6202638773266444) (lf 118501) (lf 118501))) (node (node (lf 13763258682500) (lf 212315) (lf 13763258682500) (lf 13763258682500)) (node (lf 25413638827) (lf 34124347416) (lf 25413638827) (lf 25413638827)) (node (lf 27567950477) (lf 8952247060316206) (lf 27567950477) (lf 27567950477)) (node (lf 29152811) (lf 5851894829828110) (lf 29152811) (lf 29152811))) (node (node (lf 2285640201) (lf 27431573528) (lf 2285640201) (lf 2285640201)) (node (lf 32123997839) (lf 17483234322456) (lf 32123997839) (lf 32123997839)) (node (lf 32401366673) (lf 8458845508642894) (lf 32401366673) (lf 32401366673)) (node (lf 29679213) (lf 16789874468902) (lf 29679213) (lf 29679213))) (node (node (lf 19244814706696) (lf 55674452) (lf 19244814706696) (lf 19244814706696)) (node (lf 25145726619) (lf 17486992433180) (lf 25145726619) (lf 25145726619)) (node (lf 115417) (lf 6624850704607240) (lf 115417) (lf 115417)) (node (lf 63085) (lf 8390120394250276) (lf 63085) (lf 63085)))) (node (node (node (lf 83603) (lf 197939) (lf 83603) (lf 83603)) (node (lf 14105727527) (lf 6556132301101072) (lf 14105727527) (lf 14105727527)) (node (lf 11964549641) (lf 17486992433192) (lf 11964549641) (lf 11964549641)) (node (lf 30724709) (lf 5992632050796556) (lf 30724709) (lf 30724709))) (node (node (lf 6047408653) (lf 209257) (lf 6047408653) (lf 6047408653)) (node (lf 31855037069) (lf 30089957400) (lf 31855037069) (lf 31855037069)) (node (lf 8318658068973708) (lf 28506630216) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 28625485) (lf 8175712672446478) (lf 28625485) (lf 28625485))) (node (node (lf 21647138445) (lf 30107549724) (lf 21647138445) (lf 21647138445)) (node (lf 15179471377) (lf 27669319708) (lf 15179471377) (lf 15179471377)) (node (lf 43603) (lf 25543353918) (lf 43603) (lf 43603)) (node (lf 32409246441) (lf 16791216646192) (lf 32409246441) (lf 32409246441))) (node (node (lf 8194894349) (lf 15418170064954) (lf 8194894349) (lf 8194894349)) (node (lf 8471211567) (lf 41446430) (lf 8471211567) (lf 8471211567)) (node (lf 108235) (lf 7329637663262728) (lf 108235) (lf 108235)) (node (lf 17557083503806) (lf 8597928361883686) (lf 17557083503806) (lf 17557083503806)))) (node (node (node (lf 43324037) (lf 208191) (lf 43324037) (lf 43324037)) (node (lf 25144153739) (lf 27686640656) (lf 25144153739) (lf 25144153739)) (node (lf 29180138121) (lf 8950872402335788) (lf 29180138121) (lf 29180138121)) (node (lf 64342693) (lf 8315212942824460) (lf 64342693) (lf 64342693))) (node (node (lf 14041895736452) (lf 211325) (lf 14041895736452) (lf 14041895736452)) (node (lf 8468585999) (lf 15416541862936) (lf 8468585999) (lf 8468585999)) (node (lf 8389164252630158) (lf 34150087776) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17075330639) (lf 15964432289812) (lf 17075330639) (lf 17075330639))) (node (node (lf 28097987217) (lf 26886311976) (lf 28097987217) (lf 28097987217)) (node (lf 16516476655760) (lf 14591904996380) (lf 16516476655760) (lf 16516476655760)) (node (lf 8600133718083732) (lf 15971287879740) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 30729779) (lf 16386415975528) (lf 30729779) (lf 30729779))) (node (node (lf 25677344399) (lf 17483252431956) (lf 25677344399) (lf 25677344399)) (node (lf 50159263) (lf 8458014432464926) (lf 50159263) (lf 50159263)) (node (lf 24418845) (lf 6908249828777992) (lf 24418845) (lf 24418845)) (node (lf 203021) (lf 8386822664648746) (lf 203021) (lf 203021)))) (node (node (node (lf 52236935) (lf 210255) (lf 52236935) (lf 52236935)) (node (lf 14641550885) (lf 8459661820870672) (lf 14641550885) (lf 14641550885)) (node (lf 61710027) (lf 7471892081439790) (lf 61710027) (lf 61710027)) (node (lf 119401) (lf 8386818638116876) (lf 119401) (lf 119401))) (node (node (lf 23526186631) (lf 42803216) (lf 23526186631) (lf 23526186631)) (node (lf 23802500751) (lf 14043757704216) (lf 23802500751) (lf 23802500751)) (node (lf 15192072781) (lf 7895480549809210) (lf 15192072781) (lf 15192072781)) (node (lf 34288819919) (lf 11429486808100) (lf 34288819919) (lf 34288819919))) (node (node (lf 11416121877) (lf 13770113454126) (lf 11416121877) (lf 11416121877)) (node (lf 10915272581735446) (lf 15418152481820) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 126687) (lf 7327988395808776) (lf 126687) (lf 126687)) (node (lf 126709) (lf 7330466055086116) (lf 126709) (lf 126709))) (node (node (lf 85667) (lf 17474107486224) (lf 85667) (lf 85667)) (node (lf 90785) (lf 15416541862952) (lf 90785) (lf 90785)) (node (lf 30257033937) (lf 8177086256685064) (lf 30257033937) (lf 30257033937)) (node (lf 215325) (lf 8317004481071152) (lf 215325) (lf 215325))))) (node (node (node (node (lf 69253) (lf 197931) (lf 8388199470112828) (lf 69253)) (node (lf 5299825683971458054) (lf 8947707548285968) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8036632797480068) (lf 15420031537192) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 117411) (lf 8313701114325004) (lf 117411) (lf 117411))) (node (node (lf 3938827) (lf 211297) (lf 3938827) (lf 3938827)) (node (lf 23264578189) (lf 41434136) (lf 23264578189) (lf 23264578189)) (node (lf 31867642573) (lf 55617590) (lf 31867642573) (lf 31867642573)) (node (lf 62248619) (lf 5992769758186510) (lf 62248619) (lf 62248619))) (node (node (lf 10876100105) (lf 34142485528) (lf 10876100105) (lf 10876100105)) (node (lf 8385998717799566) (lf 11978407427100) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 32405562061) (lf 9639002118152) (lf 32405562061) (lf 32405562061)) (node (lf 15195755089) (lf 13491876431914) (lf 15195755089) (lf 15195755089))) (node (node (lf 19253271211016) (lf 63014512) (lf 19253271211016) (lf 19253271211016)) (node (lf 8809175004832922) (lf 13765120643102) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 42571) (lf 11428943645704) (lf 42571) (lf 42571)) (node (lf 59965) (lf 8596691411293222) (lf 59965) (lf 59965)))) (node (node (node (lf 3412485) (lf 207155) (lf 3412485) (lf 3412485)) (node (lf 14103628297) (lf 11976530484240) (lf 14103628297) (lf 14103628297)) (node (lf 5911824443228325896) (lf 26888671276) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 28625445) (lf 6696319497816076) (lf 28625445) (lf 28625445))) (node (node (lf 4830535838627795972) (lf 207213) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 8315629705185420) (lf 23099627544) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 14918915655) (lf 28507678796) (lf 14918915655) (lf 14918915655)) (node (lf 32408721069) (lf 8175850111400974) (lf 32408721069) (lf 32408721069))) (node (node (lf 23794622089) (lf 42810398) (lf 23794622089) (lf 23794622089)) (node (lf 5480321169996402704) (lf 45111324) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 124627) (lf 15349719267364) (lf 124627) (lf 124627)) (node (lf 32409244337) (lf 13494292351036) (lf 32409244337) (lf 32409244337))) (node (node (lf 9998691925767180) (lf 14045667956808) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 17062196783) (lf 27690310686) (lf 17062196783) (lf 17062196783)) (node (lf 104091) (lf 6626087655197704) (lf 104091) (lf 104091)) (node (lf 33350241) (lf 8319477040074790) (lf 33350241) (lf 33350241)))) (node (node (node (lf 51714693) (lf 200005) (lf 51714693) (lf 51714693)) (node (lf 6556273527833738) (lf 34129116176) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 7614145052117128) (lf 45640750) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29151847) (lf 6908250365648908) (lf 29151847) (lf 29151847))) (node (node (lf 10607664647) (lf 210303) (lf 10607664647) (lf 10607664647)) (node (lf 6319525391) (lf 48788504) (lf 6319525391) (lf 6319525391)) (node (lf 13040393805) (lf 14595394670646) (lf 13040393805) (lf 13040393805)) (node (lf 17074802255) (lf 6625951826855956) (lf 17074802255) (lf 17074802255))) (node (node (lf 7330465535302792) (lf 32263430184) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 10774259140674578) (lf 27676) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 61011) (lf 16243057802812) (lf 61011) (lf 61011)) (node (lf 8813030826419378) (lf 6696460157996068) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 7824008820894862) (lf 19337850896) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 34275686063) (lf 7473264323501086) (lf 34275686063) (lf 34275686063)) (node (lf 58043085) (lf 6626912288924680) (lf 58043085) (lf 58043085)) (node (lf 206095) (lf 8319477576945706) (lf 206095) (lf 206095)))) (node (node (node (lf 43855495) (lf 221519) (lf 43855495) (lf 43855495)) (node (lf 8200149541) (lf 10500120) (lf 8200149541) (lf 8200149541)) (node (lf 14651005509) (lf 7472854154121262) (lf 14651005509) (lf 14651005509)) (node (lf 12674084653010984) (lf 8317824282959884) (lf 12674084653010984) (lf 12674084653010984))) (node (node (lf 27829019279) (lf 13770105589776) (lf 27829019279) (lf 27829019279)) (node (lf 32124526247) (lf 16517668303896) (lf 32124526247) (lf 32124526247)) (node (lf 15187874321) (lf 8952248670928954) (lf 15187874321) (lf 15187874321)) (node (lf 34288293551) (lf 12941315307556) (lf 34288293551) (lf 34288293551))) (node (node (lf 55650962) (lf 16518892544046) (lf 55650962) (lf 55650962)) (node (lf 8471737899) (lf 17481623703580) (lf 8471737899) (lf 8471737899)) (node (lf 8670640303869078) (lf 11014210853896) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 119513) (lf 6626916047021092) (lf 119513) (lf 119513))) (node (node (lf 13566757381) (lf 11976528377872) (lf 13566757381) (lf 13566757381)) (node (lf 102083) (lf 48788520) (lf 102083) (lf 102083)) (node (lf 7931769028452512) (lf 8319473013542920) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 213279) (lf 8601228238968880) (lf 213279) (lf 213279))))) (node (node (node (node (lf 99973) (lf 207147) (lf 8390123615475772) (lf 99973)) (node (lf 30915776162) (lf 13763241594896) (lf 30915776162) (lf 30915776162)) (node (lf 60658375) (lf 16520084232232) (lf 60658375) (lf 60658375)) (node (lf 124651) (lf 11703822603276) (lf 124651) (lf 124651))) (node (node (lf 40704651) (lf 220075) (lf 40704651) (lf 40704651)) (node (lf 31855040141) (lf 16513910193176) (lf 31855040141) (lf 31855040141)) (node (lf 29715958413) (lf 26892341306) (lf 29715958413) (lf 29715958413)) (node (lf 65918635) (lf 8315213211259918) (lf 65918635) (lf 65918635))) (node (node (lf 10884489741) (lf 99868) (lf 10884489741) (lf 10884489741)) (node (lf 90673) (lf 14589757504540) (lf 90673) (lf 90673)) (node (lf 30253879953) (lf 15352396292104) (lf 30253879953) (lf 30253879953)) (node (lf 29678185) (lf 16790411339818) (lf 29678185) (lf 29678185))) (node (node (lf 15481371) (lf 66684542) (lf 15481371) (lf 15481371)) (node (lf 8202770973) (lf 23126890526) (lf 8202770973) (lf 8202770973)) (node (lf 6237280849675981850) (lf 13078211099656) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 130687) (lf 8597103728156710) (lf 130687) (lf 130687)))) (node (node (node (lf 5511685) (lf 219447) (lf 5511685) (lf 5511685)) (node (lf 5370334616419582986) (lf 7259957187075088) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 31325523653) (lf 32257400876) (lf 31325523653) (lf 31325523653)) (node (lf 62247653) (lf 8596275604768780) (lf 62247653) (lf 62247653))) (node (node (lf 23257750149) (lf 203119) (lf 23257750149) (lf 23257750149)) (node (lf 89647) (lf 14179318126616) (lf 89647) (lf 89647)) (node (lf 6020685853485732878) (lf 28508203086) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 31869737645) (lf 8389842563551246) (lf 31869737645) (lf 31869737645))) (node (node (lf 21647137417) (lf 14590448019486) (lf 21647137417) (lf 21647137417)) (node (lf 46489261) (lf 14179318126620) (lf 46489261) (lf 46489261)) (node (lf 6128983214411523140) (lf 15349719791654) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32408707761) (lf 16380510395452) (lf 32408707761) (lf 32408707761))) (node (node (lf 10069198377858070) (lf 17481641819208) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17062194719) (lf 34132786206) (lf 17062194719) (lf 17062194719)) (node (lf 25475669) (lf 8314937528044552) (lf 25475669) (lf 25475669)) (node (lf 201987) (lf 8315629286219818) (lf 201987) (lf 201987)))) (node (node (node (lf 6907426824589445) (lf 211273) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 8245948290253962) (lf 17474107501584) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 8177645701662856) (lf 27694505006) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62771943) (lf 8385994004389900) (lf 62771943) (lf 62771943))) (node (node (lf 10615537167) (lf 219519) (lf 10615537167) (lf 10615537167)) (node (lf 14910510607) (lf 55617560) (lf 14910510607) (lf 14910510607)) (node (lf 15187877449) (lf 17483234322486) (lf 15187877449) (lf 15187877449)) (node (lf 6597710796860988462) (lf 8315626333429780) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 39660179) (lf 26217573420) (lf 39660179) (lf 39660179)) (node (lf 32529540770) (lf 54041628) (lf 32529540770) (lf 32529540770)) (node (lf 6165082517612825622) (lf 16795921606716) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32946899156) (lf 6626366291203108) (lf 32946899156) (lf 32946899156))) (node (node (lf 59064991) (lf 19341520912) (lf 59064991) (lf 59064991)) (node (lf 50166449) (lf 8953344424468510) (lf 50166449) (lf 50166449)) (node (lf 65119) (lf 7331286930716680) (lf 65119) (lf 65119)) (node (lf 218385) (lf 6909079831214128) (lf 218385) (lf 218385)))) (node (node (node (lf 5509489161) (lf 214357) (lf 5509489161) (lf 5509489161)) (node (lf 14645748269) (lf 14170136) (lf 14645748269) (lf 14645748269)) (node (lf 5984586550283113540) (lf 8458291457857582) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 63296229) (lf 11015017736206) (lf 63296229) (lf 63296229))) (node (node (lf 27829026447) (lf 51132440) (lf 27829026447) (lf 27829026447)) (node (lf 25681548967) (lf 14595394670616) (lf 25681548967) (lf 25681548967)) (node (lf 30253883085) (lf 7473269960645704) (lf 30253883085) (lf 30253883085)) (node (lf 8953355324476622) (lf 11704633152550) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 77335) (lf 99894) (lf 77335) (lf 77335)) (node (lf 5660817894048289818) (lf 17482160576540) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 23374361) (lf 6624438387743752) (lf 23374361) (lf 23374361)) (node (lf 63035) (lf 8175715625236516) (lf 63035) (lf 63035))) (node (node (lf 10280713976038404) (lf 13763241588752) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 5840188786643076100) (lf 55617576) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 52837) (lf 5780013988191244) (lf 52837) (lf 52837)) (node (lf 220447) (lf 7331431348993084) (lf 220447) (lf 220447))))) (node (node (node (node (lf 99975) (lf 198961) (lf 8390124689217604) (lf 99975)) (node (lf 6587436581) (lf 15412515328016) (lf 6587436581) (lf 6587436581)) (node (lf 102985) (lf 16520352668712) (lf 102985) (lf 102985)) (node (lf 100003) (lf 13078212148236) (lf 100003) (lf 100003))) (node (node (lf 44899979) (lf 199017) (lf 44899979) (lf 44899979)) (node (lf 31859237549) (lf 14176280) (lf 31859237549) (lf 31859237549)) (node (lf 7754883078391948) (lf 30113579066) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 28628525) (lf 8315625528123406) (lf 28628525) (lf 28628525))) (node (node (lf 9575653213215756) (lf 26894700572) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 15179472425) (lf 20508) (lf 15179472425) (lf 15179472425)) (node (lf 8458639374389392) (lf 14525079255052) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 29678129) (lf 14317315465264) (lf 29678129) (lf 29678129))) (node (node (lf 49102491) (lf 34142485558) (lf 49102491) (lf 49102491)) (node (lf 21723557156892) (lf 7259821627168798) (lf 21723557156892) (lf 21723557156892)) (node (lf 128733) (lf 5851894024521736) (lf 128733) (lf 128733)) (node (lf 6885977045520137278) (lf 7331290957248550) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 18098693) (lf 203069) (lf 18098693) (lf 18098693)) (node (lf 5372024291182003210) (lf 37776400) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 28104297097) (lf 16515789253676) (lf 28104297097) (lf 28104297097)) (node (lf 64346853) (lf 6274519346467852) (lf 64346853) (lf 64346853))) (node (node (lf 11839114384516) (lf 203659) (lf 11839114384516) (lf 11839114384516)) (node (lf 14911036971) (lf 45636632) (lf 14911036971) (lf 14911036971)) (node (lf 32132402831) (lf 30120394836) (lf 32132402831) (lf 32132402831)) (node (lf 16524545464492) (lf 12116141563924) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 28093784717) (lf 17480961031198) (lf 28093784717) (lf 28093784717)) (node (lf 46488209) (lf 12805191785500) (lf 46488209) (lf 46488209)) (node (lf 8600134121530564) (lf 16247773255728) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 8495820645179568) (lf 16243339876414) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 21650814607) (lf 16520106008652) (lf 21650814607) (lf 21650814607)) (node (lf 11197297448213534) (lf 7471889933956126) (lf 11197297448213534) (lf 11197297448213534)) (node (lf 24422989) (lf 7330049980126216) (lf 24422989) (lf 24422989)) (node (lf 201993) (lf 6909079025907754) (lf 201993) (lf 201993)))) (node (node (node (lf 10231303) (lf 211277) (lf 10231303) (lf 10231303)) (node (lf 6588487181) (lf 8458287431325712) (lf 6588487181) (lf 6588487181)) (node (lf 28089931) (lf 34136980526) (lf 28089931) (lf 28089931)) (node (lf 62770855) (lf 6909074999375884) (lf 62770855) (lf 62770855))) (node (node (lf 21378702987) (lf 13421542128656) (lf 21378702987) (lf 21378702987)) (node (lf 14914706959) (lf 26862447640) (lf 14914706959) (lf 14914706959)) (node (lf 15187877393) (lf 8458018190561338) (lf 15187877393) (lf 15187877393)) (node (lf 32409245359) (lf 8175713477752852) (lf 32409245359) (lf 32409245359))) (node (node (lf 47003283) (lf 45696558) (lf 47003283) (lf 47003283)) (node (lf 8470160935) (lf 66649116) (lf 8470160935) (lf 8470160935)) (node (lf 111255) (lf 5779876012365832) (lf 111255) (lf 111255)) (node (lf 130807) (lf 8315216164049956) (lf 130807) (lf 130807))) (node (node (lf 20003) (lf 14175560019984) (lf 20003) (lf 20003)) (node (lf 50160289) (lf 12805191785512) (lf 50160289) (lf 50160289)) (node (lf 130783) (lf 8597924335351816) (lf 130783) (lf 130783)) (node (lf 213273) (lf 8386823469955120) (lf 213273) (lf 213273)))) (node (node (node (lf 4758337232222555140) (lf 213335) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14641547789) (lf 27669313560) (lf 14641547789) (lf 14641547789)) (node (lf 5984586550283110412) (lf 8951010109725742) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 16524007557320) (lf 12116139991054) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 7259959083474570) (lf 99864) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32128196267) (lf 17482160576536) (lf 32128196267) (lf 32128196267)) (node (lf 32401366729) (lf 8459669337063496) (lf 32401366729) (lf 32401366729)) (node (lf 8953355323415726) (lf 13491339560998) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 14433815) (lf 52528712) (lf 14433815) (lf 14433815)) (node (lf 33738290859) (lf 15421642156060) (lf 33738290859) (lf 33738290859)) (node (lf 59093717) (lf 8383657005292552) (lf 59093717) (lf 59093717)) (node (lf 66975419) (lf 8316590553594916) (lf 66975419) (lf 66975419))) (node (node (lf 15691169481860) (lf 16512031143952) (lf 15691169481860) (lf 15691169481860)) (node (lf 30789702341) (lf 34124360744) (lf 30789702341) (lf 30789702341)) (node (lf 54887) (lf 7328126371634188) (lf 54887) (lf 54887)) (node (lf 204069) (lf 8598068753628220) (lf 204069) (lf 204069)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x499bd61049ace6bda0be8619bae156a1321cd82d1861c552859cf1a6f460bf68b98521849bc61b787526eba18e5cb507f11e9b4e12c84b612a9b7d1cfc47a6d3873e3e3c4de12da0bd1cfc6d611e9b4e6c4807a0ee84726df86f66eb83e23fd8ffa462917e410907e19686561cf820a0d39ace05f852e8594d3b11e9b4e0ad9b1201e8026010901e4029b666e483ba2fc8bfe105841a00280be6bd8f8e1b5a1826df86f66eb84de0fb8ff63fe918a45f904241f865a195873e082834e6b38d3a05f852e6f461830ee84b611b4f8f2fc8d0211e9b4e0ad9b1201e82ba0af80426e483d60ee9a2e1ab8c160fb8ff63fe918a45f90423e3a1826f497b65f7a1866df8d0e6f586126f186de1d49bae5c5a18f1f18395860cd02342a18212b9b7d862cede2b7618711e9b4e01e84aa14b84b214a9ace6eb834e058865a2368e0635c61833428d066df86026f5617f3938cfd85ec0e210d6177029a091451d17e45161733448d7585bc3460d0805585ac3c2402901e106800a11d616738f9bd1858dbd63888659857d0263dc9b71856cd0e6f5615730b8df13d9cf6600660ff17c80d683f61530848655853c592196614b3218d750e3c38e07c61470ef856e105841a1af80be6f185fa6bd614334b8b6584fd17e456613b02684070f2840584de0ee19961332998a6a6f28c631f6892b24c881d242c7d63188a6a1fd46b71f19b35151c92a2428b6511ec3ca15184b20fe854611e9b923219bd213c84ee6b383f66eb45471519bae1ad8f1e6f661232d68945847c6066bd58630368add38dc7da2074d870388add152ccae33f45471ad9bda11e9b928379bca318854a31e8c866f39bd238d83f66b3894223a98621469b7e8478d850fdc3ca02685460fd4d8734283c204888ea361454b1ad9bda8379bca31887d60f283fa100851a151854a01680a26dfa11e6b39bd26c483c20488d0a23a8a6a11d87f6407918642646b70f28c8e1ada1226eb851a0fe612f03584313e2cf8a84ad18a410612710a842e00c8c2212b61231ada1121478c8e14883ca1009ace6f480aa0289bca2509b1223a834e5aa6113323907b0f283f91adcc8e0f283fa323847a0f286b641e8562026840141edb7e1ad9bd2342847a844a11e0f085468379ace6f2812223a8c5a361cd8611d46b76df8c8e0f2854a6eb907a1b586e26e886b60098401847db7e11e9b9282b857a84780d66bd507b1539ace1529bae6df83c232383ca100801e0289b1241ea11f6df847a6e483ca15ba0ae15f843232f9bd56dec0360b951630f29b793decf7a458611b4619009837c3ca02aa0dd844e1126f461173a486b1844ce3e6e44f733dc901144ed0323028f7a44e60bf82f9b7d843cd0a11c610b38f8659841c65a83bd00a461903d44cc6f683b447b11e9131840d00e253d18a40843ff0f285c684083fe3038c122536103007802283fc43230884a583ecf3a1dd507b0d38122134873e11ba0ea41e60f71f680aa324881583cc7da02a8c9220660ef34784a983ad18640760e73478d79838d00e4629051253c43200c84a5250c94e2ce8941837cc9210048cb23289453e1d11a3e44f6b3e3853345f90a111ec5366b3853a6f485326eb850a6df847a0f284023238f266f6447b0488d0a0f084b20f2802601680aa0289bca6c487d631688ea0d381623e18f8e3da8f7240790a211e87f61b586e229a9ba26f686b73a486b544cc3ca8339bca83591320fe60db172849d44cc0a26c4809a6b3805a00980221f583ca3048c163118c7a3218c8e6f39bd26f688ea29a87f642690a23da8f7240791323e3a0da6df83c23428122136847a05886d60d387466eb60db12985d21719bd66d98d0632783be3028e8e1ac9ba1835c3ca0fd60d33c99bd1833c3ca02a8c920ff60cb456a0c745f8ff9830cc5e01e83f182fc6f66eb5b7b3238e921ad80261014d87355901e461915135fcd7e3048d856dcc3c202f859e1065b633e882034688fd907fc1fe00c82016d5c0ba328841915dc5766d59b721609b7915de0be6d885766d660bf16685726e260bb04f8d1e12b60b73448e0182ccbb62f58f462d6898142ed17a42e60af6d99b9215c9b7d6d4c44e10f9b5182acbb62c38be1829cbb627b88c2261607b2eea079828c132144817d220c5f6827486f220886e2b7609f34a8df5826cd2e1294f073c18f0231060970ce805522bcca210748a322b8ab622860931f68a7a322881d348cd263488b65338d19643a4cdf3388bee337608f2e18a720d5a08b43b91823f360873f2919644848f322d88f1820cb0a2ed89fa81d8b3a2f6607f2ee882a23089ea261607b20a898d81dc82a2ed89fa26160733bf8f4d81bcbb62848b9a2f6606b2308939819db866d785826e94dff34a84ad37ecdfe3088df9818c31e817cfda4688fb91c6cfea44b91ad1bec6fa05084a91c5c71a2d88715816c60e10e60570cf8395387ce1e384a021814c2fe0db413704b81362d9604f0f085aa1b78471812c2b61ac60470ee83e9) (ReplayFast.packedGroup 6 0x35d42e711e9b4e11b8d3a0b9446f0649bc615b85466e8847a6d383ba3408bfe14f9b661af881e6f585d217a85e26df9af66f486e602f812631f8e56108900e462902211b88af12c8d75207cd023438d066df9bd21458c7e19e8d7514fc5c6177a15a6df42e70649bc61519ba20b9853e1af9b661779bd63278a6514fc53e6f585de6d98ca2299453f0649bc615b85466e8847a6d383ba32a9b6617185da6df9af61b9812611f9022462908683e42e70b99bd2178853e6f545e30649bc615b85466e8847a6d383ba17485de17a9b7e6d99af617886be02f90263dc842114fc2e66f481926f1856e1519ba211e9b4e0ee853e46290221789b7e17385c66bd9b6602f86be108901245f916e0f945e30ee86e6133a10d14fc2e66f481926f1856e45a83e73ce8e0e36942e70649bc615b85466e8847a6d383ba2078c7e3b59bce0b99bae14f85e26df86e60f99b6617785da6f59af6049847e408918a45a86f33ce8e1a36943e70649bc61519ba23b59bce207856e11e9b4e0ee86be11183e610545e30649bc615b85466e8847a6d383ba17385c61748d1e6bd9b666f58d7602f86be1118e0622b85cb4048f3a45f916e36942e70649bc61519ba211e9b4e0ee82e61319b7e17385c66bd9b6602f86be11188ae0f9e1320fb42e71519ba211e9b4e0649bc61b6856e0ee83f23fc9186402901e11c91326df9b6617386be24a9af50a9c422002847d064c47a6d382a66df819212d84c66e487ae6eb42a70f9847a6d385ca17b9b9210f9b65064c3e611e9b4e0ee82a645f90260649b9210f9b66182860686942a71ed82a64158ffa0f9847a6d39b921169bce0b99bd23c683df3b59bd90b9c5466e8847a6d383ba0f79bda3a383f200182e50f7c47a6d383ba20783f10a9d0563db85466e8847a6d383ba2fd82a66c482aa0b9c6a21b8a1b10a9c47a6d38c666f68c5e6f48c6a6f283e60f78bfa2fc856e0ee80a629ea09223689326b3812211d902e4468f9205786f26e485d61789b666bd80be00682a60b946f30f9847a6d3843e084a11e6d943e711e9b4e0ee83e66d985d617b860a1819b926df9bd66bd84b6864902645f8ffa1cf43e786c86f26df847a6d384c61bc9b7e11e9b4e1cf83e63fc9af6461861285a9bd51bcc5466e8847a6d383d217285fe6e49bd632aa14640291863fc873e13884de1399ace6eb9bd21bca1ad86cc7aa6eb473f11e9b4e0ee873d86bcd1e04c852e12a612b84a8ff5836cc7e36041430508b65179c1328364193179a15a0644f8f0f58f8d064c47a6d383ba15b85e211d81266bd418b0628022064513315b85c644c9b7d82bc3d63a5a0ae10d616b343a16986acd1215961a76f59af6864cd0e16b812611d612f32ea12d0f9c0be16783ba869841a2fb8bfe0f9a19286661a70ee900a40391864628ff240883e62fca19982ccab62aea0b1868d4423d8943d867ccae37c619b049859e11d616b1688caa85a61872e58a856cdc13e86145476cd854544cc47a6d384c60ee913211b9bd604985ea6bd61972ff8421864e0ea3fc618f00781f1845c3d684550a744690a5861c5ce129616731b8d7184ce11a3fc60d324489362d95b371f39b3582fc0960b5604f3ce8da51bdc6f61f09bad1bdc47a6d384f613e9ace6f4813234786f524ac0be10846f714484a9151db9211e9b4e151843e6d983d61169bce32e843603780e200d9a2a68b86b23a5a189151db920f5854681386d61bd9b7e24a843611e9b4e3098cbe32e9bd66f38c56859492b1b580d684c9af63a4a0d26f646f76e48546813a0be15b847a6d385f61bd9bd66eb84de38a892982fc3d682fa13210a61670f5847a6d383ba12d857e3438472409917e3fe83ea01ea04a6c461330f580361ac60bf0f5a0bd834c47a6d38c660ee857a12d812611b902645f8ffa0f960bf309842d1abc3d61ab443b0f58c2230b843a82bc0361ae604f0f5a0ae81380361aa60af0f58c261ab604f15183d610d5133343a04d24ac92a41fcff684a86593e3c032010843a30986b9151db920f59b66151856e161a0ae16285826bd9bd66f1813e34a870212b45476e4847a6d383ba15191863fc892a6eb907e3e383ea016807a6c482b60b54f8f11e9b4e3198f8e6f6507f0f5847a6d384b213884b61399ace6df9bd204c91313e3c47a6d38d3b3158a673b59bcd24ac47a6d383ba137873f1cf9bda24a9bd231783e524ac47a6d383ba0f8881f31f847a6d3805a020807a01c9bca6c49ace1f68a7a24a473f0ee8c660f945476d99b920f5847a6d385461aa86b23a49bda3e3847a6d386d60ee873e6df86f63c79bad1cfd01e402847211b8bfe0028419151d01e6d99b920f5847a6d383ba010802601482a60af82ba0ad9b1201e8d3a1cf86ae3058c2e3a68e926f68c660fb8ffe45c8fb641fa0be12a85466eb852a8594547834847a6d3807a68a9a2e14b9ace0d382d22998a6a6f2854620760bf11e9b4e01e83ba31983ee3ff91723ed901e4029b7e85a847211d8caa0028122)) (q (ReplayFast.packedGroup 6 0x2ed8be12f7cbb62f74bdb2ed8bd910cc3ce10c442f0f3842d10ac3ce10a4a8f2958a8d2a0ca562a04a8b2958a89235c7e223548131f68811205c7da20549872ee89852facbb62fa483b1f7883912bc3d212b44a30f484a112ac3d212a44a70f484a5262cbba26249832ee8981263cbba26349932ee89913d1cbbe3d14f4f2ef8f4d1aec3d61ae46b30f586b11aac3d61aa604b0f5a0490e7cbc20e743932f083910e5cbc20e5439b2f083993d2cbbe3d24f532ef8f51415cec6415450b0f4a1ad0ffc50a0ff606f2c2a06d0e8cbc20e861ff0da8b2625a50eb0bd83f32bd8ba60c790ea0fc61fb2308945421c2f242161f733e8ee187cc08604161ef0a181150c6c0e60c646f73b286f587ad0763f761e71039df53e4cbc23e4487721d8add84fcbb62c48a2a2fa50a3355a13e42861e32e4832e1cd83596b3cbb66b34bf320988f22178bf2430485b2fd8859877c1be0728055876d0260c361d72308b9a27b8939874cbb20bc836d0fec3ca0fe61cf1039f2142dd18242d50972be831d3f5d0963f561cb03e9451871c63a1039df1870d0ce42b61bf05c805529cca4e29c61bb054835d299c2ce29961b74338fa1817cb8e81761b33f8906a1b4505f4178f77006911a3dd61a731b8c41865c2f20c5618b03b831d861d456054988d814cbb21dba051860cbb21d9a0513ecd0963ec50cf46890cd3a3c0ee03d95650c8c3d23a3430f0c88a960c360e31daa0e185fc0fa15d617b3b890561ad4a7f2958a7d85ac152269823d0f7ca560f761633b08ce63b8615b2b78ee233e8839851cbbe3af8f49847db8a7c984427b2610f1039f256e4caee6e460fb18e9f25838c40e1b460db27fa07940ed17a40e60930b38359817c1520d560572308b656f6cb860b382f22995bd72cf8b421c75bd325e81fd6dfcbb66df507746590756f3ca4e1fa8a6d418d1a24184ddf3779bc943ed1a243e8aad6f2cec63b28c416f1cbb628a8b0a2f651ab46a90db45e90d96e8c0f20c75b930b383156dfca362f95b672978b656d3ccba33f5b13283898d6b3cb9a2878bd968bc0f20c443fb31e83f9467cbc24675a2b2bc89da2f24acf2b38ada467c7868155193362862144dca568614fef4258fed44ccb9a2888bdd43bcfe21b3906b460906943ad1263f0d1823f050b33b08eba3104feb2ef87960e58b623d24fcb2e983322f2911e46882f21d68fc93f6cfea3f650872bd8ba60cc811a0db505b3be8ef631050572978ef63a7505316b9fbd2a1ca562e78a85413ca562a14a7f1fe8a7d40aca5629f50270d690231788fbd407c32a0bc853e0db411b8178315045c11600781191adccee1ad501332b8c6e85f500b3778de631046ff0b38a4e1bf4ffb36d8dc23104feb468911d3f2cfda0db4c4f2ed8c4d3e4c33a06f8391299caee2938a653a3cd1e1294d3b468919d348ccfa3a24cc70838355313cb062e58be1302c82a22a4c0746591912fec1523509c45219c8662fdd0ea2fcd19642c4a7b46090ed299ca760c5892b43a91963ef481f3bf8ebe1cfcbbe1e28f491bfca761bed0ee4608fce0d646f732b8f451adcebe2ef8ce63108efa36d8f451a7c1a6090469b2958eaa3488c411a5d12e3fa45e34658fc914fc35a11ccfda4688fc50fccaf62f243eb02083e90f7cb9e1fe8a810b9c8d281d42a73318cc22b7419334a8df1005cc4e33540138458e920148c41003c3ce331a179001c5466e8847a6d383ba68a9a2e0019b92005800e12c84b613984e21379b7e6f49ace6eb83d2347a1ae04c86fa1bfa0d20049b1201e82aa06482a60fb8ff2461904e1a88e8e8369bd90a9da2e68a80066e4847a6d3800e1399bd212d9b7e1379bae12c83d234786fa1389ace86b86fe8348c4636041930019b9211e9b4e00384e66f4845a6f384b268b9a2a12d9b7e1379bae0f48d1e1be84e26b3a1ae1bfa0d231b8d81004c096063400f00580066e4856e1519ba211e9b4e0ee800e6d981926f3845a1cf8ff23fd9186462901e41390420b986a2004a1820a942e70019b9211e9b4e0649bce116873e3fd918a4108ff2461901e0039b66005856e0ee8c0611c82a76df85f685841931ad9bae3c783dd038c13205f400f0019b9211e9b4e10f85466e881926f186be005856e0ee873e3fc9186402904e104800e1a540170649bc61519ba21b686b66eb40070649bc615b85466e8847a6d383ba0b99bda3198e8e00586d61b99b7e0f485ce17185d26bd9b666f580be1af8caa108900a40391864628ff2414869e00186f60fc40171519ba20b99bda3a3847a6d38c6615b83ba68a9a2e1789b7e0a99b660f385de176853e6f59af6049847e409917e41591361a880163028c9a32784366f380e20378ed286242a71789b7e1519ba20b99bda3a3847a6d381926f1856e0ee86be1a6905a45c901640a881e6bd85ea6f58d0e32a82a5207c12602fa19611f45e31519ba20b99bda3a3847a6d381926f1856e0ee85ce17185d26bd9b666f586be02f8caa1a6a0e2108446f1458d1e) (ReplayFast.packedGroup 6 0xba986522ce35e22648233748f510bad0f65979b920ec83ae0ba957654593a255782fe0ca8bb22e18a4e2c39ace55a8152513957a3ba876e8c28eb63f78fe21a5910246b88b222d8f3e55b8d8a2818982208882a43f8aea559544f0ca881e8ce95623f78736178835d0badb920eb83b259782ea5cb8aee0b38b86615876e899a3090bad72e0b38b865139cde61c42df0ba80260b761cb03ba1c98d1db563f85b938d19b918e5cb1233e88998d1cf5a61a5b936e495598c3cfd6878628b3c783596e4d65e61582f60b39b923ef85e261ca1e22079859899d01e3f78f1e8a250f743d9865515c02204250f759794568e14cc70bc832a2bb82ce2e1a28229d90e643d82023f58cc60da545755683ae0ec8f56515972d861c5e20d654570b38b862c3944e5159cdf2bb881e8d154570bc832a2bb82ce2e18e068e58d7e861818a623a30e2758d42899989273789fa622544f5129456207a38251363972e6a06e2f6988a26589ee03c9892209a28d8e4c09a05f515704f91558e3c1ee264638b19082418e1cf6261a614b347a1498e0c7361d4901d8dfca063758e858dee25225c63772ce8bd98dcc132129636f4188fb98dacdd627c89898d9c0ca87c63633fe8f458d7c09238d635b1f88b658d5c1ae0da63531e28dd281c63371dca3358d3cb6e2f2634b37389818d1d8560bc97b203b831e3ee82028a998598d0c79237a8f518cfccae416633b20795628a9955d8cdc1a20dd63334168f458cbc75a0dc632b31fa3273448c418c8c0ee0fc460f1838df52c9c1a62c9896d8c7c1a608e631b06983698a5c3328a5631703b90e942ad0aa4014de303b8b7643a4ddb3788dda310631332088158c3c9d622d81a60da8fde3f990c243688fa383896d8bdcf463d28d8a1d2a2f625c630b0caa0518c1c32a0db630320e8add8bfc1a688d5c4305487ea71062fb3bb91058bdd0de3fb83718bccfc608090ce8abe2ae0da62ef85a8e1623e62eb322880d8b9c12a05f62e320a89818b7c32a0d662db180a09d8b5cdce3d162d322d91058b3c09e20462cb2d789458b1c09e32288198b0c1a60dc62bf209a125079c81a3208945078c1e2079805511dc0d611d626b209a26981ac9f281a4fdb3f68bc98aecebe3d162b743691298acd1222f262af2a989698aac9962f262a71d483328804b272c983698a8c82a290629f2e6a0a98a6cad226448671fa8b7e2198a718a5c762874629302788158a3c2f2069831288fcfc288f628b3388a758a1cada0e5627f20981a689fa23d8a0c92a29d627f42d886189ed0b6217627723e90c63f462730b3830d89bc0c2042626b0699181899cafa1fa82ce43c8b2645f62631e8a259897c0360b5625b3bf8f49895cf4a3d1874a362837625ba2534368fe5893c0920218941892c09605f4dbb2ab90ba21848cf2338dba26062470cf83a1890c0420b5623f3f890d6460623b20a898588dc82625a6233024881188bc8c62d9622b2c38bd946ac09e063496746a896543cc7ea29c88ee43190f1216cb7e1fa885a29c62270c08055888cc8a205621f2308981886cb0e2fa6217811a12a19a62132c989692fdcbf6217620f43e90e5882e0c6811620731d881587fce0a259492b24a8311866cb962bf8bd9324cc92101612722d896583fcb7a86b60e32308985830cb9a2f6608f3638965816c2f66e45b573f09b916d4cc762035b1320a889968ac08a0248a81468c80640a519731f8c823b88ad2226518b2688d4223b8966461d0ce42f469b3a98699460cbaa87f501f2ec901d1bfcb861bf517f293a08d45eceb68384fcb2bd8fc9004c3d600446f332786f145dcbba6c451732e99a290facc6a0fa51670f4a125455c3d283f45e714485e5453c3be866512f1129b51446c4526d546a30eea0c10dccbb20dc44130ef841111dc3ce81643c70f186a1106c3be10644230ef8421105c3be10543c30f0847511fc3c211f47ef1f587ed1fcc7d61fc47f71f587f525acbaa25a4a772938a7529bca4e29b437b2ec83790dacbb20da43772ec83753cfcbae3cf49732ea8971259cbaa259496f2ea896d0fbc3ba0fb43e30ee83e13ebd12e3eb401b45f80193dfd17e3df509f462909d3fdd18a3fd51174629155431d17a4314fab45e8fa943fd18243f51034659101430d1964305107468910541cd1a241c50934249175444d09245350ab42490a93e7d11a3e74f834468f81422d1724224fb745c8fb53d9d1863d9510f4619165420d1864204f974618f952cbd1162cb510b4448b2d441d10a2cb51034438b2d2abd1062ab50ff4408aad3dbd0fe2ab401b3db8019107c3be10762030bf836f2ec836d86bcaf62f2cba62f260af3a482ba1ac4a7f2c08b9e29f46f72ef86f544ccbb644c5b7f0ec9b7d242ccc282b407f01f890984bc3ce84b61930f0a1916cdc3d26cd60bb0f4a0b9220ccbe220609b0f4a09981ccbbe81c4dff0f48dfd100c3ca100480f1f6880d206c7da2064e9f2978e9d10dc3ce10d449f0f4849d2f9cbb62f94be3))) (q (q (ReplayFast.packedGroup 6 0x31ea13968eccba10b5a3797a9a3a69084de68d65eb97a9a5613a9a5d97ac4e213d9a75979e13210465e30cca1d1977c08e10165833e09001689cc2235e556312f9561122c95a5304487689845669744271228486109a58210d65db494a5d73d69259974ccbe10d65cf2248549972e53218865c7224810d109cc2a1098055970ccba10d65bf03280c218765bb32ea5b7032843596ccd0a0f065af084834e4f765ab32f842d969c0d610a659f9679911968cf62643659f3d68f56642659b3418d55965da5e69d843e69b659303284315ffc0ca10a571b5c6972a1d997fd5c6c7721da97191c6c71a3cf572306a81a25c8658f84aa151962c20a0ed658784ca571960c03e310657f02ea569107c0ba107657b388a5773278cd995cc0be16ea56995bccae2ee8bbe3448e4e37b656b32a8419959cbba2ef8d2a32b8e01958c13e37f583f26e89e260f634f4478ae72b9a34d957d4463d6943d2aad11240646cb26794311b1c6ca2aa86c5956cb12044655704f85f21296553019a0456cdcd1e1459b35953e0ca35555630489561183cd1232f8e5225e860d01cc072811654b21fa0f5558cd0e15f865e55883c1950c0be950654718084a53e2c65e3e2815d950cca2161865e83b841994fcbee2ff8d55900c78e900653b20989aa25a53774de937601564030e9a40194dcada3d18f4a32f860a10c64bb021824a92e65333448d7194bc0c671f4dc73718832260652b2e788c227c8d622018939949c88631d8092206631f269a31d948cc6e31f8ee104ec2b204e8055947dc967b184fe7ee651b12884ae04c8569945c09231d8886205618f147809a0635f7314884757a5c5d21295b4300a804605f5b3f6d0845a11384626cf5b436d0845e1119b596d0de966d05edf7b684f672c5eab863818172dcd2a8dc5ca77299eee73184e27ed5ca772d9ca61379c6172dc4f613a9ed171fc08a0445c577159cb67dc84f671f5cb713184ca72d5c577aa9ede1349c5593be51693b9c821339c5993bc4da93b65177329ef21329f89944e51213484f67af651372384c6719650f1d98119942c4461139ec5941c04a00b818d735e5069429f961349cd5942c4d61409c85941dff67de84da72e5fc700e803e6f25eff7f1a5067bf84ee7b8650713784e67fd5fc77b29fc613e9fa9940cc8610164ff17d842d93ec15209164f727b8bd993cdc2e1319c2593bc4fe7ab64eb026a0d5939c6e672e64e31d4874e5d064df821835d8acc5e28ac64db34a84a17a5c4527a54b1b1d3840e77e447732190790d8ccbe11d43530d48b1a0d864d725ba4d32c58bc9933c2c20f764cb3d38f523b29059931dbca416a3ed930c79687764bf027a4bb04a818192dc13206064b33a2897a39e64af0288a8d92ac0a202a8a81929cc2a30c8df5928c73a0d7649f04d8181926c3d60f487164bc4b1f3f990da3f88bb2069882643f8b1e25a45071938d46141648740aa48641364971f18be1924c6ae3a68e963d2648f0cf83b5922d04e40a82b6921c0a60b564832cf8b421c8647f120855991ec01e06064771cd993d91ccad60c18986234805591bd9620f7cb020f7646b2c088a9919c4a634a8d1e3a0646315e859678a645f1619e09916c76a2596457025809e2a04967368882622d89663cf61df90ba1de825e42e0e7839a0c1a095914dbca3d441c307081ce01563ab026a3a9913ce8a3a18d663fe644b04a81f9911d05a377cf4a3778f4d8ebc9da8eb473f3bf873d910d112401643f0e987861f4643b07581be37f64370cf839990cc76a62d41d320d81d2261642f0cd83020e550ab42a87ed90ac7860e664270c0919d908cae62de8fde08085e2338911e0d58a722388bc9907ccda03fa41b3e09149882c66a317a20a41164170218181904c8b625b640f2d68f4d902c2f60bc974d889ce9a1ac61ff0c1a225823c9c622d882682350f327188b687f90f1901c7861d087d1900c1d60e663e32e6a3e18ffc152701411b0b38aee0ca81198fec2f60bc96258fdc78e075839d8a1e2862f8a3f32ae8abe3fa62872d08b3e1e5a2868fbc7963d254c72eb8baa5315b932e69b918facb0a28b8be936ecbaa2098db942ed0ba2ab4a672e182f629963e70caa1d18f8ca222f963df07b8399883c82688363db1a5906d8f5c1ae8f4e37a0de411b0bf811a880496320989618f3cb3e3d263cb2af8be18efe3be8f3a3ca7d884f671e63cf12d84e21379c818f2c4c61329c958efe3be7b19c521349ea58efe3be71384ea7ab63c712d84e61379f898f0c4c61339fb98efc4be12e9c596dec01e6de63bb0288c8e10163b762e994211a986d8ecc2f2046a1d18ebc0f20fc628f2df88b62168e2e43c496303ca28d222c9623cf487322288722b74cb732d8cb22b7486727188658eacc8615384050c5c2f60c563a71fa8a718e8c1a643d639f1c7a09a1c5639b00884a58d7ca062f9633b14b8321899c782737c4821c85b932878be5558c94e410544f0cb8b921cd835d43ddbea6b7822673f42eb) (ReplayFast.packedGroup 6 0x3588d5a6d9636b230a3699ecd09e45066f70698b272c98aa625c632f0cca32d934c8c227aa2e140ecfe608090da447a4d225a45c30dc85c240e8fe5233e52a9bd47ff27c88c23718bba20a88ce6d98d621ffa0696d9cc423c19b658abc8b6069a2ad9ebcfe608090da447a4d58cbc1a28cb67ab09f827a3a267a720aa77591fcd8a187467319ca47d880c7660caa201415d0563fe4a770b38a759e0c14a9e04b0300a804e0b54a8f4138a8e2c0a0f5989e6263d267a31339e159e7c06631783ed9e6c5fa09285559e5c4fe791441383b84119e4d09240662232a0a222413678f028a0d59e2d11645a674719ca7459e1c6720a467830a482a2065899625a677f112a57d9dec3d60f487159ddc1de37591759dccd6a1a185699dbcbba230a52a3718f062d981d285b485f209899a217676b188a76703584359d8cc8231f902986cc2fe1d9a182103a1b19d7d0de3fb83699d5c9ae20981ae9d560e327da0e19d6cc2235d67571d68d968f46753202893d9d3e1ea1bb665b996911d9d2ca260a8674712085559d0c32a45f673f20da0a5079c1e624f673b2e3815a0d767376d8824108fc23e0dc673328989419cbca260a653630cc93619cac14e0d7672703581f19c8e45606060b382c8dce2818b3a2cf89822b48f458afc99a8af671f85b8b659c6c806988627b89e91253b1c99e5ab42bf1c587223b182be1ac67170bc83699c4ca323a262f306988b68bc835d9c3ca362fa6277054a27686e66ef22da6ed894c1a622da2519c2c51e9a06707320880d9c0c1ae8bd66ff20988599b9cb0a9b7481783da6e620562530dda2529bb48d734c88d59bec9a623c66f73c18b659bce00223a9cc19bbc9a625a62ff27288b68bf51372bf91359bacb0a20a89fa22766e73208559432cfb243266e33e882417f8cafe915a6ad22cc9fa20a8b0a22c9fe18d7cc8231b889908fdb6208f60b33738a068d7a0b22f64bb32ec88b606989a67e5836a2a691023f766df27e8bd99b6c8b649166d71198555849c8b643391062a6a1259b4cd66323855d9b3c09a99e66cb0a984359a5cc0e9a5661f30e8c321f8a61d7a8cc2a1f78c321f89ea19b1c01e06166c303081f1552c79220853c355280f64f066bf3948f459aec8b620990fe44266b702884011aec12a07c42b70ad86b99acc42a10b80de0a966af2bf9136888a5ed9aac87e68a88159a9c14612b4b1734784a923fc3ca0f4855523dc8f62c588fd881e2061d8875266c6207677876e665584321ea205532d84219494c99a8c2b61c7669f32184019a6cd1e35c66973088d71983e60e1d8876e528669303081059a3c2f28c6668b3058c2e35c62fb2eca2f99a1cd1e128668304c818599fcc0e100667b323840199dc8362646673120861999bc13e189666b1e287d1999c78a81c666333c8d81997c75a978663327fa631996d0721bb4d5f3578c41995cd5205588f98a8c8a68a888a1994c0ca043664f262899220a8a49992c46a1bb5fe7007802207c5fe32c289fa3025f9722d81a60daa25225a5f777b5a3c27db5d2f7549d1a1319d2d1b7c6de7e59fe61b89ff51b7c6de7e286da7dd46df1b986de7f866471f78a5a2b76643059816e0155cb372c8a6a7035fff7eb9fc229a9da938dddb27fa8a6a7ff48ab22a889e31d8e3598fc0c2021810d491ca4e2df910148dd246492805548cd23648c80558bec3328be663b1e6a4358f2c39a0e78b428f26637280a23998ccdd681e519306591912f7ca0a2f78ab62af898698bcb5e0e463a72dfa3a5950c44e95061bb2e3a1b9219caea219485b2ba8859465cc6e46563c312da3c1899c74289962df2dea2dd93fccbe93f64f72e6a4f594dc0de94d5e9734a9e95863c132863662b023a0d58fdc3a68fd43eb0ee83e9179c3d217965ef2bfa5ed8a1c3ae8a166273b28ec64168ffa3d3518b22d8b8a462638b03ca38994ec8b694e6013289893d4aee01280c88ea73452b74ad8d4235492b94add37e35192b5988cafe2e59029937c7e230c87de30a8a0a9378985987cf0a2d964df0778df22605ea337c89916e5cda24b75b6b3658d8e4b8512f6cf9b9644b9ea21159b698b0c3da93b84fa94447071c18b654dce51a15653631d8a2c14d7d35e26789c24d8535f4dc89aa4d7634b2839f2b1f887de8d25b976cf9b967b484427ca63971f687de8e54b6f2dba4de2b966173d8a615986cb062a066174c58c41984c7821f448d34e0936e1fa938d071c1c6234898594ce53235c8d163d150f32098b8e2be87ea0b38a7221690e643390f197bcb962a0573b05381525ce479f1e7a2591bfcaee1bf654704f8d2a951633b04ca33a1e085096acc48669d5a7f1428621699c01e00c8185695e5ee69584de13e9a7d695da5613b9a65318c09e3208c6136fcdca36f8c416a2da4a6ac8a6a6a2660f52d875252b660b04ca339981ce9e310511b0ef9119980c2728d965ff032810597ecc2212965f79108cd597cc3d212a8c3201565ef6a89a761399a5d97ac1321275a43)) (q (ReplayFast.packedGroup 6 0x12c8189a4bc4b2a4c818aa4b6933a4c84f21369e11a4cde2612f9e45a4bdc3271184c270b62e32c289fa8dda2e192bc0aa92b692b87f8add9e0c82622da78223c675b0bf8eb61dba759a49c82626c8971a48cb528ae665722da65585ecebe85e691f3d69325a46c40e4a169170b38a71896cebe89669130eca0a9a43c3b2313690b075a1de9159a2a0a4640f0cf8b6529dcb8629d629b903a2999abc1522e58afe86e8fce3f083120b0a6ae7f89ac58c7c1528ab8fa28c766df2e58afe9b7690700c81810d5cb860b38355a40cb0e0eb8be9a3fc3ae313642b0cfa429a3ecda23cf66fb2e381529be68f73afa26132dccb633f62f30ca8152269a2f1a3ce32e11c944d928c14e92868ef13c9bb5a3acea63aa900998ec1d698e68e70bca8bda38cc763b868df3038caea36ceae3b85b576d58fcda35c97a37e67f7323a6b58f3cebe8f3a0a975bc5b63ce97d575acc529fd5d670cf8efe1e88721002ccaa34385a20025d631068aaa3355aff26c9afe3989d6275a5aff75b9d662149afd758daf62149d61a34c9c22b968cf3d69401a32c0d617c8429a31c12e06068c300e804607e47270f583d21c9675b2c783793dadc320839b25058cf6a0584e3338c9dd58afc4da7a962b7303a75938cde121329c3132ce2be2bc8b728ad481b32c8cb621b8b062064e1f38c8e1e8058e0a8064e33807a02638ca02d8f0e8c28f1a3c27d868c37b19ef21309eada2fc0ee2bba06297868bb20989b2069a3d1107c066107a13281168b731784fe01c68b31628da990ac3ae90a66d71cea739992c32e1cd944e1bb814a9b563d7209a3d587ac75a997a1ea0cb872e99268af3bb873299246eb3bb87360cb86e98ade2b62f268ab1ad8ef68ae68a72c38ebe3b868a33588c4189ecaf220989aa89e8bc99abcb9668aa6ad857c4a61e084a9453e15e45354bb3af8f5150ec5f284b53c34f0943a03e80ee52e53c34f095eda27c8de21287ed279ce1225689e51b9cabea2546dba279e5a1b686e6785689f1b686e2786689b35a8941a25c00e10d80de2b768930caa1b1961e5860fb645fa249e4a9179d09a24e89216585ba77c689373f858a73e604338a8e4a38fa041515c032515688fa239d7e75c843e75d688fa239dde0d39c25a23e88a0d39c3210f9c29a22de3610f9df5944c032008810593be4ee94485021359c4d960ce1696648972258115319cc6601e83ed40bc06a96080fd06dc12686481b63e7902d002c41a00283c192fe4be92e889da21cb620e868830eaa3e96e8cafa6e8687f2dc89d286b63df1e3a3dda1ec0c291243370cd83918abd0ce080832a8ab4bdf2828bdd8a8e86e8a88a49a1dc82e2296873322a291a1bcb122c38a49a1ac03601081f9a19c02204fa7dda18cf625ae658396083e9a17e0de1008c7a229685b04f84ada15c7a20cfa25a81c8ada95183a1a14e69e158a0d5a13c63e7c9684b023a84731e8401a10c40e5fc683f04f849d8accb8a054a2b2513683b314911a1fb909e403683731a8ff60fb6833030810a947c02207e5f5b16085927d6581b947981999bc4a299b84a9a0bcd2e12a59f326e99f1a0ac982262883607c68279868eada08c08e100681f02f8586106681b0328111947e81a94784de1389cc9947e81a72a84f6947681b13e84fe1399c95606e81a6069c52140a51d606c4ee606681b7b59c6613a9ef13e2c11e13c88ea3e268170a9a301a04ceb61b461b734b84a16c4c9ea6c4496f22d89a606a896e86da1690acc2b20b5680f2958a5e3ab638b277a389257ca9a2579101a02cebe82aa21a2cf8e623d14bdf0768bde0ea8b3a2d08986a01cad60e46803375a7bd8bbc8b626981a62e381520ca836a9d78fde3f990c23eaa2ed7d4c76a1039f519ffcefe3d167fb009801e1ac8c2610d405f0178c4a23aa7f721487ed9fcc70237f67ef28da21934ccd3212967af0b3a3b19bdc2ce40766a733d8cea416663f43382029bd4b273f9a7ae4368a9225c4373069820243383721d28f523628b2591cc03a01181f1468ceaa2c191a12f7c3aa2f751972c491958e9caea8e9628f092a63d3e3cd329a9443b17b87023e3843a12b615b858a159109c3ce10949af26ba28d2c7c9b22c749672668965916ceb691662830c0a47189ac9b289a50f32bba2812fcc99a2fc49a326890f19fac3de3ab59f327889da67c554b3af95498a6e29a3d44e933a48ead8d3c9ba9faa34d9d7c1a69d7896d9fac9ba0dc51833588e8940ec9ba0698af245c8826447903a43391819f9c30a8c067e3374a2b99f7c5629a78555606c4f2716543b50e80f26065bff6ff822674e4a632988a5e1ac67db3d6a7d73d899919f4e07e17aa4d199dc8c299d67cf2c18a859f2c0fa43a621300f804a1f781f22614373433820206983760dc8aa688467c70bc83759c2c09a9c2635b296a3599f0e0327e484c27f067bf07789f69eec8c226267b723089f225148cf2958bba23089f237188cd815cbba815480b2028a816d9cbba23089f2371a06a) (ReplayFast.packedGroup 6 0x531c1166c99b1e6c6843e5ed434f5cd83ae84f958e1e381161ea8c4e6e4879651a9682531802204a88120d354c753181f95a0e86a6dea51e0b654c7313801e20481166de818251a834f6cc9aba6ca9b060d3946f5a096861fa968d51ad5864f093a62bb946925ac12a9b1a449217c8261fa88b6217a1c225a50bb20990ba217546b517947a4f793a6524946651a94c651b82f63bc8eb60cb8a4e2e1a6b961ec32e2be87ea05482ce45f5587561953603c97c1561c0ee03d95855cdd87a1e398b5563c78e61e98b656383a61e387962f7973661f82f69fb991263e8bae3ad8c4e64096968faa3e22938aee0b398e263ba20e8e9587f9fb99252abcbaa2ab57372f7958e0e9878e1e58f6e3d5a3e263f90ae5cd89a263c57378fa98e542bcc4e6414f6f3d596992abc99a2098a4e2df87ea3db90fa2ab90c242b90da5cd558f1e5878e565987a56383a63d5a7ee564587b1e5878e61dcf5a62f587335a8e8161bdb461129e9961ae39e1298c2e1ac58670f483ce075878e19d8615617c1ee8da585b0088405615c9a68c7585342f88f95cfe132954573b2818be95cdc85e039a7812fdcb862be8bf6a4557330eaa7ed5cbceea259ceb61da896559dc82636381a68dea319440ca068864f332e3832a2eb88b62699f968c6a75e2a68fde3cc910155acafa68b49b306989b220982f288f9ba1557cb8a22d89a68ab81528bc90be55a437b0bc81a2557837959bc1526fa56673a88cc5598cafa586c0f289f557b2e1a09155dc38607f557394d8d87361a81555bc152a3c423f0ca81a208f556b3c888f91bfc32a1bf436f0caa2de11c836d408ce8a8ca8e850c4d0220c455670bd9179557db628e2551783283e9514cb7a0ca8fda860544b01a9d6908fc642054823d501ccf246053db0b58a814a9c03e014830a9914a970da911e2a58bc9425cebe52ea33e3d24bf303e90951b8cbf21b8954a4a9a38661b52a72fc8ebe1b8879252e8f4a8f38ef60ba8b0e3af92aa4a9a8ea4028ee231da6211b8cbf21b88b0e4ab98525ec881e1d1965e615840e616874e1cd9df61ee9f354e8df2274c859e7d846e32fc97b21b88b062c48ae220782ea8fc955a615985a938972ea58985e0cc80fa818a1d11b8cbf24ab86e261452af2efa5aaa48a6b11b8c6e21ea87ba1ed98565ec840e77d9df23c88f1e7819e0e11d8ed6773845a78046e38e18bf25ec94ba896a4da61aa25a616a25a92493da1b893a261546e3896a4923af8f4a2d88b3e52e8d8a2ef92a61b8955e4ab987e3738dc285e987a1a6912a0ba944a1a287d11b8c40e1d39f1a1b89f354f6e25a1d153a31039f313a3c60a96a4bf3a5ea9862c397b255e811661c8f564f6a21a3138be20b78b6a2e68bf2597a1ca6199b052fcd4e255d956a55995724e88a060548aea1fa8e8e2fc956d4f6c3ae0ba986e8669ace28189964f69516538956a55b93a23a3a31d4f6e1ca4f697366209886599a31e51453db0629406598966a59b93da586a3fa209876e894540750198765cc944a8c79879501cafa2eb8eb60bd831e3ee82028c2973e50188265ce9a1e43e557b2c383b244ca21a9fb8c4e282a98a622957a623989a62598922689675a62c3b29fba989a63c2f66e86987a5e9872a61a98b3d5986da61e13e6f18b960ba67af0ca8aee9eb6983619965da5fc40aa04697b61a8f5a61c63db0bda189233cb9e23363370bd917a8f6a33544ed13a86469770e7839a2b68b628fb697310ba5a610a8c2a007a0957ccc74e7cc68933ada891984c67a984635b01280520d2a359a58d8560bf972d9bddaca71784567266317274a3159b8c0ee87664d7069a63e9b8512b2bd80ee18e89ba06a82423e88faa433912a93564af2e1a6f58eccb8e8bc58670b398658a4c32a8ec5e2f3aa8ea63fe5e232dc8bc925bcda225b5e1f31b8e4e35d4d7b3448e5635e584324698416dccc768a44aab0a0891a0624a7f32884523368aaa6dc43f77878a7e13684c2a589e2277583f670c5e231f09e1f34da962a57a93e75ec09a6c8c4b28354a7fa588d3612c9dd229fa4eaa4f4a7fa5c9e1e92ba96277484b2a539e2e83583f641e801e028808e70b8c0e31e9d7a6c888ea7888a6a29f845210d9ded29fd7e629f97eda5ce9627748c9302a84b232464afa589dd212ca4ae0fe9e2192be96277484b29e3a9726c8a96277484b28339e1e2149d7a93a9c2e23aa0d68449e2e29a994e6528b9e92b6973a589dd212ca629031c0c6041696f00c817da5ac086515817da59c13605f696334da7a213984ce1f09e11a4fe93e70e9c2e1359c45a57ddd277984d677767a3a5784fa9e8695f78984c679a695ba0d9141a55cca275869473ae86b1a4be92ea51a953a549dd213d9e15a54c4d21329ddda4be93aa4b87c2a4f694f323a94b12c9079a51c7c2a4b693fa4f9e261349e69a4fc5021369e15a4be932a4fa94212c8476a4b6943a509c2e12d9c25a50c4e212f9dd1a4fe932a4b9e1270c84ca775a93b12c8475a4de7b23376933)))) (q (q (q (ReplayFast.packedGroup 6 0x1e749b73d6932d081da324c187da012803e081881e6b391d2289868a1b88f5a26d92e249f92a206b863274e5acf2f1881e30a8c3230e8c3e306a6163d6939568cd30630c8c2a00f83a698e8432a3d8e021e18c3a30f8c1a2f18c3230aa6163d689b64b89396289868a79d9f5a78f533f3d6933d68bc40e75d5a1f0bc832a8d54a972de832a26e81a62c9a63e2a5591330c8c3a30f8c2a3068bc698558fb0eca3e163bcb7a824588b1f687e22e7a0114c3c46a10386327c452c77e09f6a1379eb5234c3aa8f88c4e23452832e3a27547cd29247c51d32898176a264de397ba3ba98846ff0cca7550b8d30647498ee26e98fa08286fe1b587da00b8c320128c2a00f991204282e248291f203d988a12b81fa10c91f606a863a6bd9ae66b89aea29185a239c9afd0b8c6fe47498fa63b99126878ebe2efa6462c1820a00b803e042930626e87da014804a4a4988a07e8eda37882e206a9ada6bc9b0229a930d378d28237892c54a4c0f203b9291687c2ee47499124c198ee26e8b7647fa3228eb9291644d8fa3af8bbe2c4a646474820a68786fe4c198ee30c8c3a30f8c2a306991226e8c3230e8c3e30a8c1a985929e3789925687cb121f6802e1f78cfa03188a5622d54a62258fb1bf936f4cb8f5a4c551d363e91d24cb49b726a89b64db988e4e551d348b990647459139859219641c02e01482d663f51d347f91d24bbc2ce4c351d31bf91d200b80520b6931664192c24bb874e0bd87360db92621e583a676159071bf91d23af92321e48f4a2d8a4024bba38249858ff3af8bbe1f68b062a08b3e8fb92a563ecf5a63bc6fe4c558db10d8625485cf5a48558d79859255632cc3230e8c3e30a8c1a49ee61649e566f1b8a2c293b55973d6927d4ccd5967b29eb212f9c5d3f6cfda8c152332dd8b92494510b069966d1bfd30600b8052012803e1bf9682635910a49c9236a40a2860eb832e2658eee4e3a0aa4cc8b421cd98ca524a882900936691692d5442d3061bf98d647f88b6236802e5a080520b68bb61b58baa0128a4e2df910a0eb83b2488818246f832e0b389a6054a05e7068fc62f491063b9a359442d8d62df8a4e4c186fe47f88b62eaa21a48c92220cb82ce3bb87362cb910a3f58a7a86ea3a646f8a2e49a52334c1a21a26598d647f802e01487da012803e8a18eee6369232496875663b973263191b6042923e1fa80f291683926f058ef4968f5649558db3bb8b7e29388b62ea832e0b3a30e2cb58d71b593022e6a0aa0eb98d54dddb5687846ff4c186fe5a098da4dd921246c91ee2e087368bc53776369682014804a0d986d60d288b60cc8bb629693763bba61e63b8b6a6318bb2477949223bc99a23b53770d9937563bc04a01483661b5834a0cc8a5a3bba61e2da8bb2639d1e63d591e9636d6820d983b29fba3ea4dd8eee6369212486920a48798e336390ad636d8da63853772c38bb64dd58e3496938e4e589a24db58db22d83322eaa2963f78fe649190da4e2a08e4d94bb30bc8bb11bfc3661b593061bf98d72e68b0e2ed8a5a014804a0d2a61e4ddcebe4a946ff1bf833200b8052012803e48382f28c696824908fde4dd87362e482ce86146ff00b8c32014804a306803e635920e4788a6e9fb8c4e0b6924235c93761cd82ce1bf8f1a76458d72e6a0aa0ec91d129bc3b247848ef2e28a4e1fa8aea8be90be43988ee3c68a6d632c20a2ea88da22d8b8e86e81520608fc668c9105631ca2a8e553db1f6802e0148b062e793d9630d89281b9369626d1e262491e5625c99e78858932c39acd623ca328e5588b2918005621c0f221750270ca9026865588389892a55efcbb62c3a6455cde7a2a5756831f6802e01482d697b566330e8c3e3068c3230aa6152d2cb522d28add040c1020a8559756584e21329f65565dc9a12d9c85563c1a663f4db31cba72936bcdae2ff8db1531c2f2598518b1d08d7d3e7c27e0624d5f3598d5d3e1c6f24249031057cf863e7815e00081b142bc8261fa91893a4cc8e3a443931ee97360d3e29e53183920d3958e1e3879642b95963138f56640559729383921e5878e563834e53190ae3bc8bae2e0959651d98e263ba21a5a589fa0cb873663e88b64418fc686e55971e5878e563834e0e494c63d590af51e90ae64498e663c8a4e8868eee2e089d6350969a27e832e05498fe2ea88b64419851531c392563878e1e594c65a0947a82a969a2e698f261e95955a0d4c60e4834e563878e3d5947682a96962e698ee61e9591531cc4e0d3878e1e599023d599050e4c7861e38796636834e3d598d50d3c34e1e1878e5ef958256387861e3834e51897360eba13e63180f631398ce6e498ca63082f60e4892b2ba892a8e943930b3967d0d3d7360d38a06a40434f5cd83ae0e4834d51ac2126ae43932d0a0a90d3d7360eba13e563878e1ea87b63139b921e58bc20d383922af8aca2b6a6b251a82de5a08022531987fa11968f99e8ee15a0d46a04596826ae9b266ca9b0696b9add5a0c182026946a) (ReplayFast.packedGroup 6 0x78a4a6f82e8a6e3c89e0529bc58a3c89e91222c56e77c9e4a1689e12917a0ba1ea888a1c64a3f58f88d3103969d222cf22791471b77d9e361629e6d0dcc6761f442e37049c0e1379c090b6ce6e2fa410b0dc810a49842070eca7ed042c2e2207932e0b882da08181090c5d1f2471420730e80521ee87c61ac9bd5042c2060b6802e0128b9a0c5818200f837207d888a2d08b3e3cb82e24c18c2a8868a3e04288d21c6878219e98d91c6cda21c691ca4429225234ca3e4c18c32306810a2349d0a36081a606ba266472410b4c1802e30c8c2a306803e3808e5a398a2661018436042912e8e891c50c5c88a08182da2e68b962d08b3e3cb82e24c18c3230a8c1a0eca7ee37b8d720c59e924ad87423c89e6d0c5cc1a30c8d721f68d8e0c5938a4df936a89987ea4ad9e85222c20622289630eca3e9222c2060b68c1a30c8b9a6318d723cb8c2a37b83724c1802e012803e07d818222288d236392564df910a47948d31f69d0a7a49e8a71281a623a91e1222cb0e1f6802e1f7803e2f4810622742db0818b0e4c1a9122f6968226582da4929492484832a0bc888a624a06e4e296764d9488b4928f324de42db48b802e08180525a082da00fa91282a8f2e4c18c3230a888a46c82ce2348a6e626989281b8d8e37b810a4779b1603e91c5234e9120ca8baa22d88d23f7a30a47548d33ba9245222c02e08180525a082da2c38bda265803e0dc804aa4481f64c1888a5578b860ca920e0bc82ce331a31a3f785e28a2488b4c181a60ca8f2e0818c3230a989281b8dee222920a2baa75a480488b0698aee0b3896273c8d8e63042e30b892f51c6c31662492d10eac76e3ad871a8c243770fd9e450dcc37208183aa8a198e600b804a0eba0aa2e6818231383aa01483764df92564e2815248682da0b39c050ddcc1a30c83aa0eba0aa2e68d7200b804a060a2863d583762fe92590ead8c662482e24c1802e014804a00f83aea408c4e26583aa46d923a490923e48da42a2ba819662191ed0eac3ae313802e012989206098c60b887da0ea9346476934271093490eac3aea4089963138b0e63198924c1802e30e8052306803e2b3810a0b68eae3b88cce47f92ee0ea91e2477a6fe52443ab4a49b05081c2064c5437308182e24c18c3230a803e0dc93520cf8786207a4024e493364b68e0210c8da27d492990dccb0e0ea91320dc83760ea8c1a30c8b0e44c973235c82e24c187da30aa2864d68dee4e5a3ea234a63a6da8d4280f43778a193810dccb0e0ea91325cc82e24c18c3230a8f2e37b83723d5937d0dcc3aa5cc837298e8b210dcd7320dd831622283722c8cf564d5488b3d592dd0ddc996a4043730ea8c1a30c8b0e44c973235ca8820dc8f564ce43731da83723baa4590dcd36a1e18d4280d43173639b95081c3160818f5a0dca8f64cb43730b8802e00f935a48187960e994baa5da43a07583624a292ca929988e1a29342044a17d081c2062f18c3230e8c3e30a8c1a0dc8376985937d0ddc3722f18c3230e8c3e30a8c1a98583760b8881e4d543774c192b26449396486899e2dc8baa2bd82f286b911e0808d3a649876e8148eb60dd8b222ca888a43e437349893060b882060c5837262392fe4bd8af24c0989644790ce94e819606b868a4b087821898c2a00f84350dcd302362988e4d7930632c92fd0c5c2060b893060c58e2240e91264998f5a0dc51272078d8a4c19126565503b3d6903a499a66649f503b0dca6664e0955e975437326e93464d68ebe0dc911ea1f9205388c2063884f272c488a5388cb764c1831626e82e2388934648e92062bda1ae44885e24308ce23c9934a6418f5a4d64e23a3d93060c5903aa3d8b7626e8af686b912217890c23388e2247a922e4c08f2722d81520b38a7623e8f260d451eb3d6938d388cb7626ea1ae44890c21e18e229959301388c7da00b8c3a01482d61aca61a6f587424aa471f1ac871d0c5c2e247a91d9081c3160818e2247ac81e3d691e9449ca9697543170c591fd40ecf5a487431748893064f68e2240e8316a3d933d0c5caf626e8bc648c8bca4498fc24478baa00b8052012803e0bd831648d923e2938826a3d90fa3ad92590c5caf64bb8315488caf64c189ba2f19ace48c8bca4498fc264499260bda18a4a7503b0818bc64c18c3230e8c3e30a8c1a48c93da40e9ace49e8af626e8bc648c8bca447820230c8c3a30f8c2a30682f28c6832a635503b2bd89ba2f2911e080802e01482da2f183b600f810a48882f28c6903a0ca923d488d26a488927203c9a314accbc66324e232f182e230c8c3a30f8c2a30692b226d49730908e2225c52b308182e26b393424ac92396b3ca168e552b34ac91d968cc2ce6c152b34818b7a45c91263f080f24f6a2724d242070b893061f6802e01482064819a3262391d228993424ac923a4f689aa1cea0fe0b6934a44882ce1789d8a8b783a64995a3308182e22f18c3230e8c3e30a8c1a26d52a31e494b926de6164d5479f2e7a619081c20626d8ebe)) (q (ReplayFast.packedGroup 6 0x82a8b0ea4496222f693e20bc89961f387ba4c1963e5a794ba5ae80ee19487523629b8a935a8be04596ae9b796b14c1e2865889bc682c9b7e5a996ae26c93e14c0e7624bb8e794bfcb3e1eea0a94bbcc7631c9029200cc0e2d48b3e921902a00d82ae200a3014bac1aa1909d314b8c75a08f52df2de91714b6c4b235540bf02f8ca21619d614aad2aa7d052d73aa91354b4c05200b87da0b5a6194b3e0de323a8254b2df2216e9fbd4b0c5568ef86e14adc55a8f086e14acdb861149fb54aac45e7a6529b7cd9faa10f844e1129ee27fca84a6e9529335096694a2c5f2a0f527f5f5876e5c4527b21fa23149cc596197526714886e1385ce1634188ea3554a5b0f48a5e296926549ada5a1169a8d499cd1e869523f113923d498c60696952574248da5492c08e0415247236807d490c73a1b84a1b286829548fcca2a074cdb31584463288cd948ec892045523731b8e6633f5233162a77d2d3ccae2d351df21491dd489d6ba0b399812d3ca5e2968c6e8c9481302d821a03f41e72d38a562cd81e6204522317e9575279c21e279521b2e78945279c8de279521312e9cc9483d20e4849c7a1359c95484c5021369f61483dcaa7db84d27ee520b48284e213c84be7af520b4829c6612d9c8d482c4c21399c4d481e0f69fd9029480cc0e3048df147fc03e01281f147dcaea6f3423f275823d47cc13e07c51ef00d804207c51eb37c819286a51e70fa83e680250e334385a2048a57e84083c11c1c70a1c149e746c884a14c90e227951cb72c9c9d38ce94238c4bfb2fe9fd638b9fd92fece0e3869fd12f9c80e8baa8e12a8caa20428bfa28387e21f7804a00f8be64b88dce26494ba1e581f12fecaa23f692e22f9cbe63d692d92f9caa20428a062f983b20eb8cc52f9c10a4408aa30428bfa47292d227b8b9a2f9810a2fe91ca4b489ee1f687e22e6893e1f7a0a62a8824e8a18cc5472d1e62a88bfa3af97be47a92ce47296824b551eb04287da1f8804a81da6ea0e0825a9b051cb2a88bfa4b78d423068c322368d7204287da27187ea80e8a0a472881e4b2922661e91f5479d2de3508c1a30c88da35c8bfa04287da00b804a313a21a4b58a0a27e922606091ca4b381521fa9cd92a8cbfa4b7810a00b87e230c87de0128c2a306803e37c90aa423898207c91ca27b92d20eb8d722a892252fed6624b74aa30608bf91fcc8521fc46e72b686e506dc5ae06d495f2a8895d478c3a693051df01aa839476c07aa0d51d704aa865471c9d28ac49af20989ad143c082143406f2e2806d2dccb728c551b71e5a97546ccc5aa2747f731a87f5049c4c204951a3148a1490d3c3ae0d351333449e1d29dcaee29d5127023a819442c5fe9fc4cc71f88cc542adea2042508f9378109235c08e99e414705188d534cc14634c503b2e791a13f6df2a0424f9b8d281093e5c10a856425f097a7993d9cbaa84949af2ba89ad388c1769dc4cc7884810932ccb967f847f702087f5318c47286e4c03a1282a129bca16348480b2de8fd91e9c2f258646a30caa4a1163c0868b9452b56e82ce5af4527606856a1b8451b021813209d817d143cc6a42a83e9108c3921e944130278c6224ca46a8c443e7317a045049c57a049a5b10f8c4e613c9c250efcb9e202439f6118f56612433b9f697f106ec3d2008804a04fa09506cd07a8358c1200884a9057cc5e954401b006874501bc9a6995401b0f487420f984160ce815e0e7801a06e8dfd006c3be143852a1d0851a14984b20d9856e1e3a42e1aa83e2104806e73d9de27759dda04780be0848a6e0aa81b23e68f720068c0210844137149c661139c623b58f1a71b43e373d9de27759c2602fa15229b84110e7c15e0ce87420f98416143852a14984b201e858e37f856e1e3a42e1aa839e70c9c3670f9bea10f86be02fa5e60f8439f0e78abe0e68b4290b86aa01e83be925a9762ca843e7919cfe78c9e3a1a8811e02f82aa1af8ff24ba8f652cad7f23d697f9163c4160f481bb008804a1eaa095057c33a1d083e6143852a146852612c9df277384160f49c2a78187aa73e8212047836677e858e1a88ff24008f9605781ba06c88ea25480b677f810a6c78092825488b5ad85933d696bd0cec3e6143852a1d0851a14984b275d87aa105839a0ce8dfe15b9d7e7019d9275c9cee317843e9638071105c60295843e7143852a1d0851a14984b20d98592222839290b841678e9e4a75f9dd67918caa34186a23fc910e0f944171059e9277a9d961a8843e3fd904284244172ca843e1059c06764a8b6385907d2caccaa7799de23418e1629b8f3a1df8da6424908d29bc6be1aa9dd9105ccaa10f807a0f88ff23fda11a41084161968e161aa9e7e1af9e55222c5927829df275d9c2a7739e061a88d063858c5e4018ff63de9042355865a23688ea116845677f9e029459b1d164c88a29b9e0a77e859277c4a6f29b85821629e8129bde3a16d9e49222c88a1ea8719222c78615ba45e2228a6e2c8cb22782857e77b4b231628572) (ReplayFast.packedGroup 6 0x3fe874a1cd8b9214f992662e95b652682fe8a9901ea3c81523f882c248999663f083de6e8995514fc74a1cd832e2e48f624bf98b652595b214f92e20dea4ae0b0996265483de65f504f15f8596786a85a7414ffb1e98ffa2dbcb6e938989d3fec6da006922e1e987360cb8ee62cf94ba96a8fea1f19e3a284a0aa77e895e8a98fde41d86ee15c97b662e86525164feb7ea929a5ed97f619094251b6c7c21ed86d9257c95e6484b6f1d6874e5d346db1b687ce006922e1e987362cf9e5a4d18a112b9de6a3c69e712a4dbbe3c69bb5284d76a3d893411b6c7c21f38efe3bd86ae1e5922e1e987363be8b620e6a85a1b69e51257cf62649494b0f383d218642af3bd8efa3fea451006c95e1e594ba373810a362954a3afa28648b87a61cd832e3bd8b3e00691fa55f95aa56c8ffa4ce8a124ea95ae26e81aa2db8ae60538152447955a56990ce1a08d6629ba926568401b257879652e8dce042954a3afa2861e9922e3bd8efa3bf8b622d68b3e2a486b63fe933a006894a5528efe3be8682128895e1e594ba3988e56373810a3bd86ae48b87a61cd82ae1f386d9252ca121ab87361f4894a12882ea3fa8c7e323a3c13fac2ea1288ee22af83a22b8a3be11d92ed2b8e2e6007a449252ca122e48d663a2937226591828378ee22b88b1228e894a052944e3f385e23f091222f2997e8169921006cb3e3af895e1e594ba3bd8dce0428a923fe8a120b7933a3bf954a1ab8b621d1868296a87c68fc8fea0e6801a85e8306912a6d12a4c95e1e5954a48b87a61cd83ce4b992be1d38a924a190231f18b192a4c3cea469f35257d22e1e987363bd8b5a2cf90223af954a25c8a922848b064b4a40a413925e2579741413c7360cb8b923b98b3e4d1a3064078fde0b085e241d8c06413835e1bb8ea205284663ca8d3613686e21a085614b4cb5a55289723bd91fa55f895f3fe94ba1ee87b62574a9340887a648b934a2d6954a25c8ef647e86b6547934655f959a56b8ebe1cd832e2e48ee64b48fde08085e241d911e0d786eea2b814a119955a1a085622a48d6a3b8a8a65698b1256ca8d2568534b0b78b5a55289723af902248b87a61cd832e2e48ef63b9934a4d1a4ae407a1d24c298b23f782021ad85e241d911e0d786eea2b814a119a9821a085623598eae3fe8ee2a298e862b8a2aa65f534b552974e5d8a4e20b39db20b387ba76052d3547a2a656650234088efe1d186823bd87a648b8ee62cf8ebe5528a124b48b064d2804e0f283d247ea4863a8925e4d5c7360cb8b924d1a5e23f785e2301835e3ca814a34d855d4d2cffa1ea94b9408cefe1d1922e1e987362e482de408533f2c3a495408d54a4cf934a566957e1ea87c654e94ba96a8b192a4c2fe47e8ef62cf8eae3038d664088e7a2658d8a37395aa06ba3d68f495a22a49bc651495b14d2d54a4d18b5a25c86823bf8ef61ab832e3b9a40a978a4ae3f78fe24c285e241d8fc21ad835e1bb814a119934a9b48ead4d2d54a62c930a85ea8a62b88b1265f87aa1f1831e6538fca2159e794d1c7521d6989d4cfd54a5d39762547a4e20b3933d4d0e0aa5d9533f1ea87c676152f71d4a4ad4bbc4a20ba86de3c6a7c14b3c01e897453f0cb853e8cb52ab3d89311460e7f64b3512b4aa9b5d436c45e7774bdb6d598ed2c9c0228904a132c192ed25cc7de0428f9a47f8dce264495f4ab87191e9cefe1e999424bd92f248b8b923bd86b6567895e64e8a1225c993d284cefe2cfa286a44a8a65d4966652049733bf87a665092f24bd959e48b8b92257993a55298a225c97521e5933a52e94823628dce64d912a5f749733bf92f23bd92f61ad959e55298a225c832a0b38efe4bd92f23bd8d8a3fe8dce64d8a9606b9a1e5208b26908868a265918264c497352e874a0469915257cefe3af92f23bd92f61ad959e5528efa2d48b3e2ef8b064bb99163108ffa52e97de9ac87ba1ed8cca82a8e8620b993e265a7ca64b47a73bf87a65d4a2864d047a73bf8ebe48b8b922cf832a4d18b0ea44959e52099160bc87a61d9933e628993a8d0a3468c699351e9cefe2cf959e0bc8bda0ca8ee61e999328bb823e64da34262847a78748fe63ea90da3f782f22658a1293d992e64d8afa03ca8ba069895e25c87a54d1cefe4d0cf6264f533f3bf92f64bc99162cf8ebe2c192ee3bd874a1d994ba40298a14bbd2ee3aa8ee148bd22e53a533726aa7c90abcef63bf86b63a286821d187ce79440a73af8b522cf8bbe6418b06413902a3b8a486029a6a64bb82ae2068cfd4c1e0aaa4481f61f38615200cb06379810a3af8ef62d88b3e2ef900a1a68802413522f4c196b6a189336588879652e8d8a4c196b648b922a5528dce59e96ae4ce93e244a963d4cecefe3bd954a1ab879652e8ffa3be8b620e991e21a2839a8fc87d2a16a17a1d1816e9b453374c196b63bf96a23bd93361d6967a552a8614cdc3322dd922e48aa1d23f782023d8907644796ba86b954a1ad899659ea8ae597868291353073bf96a22cfa286))) (q (q (ReplayFast.packedGroup 6 0x13784e2734574f7b79fc14b1defa7b684ea71b44b74b1974e13184b55d3d74e7ba589796997fe0a4588f09f9ddd621c01e00c818d61ec0ba328a41d612df8e1659d290aec2ba0c252131f892115efd2327c557bb36f86195d3d2c612e9ecd12ddf8212d9fb15c6ddde78584b678d49831f787e2260810959dc6e259ae3c259a967612e84ee7af56777b584d67a9566b8f0a3c613e9f7512fc4be1b856671f787e20428a0e598c982597e5463758d32261561b65b899e65751f70f886e12dfcb7e47d55970f48dbe37f54473a08cae3a252131f794460424dbf375810a36f43570ca82f26d58355270cbaa9b6480b2708809483d20e74984626b8520f113844a6be44bf483959658684be484561b5659f8a13a9c8d565c4ee13c84c2720555b1619f15514c08e0a4544728389854e5c08e94041e3078a095271c9c61fa88f54e3d9863d799814e2c3f678943e34e283e277984e2711538b775a79670c538362c920b59e82ce55f4b634828b614dfc7561db97514dec086038536b3448e4e8674b632d8936a13fa2bd4dadc521339c794d9c2ce567437f0df83494d7c042009817d4d6e73a82198954d5d8be83fa7a627099594d2c08a0b553470cca74e8a946af1ab86aa30b804212a534318b82320869bfd4cec4821b850234089e594c7c2f22bd88094c2c0f25c7530751094463d7943d4bfdd927658e0a76352fb37e920222c52ef3d794454b4cd923ba83a94aad6563d5965949fcc2685549d31c5a2261c849cf27494422739431274c9e2274982d0adc0a20ad8c16100522f3d697d5486cf5e5f551fb5f48f625f3511f1ed91090e7c39e3d6984d442cebe3d2c01a3d2504f0549c3d408cf2279f500b5c6927e5ee453f1ed86825fd853e3d597f914fe3ce14f4ffb2d68f422644feb2e78b0640a4c63318a3091bad7165f697de58f8b2a5fc87361d482fe8a9836e3f782c241d953a1ba86921cda4ae3d897ee63f8b064a197f6006a17a78ba2b93b9cf5a5964de73bfa62535bcd6a47481762898e22158a0f23e39219301c68a9d24bcb2c3a4f52d8d20a7b59f6e1329ca92d4e4aa8354a732c48ebe87d4a13822a3a5257ce0a966495731680761fb489f04f81f921acc56117a045200cc0e68947a7094a4491d6c3d2442a6051b6c3f67119e261329de50e6cb062b7438f034838d0decb1222740a70428df69118ded006c37a029879248b87a61cd832e2e48b522cf8bbe3af94ba8d08de6200801a8a1a0aaa448b0e0e687cea2586da1d6951e50397160b3a6e11d6c32e1d682fe8a987528d1929a54e475b566947e646a40a8d1a3191b6d76264797ee1d49299006c37a0298ebe8d0879252e880200686da6608f6265f46db1b6922e1e987360cb8b920b3835a48b87a600680a63afa3421e494ba0de88020428de641686da3f38a7a29d8f1a2e4875a65c832e3b98a4e2ea8fc644188b6658998a0b382de1cd8efe21a949626f895635ba5221d18b122919db9255dd921f19dc121ad22e1b68fce1d680a63f08aee0b3801a2d88b3e900a196284475b1b68aee293922e1e9801a0298ebe8d0879252e837a20087360cb8b922d88ee62e98f6263b875a65d8fc6178949a0809106448a4022f2976a255a7151b6c01a56d8f6256c460f3bd8efa402a4510dec0a63afa342006931a0f480460f3803a1e48b3e3d893128a19305029c0a62c0801a48b87a61cd832e4c692be4b9874e4aa91fa013803a2d48bbe8a1925e0c2a4ae4c2a90e2bfa19a97b91ce3af837a2b7886a4be439b2cf933d029c0a68a187961b6801a48b87a61cd839a18398ba526998a1d68b0625792ae1d397f64088fe91d6c01a1e995b62bd922e47199664c787360cb8b92660922663b8fce1788a7a4488a7283f92de1f989ba65599762c4a6a66c4460f029a2860e6801a1e586da48b87a61cd8f6252595b262d864218382de65f82ce75f87c676a460f62d8b0625792ae1d3a10e5fc439b029a2861e586da0068ef63be8b622cf83a60e5839a8fc8ada07692ae52e810a37da1de32ba8de68aa4aa44b97f614fcf625fc40a71b6801a48b87a61cd832e2e48ef63bf8ee62cf853e413860e62e976a1d6a65e4078fde489907602986ee3a8918211993568ed460f2cf922e006853e4138c061b687a61cd832e3be8efe3b98f624478a121d6a65e92b8fde17890761bba8ae1b892d23fe9e3a3928e3e15c857a79d9e7e77e860e74152d300687a648b8ef63b98b3e0ec997e02987c6460a649284ca120ec9765413d5b63d892d13fec75a78e904e7a04c071d2853e006922e1e987360cb8b922d68ee62cf8ffa62e95b65da901e97892263f7a91202985e2301998a3a8835e3f28f2a05289962398d3625199653fec53e2cf8f624478ffa4b4e91256c511fa4498b53fecf421d286da006922e1e987360cb8ee62cf87ba284a5e23f790761bb84663fea46215f8e462c89d0a84b9e8d3fede4a38685a216b9e4277ca12e73f453f0068b3e3fe853e1ee8a1114fd22e1e9801a) (ReplayFast.packedGroup 6 0x5248152218834e3eca13e984874206293c21bd4dcb090995e2a6949205488620d387823eca3523728a06375a2e288a8b3e2d093c2045a266001818a2729aca6b48f3a67e4dcb2a69492090995e054886219e834e1e08fb23728b3e2d08bd2899818a0ba87c69208f361258d224658d81372c24265788623ec834e2a69492054867a1e09bc63d9874212087164f081163a48f1618886163728d9e10d4e931559ac63a48f1e6b54f673ec88626f182426578a9a524815206282ea1f18f374f081161ce9ac53c5c12a91e81f5367c01ea414d4f2e397aa684832a2698bb28ec8f162944a9b21882063ec4a530548b8e22da2ae61448fb27e8be9218d9820d38f5620799851bdc1166ae423b3f98faa08e434f3ec86f6090995e218993a56b8eee1cd832e3ec83ae84f82426578b8e23e9732440949286e8fc63f38fc20d399aaa6399ed0d3cbae0eb88b665b91063ce8da20d39a4d23ee28666148638a18f3621899d23d599d5218ca525248eee1cd832e0eba28682a8b42a40899686e8fc63f4907234e8faa23e886227ea3de5328f5664999f664087563ad80f21bb8f3e15fa4f923ec7360cba1ba3f490c622da6fa4a087d63509a1a4e188f9294ceee0eba28682a8b422f7a3ea90099863d5994d1bfcebe8d046f74ba8fb209086f61bf993a65782065248736294952a31895c5294c7366578206524a1ba3f182028a5976123ec73686e8fd24318fc643390723ba8bae2e388b6269996e01b8d9a36792824418f3a3538a9a29486ee44ea6ed1bfcf5666046f74ba8fb2090995e1bd88fa08194921bf82065248736090995e86e8fc6080962e090995e1cd8206524a1ba3f182023bba0b204294c686e8fd24318fc62e388b62ec89a665b806e4a0926e36286e234da8aa1a08e7923ed2ea575977e675a0b254099ca52483b26dfa3ea9c38b3e66d8aba9f88826266a70263346ff54a960e557a0b258046f768092ea3ec824265786f652486fe54a960e582955e4b88ebe580a34256246ff3bb8736090995e2e3a1ba3f18fd6080919a1bf938e5318d423ca8ea258ba8a65bf801a442a21a8ae87aa27e901279a46ff86e8fc62e388b62ec89a63d9928238397a51bdcfb20eca21a282a3ea3bb8736090995e1bd88626838ebe8f387921bf46f766188b60eca21a265a9122cf8b8e8ae8d8a3d990be46386f635099811bdc3b28f38792a448b3e8aea21a28289968fa8b8e3ca88fa3a8814a056a8a61b887aa1ed86f6404a09e158596f2698f65653d92668399f6259990158bd7aa8a999ad586cebe57be52294c550305492ea2e3977e67288b62698bb28eca2ae3c59851531d9aa8a9979d4bac32a0cb977d42de64e2904fb35ac95ae65f8fb26449af13ecd97e09097623d88f5a6618ebe442801a1d2931e660a2d65864b1f8f6a36e5594243090a29e6b847b30459b05090cfb22c787b26b88b9a81b83b20eb94925e2881e88a9892265824267d4b1f2c78fb32f29ae12c7c7b26b883ae20798922c79ae262487b220783b2524886226c8f375838f5658248636838f5668447b36b898926b883b252483ae1eca06e2e68bca88a89962188b1f5e98f565ea486309099d258299f66869a0e0bc8afa1d8a2962c78f360cca8b9090cf5658399fa68494c62be80f20698e1a09047b36b883ae2369afa2f288625df962e5e9873644283ae5e783b252487b21e487be5d181fe4ba48632e6a22a2658bca3af83b2524a06e218950257b96020ca8826069801a8bd48632f2a06e0ec949265389b265b42432778826a4990d643790b63ec886239182416b8c8da6be997d0abc2ae98946ff1bf9ae1647e1b68ae56ff1ee9109531d60e67e9a1253197a958bd6fe0eb962d1bfd91e653996e62c82fe1bf5afb2a596b16bdc41639f5ae711a93894e3d9268a997a536cc32e36c4a972a5938e687c792442538f4e3954a6bc4a972a59a1d6b8c01a6b95a1f3d899812a5d95e6879ae25249af23af801a8b58f468fb8d8a5d88a9665b5af33d699856b9e3ee5d85ae33d6868a2898b7a56b98b264799861d38ebe0068eee1cda3ee8b5976265b8fca4d189aa11a994e1b88d6a3485adf006a2b96b6cd5aa284e23474a0de3885acf3ada1b16a3c9920425407285940568cc16a86f5a2b2468569680da026755a2798a8c05687cf5a6619a032079939644c79644259073bba64963fc14e70154cb5328bca68054cb0cb8736440a21a686899627e8a0a67e949286e80f23f48faa532a4f9639d8e663f9eee1409c6163fc4fa13f9cc5639dce27c284f680858db15a85569d8a699481c1461c14a8f92a920699e8a8d635d07a31ea1123b858cb2e6a0554a5c3d20f587821c5528f470928e2769295630e5ee246a1993a6cbc21ac86aa2988e9a90357b38ef85565ec589b026a8455d3dc1277084da769517796a800e45d40570769212283868a0e9829e0a68086015989a373974d626c1da283898a45d8b5ea01405707680568a0a62e074574f2f7a91e4c452c74b1974e)) (q (ReplayFast.packedGroup 3 0x20b854626c983525bd7aa5e2979e5d1972e5dd42eb1ee82e9151cb8e67b978a3ba832a2ec42eb3ec83b25248dca218834e090995e0ba87421a0881e5fb882e281a22a6f5854633e849a22c454752480ee0458546272978a67e98de8cd999d20bc0ee353882e18e896e5e7a33666a482f5d1985663d449b3598cf23a242eb090995e3ec83b2218834e06282ea12687c652481523cd8a066f1a2e220a965e920449b0ba82423ec83b20628dca218834e1f187ce65794920548f362c29bc628aa4829198022944849a22a8ad220b873e3808e869988e81372ca9a37286f7090995e) (ReplayFast.packedGroup 1 0x1e183ae90a839684f8abe0c18bea28d8a0652481521bda44aa0c93c26ae42eb2a694922188fb20baa13e372834e090995e2079102353896e))))) (ReplayFast.packedGroup 0 0x2eb2d68b5e899424356b8fb2218834e090995e0ba833e))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317174956040),(2,5378642594998538279),(3,102055),(4,16867739158707),(5,12674429190720552),(6,130811),(21,8493679984059018),(23,11407241090701833),(27,22825489685009),(28,10280714513697293),(31,22280833894933),(41,2217922979068116565154),(47,2021313870666157583),(49,20304695940),(56,11842739051140),(64,3754079064902932613),(66,105667),(69,52502665),(70,2994939625224729),(73,20493046666767),(77,8811378329066123),(78,3500503850672786564),(80,4511425704497862283),(81,27702433451),(87,10281332988987913),(88,5857356555278881796),(98,27425579149),(100,8953355323399339),(108,25009673893),(109,2002345645007969798),(110,13079693835915),(112,3500961728144154244),(113,14321486209675),(116,14321487258247),(120,1792763079285815452804),(121,7438223057164420),(127,14179607584911),(128,211743),(129,63292049),(142,10103414633011208),(143,2038340495146236433),(144,55617565),(151,1765056935134679604873),(169,8142874722520726),(171,8988606929140898),(172,40708740),(173,25011505813),(174,24066469510),(175,4602484712201615018),(182,8495750445097632),(183,108693),(184,1737170257492674095116),(185,15489718099083),(186,27295309485),(195,37587527688),(196,10033596720490504),(197,13770105573385),(198,9861050570910740),(200,16309915047562),(205,11016496293518),(206,34154332200),(212,19524392069132),(213,5845323887116),(216,62738063),(218,19657937923086),(219,1749582213826227220),(220,13081979469969),(221,8315629299851309),(222,14320680929416),(223,6555377886371466),(227,6732192562617994),(228,50150958),(229,13078217176214),(230,8670639901215894),(231,17487018123304),(232,13078081645710),(234,4476813809827357),(239,14872049166469),(240,10492233332577802),(241,21043475932690),(247,28642218644),(248,8315628494592045),(249,10281332988987908),(250,20075359784997),(251,20079519484420),(252,3419217028459528),(253,22859012653),(254,61167781),(255,23801450149),(256,59853444),(257,30646815364),(260,4277589541349825160),(261,32126883471),(262,10351220965264902),(263,942587290595264055817),(264,17480431524910),(265,2236169484955597743236),(266,45698694),(267,60382375),(268,30915776134),(269,60378758),(270,25682597543),(283,16524543877803),(284,147229),(285,62216357),(286,14315832778760),(287,10492234943714826),(289,4023836817830732329),(290,2217325329199181078543),(294,8495198403649709),(295,12805221734026),(296,16105367754923),(297,16103756617354),(298,16105367230090),(299,16105367754378),(301,3753621669412905005),(303,8316454742086796),(321,5408299516110053900),(322,31858448013),(323,2678969353654309),(326,14385500985993),(329,16243075664012),(330,34124376597),(332,203589),(335,23801970728),(338,16524813650120),(349,3428939870916075016),(355,11839114910345),(356,66634268),(368,1015689508846934176782),(370,5318195852086902318),(376,213789),(377,13150431041165),(387,4602518591441034914),(412,4258025584266135697),(421,219935),(422,1159188325357606077547674),(423,4902736579635454472),(424,9998689913027089),(426,48850578),(427,25011509419),(428,63530642),(429,8988677403673762),(430,6132957785692806),(433,21311373730854),(434,3680010522196725776),(438,8315216177731629),(439,4258096022131628091),(440,88108),(441,15835331120791),(442,30113610792),(444,12885122301066798),(446,12004201134830612),(447,66952879),(449,4006951489216804523),(453,13081982624938),(454,4294053624159434799),(455,4512127327398605970),(457,17205419656858),(463,66972859),(470,310080955790626680631388362378),(487,28642216084),(489,7260167389125254),(492,7047889436026888),(507,11406618723912196),(508,5840366359381545476),(509,22276404709925),(511,1140123200426818990326938),(512,16524544678060),(514,896255068865249950230),(515,15696548434117),(516,4758337853920645636),(517,1885177719484501546116),(518,2153215047963650632836),(519,130747),(520,17556547402927),(526,15833181032070),(534,1876493624525753364),(535,813190783305485917192),(537,2039292057778137096),(538,10281058110280196),(539,4439755275991616150),(540,4439755275993715350),(541,2273154701721233337481),(544,16524806543015),(546,66699292),(549,31329689737),(551,7259960828305030),(552,15970888681608),(554,1996074744839839223940),(555,16524545476653),(556,4187377981426866377),(562,8318658068945035),(563,2226677025043123094682),(564,6319001116),(565,64309897),(571,1534008740051973663),(572,5984022775561750540),(573,11688643994617868),(574,15490927661728),(575,12942929381004),(578,33200629415),(586,1533938089839831048),(592,16245767637132),(594,16380783058595),(595,201515),(597,11407237199202829),(599,6561154027295381548),(600,59085457),(601,2292126543291641391),(602,3718155685171633805),(604,8988603439733918),(608,62496963),(609,14321487285390),(610,16383207117966),(611,16383207115918),(612,16383071587470),(616,2038623142391593497),(619,3981685824983572),(620,5438644695569),(621,586255627069774972827812922),(624,14680278366460442),(625,5984763572326273548),(627,8458287427396136),(628,6697975101863058),(633,2003438906652758532),(644,19596479599124),(646,3700035867360434312),(655,12340764),(660,1948375227972729361),(662,16317849118379),(664,108211),(665,7982882241049),(667,16593123119792),(668,34289607369),(669,23380213643801),(670,215893),(671,1034912703362023300617),(672,15147331848340),(673,16796599294612),(674,16796599290004),(675,7755433908474021),(676,8601229854799880),(677,14581570246685),(680,51207214),(682,14388858017933),(683,426298806659355057314894358),(691,33200881823),(696,7259960962522765),(697,16799277072444),(704,83605),(709,16311525660298),(710,3428587325617888809),(711,2290928621338243601),(712,8385585190298159),(713,76427),(714,66699304),(715,7786519121491432474),(722,17281662946454),(723,16455825729186),(724,15147331836069),(728,8315629300946989),(731,23395335739),(732,3418182885061137),(735,23380213668425),(748,1126911498020117295633),(754,59088589),(758,1750391454115050006),(759,30253334161),(760,30256771232),(761,8670227448565957),(762,30255718560),(764,19251262140950),(765,785430348292074779144),(766,8390129538359856),(768,4204685318919627404),(769,8493542679058568),(770,8177645703238280),(787,59091616),(792,1172757472211851555857),(793,20081801185813),(804,51726893),(812,7931148401453197),(813,2217814681019461767318),(817,14319869312144),(822,12674084645129765),(823,24754071572520),(824,213845),(840,16593123906224),(844,27291900075),(846,211839),(855,4367980190405057186),(859,1139984723146309065333393),(862,8425382100427436),(863,32274487468),(865,2272956331818542517910),(871,27418237575),(875,12886153900104750),(876,9998691795745297),(878,558200063828146558086152),(879,8531211577286306),(881,16592452820682),(886,4602202692574348450),(887,4602483407068946082),(888,15490522110117),(889,4602166747720152738),(894,17487022103726),(895,16448965138058),(901,3359310861627470141453),(903,4295746327954907708),(904,16588957899409),(908,6204153852401709),(909,2254040297070268808252),(931,62750375),(934,15145443868306),(935,17212950832818),(945,14169252600348),(953,34116751388),(961,8847113526539938),(969,15969948371080),(972,2290613471667301393),(975,13449173917031486),(977,34291182830),(978,66972862),(979,34291178686),(980,34290130110),(986,3176173276195987983),(987,17478130621468),(988,203559),(989,7298155903778819076),(990,208749),(991,203529),(992,207625),(993,10527769371115054),(994,271314758837307028453202436),(995,27295046827),(996,11016496292491),(997,1163957006858768323521670),(998,34288797329),(999,14389796225677),(1002,217873),(1003,219921),(1005,204565),(1008,215833),(1010,1750639123141246489),(1013,221981),(1014,34288804035),(1018,32805067460),(1019,221983),(1021,201509),(1022,8989291306385038),(1026,17478142426664),(1028,32140284616),(1031,1659510221278818836),(1032,16243347243070),(1033,1660425014953128468),(1034,16797136956100),(1035,665327331016819347974),(1038,60140237),(1043,3428374847413565969),(1044,2198555448270330287631),(1045,2356363878522562372770),(1046,8989294401258658),(1047,5532744849849584644),(1048,211767),(1050,215863),(1052,211771),(1053,213819),(1054,59857061),(1055,10316724192172072),(1056,199487),(1057,3417152627159572),(1058,204607),(1059,17487018428049),(1060,208751),(1061,8988057173327010),(1063,201541),(1064,5858627669931890732),(1065,207685),(1066,17487010552974),(1067,3983404617734729),(1068,17005177570466),(1069,2217904611379554885774),(1070,285751209015147019488996360),(1072,213837),(1073,217933),(1074,170769),(1075,211791),(1078,3392488166030070281),(1080,2001149307240847881),(1082,3419217036325384),(1083,10106032023692310),(1084,2092913033848825864),(1085,3176173414194881038),(1086,7444104811786046486),(1087,7588219999861902358),(1088,32405560992),(1090,130750),(1091,199535),(1092,208745),(1093,201581),(1094,20217631100425),(1095,130737),(1097,26887408265),(1098,2143214871364120891942),(1099,8174891275718697),(1100,32140284588),(1101,32808217236),(1105,203625),(1107,1913118077396995599),(1109,23130361487),(1112,16861283309733),(1113,25010198183),(1116,24202299085329),(1117,8493682002829966),(1118,10915890115400214),(1119,1588262417285523468),(1120,32946895013),(1121,171853),(1122,16524537592507),(1124,6697148857507343),(1125,31869739209),(1127,25140739734),(1128,32274470565),(1130,14045259307658),(1132,11407237869474308),(1133,34267545230),(1137,3418941756815889),(1138,2254039801739206746124),(1140,16588959996561),(1141,12942929370763),(1142,27016025885205),(1143,3699591022661129),(1144,8985368246166148),(1145,1381111266239533025348100),(1146,1201699009484327038044300),(1147,11978433962127),(1148,6133853018201734),(1149,8315629569392780),(1150,16522784824360),(1151,13423693340815),(1152,17487022115502),(1153,2051559162755627710123),(1154,23376190485),(1155,4185190836398739982),(1156,32397664910),(1157,30115954200),(1158,8948802891570216),(1160,7261129063866511),(1161,16521157947925),(1163,17478126427176),(1164,20218437193225),(1165,16317849117384),(1166,31327592585),(1167,20217631886863),(1168,45120029),(1169,22292655802901),(1170,22183744134),(1173,7336301135749762094),(1176,50155151),(1177,31854512684),(1178,4186777297999651369),(1180,2805926620675386122255),(1182,14596634151561),(1183,17487425035950),(1184,997568046151027143697),(1186,12804953034383),(1187,7895065158525480),(1188,7189446851319836),(1189,25282043555),(1190,3429362495678609449),(1192,66968751),(1193,16934844335774),(1194,34154237980),(1195,34282232999),(1196,2143215221273492738599),(1197,8316454741559356),(1198,2254761084115815012924),(1200,12942928595084),(1201,4402140014942677037),(1202,2198555455556205698575),(1203,76423),(1204,4476187950464541),(1205,30794951316),(1206,6563335665061775436),(1207,24202294082065),(1211,8946741307265040),(1213,1533338997470542361),(1214,1201699009557243511280302),(1215,4295746321501970964),(1216,4349859687687105200),(1217,8953353287520272),(1218,3608441585498595849),(1219,1626381770900662671913),(1223,3418389980396057),(1228,3428939870648695853),(1229,1750639056302920217),(1230,25144677932),(1231,59095229),(1232,7328126363509257),(1233,2199942180328199199),(1234,39134345),(1237,436370168146994999289571719705),(1238,896255139508607269402),(1239,23124058253),(1240,10071468409634321),(1241,12793246398997),(1242,17486887375534),(1243,66699459),(1244,2180937797416389270180),(1245,2994729975557140),(1246,11842739051145),(1247,12803062398519),(1248,28499794965),(1250,16240655489578),(1253,31854774921),(1256,1737170469836129591343),(1270,55941827),(1281,16592183595696),(1294,31317642895),(1297,16593129939120),(1298,22279223282185),(1299,38133316108),(1300,3176350573678631045),(1301,26881365641),(1306,2887238926039522824),(1307,3826243863183645724),(1326,66968766),(1349,25091881586725),(1362,66970287),(1366,1737062235410834150415),(1368,2021521471400058893),(1369,10915890115400217),(1370,9856644067895313),(1371,2713257416342033),(1372,1206513735508808806535335),(1373,7261129466519695),(1374,9998210889430041),(1377,13767261299209),(1379,2346453594199646020111),(1381,4367980327573477002),(1403,8988952148422860),(1414,17555741061324),(1432,4348802642275293355),(1433,16587611526801),(1434,8316454741559341),(1435,8316454204688524),(1437,8316454742086820),(1440,59091651),(1443,16936186497668),(1471,130721),(1478,3392911073634973741),(1480,7258844646351375),(1483,4473854447873583),(1484,32405536401),(1485,8316453934678061),(1486,16591649611424),(1487,10386267629963785),(1491,2180108499150053595668),(1516,6626779440683048),(1518,1145039635495345162112162),(1519,1390112808202592697209865),(1535,45698697),(1542,8316454739974189),(1551,8458418553901073),(1552,16039741299332),(1554,2198555242800705986090),(1558,30646815371),(1559,16589230792351),(1560,4439367835568381575),(1561,23530913425),(1562,898987000514606046717066),(1563,1736990112672209195556),(1564,8495816879988909),(1565,34136965678),(1566,529875304121149771747844),(1567,33074268804),(1568,8988949726987963),(1569,27425577607),(1570,8494098487779980),(1571,3771635239927183396),(1572,63292109),(1573,6204429132964492),(1574,61164173),(1584,15490524457101),(1585,32405557955),(1586,8811583144565402),(1589,33074272421),(1590,581325310133870723792717964),(1592,4476191985408585),(1593,4259573763872444461),(1595,5119507910001701913),(1598,59087505),(1599,2887520675360417809),(1601,1485445906190815121143325),(1604,130719),(1607,8988395128314027),(1660,8458432382542353),(1671,130735),(1673,4348694679001309836),(1674,2180488036345503111844),(1675,2996029829985096212),(1676,3699788614818142854),(1677,7859057902819373),(1678,61168807),(1680,31317904013),(1685,8318861535430701),(1689,14041896524423),(1695,2199438655054371691661),(1698,4403372845578627644),(1699,16382399448718),(1708,4023837646242478121),(1715,4472201145499162),(1718,4367980190407951522),(1719,130798),(1721,8315215614336557),(1725,2227092236023225210511),(1736,43321389),(1741,31856088719),(1743,6203878968185385),(1744,23128252557),(1747,16524007018663),(1748,16040145817797),(1749,19596466991638),(1753,1140123200426475392943258),(1756,16039071025805),(1768,19251257945105),(1777,32405567689),(1778,8989020060222626),(1780,8423450695245967),(1781,15212555105970),(1782,7982875949593),(1791,1921636923615767436297),(1813,3392981442373903405),(1823,26882675334),(1833,4185967232828887085),(1837,16447354001037),(1845,4258096021049998381),(1847,4510297602473679514),(1867,2180108500249846241806),(1881,17548748608671),(1883,8948802614218791),(1886,43325997),(1957,16447756654218),(1962,3681070253720017546),(1983,4258096021861596205),(2004,2198591129836156902953),(2012,62215845),(2033,17556679805063),(2041,11978433175173),(2047,2254040225876890908720),(2064,16386965430833),(2065,10280714513697284),(2066,63530645),(2067,6597218146260123182),(2068,19670830431770),(2071,9997656972077073),(2073,1755833597797380152840),(2074,8495681052187332),(2075,59087561),(2076,34288008379),(2078,16383207117454),(2079,27836912270),(2080,30253355662),(2086,17271987721866),(2087,8460704180427947),(2088,12186336434820),(2090,59095200),(2091,64317079),(2092,34288812751),(2093,8953286335503534),(2094,16311526184591),(2095,39134349),(2096,30255718605),(2097,203557),(2099,51730597),(2100,4511953607518925965),(2101,45173380),(2102,16593392079502),(2103,101029),(2104,14252498297486),(2105,8460566472513707),(2106,199467),(2107,156455),(2108,28506688165),(2109,27432946341),(2110,1755617066012769537041),(2111,24202295917081),(2113,10387092936349736),(2116,64313509),(2117,64317074),(2118,199463),(2119,1755617073034107052073),(2120,8847524773337740),(2122,156453),(2124,151333),(2125,10387092936347664),(2126,30646815373),(2127,32405557920),(2128,4241209726855632538),(2129,66974910),(2131,5480325432886974504),(2135,16106038318730),(2136,32812420824),(2137,16524545479372),(2138,4902701257823887886),(2139,6838640511356036),(2140,16524814698668),(2141,32936921749),(2144,19661164658202),(2147,27425327757),(2148,20493313791503),(2149,19253272785428),(2150,59091664),(2152,16522776956944),(2156,4155541796699674),(2158,9997661133616145),(2161,3176385745946169873),(2163,1737170321802696613417),(2164,19662099985433),(2165,16248049867460),(2166,1659437721558722568),(2167,3501489495608205956),(2168,38133316116),(2169,3392558528733142569),(2170,2199835731973388825),(2171,28104016521),(2172,19364385414),(2174,8318658069502604),(2175,6836922120737924),(2176,19661164658205),(2177,8952248663047711),(2178,1034982964628536172548),(2181,1034820835041950834692),(2182,59089056),(2183,16383207119558),(2184,3970782161138690180),(2186,59095248),(2187,4511883240118262426),(2189,11757088458445326),(2190,14321487286926),(2193,13081841052814),(2194,11839786261130),(2195,16245767606917),(2197,1206513730503195102030862),(2200,34290103967),(2201,17205013863066),(2202,6026877271229082641),(2203,13763260256900),(2206,3419216906848264),(2209,66962079),(2211,26881104521),(2212,3100489519739412),(2213,19670831480345),(2214,17555464748174),(2215,59087520),(2216,2217796524988496421000),(2217,38401764895),(2219,7442766773364734481),(2221,32274501292),(2222,66974958),(2225,16864778488461),(2226,8318658068952716),(2227,14595962014349),(2228,3811453721503374023194),(2229,17557085610703),(2230,8460704180426383),(2232,32002907849),(2233,11839114910340),(2237,1206513730503194565161998),(2239,11757019470249489),(2241,19662099986966),(2242,19670830431773),(2244,16313948932740),(2246,10068163423644689),(2248,1750639120719555601),(2252,4602343361617167522),(2253,2289766986495570449),(2254,31859758733),(2259,3418735867608593),(2260,34288793263),(2263,8354461990884038),(2264,2356472141043391890594),(2265,22452181641),(2268,16103756617357),(2269,30255718603),(2271,8495406845354159),(2275,8388132652801695),(2276,11841933744778),(2277,32401101507),(2278,16103756617349),(2279,1755833985655236539530),(2281,23376050819604),(2282,62212749),(2283,3419216088935441),(2284,2784864855931409),(2287,6626779440683053),(2290,15487425658510),(2291,34284600480),(2294,9857678891561489),(2296,30252810385),(2297,19662099986969),(2298,30251761809),(2299,34291182751),(2301,23529860241),(2302,21213753879),(2303,2887520679655385105),(2304,23529862289),(2305,12874209902751),(2306,41431575),(2308,11759150178277902),(2309,14038137640073),(2310,185097),(2313,25140739731),(2314,30248091278),(2315,25543392915),(2316,7893273607700023),(2317,13081841319566),(2319,12944406560401),(2320,185125),(2322,7259957204163206),(2325,15147331820165),(2329,4348800508206601866),(2331,7895963613053004),(2332,11979107934351),(2333,15418152483357),(2335,6204498256665711),(2336,15212555105962),(2337,16797136956050),(2338,16797136956083),(2339,15418303788688),(2342,25550734906),(2343,2309849960703166847620),(2344,9998689912501265),(2346,15147331832453),(2347,2994940296313369),(2348,8495682662785167),(2349,14041762306692),(2350,27417975433),(2351,1996002546301737705101),(2353,4601920599118922911),(2354,8988400770710690),(2355,28642218517),(2356,31998188233),(2358,16448965138603),(2361,1755832323865383294476),(2362,45173389),(2364,3068228997557279244),(2365,30255718093),(2367,62740135),(2368,31854774916),(2369,27431622797),(2370,3392910653373043239),(2371,2994457515145753),(2372,37820041),(2373,31326309001),(2374,2180937797416389269156),(2376,33079806680),(2377,31328406153),(2378,16592185695949),(2379,26883205769),(2383,12814822678501420),(2384,2021310365301481487),(2385,32123213455),(2386,14389802781321),(2387,5282166917628467244),(2388,10280714513697289),(2389,16103487917711),(2390,29161229444),(2391,17484849631248),(2393,16455286217899),(2394,10351839440555526),(2395,32140284639),(2396,20218434833935),(2397,6489131755068493864),(2398,6489096157701104168),(2399,10351839440555529),(2400,6561154026617987628),(2401,2003119425784651268),(2402,30107057169),(2404,30915776137),(2405,4023837646518253609),(2406,6561189349643294764),(2407,8953353295421486),(2408,8952247060324910),(2409,45698703),(2410,62741671),(2413,60378761),(2414,61165193),(2415,8385998717784711),(2416,61165190),(2417,8212340430670980),(2418,1135558009535001870029966),(2419,8460704588866185),(2420,62738054),(2422,34150123036),(2423,30646815369),(2426,12805221734029),(2427,30254925972),(2428,3356741605425482884),(2429,10316731723073576),(2430,15897598187146),(2431,22452179588),(2432,23800388233),(2434,31855302285),(2435,8949631677120016),(2436,16586675936928),(2438,29583837332),(2440,32808217284),(2442,45173385),(2444,16589229743758),(2445,14252096430734),(2446,12874072276625),(2448,3500891359399975558),(2452,13766347526788),(2454,6363379435918087194),(2457,66968763),(2458,17548748611744),(2459,2199384611858842474150),(2460,4294124750164023974),(2461,16383072345223),(2462,64309892),(2463,60639876),(2464,7189454645172868),(2465,16311526185131),(2466,32677944012),(2467,10068163423646225),(2468,19364909700),(2469,32274501324),(2470,16524543891627),(2471,62212740),(2472,4510297602468162195),(2473,8989294796833954),(2474,2106899606564699736713),(2475,37453789381784207342406519430032400904),(2476,15284770004135),(2477,59853461),(2479,8989227832695505),(2480,6132957785691273),(2482,7825802240273542),(2483,64309901),(2485,19526677969434),(2489,30256766665),(2492,1921998830070982023740),(2493,1755617001016095429132),(2494,11686650724760081),(2497,16315023724741),(2498,14041767813261),(2500,8495682661212305),(2502,16798347274957),(2503,605513308098504043514104964),(2504,3970782161124006538),(2505,6133578140294794),(2507,4348694953204194444),(2508,8495679036007052),(2509,10103418794548232),(2510,9997661137811994),(2511,15489719147655),(2512,1588262417554745356),(2513,3393298446534386316),(2514,4348694953204193416),(2516,3970676264559777925),(2520,16317309628629),(2521,60378767),(2522,4295532331206005927),(2523,153024760132162741365794717377156),(2525,16589228957329),(2526,25550747299),(2529,3158617650145859720),(2530,188269),(2531,45173397),(2532,188199),(2535,20080727443977),(2538,8495682650710669),(2539,5849485163033),(2540,185157),(2541,8495681052187276),(2542,16383207119502),(2543,16383072362129),(2545,19662099984910),(2547,32805067412),(2548,14252499100335),(2549,34154282081),(2550,66707553),(2551,6626779844909188),(2552,34291180207),(2553,595879699028562733398828166),(2554,8636831930618516),(2555,32405536913),(2557,64309909),(2558,47009413),(2559,34290130107),(2560,16589230792337),(2562,17555872113312),(2563,64342227),(2564,10915891057019926),(2568,59853449),(2569,8636831934548116),(2570,2198916836731160961162),(2571,17273598334602),(2575,12805221734031),(2576,15406062132775),(2577,61164164),(2578,61164169),(2579,1755617069519477690918),(2580,6626779440945284),(2581,17548610459295),(2582,16105367754383),(2583,7613663604445316),(2587,16521854556304),(2588,16863704746637),(2589,8178677567555720),(2590,7259957204163209),(2593,17274131786894),(2594,3392910798193971749),(2595,889431208429384354517533),(2596,4472201145499165),(2597,8671190866568359),(2601,34289602785),(2602,8988608281543842),(2604,3377775690885187002919),(2608,14179608895631),(2609,14039614823044),(2610,44912271),(2611,17474099886096),(2613,8953355317894287),(2614,8672016845615316),(2615,8672017785925844),(2617,1533409364335669777),(2619,2180107296821870860808),(2622,6885977045511994415),(2623,59091615),(2624,59089055),(2626,272870072253681146879520358033),(2627,59091601),(2628,59095185),(2630,21891931687),(2631,66668129),(2632,66968787),(2634,595841864647958121852769412),(2635,7189315729775117),(2636,27418237485),(2637,22348889886760),(2638,62212653),(2639,8316453933619245),(2641,64841362),(2642,59853357),(2643,64309805),(2644,6626366317419021),(2645,2021313870263504390),(2646,24817002629636),(2649,2309849960698871880324),(2650,13767018617481),(2651,11839114382980),(2652,6697010342740127),(2655,10918648562085398)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30634,get4 s30634 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30634 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a092b604c9b127ec9ec67ee9fbe7c88e126d884b26dac18e5ba809e2379fad6d8c0667ec815e40090a63e091b27eb9b7220f943a74c80b608780fd6d5ce826c596556ccc2320869d496c4db1614999ca3a09655683e02e1399ef5672da0e6729b123e745cb32a856e17ea57e1729efd495cf3a4955b1b0f48f06a0b5b136c486e21399b19643c6e24ad9b3280b9232162990e4068d0242484a636b85fa3ce9efd6ccc4e67bd9a83341990d672c0ba57592b612c9a827b19fbe01991e63fca11a95ca56a74c85b67ea99ca78d5a8312c9b5638f84b26d59b326d89d567bd85866a0806684a91e56d8d232403a11a3fd903e05792727445b5780b9ef248c806684c91e56ccc4b26cc9ef66d3d232162a1056ccc4b24ad80664798ff23fda11a41092326c79ffa6729e6d6c7c5821965a0f6839b1e7ee9fbe38396556c7db1668396556b8dae27a659d34ad943a6749f2238f9f456c5ce3e38aa02d683da0e6c59b1b62381896c5da0e3e786e21399b130629b0309f9e696bfc27e78d4f9f3e79e356bedd321399d516bcc2560625ae37c884e67d15a0f38184b26749a0e6b25ad701991e64018f7a6b4821a7eb9fba7ef8c6a9665ad37519d327559d5231aa5816b2df227a69f467d29d22057a12a49c5a0f12c8e0657592b668e85ee6839abb7bc8f1a3b59ef9683c56e0199a0e4798ff64109a4e6a0c21a1975a4f7ee9a133c68ed67f05a0f7519d327559d42680c3ea84aa14d67edfba67dcf1a7f059ef7548f1a75659d792d92b5674c4b24ad943a7c89e9a7d19f4a0578ff6410a14e7cd9df6672c5fa09581320e19ea966dc5d234a99af144a37166ac0ca65359a318280a5667d44a9ec8e09661d0a2512596f0a08542062595f21ea0f5336cc563288cda44f91428468ff610680028114c5301a8c52204a41a95e590339c8892640488f031810e223a6c9653c08609da5c564ec8de143590f48ca7921b452730869271382ce0a95d486f3b4886d058cc8614ea5dd01dc07605887ed640c28a29258f725696f5537d3d653780f259158cf3b4a8955a2d3fe5b680f25424aaf2ba8aad3fec97a8b64d9303b98cd2c2cdce3fe48fb2c288f9363cd963638d925a243731e38371637cd2ea16474f67799b21d3990d4c2d30a54980f6544546751980fa508530b03b9309633c0f260758cb4f594de59389b259153f759c93f606b93dd59cc1a20699689365d70e5a68d965be414305084ad57bcebea1b95ed4a4d29259c8d525ba529335192913e3c55a4dc8f8e8505883312a955616cd463549a090acc2d60aca6a1615c3f679a58531389ddd557de6a5579ddd571c0f257158430b39d815fbc4b21d1472312c97ed04bc17e04c812e1c858377bd9cce1329f8d5fbd81a8efa76283957eb1a181769cb558f068958d5ebc2c20b3a7ce09041cb89381ca04457ab19f874290f4a130b38a115e9c482227579f1e383ae1f4579b79b85a2785578b96482955dfc25a1895177969917542ac10a076921242a57776e1820e74c576334380ba32a85a25d1c41a9e48da55acc68605da749570d5be1fa95c11bec2ce1be4cb32bf8b9691581822c98cb11b4ccaaa2c441f110841d05ac16a1b4495f312895d279c06a27947f331487f11b9caca1b949a7269a2ad562c7de56240db18080d921ac06621a495723a8955163c24a16351b301a91b1575c09e610546b3708db6373810a31050f7236a6ad206cc0e206507301ea959418cbbe6204f6b0f3a9711a8cb921a84de3007842934ed0f63da821a51a456b2e58afe15a855a04ca721232e0ce37846ef07595d6a4246d328988c9102ceb63bc906241c8d3a1b486ee1028f3d562cc1a30e9589377c7de1f89a8d183c60e377440b102846691f56773af8eaa3a98ebe006a3614f0d3c285b98c9597c10a28389813aacb063aa8cee3b8562f92a84014e1c4824e1560f17d8e01036c0da25f889d582cec242c8f0688b41c70718055580d8ea668840e60a49872618109575c3ce0f486151becb861be485f2ba899a21755c72778245070c10a0704bab2eaa2d10cdc33601555af3b08eba3574a130548a11562cdbe1f8a38e042555f13f9c39284ca120d4552b2418189540c04206054cb0b395b5531c9ee88753c307aa73d1e6c33e1e69cdd219c8665eb46fb1bea3a5219d79a5ca88665e4538f31b9b4d219ccd221953879daa671216c82626688594badc9a72b85b671c52e32e689ee87e52cb61684a549bc0c2227513b7609e5e29a9e71441e07e35c4ffb3fe8f45414dd324149f613f9d2ca74c4adb3d48f4e2b6a8851e8e2621e88ada8914fb35c594265f997ea294c9a62944f6777c9e421149b253cdc08651581813c5c55a62685613a4c55a9b38561372c55a59d4d871039c75353ddca3c69dc125cc7e225c4cf338e9fb121cc8723614b5f94692b52a6d05a8ae4a236a08add25be8426484863076a0e120bca2283046f70bc832a0b38b866d58359151c8b606ba2f62a9a2550d3c43e7ba424309096b1) (ReplayFast.packedGroup 6 0x2b696d258d875264942ab39e9aba1498e7a016807a4ad8132115813a060827e6ca413b007a5c1030c05a01e9b164ad852609585f250e8e7a01fd3fe18e969501ed86e115843e6d7405b01f805a7ee9fbe6e18e0e01e84b2030813a3a09fb20b4850d04ec4b2149851a4ad40c314980864ada682025c26e78d407b0169fba7ef8e0e7b18c5e341807e6e185261b8838a2608e827ec80962368176355915a83183ea0f99fae01e890e24b9daa14385260219fba3839a7269d92b604c83d203082aa04e9faa2d98f3a006970d025dfba7ef8e0e7b185260259fb69459fae237982d025dfba7ef8e0e3178c9e0259fae10e91420058e0a7f0883ea1c443b7ee8ff60f999fa01ea17676a438b149807e0169b860219fba7ef8e0e3419ec64ad813209d818231788da2468d565459fad0b4c4b216385250aac7060aa405b0169b5503fc08667540972119939016db1601f805a6ee8096672405b149807e4ad805a12c80fe1469b4503fc4b214992b6139851a6ed405b149805a248890624688da6c5807e4ad81321b8817603f9a5e6969ef26d19ee63418c5a3558f7a412a14e7b887060aa9d1216586590aac5fa0e2a6c103fc05a6c5807e0aa9655000c0fe454915a846a0c60fa83e67ce8002162a5690aac8da149891a0aa9b1639e8a1666aa28e20486c21dd80fe41f91520faa11a95c9d450aadbb66ea951603f405b01f92b614981320169bba02dc08609d8181025c89287b9e6d016c07e149805a09f82766ca405b6c5807e4ad852604c88be12c81820168096021809e6d19bb66c39baa4798c5e3ff90063fd8fb63de911241080fe8539ba602d9b5e10e9b9e0aa82d21fa8e0a1729bb122fc6e29a08086213db461399bb5210d09241248131628596748477b3278caa7d04777754a00a95ca1320fa46c36d7889287b9df5172d5d666a9baa0fa8ff6410a14e6e984ab17b9a3904bc12e41f83ea0f99fea000a14e83ba56904bdf3a6809f3502dc58a196407f14980b601f8e8212a9fb27ee9fbe384812e78d824e143dd329ee98f504bc8da7b19fba7ef9fb23848d0605784b2149812e143a2e62b8809e9349fae21296d9143dfba34192b617c85ca7c8412f7ee9fbe7ec8e1274c821e04b44ab01f9b5504bdafa9ee848901fc0b6236852624684aa7b19fba7ef9fae317807e7ed8852667407f12a852602d89062489fbe2369ec67ee8d06383815e04b9d32317806601fa5867c8407f12a85266bf92b614980b6241892212a9a7669c88da7b19fba7ef8d06383815e12c877632e812e143891a7eb81328929daa9e79002429807e7f08c726c686c11ddc5ee1c1a5e91b0defe3d38f3a596465f8268f4e5a6450f1f79a8d04bc4b27ee8e0e3419a7269d92b614981320958daa7c885ca826a5ea2d9870604b833e7f9415f317a54e05744ab02d8526248890624688da1b0850e1b884aa683865e7bb9ee63149d11197c4e66bea022314a009143c526248890624688da12c8176197a0267bda00e214850d1b0db1602d8526248890624688da20484aa1b09d1208693d628996551b0c6e26be85261b884e66c0821a4f544ab1b89a0e6959b1626592b6149813209584aa6969ef236a8d067a685ca64389522b844ab1b89a0e6959b164ad852604c80661399a9a6a79a968028c6a36a9f4648c990e403895242787ee210884e2b89232405908a16281961b8852604c85fa1729efe34088be36684aa88d86d6435877a1dd82fe1b090fd36ad28a9559b620cfa141204db1602d8526248890624688da4ad813212c8176197a02e7bd8c5e0578ff24018ff68468f7a410a53e3558d0236a9f4a2049ad64f54dab6a99aaa02e841a6c7856e7fe870612b481350e92b5197c4b26c592b614981322049a5e6969ef27b98d063168d564548f7a846904a48c92728539e9a744865e7b8481312c9b164ad852604c80664798ff24018ff68468f7a410923249ca14e6b480fe6a69aa27d19ff6197db6217c87060e2c38a3e340ff317a58102dc5264ad865e6c486e241c8e1e2049fb27b19fba7ef9fb621580663178e0a450914a4278f8246c9fae027a682082987a03f9ae202d915674c48133879a0e2049ef27bb9eea3418c4a327885695e913e846910e48c9ae24559d12165895a36a481301984e6806a02208c8856315a57a61e914a6b88f8220491566be50731498f9e1b892b61499a0e41c9eee6bc9d123149ee6027988e9a050731b885264ad84e680890727548c52802809e6c0a681314c852314507331584e6095a682025809e770a00a214907295e5b6317ca7256c4c65e12c9b121499ec67ee9fbe7ed8c5e0578f1a4019fc24448e0a20f8852a1c9fad6c4db1619799cb39e9655197d2b614981326728e826d8865e6c49fb27ee9fbe3849b696dee01a7bc823201980fe20f884a6dca009197c52612c9a4e02e9b16197a02e8079ef608c806605790024298f8246c80fe803883e6dc465f48c858a403a11a3fd903e19782327ba815e8065b6314999ca)) (q (ReplayFast.packedGroup 6 0x7ec4adb1439fba6848e79279e0de7eb495758796724f74953026a67a67d486f32a9745143db16143886e54288725c18b9a81b8bcaa44a29e0eb96da5bd93fe26c9635248d4c62ada4f521bc50e01683ca3a08e7a28789f2042886d241e8ce4fe48bf04f80d307d80d2618489f6858f5a686488f5358f5a533450f6c5850e39e96b921ccf5a6b7970d1fddcce1629c75172cab62ae8cca8cc450f016a84a016850e6c585ca5baa0de0168c7a6c5a6b63b58ede4ae8a8a5c08f1a1fda009172c5ca01683ca3a0965e28d886fa2a8889210d6e63d696ed204d5063d6950d1fdc7ee29a92b91fbddc270488ea76d46e72049f4a1619d55172c05a83785ca20f850e12f9b161b987d633e94991f5db16163822650e9cce7329c3a71d8d06162923232a87ba406925672e477f5c38f5a5c145cb0168c7a14384be6c5a0f69ad8ed63b7a846007802297085ca1b4ca921b493d5172ca8a16385ca25481f62278bc217e979e1f48a3a09083823a0819e32d46d31129c767d19f3a23a93f1172c5ca6b19bb66ee85966ea9b5e3418c5a1b4a78a38547777d39f3a29a9da11b9dac66ed9bba1659baa2558d0623a8c5a42846c36b1865f6ed88ea6ea447b6b1822e11e45cb0899cce7329a8271d458f1639ac60849aed12fc56212f4597a3b9ac5163c21a0899bf9146c2266ee450f6c5805a026850e1468e7a163824a86380825a5a5be187a67e10d458f143805a026a512060451b143a84a016450f016809a6c5850e39e965699e84631468a92118a029146ca923c68462808450f626805910ec3e66ec844e6d743e7118844a7d040d303481f50eee67a0e2cf1a7d342fb0b48d9203c8f5a60942d35538f5a555419f6ab9a8629a9a45002db766ee9b5e15c865a411903e3dca0ea002419b1ee862105edaee1189d4d049c21a6ca40ff32e8ede63340c36dd9bb60499aed02dd71250897ce5f1a34e5f24083612857e15e9d55016c05a0209fba7ef8e0e02d80c205e80fe7c8a50a7ed889648e8e827eca0c24ff970627689ba5b6a4d25bd417b02d808204ec09614940ff02d80ca87c8525030c0b60208526025852603f80b70209fba7ef8e0e7b1805a4ad852604c9b86110845e7c89fb612a943a7ea9d323ce85be03080b612c813a1979e369ef827e3a098f67ec413b01680827b180b612c92b66e184427c8845e7ed852604c813a05f40b703088da0209fbe4ad9ec60169b861109f221179fb612a9faa3ce943a0199fba3838d0631785261b88d5605d915a02d85322469fae1fb80f652e9401030c0826e180827ef92b67b1805a1109f221179fb612a9faa3ce943a74c9fba38385260309e3609f8e827ec970e256a29a5bd40c302092b67b1805a1109f221179fb6149813204e818102ddd327ef8e827ec821e25694d68a694c1020c05a149808212c80b60309ae210f8486149808603892b5030c05a02080b60669a0e12c9b1614992b6455937a09d80c23a0a7ba05e96f6744895a7ba419b14980e612c92b622f826e777843e05e80c26b8417b116810f139a021030c52609b8cba96485ee1f440b7016808218c9a0e12c9b164ad852604c884e01e82aa115915674484aa7bf8f3a02d80c2197a7be0438e8263d9ee9043c27e1f440c302092b6016807a0aa8cba12c852604c817e007843502dc08268392b6016807a213845612c91567449ef21498132a4c9dde09f9eea27991aa7b940836c5805a14992b611986e202d817605e8082030a5fe067810e39e8199067d2b6149805a6c586e202d817605e808297f80c21198e82066d3fe18e969612086260e487925b4874a58d970e3bc9346649410f1b8852605d9239030c0821b8852602d817a05da691020c6e214980b605d9b1601692b601e82aa50e80826d19d1208693fe3a08a164fb80fa4e6408350e8cce2369b160ee84566ed9bba6889aee3418c5e35582d216584aa454915a4578f7a265891a6e9908244385324129baa3ce87f61f5808236b8da619887ee067819a0698ca62ba8f761df82fa36e40b76c5805a4ad852604c80c20f99ef20439e9a9429eee9459ee602d8e8210e9ee9043c0c20f99ef66969a5e14980866c580ca96e8e7a0e29eea92e9d122568222043848709b9ddd0f9db1601692b61498132116843e0f99f427d1a5167ce80b63a09f3e10ec8de5ba43e7149805a6c5a4ba1168086032a5ba39ea026753926a6a4a0220e2a01625696ea5bd88de263898a81ea0062ad8b3a8b39c7e888410f043a07a530438b032808609d888d030c05a0309ef61159bb9030c05a01e82aa32e92b650e84866c5852603082d26969ef27ba9b4674489e67b986e621b9b710b4d43a1159aee6eb8596088895a12a9ba63ce8dae21086610aac2aa6d184627bb42ab11684566ec40c3016807a1219b164ad80c20aa9a5a6d19d12118821a1659eee32e86e63b784aa7b88f3a198903e4438dae2548ed221c42ab0aa86e2030805a01e9b164ad845a1159bb26bb859612a9ba63ce96965c38482) (ReplayFast.packedGroup 6 0x1149b86456c8d667d46ab016884237486a9210c0c27ee805a22a915a4a2929a7ed8e8a8379fae2549c9612f88ea17d85fe2109f221f48a6e114a1ee6e1529b45680c233b92733b58ede9ada0de7f08a8a76a9fae495ca6a090515b01688aa03092b61499ec617d85fe4a29f221f4a50a1109fb66e18cfa45648ab030805a495928a96a9f2210396ca3d696c51aac05a36d865e373810a33b909622a989a1aa84bd22ac65e3708dce0428cee4168ebe36d92b622a852549ace2e483e50aa5552074559fa946bc1a24c251571ee9e35420c4426e14fb738b9fb53dbd7767254e1732399f5333c21e74c465f0f283d24ad464b1058e1e16340c3030865e1929a1e0168f4219248ab04c8ed61d6464b030864a197d0725ae464b22a865e030805a32b92aa3338c7a15289621df907e1928a021b88dee34a8f1522ac65e030805a37e88aa41c877e2828d930eca21922ac0c2364805a4808dfa1978cae37c819234992b612f809a4aa854a690863e2c48a0298d882a05d877e866824a22a465f1979a1e19780c20168d8a385979e4aa8f6e41c970e58d8eea54299268fe876e3ad8f3e46991ae41a8696a04a29611396d21e09ff13dbc0c2385865e0168cae3db8c7a1528d5634a86028208ded3dbc05a32b80c2385865e4ad852634a860237b8bca8208ed649a8f365378a91385c9064a286521df465f030865e41c93fe3859695197c05a1978f432078eaa355881e34a84ae008a8453aad2b634a8b5d384d6963d89691197c0c20168dfa1978b0e2f28d9238490724ff8e1718e9655384d20237e8cae152819282089fa20aa4be12f4d933db9695197c90649586421df443b32b8191030c05a381843a082865e15b8dd2081928a3338d9212f809a83584b2198903e83a8e123a2a7aa09d82561f480c218283e5384c05a3338d56364ce0617f86021f48ab23a2a712289a1ee3ed4ab3396989a2ac4ccf4ad908a4ad852617d9155197c43a0168206333865d355d89a12f4c0300c8022044465f355843a081805a4958c023a2a7122838a2683d884219784be9ea82561f48e8e15e465f081928a34a8e1e1438e0236483e63038402023865d300c43a08192564a286321b88f160168e5a10e8206495928a3558e1e96a8e121ee8c01384ccee3b58ede9ada0de4a68a8a16087760904d5710e820601692b61498d2a04c9cb605b8b5e207928a355870a96a807a44f8daf34a8cae33b8cfa044803e3b58ed21d64d571f4826e3854ab3a128295050cdce3af8db62ef910a3d08d563238eaa3b88ab20504d574428f420f28dce36d8bbe51a840229780220508ea636b46ab1aa92c9050ce1e9cc8ba205046d312f825615e41430519206050443b381805a10e8dd635598925e78e121b48e8a28a81164068fb649c84bd3edc5f6180a18e0f9920e1638fb5406d8ca58546d3016843a3558e120fe86d217d8f15384d892016926a58f4d57016843a375810a37489064a286461b8901a0f2881203b93c642087ba0ed93ee0238116492a5129a484023849406032a8c635553ef6ec844e6d785f63a484614f1ce5a626a84a11e501b4ad926a17d8a6e40652bb3968cfa045887110ec05a4ae843a36d881e2d7a5aa1b4a8a699ea6ce0088dfe12f443b4ae989201693c696a86d23a28a0628a811610e963a596964a591964e5cb96411b4e0de6248e5a3b5a84a626847a1b453c74ae989201692b61498132060808696a807a58f52bb01692ba333cdb62078b5e96a910a1ee87961ba8cce4dec3fa1aa8f154aec906495863a4a2cee659452739b38f36118526b4ad852617d81329058079495d69a3d69691479c09a387818204a857946ac19e090447b2b68479457cbb62f48a1e927515b09b8115455c26e01e51530f4801a36b514b1619d4144fd13e10f844e7bb513f7a6845a7d050ff7cf88de7ce50d7309a8dd428c78a105509312c84a1422c5fe1f450831f4860a333507f38f8e4a806507338f8e46808501b0458079405d47a3d6947129ce67a29c46ab373810a0f28cee370905a3b58dae415804212386a9401cb123bc80aa401500f4f38f5a4f150072c4a8760238ef13ffdfea7fd88ea72e4fb71659b5e9509bb13e3c6026f44ccb332a55d3e0cbc2a4a4f7761586e13bce67a8584e1f1479cb5385e5aa01e4e1387f83a1382cc5e02f4dbb0439eed36bcdce0428dc236d9bca1d682ad36ac0321294da7373810a3708db62ef946a6f2905a2979571366c1fe8988415355cd920848d55364dcc61139c75355dd4e1139d21333de661139df5332ca9208699ed15ec57a74a85727484c6b3038e0115ec57a5564adb08c822673048736cc9bae0889aed049c126740450f34a8cbe583405b1439fba7ef8e0e2b68c6a21c89225bda06e2e6805a2c3882e2f893fe0eb968a58d9b86069808e89b9d3121ccada1439fba7ef8e0e21c970531acada1439fba7ef8e0e01696ea3c69fc29b3a0de31a4ca72359b85327c08e97f4c6b7eb88ea7254aeb23a88e67eb995e))) (q (q (ReplayFast.packedGroup 6 0x8378841329c66e5308d3e3298cae47a54c30ce94c29674f7754585123dda0ce250884223783fa34f4f773dd86e1545c682545867a5969639453d14e5808f5a60c840e669565b41ea0d6304a39958ec7ce144868258e55171a086e21448f771f3955d30bcb3e8484a732d0a2c924ede661149b29179c08e29c8115144cc2e04c851224e85e63dd827a09c867666b8c1284e94d60ce4f7730b851204c85e624e833a30ba0a20218132144a3925454c2f30b8d2709e867e3dd4c2f59c80869a4967230b893a447866e14d87b6166a59e349968648b4d273498ca6224965a6534d27480a5ce34956871f385b159ccc2e14d951659bc7ce14f4f5f545833939cc59a5f597d23d797cd30bcda61b84b0b0e29f4524ec68a59b813214499b6062a39205f808624e8e7628d89f219e85e697a8ae2957922e1f387b690d8b0924ed66e1448132062817e027935e39c867a66ba5ea34ca09a24e8b4230b871d48bd22e5f3471f1ed871d59bc7ce59b85363dd566f1a094c753186e1596ca4699d8a49593cf5651e564b17785d652e56472c48115590cc7a152563ba4f86e1530c7ce53048df6818f5a68245e766da66617988dd585d55a585561f9f69989585e022383a025237e666237560f02ea955556ce1a38ba02d0e7e59e556839d55cc7b6254555b1ed85bd553c272021a651486d4ba48697cd349ccae37e8df24808d2688e8549519c53e51997d1545c7ce535ddf66ca844277754c71f39735530e1e6649509b7cf9f82168a01d3cdcf363839ef27d184426ed4f377d29ef61109bb934fcd3e8068e2e8054d3f38e8e428084ca7329a01e383a019329ce2638ea02d1e9d46e19e88da39d89f224687a604d8ca65128852426910e530845e1ed9ef27bd8f367b88d3e1bc54c35f0981606a942d519c7be16a4a7f6dd8a7e6ee44cf7bd84ce7e353f330384313d3dbae6b182166bb45bf3d3a02675385be7fc4bcf56194664e948578649d11212cbce6ee47a703587a5211d3f26d1413704da009167c84680188566ea459b166859d211c8462129bb101cc072328886a6b14f273c99df551bce1280854078059eea1179bad16cddde77d844679945a73288869166c5a6748859a74a45a716c85a67c553fb6d19bb64fcc4ce6dd459f7509f361679f794a6c0c2806526b8099f8616b9d4d457df7a7b884ce7fd514f63c8f5a63a512b10b842a303801e10150ff7339c761689c8122ac5aa1ef8a1d210c84280688aa7324ffb8029cbe1369f7d3d3cf361179bba6bb85be6e94f377bd9d1216f9ee13c9dc3a01c9ddd3c3d16610a842e124a7fe3039fc501ccca23158cd6910807128dca3644a4ef399998de8ae44ff7549bfa13f9d113b2c42a10b803297e4e17999991d384deee1339f8528dca3611184526d14da71f39855329dd52316dd121339d2921acc56117a5f621a4bcf6dda1926bb4b0b5c89d012badb766ee85ae6bb4a7f1689b5d28ddeee6ec84427d0439b2958399287d79a77d45ab28785aa7d2859a7e34a1f7de9ffa1689f3527ac00e10b8eca2c24953a488bbe3d48aba9ac48e78a389fea1e45ab16d85aa7c548e32648f2628e48dfa0b8f4d22ac8e28024567159966d210e6f223988de72f46ab7cf9b5e0879d21143df3e6d79f3a43f884a6788f5a67a41377b984ce7df40c37e084ce7ba4077026a18e06281827d884b204a8d0a4539d31016c05a0309fba01d9fb638b96b901dc0c2693405b016850e3748db601d86aa3a28a060428a1e28a8a360309fba1978842385a0f66f29fae04d9c9612f88ea36696e25a193f206a9d3104dca2a287a0f67eb8dc2281810a4168dd228d9a7269d809a8638182457812a04d8c4e2f3946e36993a1210cdc23749fb64ad852672d813215a81828b3801e0219fae10c9b8644b8852591450f01d86aa3a28a062878a2a28d80c27ee805a143a0f67eb884222a9c9612f88ea18096e24fc9d32069962a0eb9e3522adfba062a18e3a499f5210c0c201d86aa3a28a2a287805a28d8a06143a0f67eb8b0e7ed9fba2109c9612f88ea34a96d63808852329a161210e0f67eb8b0e7ee8c4a381809a86381827d8803204a9d323cd8ef26e184322148a7e7c8450f7ee9fb631292b61499ec6143818a3cd9f226cf84b26e18ca202e964e5929646596841e49a8f0e259480f2bf8a8d1aac0760168e5a86680c27ec9fba6248cee33e880e7eb88de5b5884a6e18206045411f2e6a06901dc0c27ee80767ed8e2e1aa96b901dc84268786aa0308e1222a80765959a3a873992501dc05a1aa80c27ee8e3a7ec807625484bd01dccae31e8cfe21e9fae316883e34aa09e38792ca3fe89ea72584b274c8aea047807522ac842016881e3aa48431aa80c27ee88420168cae22a86aa0309fba1df928a38e9fb24a68c7a33f8b1221e9fae3b5a6b67f093ef76a92572a292554a6d2b61499ec617d85fe7c887d2110827e48e9b85210dfb638b877d1aac0c27ee805a2108dd23af881e3aa86aa7ed801a96aa3ee7c886ea) (ReplayFast.packedGroup 6 0x4509116427865a01d8e1e725805e27940777ee9fb63129f223288e0612f9f624e88076342a4b22b888da4b6465b14992b67b19cb612c88690eec28a0258002004a55e381856e19c86be1969f466d782260ee9c75196c56e02f80ba08684c21809d4e6209d51130c4be9b3809a1008c46a558a4a80840bf15b9bb66ec8ca23128cd602f91126bb904a180865a1309b751afdfba7c89b867ed80ba620467315b92b618086721699b5e0869d21169c6be0869d127539d5213985a51afdbb66d19bb23829aed19cdfba7c89b867ed80ba312920d165c796162c78a1ba450f7ee9b867ed9fae312885201a9879113c5263aa827e99a43ef1e5878a6f4864a15e42b312f858e92c9221063e4b255d40db04987d23e38786105401300080960a28e7a0574003025828a19780127d19f2238f8002057929e0ce9a1e2078eaa31e838242540030049f460a29f2238f9b5e02580023969f3e08c813a33e80da4dea0de0fe8e22143413b7c89f466b8813a7a64003004828a6d780963a0800231e8cfa0638a2683da6b63b58ede3dd418f025828a0049f226d78e82000893a6b7818e12f40037d29f467c88e3e1499ae27a695d61b89aca00088da6744013025828a004815e0ce9a1e3d0415f0ce812f20786ea019c79652e4013025828a04b8e5a004806683783fa3c5989a2ac937a3888842180914d019da4e0048e5a33b8ce6381865e14992b604c8ed63b78ed2454815e1f483a609386ea4848f06019900a452922d019c20a15b867219986e2411884e8318f7e02e80667bca0326de8c6605c82b277040670198f1a7be415f4ad8d2a149813217fa5663aaa43e1c292a61d64013004815e4de93c695743831e586e9057ce5a33e9b867ec80da08a989a72540db50f942e95789aa3739435004ccee14992b604c80123b58ede3b4915295792ba2b9860203687ba0eda56648b83821608a21004c0126e1412f33b8cfa025828a197805a3a0812e057965e289a8aa83d82d29ad8ed63b78a8a09082ce353415f04b8e06025828a05783fa3c5989a6b783ee063c7d6957415f3819fba6e19fbe02e815d04bc28a3a080961978526063812e597825609fa8aa1b987d20e4922e107c7821ba412f0a280960638e8214995d633e8e063b59ade9578ae61ee82fa6ed9b462139bba819812d063c5264ad81323a09b867b18012289818e05b8f9d0e2db160e29fb90fbdbb66ee85961628caa3419b2a19687ba40f9ba6443a04d057c15e48140671398066317a5528858ff608c90426c79fed063dfba3179fbe3a08a26095818e74c84b25cfa571004dfba7b18c5e01980ba1498e06004809e7eb91567ea815e7ef8e5a7ec91b242990020fb415f3418f3a16d886d004dfba7b18c5e02e9a7269d85264ad8132381818205f88da12c815e9548d022ff8d063fc90021079fbe84690a63968cae1069fb215b8f1a46c8eaa7f09fae31c890e24b80121c19fa61af9fa904ec06688240970a2813a0259f22113913e2358b09113c13aa12828a0259a6e69a813a1499e9a021907a031409704e828a02588761138ca644f48777ee9fb6456a509025c13aa128095121d476687888d025c13a0a285269658086025843e69684860314097149808669c8096031ced23b780c621d811504ec13a0a2805a3619f467c89b5e38f807a0f98c7a9ad9da23b78ed683794ca3d7493b0ee9f45112d2b2113844a6ec438b3839fbd04eca420a2813a7d1893a0e285267a6907b09ba889290c28a04e9f226d7907a01e43bb02683b904ec93a0a28d8604e844e2908e8a0a19e65290cd86a12828a24e8d8604e843e121852504eca4204e4d870a28452237493b24e8d867d190826d7838b2358389420c28a3619f2224e907b0f98c7a9ad8ed63b7a0de3ddc7763d7ca8a0904f371ee82ad361c93a0a284520238d8611388d6837a8460458106801a02a2c492ce4959dbd361c45202388d67f0a0de04581067eb8b124b393ed114c452113844a6ec8c7a3b78ed69ada0de6ef9b0e4959ba9114db861149fb631e9271329e0222358a4b3c6a029290d15a7ee493b0a285264ad81322909f2224e8079290c28a14992b604c88de24ec0860608a6e04548df01e90827b1428b4478289229e51237f45130238ebe591968d10ec79607f428b5458ca60ce843a1f385120a2811622485b22358ae5144cf5e1f3833a144893a77d451383787ce31e8ed69ad8fea38e443b545833a32985121f388de10e828a640a51258588a619b9202a0885b1229e62a7a5856510ec33a1f388de361867e19b8a4a290a86e10e882a837a85e22980a23b58a8a38ed13a0904d87361867610e907a0fe9202585443b1598a3610e8f35361c68e361a0de0fea2a1361c5661748f35237cd861b8867e19b88dd361cd3e70e48df96788de3619925237c77e23781522234d3f1df815a2374ca754585123dd8ca647a8d3e38e85125458f76329866e83788424534e3b7d18e3a7cf4d3f5458f761448ca634f91eb837894134fc8de)) (q (ReplayFast.packedGroup 6 0x26a67a8d9856e0d8821a0cea0d612ca5d23c5a0de367805a23684862a4817a0a2415f000815e026818e99f842d063c15e0fb80c2000818e1e48f521888cc29d9418f057809a0fb80c20e2821a000888e3278402303a76618887ba049415f030821a000818e05742b75ff82a9063c18e68e8001063c0c24ad8132086800217c85ee37787d2063815f8d9815e0aac2aa7b19b861179fb5086c0c200082b60e8821a0ad80c2000839e3a387d2626a7a90a2c28a6e1421b00082b6030821a0e8e4fe12f421b00082b632f842e00080c20ad83a20fb809a99e8dd20d883c23a28e0697480ca1308d9e12c88da2468a920a28462332417b08681790f0c0020ada4fe0e880c235543a300082b6030839f93f92b50adc0c20008e7a0ada5c2007a8450adc0c23a08e7a00085264ad82b609f84aa1f442b70308e7a0009a3a0308e7a00092b650e8dde149813217b87d2063c3ce3b48ede003a5c20ed801e03783a22d58f8104ddec66e19fae40b9fae2149fb5036c8720639b85025c0966ca405f0178f4d030c002030a4fe04d80da0ad8002030a8ca585800203083fe17197fe3c3839d0adc00203085c668e41371a080d9048cc0e3048daa10c40db00080c21718ec9030c00214782b619f80da00080c27e281360ad850e732812280884b280b83c25ff857a6ed43c3343856e17583c23e19ff50adc00214780c2000856644a80da7e2a02e343850e58586e20308002159a0ce3fea02204d9cca048856e1759cd61bc916e45a8532253847e1b586de24291620ad8f5280c974e4918d3d04dc68204d40db000851e036867e00080c2159912a19d80d904ee55a5a340db000850e036813a14d866e15ee5a600080c2585848a1ed8952223413b00080c21598c9e14d80da12c850e58580020309bb26b1857a9699bba2128aea40c94765a58f7a04e457b15b85d6176857914dc682036413b054895d036c50e585800203085661b88c9e03681361a385da04e848b1f3809504ed64a22341370308002159867a44a40c3000851e03081361a085367bc800204ea022057845e9809bb504ec136122800104de4ea53140c3000851e34980c214da4e9030c0029808002143813a58580c2057866e12c87b696985be51d857a03b9591030c13a1b880c298093f9030c6e238496161a386e21338d0606288da15b85d6176915e03086f22aa916e04d8532512413b1a2868219e818a04e859632f84c210c413b04ea13a00c93f1165ce76285954e1a086e21a287a621145871619b29163dd020879e61161d0da799457b6dd9bb22129bba6e98d0a3e1451f177a5a9143c00236986e2122c66e68e40c31338c5a030a7ba0878489130c01ea5b441b1638f6d0fbc132147a3910eecaf220242fb0908ba26a28b650acc7f684d9ac648c9ccd0a2dfba7d89fb67eb8c4a3429985063ccce7ec41270499e35050c852a4d944904ec5368e440db6b184da6dd409770e820e740405f0179cc20839d49017c22a0879bf9004c586841923d000c28a19780960008012036805a4a7815e017813a0ce881e3aa808e47886e904ec15e017833a20785123aa40db0048002025828a057833a687881ea128ea902ed07e33c9fb9004c0020a280ba3a28e7a004828609d8a2628387d212f85269528d2a17f81420238c6a10040130a280ba39e8e8a00080da1448011036c0962ca40bb0a2800202e80daa12813a14992b63aa808604c826e1f4870a36b413ba1285264ad826e42240db01d800102fc57a4e840bb000828a3a0807609da84a149407733e811501ac6e63f9406316587d1004cdd21498eaa11388e61e287a20ed87d1000c0960a28002004805a5fd405f6878339016d0723ed9fb9004c01200080960a28e063a2805e082a712289806a01d806248b805a1b49f466d79f4204e8e1e83d9c767ce885223a9811018c81e0e09109016c28a02580020048e06017820a9c48e8a289806a01d8a0e01682d248b8572161858202ea0f602f86d234a8e1e3808c0e4b2a6b612c866a41185324538ffe1fb87ba01882ce79787f279940bf6dd8e1e1b0914d02ec526095827e74040777c89b867ed850e328a0f6196406b000828a3a2805e289a71208280960048e0615b86be1999046451806a6d79f4204e8cde83d88527ce406b15b86664118f7283180be44680ba808841a2fb807683d84c28018602863806a7538f8a73140777bb8dba954405f0a2809600080123a28e0601680da687881e3aaa0de01d97b60639f466d79f427ce88523379142427944a01788da4799c75063c99615c8582063864a0fb9f79063d43e50a939e83f832e3bba65901dce0601d86bd036c28a0258002004a55e0ee922e01d80da6d782260869c76748a4b29128d9e29b82f9036ce8a15c85821698672089818e38780da0ac9cb9063c57a785818e7de467316185723a2a0666dd9aee06380d9169c58218d8e8a38192b61698d2a036a4b20638e028199ee27fc8c9a21a40773819fba7c89b867ed8ca23128cd6) (ReplayFast.packedGroup 6 0x7989160a18ed63fa82dea238889079c00200281ce01d846e14c857a0cea59631b83c23b5838a949a7ce221809233f81e694b88190e2c77e3fa889e0b78776532843e7ff40c3000800a073807611b853215e833a112923a0ce83c2030888e08b838a2258ed602280920ef9ffe227457b000800a01d8c6e9a6453304c852e021851a05f446f01d800231b846e002425f08b8212752407700283d20008d1e399898231b81ce39a853235aa51601d8ce631090b233e8c023b78ed6097825a0e987ba18984ae3c18e9e1a9934a2a282427ff877638d86e6402920a10fc43e767425f14b87d20a6825e82e870a1c08e9d14ed8323d6982914cc076000800a39a81ce1468cfa300451b347a15e0c8977e1f4407701d81cd112dc9671d843e71641cf073853a01e83390aeda5a69c84e268f41cf14e807a000800a3818e6633981ce12c852e114a55e0a883a61ee86ea4e1922e402851a81985327cd41cf002853a01e800239989820f48d1e3398c6e31090b229686e2112847a0a88d8268d82960e9813e0c89b1aa0081ce3b58ede3e582ba3a7444b1b8800a0008e662608ce62968c6e34783d215ea55e11284521f4a66e3c1a48e8348bc20ed457b3998e0606284520ac93d6056943114ec00231b800a3478e6a1458d7514cdb4e1609ff9146df227ef85b67ea4453114851a7ec8ada6eb451b08a822e6e1447b142a60a8cea6120938625114dc962b69ac5112cd1e8cea15e04f841904ac51a15e400b04a800200280a3023a69d002dade00280a216f83fb0f98339028c0a2002800204a8c860cea6b63b58ede8378a8a1148241086c41e0f0888d028c00204a853a0fe400b000812a32183ca00294ba8ae954a1e58b3e3458ef625c8c42a2a8449002c00204aa3aa381821a082868a11d84b2028800a0f99f227d89fbe6e190e272540a3000821a04a868a11d8d6a8ea8e6633e82a283da69e0288ed63b787ba2a2861a16a8242114922d086c00204aa3aa16585be0f9a55e14c922e11e821916fc00204a85a714e8475165c00204aa3aa3218e6a399841e957a6b63b58ede8378a8a5248453114877504ec08e04e458f0238c860f2840695695ae5a3444b172918285843e711283e67c8457b7ef8e1a7ed451b38a8e46809400b0f9800a0ac43e711283e511fc51a73343e70f99b5d002c66a00290463dc847e7d29f8e809857244645377049cbe29a9cd111fd5625ef447b43f822629f441f11e9b86725822a7ec42b372582b271d43ef05d971a1b843c30f08e263929fbd0f0dfb238aa01d0e8cf620f0434f9678f56968417b3908e26809415f477a01504bcd1a42d412b0e8812e04a83a20fb92c2057834e48b415f187861a075841d04ac3ee4b083a2000815e05e91fa02f85aa04a833a8ae87962d681fea0a838f24995ed05ec15e0fb92c20e8861a1e4930605e87ba0e3a5be87c438f11f9e6e38a9e3505ed2c200086e206292c224984b605e98461938e267ef417b27889da60fa4d2608415f0fb92c20e8800214d857a359858e3cb8bbea4894ba0578ebe1e589725ed80be426812a05ea47207f89760e385ca2b7458f0008d6a48b80be16a821a2c8838636786b915ec3a20fb92c214d80021b8857a52e815e1e584b62499a661ae80be5ed457b48b86e2086863695745370fb83a214cc61a1e0856e0e486e911fc4b279b9b2a77d9b4e78d43ef0e883ee1a2867622a91f90fbc3a20fb847e14c868e51987b616a921914cc66e1b8850f1f383fd12adeee73184ca7e144877b89f7a1329cb911fc00211f892665b447f0e883ee00085421a392a211384631f39e61113c44e611943e26f89d6277983a60aa7d2607444f11389e24bb444f273944260f89da9f498210fbc3a219e87ce1ed94ba79b9e5a75b9df50e8c3a24b0807a0fb83a24b0807a02180ba965838a0319a6a10f9a590e8c3a219f86e21f394d609c83ffa549c390e8d6860e887ce1ed94ba5358116224a7da6629e623899e6d0f0d4d23d594cd0e8c3a24b0807a0f083ef09ba88a77743c30e880ba01d80790e8c00239a96850e2c0ba01ea59669c80c50d3c0be0938a1d086df227d885a27ef417b3818e6633ea01e7cf9f828a397626eb415f8ae8ef62658e862608cfa4a386b5030dfb20d39f3d02ed13e7c8a50a7ed407b237807a7c8405b1639b29000c002030821a057817a0e8838a01680ba31e854a280989a22084bd0e8c3a2687800296a9add0a9cc8e99e8edaa03801e00984360c28c260a98b3246041b796a8081063dfbe7d89d327ec895a06d417b057821a03080024ad818e0e280ba05e85f6113418f03085264ad813200083a2687881e37f818d0e8c21a587428b6ac80fd063cebe4ad94ba8aea7fe17b8efa2d7415f030800205784be063828a0e7e4fe99991650a2da1e063c0c2000815e149818e10b842a303801e100418f030821a000815e12f817a0e2852615b848617c8c9e106417b32f85f606440830209051057c002057a5aa68780c2057800217d92b6)))) (q (q (q (ReplayFast.packedGroup 6 0x3938e5634484520f980a24b091c20338d9a9518d666f240cf01d800a01e8dd20188dce50d943e0008e523938e56033881e93640cf38184b235a86ca03340a3000800a01e8e5201880763f68dce37483ca32182ae10e8002321800a01e8e5639383e6394845201880763748d1250880be14892c9018c076002807a0008e4e3958062028a3aa092826e02e818746d858a1f440a3018807a01d80020028e52395818609680a20e24187018807a01d80020028e523f68dd23958d120a681864b083d207382921288c021cf8aba2b4a35e6f241cf39592c20f48e523f68d663cd4187000800a01e8e52395829a01d8fda061406307381e60938076002807a0008e5639383e601841e701d800a01e80023958e4e0f98e520a783a620786e9073c002002807a39580763948fda0a582a206192c20f4a5461058d661e28de5061c3ca3218f35033dfb2752a0169509f3d031cd12859817644c40872ad8ad2948407b01e911e01d407b06180762ef800a00081ce0e082b20b883a224c807a87c8086033803a2d380c501ec07a86880da0fb81e62289926554984660882f62dda3ad0fbcd1232b901237d897e0de43a300281ce0b882b206180764b083a220788a50e8c07a114a1a10b8c2b20e081ce06180760008c868ea91a29ad8ebe100a0de023879e107949251680be0b89fe63ab8ef68fb42b30e081ce061807600280020ac83a20e2a60a0fb438b0e292c10e8d6fe01d42b307380760008c868ea8ebe0ac840202382a10e2c7d242882990e0c1ce000800a097838207980ba5fd4383344a1650b8dffe1dd85727df9da629a9f910acc7ba3d2425f3448c8635c41cf0618076000800a344881e073825e0b88916249838237d8a463038b12a1d82b2144a51237f97b10e0c92625ea07e04583e6106a1a10b8d5ee000425f01d81ce06180020028d1209789f637d8c0e207910a0ac8381097c186000800a344825e9a58df5097c076073881e000800a344897a35c8c8602e96fe46d86e9073c186000800a3448c6e32b8df625e910648d40a734483ca32180a5061da1e01d415f0e8888d01dc0020738c86a0880020028076057818607383fa344936a32b901237b81de07a897e25e924a8378379073c186057807600280020738d124da8cae1848dee1f481de094c1ee0ed418701d81860ce41e70798e4a3909fb5079dfb2391a015061c0020798c86061815e0ac41e7061815e07941cf02e8339061c076000800a3448c6e32b90124418ded057c0020579b36061826609485a619f83fe1b8418700280760008d1205785ea37c8dfa20ca8d6073868e169809228d966d024c1169a48b120248899057c076000800a344815e19f867637e8df220ca0e2200415f000807607385a65a1815e14587b619b8e71057c15e01d800200285a61b8868e174850d057c07600081ce16996864c185421a3844e061800a00085421a3856e0578d7a320a2a2118415f2368932249a0026eb815e1aa41879448542021818624c892603341cf01d80020028d1231b936a32b901237ba7d235c4017005825e0734077000800a39580763598e4e2ca82b302ea8220f9407700080764e580020028e5639381e702e8b29033c11687c8b12033889901dc0020028e4e39583e62ca406b2c18ea63b840331f787e226140170799bf9002c002002801699980324a8a0b900cc07601a800a0058002347a6660b882b2148803204a80ba4a897d100cc07601a8dde0ac800a0008d1e005a6660b885220f4a2ba4a8a6a612b91fa00c802204480790acc00a00582b2000800a347801699983d201d82e23598dde9328796148838a02e86e90e2cddea2a42e399b879212842b33bc85fa52e42930c8a3522c541cf74c82167ec407700580020028d1e145a6664a884a1005c0020028016468807607380ba0058339079dc960889cc1073c00a000801601d91a21f385b20ce40971f38095005c00a0009f7207380020058d6a1b880763a189267298a1628980ba381800a9578116106813e0c8856e4a2814e7168c560e241cf1a2800a000801635a81ce19ea5120c840737eb84e27b9401701d81e602e8e86381800a000801612c852e01c82920a18f26799429301d80ba000800a14b84b20ac829209a87d217e871a48b42930a486e61ee862648b40730008016002852e12c807607980ba14e8e069578072045883e0b881524a242e302e9c9671d9c5a73187f6336407302e82b211f80720899b4e71d40736d19b5e01c9bb10acc0ba7c89ec601c9fb5005c07607980ba14e8e86381800200286e2005820a11e8a324a2815a0ac8c02146401701d81e602e80020028d1e3608c7e3208c461b8853a381a55e055818a72992c67259cce71d9c5a72f86361dea9560e2801602c8106450808a47682e10e2dc765839ac5079c0020028d1e1458d8239b91961a28116073c00a0009b3639b80763478a36957867a66b805d01dc00a01d9f7200040c33d5998d01dc00200281ce01d846e14c857a0ce80c2) (ReplayFast.packedGroup 6 0x16140632ae9301005c05e0028012005807a0188e8626580020328dde16380a20398d3610d8c0e3088c26330811687c81068368b1221f8a164b0808a3b88d82a09a80e1208b322daa6ca0bb8b2a02c80768c8997264f996222d888a0cb928102cd00e0fc9495028c07a03294ba3af85ee04ea1f24b0407b032a5d1018c00a00580ca017801200084363038c223098cc204581062c4808a3b8a7ea35c401701780160188e86004800201e8926028852e06240a3018954a004805e000807a8ea82aa9578126005819901ec00a0038062552805e0058e860048002106a55e0aa8c869ad9f7211da0de1888d6a238878e1ee8b3a0a9a61a38e4073106a3aa0aa4063017800201c8062106407300592a2004815d005c05e004800a0008cbe0058e5237480da002800210d801e9a782aa9574017000805e00580638ea82aa00480020cea1a20e380d9005c00a17d8002344801210692c23218016057405f000805e3938dde3998e6a381800a15b80120f3a8aa970a5ba02c80da95780628ea807a1304063017800a0f380023938ddea2a801239a8e6696e80da957a5c20078c6e01886e210182ba0a24063017800a0f380023938ddea2a801239a8e6696e80da957a5c20078cba3578a5e0a2a69e000405f002a5ba000806219b8d7e0028cba59280120578c6e33f807201789320314073000806219b8d7e002964a004815e2498095018c0020028cba31b80120f3a5c296e803e0188a9a01c80da057407300283ce0008c6e32ea5c200f80622a6a5ba004815e106892604b8d71018e5c200f8cba31b8cfe2c483ce3448b4e95b90b2a254013004868a000800a01c80120a082720189a3a09e8542147a60a8ea800e10b841220088da16180a103fc59e67f40a347e926a2ba81e60928141018c676004c00201ca3aa0048062028a60a02080fe3a1827609f82aa061922d03fc0a268e8009028c01255280a200080728ea80120188e8609d82aa09fa6120dc86e9028c00a96e800a32e843602c80120008e6615b80624848e0601ca3aa08283ce028807a6ac98866b68a5e03f407b12c852e063866240fa0ea212845601e40a3004800a01c9212018820a4a282d20008cfa3998cba15ba3aa10d80a20448d5a621411332e84360008c6e0f38c422978d823b580fe4b397ae69240a302c801e12c8d6a14b881606380a21954063002a5aa002860a0048dd20008e4e01ca3aa1f4826e0aa8b29004c00201ca3aa0028012982806200480df96a8009018c08247e9a3a0ad401300080720048062999879269f40cf0f38cba31ba6a633f40630188009004c00201ca3aa00280120ce8d7e05c892624c80ce0aa80ca956800e2268111033ccba31b8cfe96e80c70038379004c00201ca3aa002817614b833a9a5843600d80ca03782aa8fd8c6e33f80c685986223468d161e08012059834a2c4816e05d887a3b582d62a291aa0be40bb12a829a11797fe2ba40a73088d8101cc292029800a1a280720a88292029868a000800a01c80ce3a18a2602e84764b08d1e0488d8102ec292029868a000800a01c80ce3a18a2628c84b2097829e08297fe10a98960aa801e02c83a61ee900a8c481367fc80ba7fa425f378a7dd033ccba399978901cc292552825e1b882921a280a600280020a58e8628984764b09ca634785ee36087d2320828601c82aa033853a0569289097c292029868a000800a0a58e860979f7217b84821f483a60a182aa1ba42971a28e6696e82950a4c292002800219f86761f386e211d8eca0ff429b7bd9d1216b9ead0a4c0a6002829a0a482a325487ba62542930a680a60a480090a7cd1e1488c864b2429310b9a3a5ff842a6258c0e04a801e0e984020a499250a6c0a64a880a600280020ce825e468829a3038c6e10d80ca0aa429b0ce829a0a7812a587429f32e8cfe96e8a19097d2c2188825ea14429b35fa68a9a584360078036032a7de9a7842631b82a90a4c2960aa899661398465959726554876e4c7425f1ee9451029c00a0008cbe0298e56394a5b60a540a7002851e002a4fe4b08cbe0008e8e09780a681f89f64498295097c00209792c1092c17a386a01d079e00e75185ae7df41cf74a84ca74440cf7259bfa6b18c5273340bb7fe9d423149ba501cc07272f40a3411903e831a0ea01e83ea8039d468649f7d01edef62159ead01dd5ba3d695b1018c60a442401732f83ce37a99a1004c7ba0a7400b000800a01d807a3748dce018801600480a23598d6225a40a301d800a01e8dce37480120008e5201881fea308fda3708d129314013002800201e8e4e39580a202e8076374801698280623738e5238180be50897ce5f189ba7ec9d4a80584b60049f3d028c076002807a00080160188e523f68dc22ef8d120f28c86026854e51a905a3608a5e24da965005c06201d800a01e8dce374800239580a207392c249b8002002807a39581ce4b08e4e02e8e5200580cd073c07601e80a201885e5028c06201e8076000800a3948fda3738dd2)) (q (ReplayFast.packedGroup 6 0x54740b302b806e02580721ca87c6313910202c80ca8ec95e9032c0961ca807201b80ae1f18c4e440952602cc2420548aee0b383523f38fc202ca3b205e999902cd7728f6971d02bc06e03980ae1f18c4e09080b256940b717886a102cc072039872a03c80b25d640af02580e6652406f039806e02b87c60668c4e090a21a02d80ca28280d75ae98e25ab40b702580b602bc06e08193e101bc0ae03580ae1f18072039910253e94da04a806e53f412b02594f602bc1e6039807202587c6313824244082265b5962a26c96e101be2fe43490de4308fee01b9362538874253c409702580ae3d5812a25893c902bcf5602b812e0548b92025812a1ca816604a807254b412f3d5809604a80e657e40af0258f5604a9509025cf56025812a2589499025c09602b8b8e04a80721ca81523d581665da40ff8668241025c12a25880ca3d58072258812a02b87c623ea0aa2da8eea03980961d0918a062929206786e1025d6365bd80965b440af1ca80e601c812a02b87c631382423d5979605e992502bc12a039819901cc0ae01c95b902bc0720eba0aa2d08c4e09080ae03f89622f79732900811265699922689979044d6de5be970e36590ad03fc3ae313824203f807202b80e60b7812e52740ff01c96bd02bc072039996901cc0725cc818603f807202b874619f83ae5cc8bde2588c4e0908f566498eb60bd99562ab997502bc3ae31382de02b40ff01c97320398f5665940af01c8bde04289620eba0aa2d08b3e313a9022c380e61d0a42a2b3878609582622f9872687798d602b407301c93aa01c8f565268eea0398b0e0eb8c4e090a0aa0868072078948a0b78aee0b38bae2938b6aa40973a04494868e990e603f8eb60bd90fa209948d03fd4a603f94a1044c7421e1818a1b8815a3549c167078f3a3949c2101cc07204481873d595b5044c1e208683ae313824203982de04b825101cc1e208683ae82a8c4e0908a4e2da8b0e039973a0b78eea096812e01c874256887ea56a8112567407303983ae31382420788b0e5ce82dea408996086825a04b818a1d186e290a878606587c204580723ce95aa01b9186904412f054872a0b3824a0d4818604b425b03995a60eb8c4e0b781e2086824203982530b3994a03c87b1092c18a63f86e108bcf5657e421b0eba13e0868f56526422b3d594bd086e90227e83ae84f81e282a8c4e0908b6a03982de3ba8f5653299660548a4e1caa3fe0d4818a65d8fc61d08baa0cb9941078c1e64f883ae3138b0e5ce821a078824253a82272bb8bae29396a65a796ae1fa82f603c8eb642e421b0eba13e079cf565ae41e303996a9067dc4605580c9066cf565ba418f6d4a7063a241873a88fce29e8a75059c32a0d78fc6080a30a059417b1dba4ad059cf56649416343288f5057c0ee53741432668baa42f88f104ec8b623b41376648a0665e412f0b39d9a8ff8f1a1549d91044c32e044412b1f1a13d048c32a31841132ea90be9be40ff0cb8ba9039cb9a4cf40df4f38f564f240db54380d73d59509033d402032cf564ff40c73d5979102ed6de02dcf565b6405b0bd805902cc32a0bc80a72bb957a0b38311028c9be1a740970cc8bb1020e92e711407b03e892901cde3a70f82266cb405f90b81e1016c2ce4dd4017075a785004c22208b9ab5002c22a6fd4003002801200085da969400300280129698002002801217c80d6016825a492a3664b04003002801296980120028016000a3aa18180d60f3a7669708c0e30a82aa1838b29005c00a004800217c92c2017805a0d880d69d9a5c211d90063a18d6a09a8015017c00201c805e8ea800a00486060d880d652ea5c20aa833901cc00a9698011017c01200285f24b0800232186069ad805e016836203594ba9d9a5c208684769a7a0de3088c269a5812a47580269fe8902247879e2278716460819e6a28f0a0df8b65017c00a004805a0d8826a09383c2260a5a6004800a0f3800217c86064b08c86183961d016d2621f440170948a39004c00a00480165ff40130028002017807201e8012005957239b805a020408b30380a5016c7ce0164083957901639a86821b88eca2ba926a020845e8ea8299020d12a02e4073017807a005801200280021a3854214595720d3815e1228ae9017c07a3778016004800a0f38002017808a254a8aa1d28096106807298280821e592ae27a8b0602d409701e805e0028002004801602283ce377a8aa3a189960e792ae0208b122c1945e51c93a62f394922e090e9022c08a10680da9828e66020807248b408b9579016020829e68e82a9017c07a3778016004800a000805e0e7a2ba02080ce47e812a01c9475017c34e017815d01ec016037405f106a60a0204017005805e01ea602002407b00280160178002058866e1b885c6143405f005866e19e800a177805e004800235f808a2448926262800219e866e35f892624c88a28ea800a177964a01e833a501817a67c80fd022c01619e800a004964a025815d01ee3aa4c187ce) (ReplayFast.packedGroup 6 0x3ac82ca0b18fc241a996a2cb831e01d86c5096c81e22241cb548876a546419f1d9840ea1341771d0848289987160d0a11505acaf68a441539c898d903ac0e61c58e92155a116915893254040e7837a7f699e8a82009a1166f540c7120a4823a491829d18176093a5c9025c40e1d9a0f901dc0ea0f188ba417406b0eda611013c06a4428bc60cc806a01381da5d4910a1d2801a3af9a1e0ca80c68b580764c79932267993501dd58257381ca574406b0b88f5a56e804e3d6996a2bd91c60b58bc61cd80021d1a7da1a08f5a0c0804e65a80960a48d6628c8cfa3a182a201a8af647184b2076a91e64a807636f8cbe1ea87c61ba8b1a62f40970bc992a65687520ee4077527932e4c9992a1b887520bf829a0ee9959013c1da0a8809601d804e031cf62650409702582a2076804e01dc0c60828bc60398075025c7362f180023d680969f540c705480c60a881da0b5804f4f6801a3afa2d601340c72f182ba35a86820a88b9e2898176474819e031816a6228c2e25188062d188c65118b06837855e0f495961a690b29228e9d054c1523d899421cd8f623d682a240e93da64982fe1d495b64c699920db931e3af801a3d182c25eb83de3a9995637689aa65d41530a88b9e0768f5a3d8815250691ba46f941e40e8351054cf623d682a22e781da2de81521d181760be8d6a474988a9ed87fa2f1804e1ba95325de97924cd97a1054cf5a0a881da2f1828a000873605497865528259013dade3708ebe40e8bbe2e7835200e804e2c0830a0f7883a0e643536b78b0659da48a41542a30a8881e0a882422f18076076834e0d482f20ca8bd90d3cf5a207976d0cec81e9f6433752ba18251e42a30ce82a20cd910a090834e56783533c79bd90cec2a20b8433707697510a8c336090833a442874a0d382a20b390850d3cbc60c4433b0cd82421cd8f5a56e92f664a43370c0910a2f183331cd83131ea80010c0c1da3d6976d0bec1da5da42e33d699450b5cf5a527405f1e3805d0aec7460a241db64481d9078d7ee07841db3d682ba0768b7a64a80930bd949e9f68bc62ca80ee43a8b728eb899626e996a656997a2c48cfa81f882a02440e73d68af62de8bc69f6994652791c61cd996a00087461a08d6a29b995a03c917244885e2878944e03982c20528b9e1e7a7b61f9a27a65e42d312389d1098c2722c18a560cf8bc22e7903a6178a8692192ce2c083020988f950aed9120adcbc601d41db64481d90a4ccfa9c441db9f683a62f08bc6076a63a46797aa2af8aca1b8a6b22ca8f5a64a98be10386320a441db9f68bc601d83a6071810a2de8f5a64a994665e93261cd80021d187aa2caa1de4cd810265641c728381da2b5830207141db0768f920cd42b33ad876aa3e42a704d82410a8c736567429f61a89d10a6c68628c8cfa01a8d5e3a2425b47487fa09641b71a18d6a09697ea28981761588cfa6bd40bf06d80bd0a5c40e1da9f250a4c3a61a29df104dc3a61e3a3f604da4010a2d24200042531908251057c20a05742879aa9279018c67a01840c71a180c509ecb96203427701b979d01aceba01a427330f958909bc06e43d426b1d58409098cac6582425f34a8759096c68635b42572e4a4a1094c65254d424b969842a0c1a24508ad6121da9591089cdfa584959255496063689f51086c73a00041e31cb8001072c99e151419f35a81762898a7105ecd6a5ac97ea28981c9040c68605b8101059ca263a08e863399ad9040ca3204041533d89781050ddae7f38a6a7f7413b1d4934504dcb422af86ed04be4da38540930248c09039ca960cb98ed031ca2661c40b33548b8a3ca406337487922528dd29f88792208860e2cf806101bc09601b40af068864274f40971ea910901cc0f6217406f039872a01b80961f1a21a313824202b996a01c80c602ca7ee28280cb65e852a26b961102cc72a02580e601b87c602b996a313824201c80c688693ce0ca81528eca1ba04d8fd235090c6271407301c806e5db40af01b80ae258995902bc0e602587c601b80721ca996a5db949e8ec997a23e9959025d6be01bc72a01b80b21f1a21a3138242032832a02580c63ba8f5602ba7ee282812e1b88742581813a650412f1fa8a4e2e3815a050997502bc06e1ca8f5602c87c63138242032809603180ae2c3812e5ce93c904bceea1ca80c60ca812e1b887424ef813a520412f1fa8a4e2e3815a050948d025c7c602b8096521a7ee3d59955032c7c601c80ca9fb8f565da40cb01c80ae50340c70ca86f902cc0ae01b80e61ca80b2031822aa4382421bd822d031c0ca02cc0ae039820652240af01b872a03180ae05489ca02c832a86e8fce3f48a7a43187c631382421fa8b7e3c688f502cc0c602b806e02c80721ca87c63138242284812b3d5952d032c0720398f565e540c702c806e02580721ca80ca05480c62e38165031c0c65e340cb02c80960398f5667940b301b872a02b87c644080b20caa3b2318991902cc72a01b80ae02c87c631382422848072))) (q (q (ReplayFast.packedGroup 6 0x39c1fe77c9cfe1038955034c00e0138073442888900dc00e00d87aa1f180d201c910a6629e3a3d5874d036d7063d59709034c7aa033c04e03340370038036024c07e5ad4037000804e00d80ce1ee8092006a2ba034a5aa3b59df27908f6611188d677540d33c79e4d033d10a024cf621df407f91d800100dc03601f40730249472194990900dc63e19493dd003c03600380721e08742120a482a4440371d080721e084821c5a48219b800e2eda0aa2c3a22a0eb80ea03380362f28a0625e80e6036403729881f600d80d1036d38699c8c0e3098cba3b0a8d9033ca62188861632fa5d2a25803700da94501cc07200383ae46783062afa42a9098ace1e1833e1d080ce1a0867e2f88bea2cf9bd6920a0ae5e989fa3b8871e3058c2633f40cf01c800e0eba40502bcd4202b4073003874201c867ea4383b2090a66a033820640292aa05a80da9eb818d036d53e55595124b49551033c742003807219f83b299aa90e09080ce88682068a78a0a28b87d21d280da9eb975e5d5976a2689759037d79203e8865036e29e036819a03596a5036c1125bb40cf1d0800e01c867e0eca66aa438242033a21a081a29e282812a56695ba0ca80da3d59591036ceea0bf917a3d5906657e89c258140cf08180d901cc00e01c87ba1f3881e033900a54e80de054942606780f60609715067c81e40294262c38742039a06e060818f5ca8f565c941830bca3e63f88fc26e897e1054c2429eb9715037d63e033c00e2ed80722c3829a20787ce1ee874203780ce62480f6045818209082de05d82ce06380ee0c381526c3418f50382ce2bb818e9eb41831d0818105dd3e2588969e59ea3365af40cf037800e2ed80722c3829a1d087ba20787ce05d80e609082de03382ce06780ee08a830e76a81533ef8ce23c78a75039c0ea2e5815283780e640a4177037800e2ed80722c3829a20787ce1ee874281b8b9a830811605d82420b780ce0b3819e03b822a6c2419f0b38aee096940e063c32a8658fba08083368c28075033c262033417740e962e44b815e3b59029037c00e2ed80722c3829a1f387ba1d080de62480f60458176060cb968668a8e094856905dc00e01c87ba1f3874203780f620782425478bb62c3829a4ea82de6248116060819e281a22a063a4821488e8aa119fe605d419f0a682de04593aa07f8182837817705d81ca56191ae0929d35060c19e05dc63a55f40f76248b0e20787429de9bc66318a2a33e8b969208d221268e8612495ae22c90d638040974e694ee536809653940df2ed8b0e0a6881e03680de05d82ba06082c604580f66e295ba04a876e1dc989d03dc0f657995f24c29586092823d072db8e6d69b0a570840e482419f0a6a11e44b8ed656e819e07242c78b8a6e6820927e6f591ee1ac42bb2ed8b0e0a68bca060429b10b9a3a9ac8c0e3b0a80e3b84253399912d067e11e067824b56180f61d995bd067db863c79b9905dc25218e9591057c91668a40cf4f593d24f993de06793fd01cc00e2eda21a313a0aa2078b0e8a782422cd82de9ac80ce1d287b60928072057a13e045817655f959a8719539057c15e0b3a7ae75f971608ac65218e98b9057c15e05a9552544823e551415f2eda6b208a94ca6499a2e564407331382de090a29e0a4a13e440811640680720579b066c9863a482407353694fa53d94fe4fd80710a4c0da58f82632bb969e59e8b1e5af424b1d28c4e090a29e4f8825a84f910209293ce4e993be4ee93ae5cb93b5096c0de092e7ae50340cf0b782421d0a4821f485161a0853e033824a0b39d823c89d91092c22608acf5656e4227532992608a9d85060d5ba3d58226649412b04a9531033c18203380da03b9b2a3c89b39060c2de04588924be90225ae92fe482852a1dc962105dc2ce9eb930a6c1416b5c4a7ae54d40eb0d180420b440c730586b1024c63a18f94cd01dd45e1dc9411003c742003878603a84821c5879a3c0a04a920833e900866e0ba80c601d881e000998e3a695b20108026648a7de0608f1e3d58a6666282422c1809209840eb01d800e03a878609297f262d896e648876a3d597aa66294961a0a0f903ac076207998d031c0765ad409303aa61901dcf5a00381da20796bd003c81e1d080761e0848219b87161a4800e024998e56c9766648a40a0caa0521db8eb643b40931e087161a496325c28eea54182f25b1876e3ad86ce41b906a1a591a69f191923cf400f1d080761e084821c5a48219b929602482a22c1a48a05d8e9231f8ea63b387d282b8b4a0ed80c600397b9024c81e1644077207807602497f266398b65d9a892648409301d881e1d0950659496325a492525c2924e1dc8eea5b18eb6103a33655980023c78f56241906a1df867e46982b23cf96f236291762838e863a08cee3398ed63b48d5e3c19f567cb8e9e15f87027c740772078b2a096881e1d086d60008b7a2e98f5a3d88f1262f976e56e999264a93224caa40a0ca8af61038766880809286c816a3f88fee3888a9e) (ReplayFast.packedGroup 6 0x1109bdd038c0e26fb850274640e313e84f670040df03784fa13d9c45037dc261409de5036c37612e9389035c0d613784fa79140d777584ee77940d370c9c3a1379c25033d81a97a9669032c7325a840c32958b9e05ca71d02fd81a038966902ee95293c83fd025c5d21738ddd024c1de070407f49682a24e4405f5af81da663403700d805d01ee7369f140775a7876e588403700d940a1da8075017d4ae507876651e405b0309989015c0563d680d9015d70a3d8970d00dc76e01d40173d69929003c03619f800e005806ea4383b20908206a448b0e8a7a21a0b789621f48b3e282805a015963e017873601e82ce76a97f63918e3e38a9dbe7709012771407b5548f56555405f550980e60198022689809015c06e1f4874a88689960b7a29e0908056017807e9eb80961d2a7ae0b3809264982f601e9955025d966024c2ce1cd9daa3d5863e0e480dd01fe29e01f809206180c9024d5f23d595f501fc22e57f405f5aa80ba03596bd016c67e58687923afa2ba435a09e158855a3c5816e5a3405709096a24d9805664c805a01780fa01e87ea2a98bf5017d9c23d599bd016c74a8a180bd015d5de57395ca5748cd22164017003805a01397f2003803619f805a0178092015804e01f87aa91d99223bb832e00d83a690b867e00395b20bd8096619a3f607583064c5998e04da64209a82420058fba2bb82ce0c6409762d80d218f998e662917a071906a65c91a60ac405700d83a6003805a013805e01f87aa90b867e4d39352677a1de3ba8f56008999657699da0158eb60bd810267399ba05e99c62598aae0a998d1024c0923bb804e01f87aa91d809664895b25d982f6881a2a6663813a0ea8fe21198d8a41aa97e186409762d99220cb97666b3998d024c04e64f405f003805a013a4760c49109016c05a6448889016c88a01696b644287ba1ea9a1e00d800e59e8ebe687801a2dd8f625ae94ea58881b68b58fca3b196a9016c00e5a8403700d97da024805e00d8096033873654e805a0908c4e0eb94265fe97160488f565f998925fd40cf017a28600d8096024910a68787ba8a794265c597e655b97b5025c03600397dd024c03658f405f00d97f2017800e013405f00d965200d800e1ba99123b9403700d80921f38c4e090866e1a087b6017806e003911e02587360b79842029c18656e409731382422e1806e82a82de2d0809602980ce0e582ee03a80ee0b390f23c79d8103ad5e23d595dd033c0ce04a40a731382de090836602982263d595e1025d4b63d594b1024c0362c3805e01b800e2e48092025832e1cd80ea03d80ee87682c20b382422e5a19a4b5a5ee44da0de3b5815e0a182a903dc7362c3806e2ed80f654783ae09d87d20a6839218e9f22103959903dd5ba3d5873656d959a624812256940eb0038036017809202587362c3806e2ed93aa03a940e0eb827631387d2108829a09082de0b39da2103947d03ac7360cb8b9201b800e98386f6874901e0908fde0b085e241da5ee8379905025c06e520959e03383ae09d8c4e1f4842209082de18e8095033d752029c2f265199164dfa30a9eb8f563f882426508fc22e59ba26f1992d024c0362c3805e01b800e8a19a1e4428ebe00692ae1d287ba3d18c4e8a7a21a6f482420b780a602480be1cd8126045a512905a13e586856102fd916567811a5d44093024945a1cd80bd029cdfe008813261fa88d025c2ce75f409350593b2528a50e518405f00d805e1ed86821f3866e4428c4e09082924f8405f00d800e029809209d80ae03387ba6248b0e01b8bb600396a24f894ea5af80ee01780960908a565a08b968669bc6281811609e8cb26e29b4a15a88fe155a6f611695ae39988be0849d5d033c06e31387d2090874a025d3e25a880ce53a409302980362c38bb6003829a02487ba0eb817602540932ed8b0e0a6806e1f4a29e10880ae5cea13e04593e218e80923bb80ea03b88d26d640eb54394ee53e94fe25994f502bc1e65af40a700d8b0e01b800e8a19a1e4428ebe00692ae1d287ba3d18c4e8a7a21a0909bd202980ae9afa13e36d8e5a0459372a2993e29b38d3902bd61a02b93e2033e8e658840af4e694e6536950a02b94f9029d3ea59f809387196c1017c7621d5962500dc00e00d87b61a087c2017807e44280d9017c0361a087b600380cd00dc00e03a8036024807e1f187aa91d80f652599220cb8b92687811256c80ee0bda1da02993124c5998e0b0824201787562c1801e6cb83be87c904e65841130cb8b9256c80ee0bda1da029998e4df97660b082426cb812291b811503dc00e64f40eb02496b5039cf226f9409300380360139a1e2224037003803602487aa1f1910a62d80e666594aa66c863a1d79e39039c0d218e9495024c0360038091034c40e034876a1d340d37c9916696aa5a67d99fca16b9d3501cc7aa01c4037003804e00d80d21ee967a5a7840e0398906204863a03b9df25ff9b25039cebe6b78796006a2d696a80e607f840e18e9cfa4fd93d1)) (q (ReplayFast.packedGroup 6 0x4ac3a6289868a02b800e1b8878698ea4365c2924e5a496c604a81be1da81729199a264cc405b016819a060c3a6289868a02b800e1b8828a1d1802a1e1919e909a63a90d830606081be301a46698a9332663a432648419b02b9765030d03a9f38ea636f8165016c0ae003805a0a2402f00b80c1059c02e059406300b8061063c02e6c6418b00b8a99061c02e4f0418300b9a3105fc02e6b6417b00b90b105dc02e097416f00b82ad05ac02e425416300ba6a5057c02e6d9415300b87fd04ec02e233413700ba16d04ac02e877412700b8f05048c02e2898b9e295a76d02bc12208180ad048c12263e800e1b8873aa43824201b820635f985a0b7852a77041233d5800e1b8873aa4382420ec806e08182de5329d81046c11a7c284c67e7411b13e84d67ae410f0469eee0439fb5046c11a13784fa7f4411b7c284ee7b4407701d96bd044c002032c73a03240cf00380ce1b8410b00ba2b635d8c363448a99041dec213d9c91040c00e1b880df037955d025c00e844409300386e25fb807f207805b01b8059011c00e1d1403b0038d7d00ac02a1f0928600a806e4c4800e1b883d20f3a91e3d88066207954a4b992f24c392bd00ac03a926802a019800e1b88c360f48c1e0f58d7635186dd00ec03a00a806600386e230d83d20f28c1e35d966a15987be0a08f62886931100ec03a4af80461e4932600a8f56019404700e92be4a592f2473800e1b883d20f283d648a9b4201f872e053a4e6715403b00e80924bc8786926403b15b91ce011803a49781f2068802a019800e1b88c360f483ca3078d763519d2d00ac00e1b88c360f483ca307802a1a2966a36098fa0a2922900ac00e1b8804600e91ce00a92be02592f292687864b9925e07c81a2a4683d20f283ce7479d221319d0d025c00e1b8802a4af83d20f3873211a9f164a1840e4b9402b00386e20f483ca00a804619e817e8ef409300386e211a807f473800e1b883d248a9b421cb814e720405b9f68059019c07e5da806666283ae3138066662807e5da83ae00386e256d8066662806e5ae82de489873a760407f01f9992019998a5ae832a56d82f2024949a0258b9604099569b9a06e65d8f326594103025806666281020b0913697b8c8a1f996ba86689962bf8b960038b521b8832a56d8092526814e0bc806e20f8afa03c810665da4f6659818a0a1826e1c89abe18b84fa0588245041c1a608ea68d040c06666280962bf96ba0ca95b6024949a040a05e659a06e93d995626c9975040c2f2019998a3f18fce0808fc20daa31a55a819665da08265540975ae800e1b8832a56d8092526814e0d59981024d6ba00386e2019998aa4383b22589982489a3e26558aee65987ea056917d01fc06666296ba442800e1b8881e8a18792650976a62e95b63bba1e9019c33a650800e1b88bc607896b9014c476835809a12f404b28f967900fc4f67ae403323681563548d7e0629cc900bc02e019936d00bc00e00ca506306802e207812500cc00e019804a00f810a1f6802e30c805230f87de30a8c1a27d886200c89820248df22078d76250824e04840670428b0e93d804a00f810a30c8c1a01b8a0a2c3908e00c898235c8ebe8869062093826610584bd012c03e08187de042803e9dd8aa23e690aa025807e00386e21a2966601293da090806649d92521dc873a92b407f00f8f9a003868a599807e4f68049025c03e3e6921648740670a8a5d9012c00e30c8c1a9418d82046403f003802e30684060198c3200f800e01284a63068d76003802e012817e1b88106046403f019800e00b804a05f810a014803e02581ee1e3810297ca43604a800e30c8c1a35d87c604441030198c32306800e35d800e00b804a05f86e23068139025c00e00b804a05f86e2306809604e80660038c323068d75025c06600386e230c8c1a025812a35d810104ac00e00b8c1a101410300b804a05f811201b83b60f84067003802e012817e0428c323068066040867a37582722608a060ed8d8210191f5019c00e00b804a05f810a1f88c321f784a60198cc647f8136264406730c800e01284a600b817e1b88c1a04a806604ec11a101810704487ca1b640670198e6e3958981019cc32003804a129806600b8c1a1018aa2042802e30a803e041843215d815227f8e6604e415300f8c2a10c802e04189828e5936a04ed12e0c5412b30c800e01284a600b817e1b88c1a04a813600c8386101813a3958e3104ec00e04687ae04441373948e62046412b1e1800e00b804a05f810a306898227c81271018c3230687463608111019c10a30e8c3e30686fe049946a0198971049c04a003881e04286fe127802e05f8c323068d76046810a1bf800e30e8c3e30687b61a3946a52e412300386e200f8052012802e97c810a30c8c3a30f8c2a30686fe2a8897235d9ae626d411b00386e200b8c1a1018b61036c0da61541131b88c3201285666068096129410304289f2375898103ec926830404f207804d03dc3b201ba66903adf5e) (ReplayFast.packedGroup 6 0x72f4057013940e52581da4f8404f51f804e552949e4f880565259892522832a003876e4eaa3e611ca6d5015d3e201382a23d68062527404f0139496624948a00c800e4f8a9321ce815a015a0b2281949e03f877292b93a9015c0320d9801652381fe06b9bf9013cbc63d6949e207800e0058172520403355f8032516804e62d800ea4380ae0ec98b28a18aee5d0a3ea8f898a662a87ea59e9382056a74100cc00e082801600c80b20159742a4c83920eb989207587d1015c08e019864e02c803205280aa81b98a655f89de03c82f209180563e998ae3f0a4f655a8afe4e040ab00c820aa4c408f02c80320829892a4c403359e804e62d8032628872e02398aa2e381560058db270e8fc60eb82025d0a2a6627408f02398a200cc03202d408f08280aa62d989207580aa62d803200584be4b081f2023801e00880c21cb9679030c20a107841a27b81f902cc04e62d403359e804e62d80b2019989203080320e483ae08aa3c902cc14e082801602c98aaa4c803235298a207b872e73240b3193804e62d814e119873a141a06e40d957e6298fae571403302c80c259e801600c98a9030c04e62d974259e820a624800a62a81a662b40b702c974262782fe59e801602d86a23f182028c298be1cf8efe0af40b759e80b25d0874a8c180b63f740b3005833e59e81da0e498b60eba4260a081ba274404f61d804e59e40ab2f181b659e40a39468dc9021dd7a003407f03d80ad01ec23a00340731f0871d017cd8e0194047272807900bc02e6949a6213b9a5900bc02e13784fa69e402f6a684e669c40132a48f1e039400b002802e281800e089825e2ad88365ce91f22628d2a1f38e8a02181c1002c02e281800e089825e20d91f22628d2a397800a31e8261002c07e0284007002800601180126ba402f2818dd601c805d002c02e002409b02a80d213a985101cc1de173807200380a23478dd60268c6e8df40ab0349e3613d9dd5028c06e60680bea4c809e047409b28189220708e81024d8923a08e8601fcd1e31b81c101cc5ce04f8dd628180723a0824a49940732818dd6173809207781ea04f933a125807201f81c22818dd61738e81024cc86049407f0f4a21e2e692e22308ac220c8c8624f818e02a818501cc3d2026a70a04d8b9a04e815283c815d017c98e2628ab68dd40134d08011015c0a23e88202433a269011c2220859ac100bc21e083400b6ff82320024017005806e56c809200b828a003801601b80560c980465ad805e900867a525814e1f1919e5fc830603b864670ca1f26c9405f1f1801601b98b6003802e0a2991201780461e199225fc8f6a18c87c20a54057005806e5ad802e0a2806e005800e1ca8046207805e3ba80563f38fd23f58fc23ea919a01c996202c8ea22ca804600b828a005806e1f1919e2b38abe0bb8ee22fc8cfa654407300b828a0118786207806e005800e060949605397f219180ee08d81961f1a435015c06e005800e1ca82569ce9496015996100bc06e011807e2078b2a01b801656c806e00596b60ca881e003802a1ca82f201c99720308fde17886a255ea73a525997e00b9961030c06e00596b6207836603040730bc806e005998e0d9807208080c304aa30501cc06e005800e3ba832a2e4802a1ca8fc646386a255e835e0d6a73a525997e0b099621a2a7ce3a980c23a8816662d8f2a362877218c81ae13685c1005c04620780160038f5a01c828a0a6832a01182920ad8af61ca807e0a7996a9b5935a3f185e265e8202448a2024d5429f0a682a2011807e3d68b7a0a482b62bd80720a2802a1ca802e65e97fa4cd995a93390250a6c06e222429301b888a00582d601c828a0ca8b7a0bf800e1ca814e0d78fc61788202448a2028c2836a8c692de62f819665e995a3d8a632019407301b81da01c428b01b9766003834e5fb420f4d09bfe0839ca1074d6a6334963d049cc7a39f4123022a0b500bcb9e94a8a0e23081d23718bba049812200ba75108bc22e759403312c80310a1c4b285c410b12c8109014c4b201440bf12c80bd003c00e1b8408b12c808904bc4b204b428312c829d09ec4b2a5a427712c965909cc4b23b2426f12c9529063c4b2063426b12c88c9099c4b20c8426312c92c9097c4b2598425b12c935d094c4b21ab424f12ca5e9092c4b22c541b312c81b108fc4b29e3423b12ca15d08bc4b2a15422b12ca83d089c4b234c421312ca39d07cc4b294041ef12ca685079c4b272d41e312ca545075c4b21a341cb12c849d071c4b235f41c312c8d8106fc4b2129403308286e21ce8031069c9a6294a3b20698fa213ba16906dc6d6078419b00386e22a28199067c10e2499ca5035c0d60349e36775850a1319e11066c242050c19a05084ea13b9cda73a8a6a70741430508502472419b7ff853613c9dc28028a6a80c4037402864600d412b5d9998e1db9921035c0d679a9dde1399e35016c00e999a35236d84a5015c0ae016805601680ae58c80ae00386e204a87465b381731cc8001))))) (q (q (ReplayFast.packedGroup 6 0x2f5826e00c8c2201f8d2e2d9834a1c3849600d8cfe2fe4033003801a02b806e149a93281b989202f8026007802e0eb8bb605e830a32d8ee1004c002003806e00e98920048926005d2c2002cd1e22b400301b80023238c860038c9209a801a02b8b0e0218242026823e05080321eda29e2f89bd606c8059000c002002a29e00e4003002803a31f802a3038c160258c6e320a71a81b801a01980ae003806e09082de005807a1f3819e39181d2000814e4724017002801300e8b9a88a400b00680ae003806e0058c7631ca622090803e0eb8042052a932624a06e019827a00280a600083560044003000949d010c05200fc06e00680ae003a29e00f4017304801a00380ae01aa9326248c0e005808a37b804281b827a0198c8a01b80561f3810d015c00e3918e1a38b955a2fe805680f9f0e6f899ae21480825f8406b010805301b8049005c04201b8c96005804b1f38525005c01a02b800e01b809ea4c80be8289892246804a0058e4201940433048c0e003806e028852615998e6014867a42481be0108c1682a8b3e2d08071014c06e1598526006800e019806a3868e2e01440a300680ae003a29ea4c409705f803900dc7c6372852604c81ca07987ba7bf82120cf809609fa07200d40973728526079a042019409382f98c1022e06e87589ee866a2c501dc076121407b24981c5015c05601e84d613e9ec1020c4fa02085c603a845e1119b6d020c4fa13183da005845e6e0407b1338055016c3f6020401b01e805a006800e68781d5006c07a3af8b0e003801a9488109006c81e687801a01b8096033405b006807a2c3882e0228096016408b364828e1eda3cd01fcd2a3448dc9006c08a01fa8a6006881e01e806e851a2ba15290125908c1237285fe028408b0228b3e1f3a0a9022c7b685140134c2801101fe8a600a8cf605a87b63af807aa298cf633a802a058816a062807e2c3a06e586806e372808612f407f17fa09e05d813e0b9407b624806e442954a003881e00e820604ba93212f87bea0240033d5800201940332c3806e00387ce00c407701e9eb213d807501ec48613480771219c861319c5d01ac5d2064406360d810613484c671a403b0008039012d29a01284d613e9eb5012df9a1319f05011c1ce012400712a80061348045016c00e01b83b202b807e1f4879207180cd015dfa280b84c67c34053739a02e13d9f0d013d58e5e881aa5d2404b6fc9bee1319bf9011c4c6718403fa4c80dd005c11a51b400b3d596bd001c03e7224003005800e0018046000a93a6c8a94a75e8022304807aa4f40030009892003804e082a932011804e000800684f800a1ed8005002c20a00592c2149800a04f945634e40471ee8005002cd1e01e40070009892003804e0828016001800aa4c8b0e00cc526324a94e08f8199002c0060009892003804e082801619ea93201183ae002809a09d8716012400b013820a0009892003a93200c8016159800a07f805203884fd014c1a206a975d012c05673540470008016013820a624800ea4c867a001a0aa44080466c8809a09d801e0089bd673581fa8f28055011c002005804e0829892003a93203780070008016011910a00140471f48b0e0b6400700380160008006011867aa4e83ae013820a624a9320128d1e0028d360708c7e32092c698882de09080520538fb219191c9014c01601d8f1e38d404700083ae013820a624800ea4c804a347800a005803242486366f59bc60488272011814e4ba8e6e88a404700083ae0119621012c0161c5805219e80320158049014c00e00580a9012c00e395a93a01a848613d84c672140071f38a62013820a0009892003a9320eb8bb600580aa0028d1e09487121c381462d98bd202281c202491960788e020458005000c04a01480b2005805a4b08002003804e082802aa4c8d6205b8061000c7ba000405b02c8059014c0b2012800e0058051000c0b2000804a003801603680b613a84de12e9dd28ea9c2d02dde1213484c670ca3aa77540b302c804a00587b61c580b63a5873e01840b71f3801602c804a1ed87161ac800e026804e082825a02e409b6c8a94a00980c5000c016000406b7ac9f0216b85a2745a5a67a740530148dc9016c04a0038016014405700c8b6e5d48766645404b012954a19e804e00380162ca864601680560269e3670c9f7202d4057015a58a013405b013800e015804a5528b2a191867a08280160529d7a01683b6035405b0128056013820a0058069012c056013820a0ed800e0128132093805a018404b003803200580c2099802204f81f20268e5609c80020129c2a6fa85ba712404b003804e05384f60129dcd030c00e09d80dd02dc5027914057003801602c822e01540b3003801604440ab01492c1011c04e068800e18d989253a96aa5af96a61dc80f2011404f0138206023c00e0058002018881e03240630038057005821a222404f005800e013940e0159892a3f83ae52293e2a4c949284f815a52187ea354873a732a706) (ReplayFast.packedGroup 3 0x1c00e004826a0eb800200680ae01b8066866801e005803a0a1800a81b892224580624b0879e38687be4b38b26001807607d938e3ce862a017873a011859a013964d005c0122bf8b96003826a01b801a02b87ce005401f004801a02b800e0968092a4c401702fa4561494013000800ea5287ce000800e01b801200e9892005801200e8b0e03e401300483ae000801a02b800e01b8bb600b80be149801e009a932022a06e3ab8c263ae8b0e9f94013000801a02b800e00a806e0048526a4c8b9a88a801a00380ae01b8526a4c9892019a06e2e680be0098022372802e0eb8bb6)) (q (ReplayFast.packedGroup 1 0x8e01b801a02b80068a78002003a93200e8101000c00e000a949001c006003801209a806e624801e00e8049) (ReplayFast.packedGroup 0 0x0))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1663:=zu 31 1 [29,27,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2472:=zu 47 1 [45,43,39] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3167:=zu 61 0 [60,53,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  intro h16 h26 h62 h64 h78 h92 h96 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u91 := (R u124 (R u96 (R u92 (zu 27 1 [26,31,59] (by decide)) 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 (zu 27 1 [25,31,59] (by decide)) 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 (zu 27 1 [31,19,59] (by decide)) 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 (zu 27 1 [31,11,59] (by decide)) 92) 96) 124)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30634 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 17 4 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R (R Z933 u84 84) u90 90),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1771,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Z1771,Z1771⟩,⟨bk49.1.1.2.1.1,(zp false [5,6,53] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨Z180,(zb 42 2 (by decide)),Z180,Z180⟩,⟨Z1115,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u76 76) u78 78),Z1115,Z1115⟩,⟨Z1972,(zp true [22,41,55] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨Z2681,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨Z351,(R (R (zp true [11,26] [32] 0 1 (by decide)) u76 76) u91 91),Z351,Z351⟩,⟨Z1190,(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),Z1190,Z1190⟩,⟨Z2082,(zp true [37,41,62] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2839,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Z2839,Z2839⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [25,37] [32] 0 1 (by decide)) u26 26) u90 90),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1503,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1503,Z1503⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,6,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,30,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 23 1 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z992,(R (zp true [7,19,55] [] 0 0 (by decide)) u84 84),Z992,Z992⟩,⟨Z1841,(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),Z1841,Z1841⟩,⟨(R u113 Z2521 113),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 51 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1137,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u84 84),Z1137,Z1137⟩,⟨Z1992,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u26 26) u90 90),Z1992,Z1992⟩,⟨(R u62 Z2748 62),(zp false [6,29,30] [] 0 0 (by decide)),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1211,(R (R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84) u91 91),Z1211,Z1211⟩,⟨Z2099,(zp false [5,29] [46] 0 1 (by decide)),Z2099,Z2099⟩,⟨(R u64 Z2857 64),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [28,35] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u96 Z1547 96),(R (R (zp true [14,22,25] [] 0 0 (by decide)) u26 26) u90 90),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨bk109.1.2.2.1.2,(zp false [3,17,23] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3252,(zp false [18,29,51] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 30 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1070,(R (R (zp true [7,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1070,Z1070⟩,⟨Z1877,(zp true [21,35,37] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.1.2.2.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R Z295 u78 78),(m.conC 8 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1153,(R (zp true [11,22,28] [] 0 0 (by decide)) u76 76),Z1153,Z1153⟩,⟨Z2043,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u26 26) u90 90),Z2043,Z2043⟩,⟨(R Z2785 u126 126),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z395,(R (zp true [19,22] [32] 0 1 (by decide)) u84 84),Z395,Z395⟩,⟨(R u96 Z1242 96),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2203,(zp false [29,30] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨(R Z2890 u128 128),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z755,(zp true [37,62] [32] 0 1 (by decide)),Z755,Z755⟩,⟨(R u96 Z1600 96),(zp true [14,28,55] [] 0 0 (by decide)),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [3,20,53] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨Z3357,(zp false [20,29,39] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 37 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1099,(zp true [7,38,55] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨bk109.1.1.2.1.1,(R (zp true [22,26,28] [] 0 0 (by decide)) u91 91),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,29,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z329,(R (zp true [7,19] [16] 1 0 (by decide)) u84 84),Z329,Z329⟩,⟨Z1172,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u76 76) u91 91),Z1172,Z1172⟩,⟨Z2060,(zp true [28,35,62] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2818,(zp false [9,29,53] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z459,(R (R (zp true [22,25] [32] 0 1 (by decide)) u26 26) u90 90),Z459,Z459⟩,⟨Z1378,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u91 91),Z1378,Z1378⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [17,20,54] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,11,41] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u96 (R u92 Z1662 92) 96),(R (zp true [19,22,35] [] 0 0 (by decide)) u84 84),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,30,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3434,(zp false [23,29,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 18 2 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z957,(R (zp true [7,14,26] [] 0 0 (by decide)) u91 91),Z957,Z957⟩,⟨Z1779,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1779,Z1779⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,9,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(zb 44 2 (by decide)),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1124,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u84 84),Z1124,Z1124⟩,⟨Z1979,(zp true [22,55,62] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨bk113.2.2.1.2.1,(zp false [6,17,29] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z356,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),Z356,Z356⟩,⟨Z1194,(R (zp true [11,55,62] [] 0 0 (by decide)) u76 76),Z1194,Z1194⟩,⟨Z2086,(zp true [38,41,62] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2843,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z2843,Z2843⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [25,47] [16] 1 0 (by decide)) u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1510,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1510,Z1510⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [3,9,39] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨(R u64 (R u62 Z3162 62) 64),(zp false [18,20,23] [] 0 0 (by decide)),(R u64 (R u62 Z3162 62) 64),(R u64 (R u62 Z3162 62) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 24 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z999,(zp true [7,21,35] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1853,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1853,Z1853⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z262,(zb 53 0 (by decide)),Z262,Z262⟩,⟨Z1141,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u76 76) u84 84),Z1141,Z1141⟩,⟨Z1996,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u26 26) u90 90),Z1996,Z1996⟩,⟨(R u62 Z2754 62),(zp false [6,29,53] [] 0 0 (by decide)),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z382,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z382,Z382⟩,⟨Z1220,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),Z1220,Z1220⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [17,23] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2869,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z2869,Z2869⟩⟩,⟨⟨(R Z692 u16 16),(zp true [28,47] [32] 0 1 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1584,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1584,Z1584⟩,⟨bk109.1.2.2.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R Z3262 u128 128),(zp false [18,30,54] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1077,(R (R (zp true [7,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1077,Z1077⟩,⟨Z1882,(zp true [21,38,62] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.1.2.1.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zb 61 1 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1157,(R (zp true [11,22,55] [] 0 0 (by decide)) u76 76),Z1157,Z1157⟩,⟨Z2048,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u26 26) u90 90),Z2048,Z2048⟩,⟨Z2796,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2796,Z2796⟩⟩,⟨⟨Z400,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),Z400,Z400⟩,⟨Z1254,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨bk43.1.2.2.2.1.2,(zp false [29,51] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z772,(zp true [47,62] [32] 0 1 (by decide)),Z772,Z772⟩,⟨(R u96 Z1607 96),(zp true [14,35,62] [] 0 0 (by decide)),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u62 bk45.2.2.1.2.1 62),(zp false [3,23,39] [] 0 0 (by decide)),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,⟨Z3378,(zp false [20,29,57] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 38 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1103,(zp true [7,47,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨bk109.1.1.2.2.2.1,(zp true [22,28,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2647,(zp false [5,29,57] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z333,(R (R (zp true [7,25] [32] 0 1 (by decide)) u26 26) u90 90),Z333,Z333⟩,⟨Z1178,(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),Z1178,Z1178⟩,⟨Z2064,(zp true [28,41,55] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨Z2822,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2822,Z2822⟩⟩,⟨⟨(R Z484 u26 26),(zp true [22,37] [32] 0 1 (by decide)),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1385 u28 28),(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,5,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u124 (R u92 Z3087 92) 124),(zp false [17,23,51] [] 0 0 (by decide)),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R u96 Z1675 96) u128 128),(R (zp true [19,22,55] [] 0 0 (by decide)) u84 84),(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨Z2476,(zp false [3,39,53] [] 0 0 (by decide)),Z2476,Z2476⟩,⟨Z3455,(zp false [23,51,53] [] 0 0 (by decide)),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 20 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z962,(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),Z962,Z962⟩,⟨Z1784,(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),Z1784,Z1784⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,9,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 47 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1128,(R (R (zp true [11,14,26] [] 0 0 (by decide)) u76 76) u91 91),Z1128,Z1128⟩,⟨Z1984,(R (R (R (zp true [25,26,47] [] 0 0 (by decide)) u26 26) u90 90) u91 91),Z1984,Z1984⟩,⟨bk113.2.2.2.1.1,(zp false [6,18,29] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z363,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z363,Z363⟩,⟨Z1198,(R (R (R (zp true [13,14,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1198,Z1198⟩,⟨Z2090,(zp false [3,29] [40] 0 0 (by decide)),Z2090,Z2090⟩,⟨Z2847,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z2847,Z2847⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (zp true [25,62] [16] 0 0 (by decide)) u26 26) u90 90),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1516,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1516,Z1516⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R u64 (R u62 Z3173 62) 64),(zp false [18,23,29] [] 0 0 (by decide)),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 26 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1008,(zp true [7,22,28] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1862,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1862,Z1862⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z272,(zb 53 5 (by decide)),Z272,Z272⟩,⟨Z1145,(R (zp true [11,21,28] [] 0 0 (by decide)) u76 76),Z1145,Z1145⟩,⟨Z2015,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u26 26) u90 90),Z2015,Z2015⟩,⟨Z2772,(zp false [6,33,39] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z386,(R (R (zp true [14,25] [32] 0 1 (by decide)) u26 26) u90 90),Z386,Z386⟩,⟨(R Z1225 u32 32),(R (R (zp true [13,21,26] [] 0 0 (by decide)) u78 78) u91 91),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2876,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z2876,Z2876⟩⟩,⟨⟨(R Z697 u16 16),(zp true [35,38] [32] 0 1 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1588,(R (R (zp true [14,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1588,Z1588⟩,⟨bk109.2.1.2.1.1,(zp false [3,18,30] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u64 (R u62 Z3278 62) 64),(zp false [20,23,29] [] 0 0 (by decide)),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 33 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1090,(R (zp true [7,26,28] [] 0 0 (by decide)) u91 91),Z1090,Z1090⟩,⟨Z1886,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1886,Z1886⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,23,39] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z308,(m.conC 6 (by decide)),Z308,Z308⟩,⟨Z1161,(R (R (R (zp true [11,25,35] [] 0 0 (by decide)) u26 26) u76 76) u90 90),Z1161,Z1161⟩,⟨Z2052,(R (zp true [26,37,47] [] 0 0 (by decide)) u91 91),Z2052,Z2052⟩,⟨Z2807,(zp false [9,18,29] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z405,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),Z405,Z405⟩,⟨(R Z1279 u26 26),(R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk43.2.1.1.1.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨Z2946,(zp false [17,18,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z776,(R (zp true [7,11,21] [] 0 0 (by decide)) u76 76),Z776,Z776⟩,⟨Z1614,(zp true [14,38,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R (R Z2381 u78 78) u126 126),(zp false [3,24,39] [] 0 0 (by decide)),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3392,(zp false [20,53,54] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 39 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1107,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u76 76) u78 78),Z1107,Z1107⟩,⟨Z1956,(zp true [22,35,55] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R Z2654 u60 60),(zp false [5,51,53] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z340,(zp true [7,37] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1182,(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),Z1182,Z1182⟩,⟨Z2069,(zp true [35,37,47] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨Z2830,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z2830,Z2830⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(zp true [22,62] [32] 0 1 (by decide)),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1471,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1471,Z1471⟩,⟨Z2242,(zp false [3,6,18] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R (R u124 Z3099 124) u128 128),(zp false [17,29,30] [] 0 0 (by decide)),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z904 u26 26),(R (R (R (zp true [7,13,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (R (zp true [19,25,35] [] 0 0 (by decide)) u26 26) u84 84) u90 90),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2484 u128 128),(zp false [3,53,54] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3463,(zp false [24,29,53] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 20 5 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R Z985 u84 84),(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 48 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1132,(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),Z1132,Z1132⟩,⟨Z1988,(R (R (zp true [25,28,37] [] 0 0 (by decide)) u26 26) u90 90),Z1988,Z1988⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z372,(R (R (zp true [13,26] [16] 1 0 (by decide)) u78 78) u91 91),Z372,Z372⟩,⟨Z1202,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1202,Z1202⟩,⟨Z2094,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),Z2094,Z2094⟩,⟨Z2852,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2852,Z2852⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [26,41] [32] 0 1 (by decide)) u91 91),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u62 Z1528 62),(R (zp true [14,21,26] [] 0 0 (by decide)) u91 91),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u64 Z3213 64),(zp false [18,24,30] [] 0 0 (by decide)),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 28 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1064,(zp true [7,22,47] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1869,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1869,Z1869⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,18,23] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z286,(m.conC 3 (by decide)),Z286,Z286⟩,⟨Z1149,(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),Z1149,Z1149⟩,⟨Z2021,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u26 26) u90 90),Z2021,Z2021⟩,⟨(R Z2781 u126 126),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z391,(zp true [14,41] [32] 0 1 (by decide)),Z391,Z391⟩,⟨Z1230,(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),Z1230,Z1230⟩,⟨Z2177,(zp false [23,29] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2885,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),Z2885,Z2885⟩⟩,⟨⟨(R Z748 u16 16),(zp true [37,38] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1592,(R (zp true [14,26,35] [] 0 0 (by decide)) u91 91),Z1592,Z1592⟩,⟨bk45.2.2.1.1.1,(zp false [3,20,23] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3322,(zp false [20,24,29] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,(zb 35 1 (by decide)),Z88,Z88⟩,⟨Z1095,(zp true [7,28,55] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1890,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1890,Z1890⟩,⟨bk113.2.1.2.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z321,(R (zp true [7,11] [32] 0 1 (by decide)) u76 76),Z321,Z321⟩,⟨Z1165,(R (R (R (zp true [11,25,47] [] 0 0 (by decide)) u26 26) u76 76) u90 90),Z1165,Z1165⟩,⟨Z2056,(R (zp true [26,47,62] [] 0 0 (by decide)) u91 91),Z2056,Z2056⟩,⟨Z2812,(zp false [9,29,30] [] 0 0 (by decide)),Z2812,Z2812⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [21,28] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R (R (zp true [13,25,41] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨bk107.1.2.2.2.2.1,(zp false [29,57] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk43.2.2.1.2.2.2,(zp false [17,20,30] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R u96 Z823 96),(R (zp true [7,11,28] [] 0 0 (by decide)) u76 76),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1654 96),(R (R (R (zp true [19,21,25] [] 0 0 (by decide)) u26 26) u84 84) u90 90),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,29,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3399,(zp false [23,29,39] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z159,(zb 41 3 (by decide)),Z159,Z159⟩,⟨Z1111,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u76 76) u78 78),Z1111,Z1111⟩,⟨Z1965,(zp true [22,37,62] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨Z2666,(zp false [6,9,54] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z347,(R (R (zp true [11,19] [32] 0 1 (by decide)) u76 76) u84 84),Z347,Z347⟩,⟨Z1186,(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),Z1186,Z1186⟩,⟨Z2078,(zp true [35,38,55] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨Z2835,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z2835,Z2835⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [25,28] [16] 1 0 (by decide)) u26 26) u90 90),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1494,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z1494,Z1494⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,6,33] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,29,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z908 u26 26),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1755,(R (R (R (zp true [19,25,47] [] 0 0 (by decide)) u26 26) u84 84) u90 90),Z1755,Z1755⟩,⟨bk49.1.1.1.2.1,(zp false [5,6,20] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3488,(zp false [29,30,51] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 17 5 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R Z934 u90 90),(zp true [7,14,21] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1774,(R (zp true [19,28,37] [] 0 0 (by decide)) u84 84),Z1774,Z1774⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(zb 42 3 (by decide)),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1119,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u76 76) u78 78),Z1119,Z1119⟩,⟨Z1973,(zp true [22,41,62] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z352,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),Z352,Z352⟩,⟨Z1191,(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),Z1191,Z1191⟩,⟨Z2083,(zp true [37,47,55] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨Z2840,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z2840,Z2840⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [25,38] [32] 0 1 (by decide)) u26 26) u90 90),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1506,(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),Z1506,Z1506⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨bk109.2.2.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 23 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z993,(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),Z993,Z993⟩,⟨Z1849,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1849,Z1849⟩,⟨Z2522,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 51 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1138,(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),Z1138,Z1138⟩,⟨Z1993,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u26 26) u90 90),Z1993,Z1993⟩,⟨(R u62 Z2749 62),(zp false [6,29,33] [] 0 0 (by decide)),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1213,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z1213,Z1213⟩,⟨Z2100,(zp false [9,29] [40] 1 0 (by decide)),Z2100,Z2100⟩,⟨(R u64 Z2858 64),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [28,37] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R (R (R Z1570 u78 78) u90 90) u126 126),(zp true [14,22,41] [] 0 0 (by decide)),(R (R (R Z1570 u78 78) u90 90) u126 126),(R (R (R Z1570 u78 78) u90 90) u126 126)⟩,⟨bk109.2.1.1.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R Z3258 u128 128),(zp false [18,29,53] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 30 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1071,(R (R (zp true [7,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1071,Z1071⟩,⟨Z1879,(zp true [21,35,38] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z296,(m.conC 0 (by decide)),Z296,Z296⟩,⟨Z1154,(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),Z1154,Z1154⟩,⟨Z2044,(R (R (zp true [25,41,62] [] 0 0 (by decide)) u26 26) u90 90),Z2044,Z2044⟩,⟨(R Z2786 u126 126),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z397,(R (R (R (zp true [19,25] [16] 1 0 (by decide)) u26 26) u84 84) u90 90),Z397,Z397⟩,⟨Z1243,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1243,Z1243⟩,⟨Z2204,(zp false [29,33] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨(R Z2891 u128 128),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z758,(zp true [41,55] [16] 0 0 (by decide)),Z758,Z758⟩,⟨(R u96 Z1601 96),(zp true [14,28,62] [] 0 0 (by decide)),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,23,29] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3372,(zp false [20,29,51] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 37 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1100,(zp true [7,38,62] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨bk109.1.1.2.2.1,(zp true [22,28,35] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z330,(R (zp true [7,19] [32] 0 1 (by decide)) u84 84),Z330,Z330⟩,⟨Z1175,(R (R (zp true [11,26,41] [] 0 0 (by decide)) u76 76) u91 91),Z1175,Z1175⟩,⟨Z2061,(zp true [28,37,47] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2819,(zp false [9,29,54] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z460,(R (zp true [22,26] [32] 0 1 (by decide)) u91 91),Z460,Z460⟩,⟨(R Z1381 u28 28),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u91 91),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,5,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.1.1,(zp false [17,23,29] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,11,47] [] 0 0 (by decide)) u76 76),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u96 (R u92 Z1663 92) 96),(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨Z2435,(zp false [3,30,39] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3451,(zp false [23,30,53] [] 0 0 (by decide)),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 18 3 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨Z958,(zp true [7,14,28] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1780,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1780,Z1780⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,9,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(zb 44 5 (by decide)),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1125,(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),Z1125,Z1125⟩,⟨Z1981,(R (R (R (zp true [25,26,28] [] 0 0 (by decide)) u26 26) u90 90) u91 91),Z1981,Z1981⟩,⟨bk113.2.2.1.1.2.2,(zp false [6,17,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z357,(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),Z357,Z357⟩,⟨Z1195,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Z1195,Z1195⟩,⟨Z2087,(zp true [41,47,55] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2844,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2844,Z2844⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (zp true [25,47] [32] 0 1 (by decide)) u26 26) u90 90),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1513,(R (R (R (zp true [14,19,25] [] 0 0 (by decide)) u26 26) u84 84) u90 90),Z1513,Z1513⟩,⟨bk45.1.2.2.2.1,(zp false [3,9,54] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u62 Z3167 62),(zp false [18,20,29] [] 0 0 (by decide)),(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 24 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1001,(zp true [7,21,62] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1856,(R (R (R (zp true [21,25,26] [] 0 0 (by decide)) u26 26) u90 90) u91 91),Z1856,Z1856⟩,⟨bk49.1.2.1.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z263,(zb 53 1 (by decide)),Z263,Z263⟩,⟨Z1142,(R (R (zp true [11,19,62] [] 0 0 (by decide)) u76 76) u84 84),Z1142,Z1142⟩,⟨Z2000,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u26 26) u90 90),Z2000,Z2000⟩,⟨Z2757,(zp false [6,29,54] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z383,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),Z383,Z383⟩,⟨(R Z1222 u32 32),(R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,23] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2870,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z2870,Z2870⟩⟩,⟨⟨(R Z693 u16 16),(zp true [28,55] [32] 0 1 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1585,(R (R (zp true [14,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1585,Z1585⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,18,20] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u64 (R u62 Z3266 62) 64),(zp false [18,30,57] [] 0 0 (by decide)),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 11 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1083,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1083,Z1083⟩,⟨Z1883,(zp true [21,41,62] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2574,(zp false [5,23,29] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z300,(m.conC 7 (by decide)),Z300,Z300⟩,⟨Z1158,(R (zp true [11,22,62] [] 0 0 (by decide)) u76 76),Z1158,Z1158⟩,⟨Z2049,(R (zp true [26,28,47] [] 0 0 (by decide)) u91 91),Z2049,Z2049⟩,⟨Z2797,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Z2797,Z2797⟩⟩,⟨⟨Z402,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),Z402,Z402⟩,⟨(R Z1275 u26 26),(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk43.1.2.2.2.1.1,(zp false [29,53] [40] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,18,23] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z773,(zp true [55,62] [32] 0 1 (by decide)),Z773,Z773⟩,⟨(R u96 Z1608 96),(zp true [14,37,55] [] 0 0 (by decide)),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk109.2.2.1.1.1,(zp false [3,23,51] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3382,(zp false [20,30,53] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 38 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1104,(zp true [7,55,62] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1939,(zp true [22,28,55] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R Z2650 u60 60),(zp false [5,30,53] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z334,(R (zp true [7,26] [32] 0 1 (by decide)) u91 91),Z334,Z334⟩,⟨Z1179,(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),Z1179,Z1179⟩,⟨Z2065,(zp true [28,41,62] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨Z2823,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z2823,Z2823⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(zp true [22,41] [32] 0 1 (by decide)),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1466,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1466,Z1466⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,5,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u124 (R u92 Z3093 92) 124),(zp false [17,23,53] [] 0 0 (by decide)),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2479,(zp false [3,39,54] [] 0 0 (by decide)),Z2479,Z2479⟩,⟨Z3458,(zp false [23,51,54] [] 0 0 (by decide)),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 20 2 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z981,(R (R (R (zp true [7,19,25] [] 0 0 (by decide)) u26 26) u84 84) u90 90),Z981,Z981⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 47 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1129,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z1129,Z1129⟩,⟨Z1985,(R (R (R (zp true [25,26,55] [] 0 0 (by decide)) u26 26) u90 90) u91 91),Z1985,Z1985⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,18,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z365,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),Z365,Z365⟩,⟨Z1199,(R (R (zp true [13,14,26] [] 0 0 (by decide)) u78 78) u91 91),Z1199,Z1199⟩,⟨Z2091,(zp false [3,29] [46] 0 1 (by decide)),Z2091,Z2091⟩,⟨(R u64 Z2848 64),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z618,(R (R (zp true [25,62] [16] 1 0 (by decide)) u26 26) u90 90),Z618,Z618⟩,⟨Z1518,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z1518,Z1518⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u62 Z3176 62),(zp false [18,23,30] [] 0 0 (by decide)),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 26 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1042,(zp true [7,22,35] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1863,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1863,Z1863⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z276,(zb 54 0 (by decide)),Z276,Z276⟩,⟨Z1146,(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),Z1146,Z1146⟩,⟨Z2017,(R (R (zp true [25,37,55] [] 0 0 (by decide)) u26 26) u90 90),Z2017,Z2017⟩,⟨Z2773,(zp false [6,33,54] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨Z387,(zp true [14,28] [32] 0 1 (by decide)),Z387,Z387⟩,⟨(R Z1226 u32 32),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2155,(zp false [17,53] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2878,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z2878,Z2878⟩⟩,⟨⟨Z724,(zp true [35,41] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1589,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1589,Z1589⟩,⟨(R u109 Z2328 109),(zp false [3,18,39] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,(zp false [20,23,30] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 33 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1091,(R (zp true [7,26,38] [] 0 0 (by decide)) u91 91),Z1091,Z1091⟩,⟨Z1887,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1887,Z1887⟩,⟨bk49.2.1.1.2.1,(zp false [5,23,51] [] 0 0 (by decide)),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨Z309,(zb 62 2 (by decide)),Z309,Z309⟩,⟨Z1162,(R (R (R (zp true [11,25,37] [] 0 0 (by decide)) u26 26) u76 76) u90 90),Z1162,Z1162⟩,⟨Z2053,(R (zp true [26,37,62] [] 0 0 (by decide)) u91 91),Z2053,Z2053⟩,⟨Z2809,(zp false [9,20,29] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨Z406,(R (R (zp true [21,25] [16] 1 0 (by decide)) u26 26) u90 90),Z406,Z406⟩,⟨Z1299,(R (R (R (zp true [13,25,35] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1299,Z1299⟩,⟨bk43.1.2.1.2.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u124 Z2975 124),(zp false [17,20,23] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u96 Z811 96),(R (zp true [7,11,22] [] 0 0 (by decide)) u76 76),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R Z1624 u91 91),(zp true [14,41,55] [] 0 0 (by decide)),(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,29,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3394,(zp false [23,24,29] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,(zb 41 0 (by decide)),Z141,Z141⟩,⟨Z1108,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u76 76) u78 78),Z1108,Z1108⟩,⟨Z1959,(zp true [22,35,62] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R u124 Z2659 124),(zp false [5,53,54] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z343,(zp true [7,55] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1183,(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),Z1183,Z1183⟩,⟨Z2072,(zp true [35,37,55] [] 0 0 (by decide)),Z2072,Z2072⟩,⟨Z2831,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z2831,Z2831⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R (zp true [25,26] [16] 1 0 (by decide)) u26 26) u90 90) u91 91),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1477,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z1477,Z1477⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,6,20] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3105,(zp false [17,29,33] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z905 u26 26),(R (R (zp true [7,13,26] [] 0 0 (by decide)) u78 78) u91 91),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1731,(R (R (R (zp true [19,25,37] [] 0 0 (by decide)) u26 26) u84 84) u90 90),Z1731,Z1731⟩,⟨(R Z2485 u128 128),(zp false [3,53,57] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3464,(zp false [24,30,53] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 21 4 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R (R Z986 u84 84) u91 91),(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 48 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1133,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u76 76) u84 84),Z1133,Z1133⟩,⟨Z1989,(R (R (zp true [25,28,38] [] 0 0 (by decide)) u26 26) u90 90),Z1989,Z1989⟩,⟨Z2734,(zp false [6,23,30] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R Z374 u16 16),(R (R (zp true [13,26] [32] 0 1 (by decide)) u78 78) u91 91),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1204,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z1204,Z1204⟩,⟨Z2095,(zp false [5,17] [46] 0 1 (by decide)),Z2095,Z2095⟩,⟨Z2853,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z2853,Z2853⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [26,47] [32] 0 1 (by decide)) u91 91),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u62 Z1529 62),(zp true [14,21,35] [] 0 0 (by decide)),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u64 Z3216 64),(zp false [18,29,30] [] 0 0 (by decide)),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 28 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1065,(zp true [7,22,55] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1873,(R (zp true [21,26,37] [] 0 0 (by decide)) u91 91),Z1873,Z1873⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z289,(zb 54 5 (by decide)),Z289,Z289⟩,⟨Z1150,(R (zp true [11,21,55] [] 0 0 (by decide)) u76 76),Z1150,Z1150⟩,⟨Z2029,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u26 26) u90 90),Z2029,Z2029⟩,⟨(R Z2782 u126 126),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z392,(zp true [14,47] [32] 0 1 (by decide)),Z392,Z392⟩,⟨(R u96 Z1235 96),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2178,(zp false [23,29] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨(R Z2887 u128 128),(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [37,41] [16] 1 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1594 u32 32),(R (zp true [14,26,41] [] 0 0 (by decide)) u91 91),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp false [3,20,29] [] 0 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,⟨Z3325,(zp false [20,24,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 35 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1096,(zp true [7,28,62] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u26 26) u90 90),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,24,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z323,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z323,Z323⟩,⟨Z1166,(R (R (R (zp true [11,25,55] [] 0 0 (by decide)) u26 26) u76 76) u90 90),Z1166,Z1166⟩,⟨Z2057,(zp true [28,35,41] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2815,(zp false [9,29,33] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [21,37] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1305 u90 90),(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,5,6] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (zp true [7,11,35] [] 0 0 (by decide)) u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u96 (R u92 Z1656 92) 96),(R (R (R (zp true [19,22,25] [] 0 0 (by decide)) u26 26) u84 84) u90 90),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,29,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3417,(zp false [23,29,51] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z160,(zb 41 5 (by decide)),Z160,Z160⟩,⟨Z1112,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u76 76) u78 78),Z1112,Z1112⟩,⟨Z1966,(zp true [22,38,41] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R u124 Z2668 124),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z348,(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),Z348,Z348⟩,⟨Z1187,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1187,Z1187⟩,⟨Z2079,(zp true [35,41,55] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z2836,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z2836,Z2836⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [25,28] [32] 0 1 (by decide)) u26 26) u90 90),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1497,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1497,Z1497⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,6,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,29,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1756,(R (R (R (zp true [19,25,55] [] 0 0 (by decide)) u26 26) u84 84) u90 90),Z1756,Z1756⟩,⟨bk49.1.1.1.2.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3489,(zp false [29,30,53] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 18 0 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z936,(zp true [7,14,22] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1775,(R (zp true [19,28,38] [] 0 0 (by decide)) u84 84),Z1775,Z1775⟩,⟨(R u49 Z2505 49),(zp false [5,9,17] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z189 u76 76),(zb 44 0 (by decide)),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1122,(R (R (zp true [11,13,55] [] 0 0 (by decide)) u76 76) u78 78),Z1122,Z1122⟩,⟨Z1975,(zp true [22,47,55] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z353,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),Z353,Z353⟩,⟨Z1192,(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),Z1192,Z1192⟩,⟨Z2084,(zp true [37,55,62] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨Z2841,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R (zp true [25,41] [16] 1 0 (by decide)) u26 26) u90 90),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1507,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1507,Z1507⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,9,23] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R Z3153 u126 126),(zp false [17,51,53] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 23 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z995,(R (zp true [7,21,26] [] 0 0 (by decide)) u91 91),Z995,Z995⟩,⟨Z1850,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),Z1850,Z1850⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z247,(zb 51 4 (by decide)),Z247,Z247⟩,⟨Z1139,(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),Z1139,Z1139⟩,⟨Z1994,(R (R (zp true [25,35,37] [] 0 0 (by decide)) u26 26) u90 90),Z1994,Z1994⟩,⟨Z2750,(zp false [6,29,39] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z380,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z380,Z380⟩,⟨Z1214,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),Z1214,Z1214⟩,⟨Z2101,(zp false [9,29] [46] 0 1 (by decide)),Z2101,Z2101⟩,⟨(R u64 Z2860 64),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [28,41] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1572,(zp true [14,22,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,17,30] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R Z3260 u128 128),(zp false [18,29,54] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 30 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1072,(R (R (zp true [7,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1072,Z1072⟩,⟨Z1880,(zp true [21,35,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.1.1.1.1,(zp false [5,20,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z297 u78 78),(m.conC 1 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1155,(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),Z1155,Z1155⟩,⟨Z2046,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u26 26) u90 90),Z2046,Z2046⟩,⟨Z2787,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨Z398,(R (zp true [19,28] [32] 0 1 (by decide)) u84 84),Z398,Z398⟩,⟨(R u96 Z1247 96),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2205,(zp false [29,33] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨(R Z2892 u128 128),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z764,(zp true [41,55] [32] 0 1 (by decide)),Z764,Z764⟩,⟨(R u96 Z1602 96),(zp true [14,35,41] [] 0 0 (by decide)),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp false [3,23,30] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨Z3373,(zp false [20,29,53] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 37 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1101,(zp true [7,41,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨bk109.1.1.2.1.2,(zp true [22,28,37] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2626,(zp false [5,29,53] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z331,(zp true [7,22] [32] 0 1 (by decide)),Z331,Z331⟩,⟨Z1176,(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),Z1176,Z1176⟩,⟨Z2062,(zp true [28,38,41] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2820,(zp false [9,29,57] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨Z470,(zp true [22,28] [32] 0 1 (by decide)),Z470,Z470⟩,⟨(R Z1382 u28 28),(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u91 91),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk107.1.2.2.1.1,(zp false [3,5,30] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,23,30] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,11,55] [] 0 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u96 Z1665 96),(R (zp true [19,22,41] [] 0 0 (by decide)) u84 84),(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R Z2457 u16 16),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3452,(zp false [23,30,54] [] 0 0 (by decide)),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 18 5 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z959,(zp true [7,14,55] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1781,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1781,Z1781⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,9,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(m.conC 4 (by decide)),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1126,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z1126,Z1126⟩,⟨Z1982,(R (R (R (zp true [25,26,38] [] 0 0 (by decide)) u26 26) u90 90) u91 91),Z1982,Z1982⟩,⟨bk113.2.2.1.1.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z359,(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),Z359,Z359⟩,⟨Z1196,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1196,Z1196⟩,⟨Z2088,(zp true [41,55,62] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨(R u64 Z2845 64),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [25,55] [16] 1 0 (by decide)) u26 26) u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1514,(R (R (zp true [14,19,26] [] 0 0 (by decide)) u84 84) u91 91),Z1514,Z1514⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u64 (R u62 Z3169 62) 64),(zp false [18,20,30] [] 0 0 (by decide)),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨Z35,(zb 24 3 (by decide)),Z35,Z35⟩,⟨Z1002,(R (R (zp true [7,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1002,Z1002⟩,⟨Z1858,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1858,Z1858⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z267,(zb 53 2 (by decide)),Z267,Z267⟩,⟨Z1143,(R (R (R (zp true [11,21,25] [] 0 0 (by decide)) u26 26) u76 76) u90 90),Z1143,Z1143⟩,⟨Z2006,(R (R (zp true [25,35,62] [] 0 0 (by decide)) u26 26) u90 90),Z2006,Z2006⟩,⟨Z2763,(zp false [6,29,57] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z384,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z384,Z384⟩,⟨(R Z1223 u32 32),(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,29] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2872,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),Z2872,Z2872⟩⟩,⟨⟨(R Z694 u16 16),(zp true [28,62] [32] 0 1 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1586,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1586,Z1586⟩,⟨bk109.1.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u64 (R u62 Z3267 62) 64),(zp false [18,39,54] [] 0 0 (by decide)),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 33 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1088,(R (R (zp true [7,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1088,Z1088⟩,⟨Z1884,(zp true [21,55,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2575,(zp false [5,23,30] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z304,(zb 61 5 (by decide)),Z304,Z304⟩,⟨Z1159,(R (R (R (R (zp true [11,25,26] [] 0 0 (by decide)) u26 26) u76 76) u90 90) u91 91),Z1159,Z1159⟩,⟨Z2050,(R (zp true [26,35,38] [] 0 0 (by decide)) u91 91),Z2050,Z2050⟩,⟨Z2801,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z2801,Z2801⟩⟩,⟨⟨Z403,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),Z403,Z403⟩,⟨(R Z1276 u26 26),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk43.1.2.2.1.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,18,29] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z774,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u76 76) u78 78),Z774,Z774⟩,⟨Z1612,(zp true [14,37,62] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,23,57] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3385,(zp false [20,39,53] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 38 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1105,(R (R (zp true [11,13,14] [] 0 0 (by decide)) u76 76) u78 78),Z1105,Z1105⟩,⟨Z1943,(zp true [22,28,62] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2651,(zp false [5,33,53] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z335,(zp true [7,28] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1180,(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),Z1180,Z1180⟩,⟨Z2067,(zp true [28,47,55] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2827,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2827,Z2827⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(zp true [22,47] [32] 0 1 (by decide)),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1467,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1467,Z1467⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,6,9] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u124 (R u92 Z3094 92) 124),(zp false [17,23,57] [] 0 0 (by decide)),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z883,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (R (R (zp true [19,25,26] [] 0 0 (by decide)) u26 26) u84 84) u90 90) u91 91),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R Z2482 u128 128),(zp false [3,39,57] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3460,(zp false [23,53,54] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 20 3 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R (R Z983 u84 84) u91 91),(R (zp true [7,19,28] [] 0 0 (by decide)) u84 84),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 47 3 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1130,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z1130,Z1130⟩,⟨Z1986,(R (R (R (zp true [25,26,62] [] 0 0 (by decide)) u26 26) u90 90) u91 91),Z1986,Z1986⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z366,(R (R (R (zp true [13,25] [16] 1 0 (by decide)) u26 26) u78 78) u90 90),Z366,Z366⟩,⟨Z1200,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1200,Z1200⟩,⟨Z2092,(zp false [3,39] [40] 1 0 (by decide)),Z2092,Z2092⟩,⟨(R u64 Z2849 64),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [25,62] [32] 0 0 (by decide)) u26 26) u90 90),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1519,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1519,Z1519⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u62 Z3183 62),(zp false [18,23,51] [] 0 0 (by decide)),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 26 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1044,(zp true [7,22,37] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1864,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1864,Z1864⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z277,(zb 54 1 (by decide)),Z277,Z277⟩,⟨Z1147,(R (zp true [11,21,37] [] 0 0 (by decide)) u76 76),Z1147,Z1147⟩,⟨Z2018,(R (R (zp true [25,37,62] [] 0 0 (by decide)) u26 26) u90 90),Z2018,Z2018⟩,⟨Z2776,(zp false [6,39,51] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨Z388,(zp true [14,35] [32] 0 1 (by decide)),Z388,Z388⟩,⟨(R Z1227 u32 32),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2175,(zp false [18,29] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2879,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z2879,Z2879⟩⟩,⟨⟨(R Z746 u16 16),(zp true [35,55] [32] 0 1 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1590,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1590,Z1590⟩,⟨Z2329,(zp false [3,18,51] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3318,(zp false [20,23,39] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 33 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1093,(R (zp true [7,26,47] [] 0 0 (by decide)) u91 91),Z1093,Z1093⟩,⟨Z1888,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1888,Z1888⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,23,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z310,(zb 62 3 (by decide)),Z310,Z310⟩,⟨Z1163,(R (R (R (zp true [11,25,38] [] 0 0 (by decide)) u26 26) u76 76) u90 90),Z1163,Z1163⟩,⟨Z2054,(R (zp true [26,38,41] [] 0 0 (by decide)) u91 91),Z2054,Z2054⟩,⟨Z2810,(zp false [9,23,29] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [21,25] [32] 0 1 (by decide)) u26 26) u90 90),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R (R (zp true [13,25,37] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨bk43.2.1.1.2.1.2,(zp false [29,54] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u124 Z2986 124),(zp false [17,20,24] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z812,(R (R (R (zp true [7,11,25] [] 0 0 (by decide)) u26 26) u76 76) u90 90),Z812,Z812⟩,⟨(R u96 (R u92 Z1652 92) 96),(zp true [14,41,62] [] 0 0 (by decide)),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,29,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3395,(zp false [23,29,30] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z149,(zb 41 1 (by decide)),Z149,Z149⟩,⟨Z1109,(R (R (R (R (zp true [11,13,25] [] 0 0 (by decide)) u26 26) u76 76) u78 78) u90 90),Z1109,Z1109⟩,⟨Z1962,(zp true [22,37,47] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u124 Z2662 124),(zp false [5,53,57] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z345,(zp true [7,62] [32] 0 1 (by decide)),Z345,Z345⟩,⟨Z1184,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1184,Z1184⟩,⟨Z2076,(zp true [35,37,62] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2833,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z2833,Z2833⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R (zp true [25,26] [32] 0 0 (by decide)) u26 26) u90 90) u91 91),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1489,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1489,Z1489⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(zp false [17,29,39] [] 0 0 (by decide)),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨Z906,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z906,Z906⟩,⟨Z1742,(R (R (R (zp true [19,25,38] [] 0 0 (by decide)) u26 26) u84 84) u90 90),Z1742,Z1742⟩,⟨(R Z2486 u128 128),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3465,(zp false [29,30,33] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 22 3 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R Z988 u91 91),(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1833,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1833,Z1833⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 48 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1134,(R (R (R (R (zp true [11,19,25] [] 0 0 (by decide)) u26 26) u76 76) u84 84) u90 90),Z1134,Z1134⟩,⟨Z1990,(R (R (zp true [25,28,41] [] 0 0 (by decide)) u26 26) u90 90),Z1990,Z1990⟩,⟨(R u62 Z2736 62),(zp false [6,23,39] [] 0 0 (by decide)),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1207,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84),Z1207,Z1207⟩,⟨Z2097,(zp false [5,23] [46] 0 1 (by decide)),Z2097,Z2097⟩,⟨(R u64 Z2854 64),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [26,55] [32] 0 1 (by decide)) u91 91),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u62 Z1539 62),(zp true [14,21,37] [] 0 0 (by decide)),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u64 Z3220 64),(zp false [18,29,33] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 29 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1067,(zp true [7,22,62] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1875,(R (zp true [21,26,38] [] 0 0 (by decide)) u91 91),Z1875,Z1875⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z292,(m.conC 9 (by decide)),Z292,Z292⟩,⟨Z1151,(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),Z1151,Z1151⟩,⟨Z2032,(R (R (zp true [25,38,62] [] 0 0 (by decide)) u26 26) u90 90),Z2032,Z2032⟩,⟨Z2783,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2783,Z2783⟩⟩,⟨⟨Z393,(zp true [14,55] [32] 0 1 (by decide)),Z393,Z393⟩,⟨(R u96 Z1236 96),(R (R (R (zp true [13,22,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2201,(zp false [23,53] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨(R Z2888 u128 128),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z750,(zp true [37,41] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R Z1596 u32 32),(R (zp true [14,26,62] [] 0 0 (by decide)) u91 91),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨bk45.2.1.2.2.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3328,(zp false [20,29,30] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 35 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1097,(zp true [7,35,41] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨bk45.1.1.2.2.2.1,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u26 26) u90 90),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.1,(zp false [5,29,30] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z324,(zp true [7,14] [16] 1 0 (by decide)),Z324,Z324⟩,⟨Z1167,(R (R (R (zp true [11,25,62] [] 0 0 (by decide)) u26 26) u76 76) u90 90),Z1167,Z1167⟩,⟨Z2058,(zp true [28,35,47] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z2816,(zp false [9,29,39] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [21,55] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1306 u91 91),(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [17,20,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,11,37] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u96 (R u92 Z1657 92) 96),(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u91 91),(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,29,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3432,(zp false [23,29,53] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z161,(zb 42 0 (by decide)),Z161,Z161⟩,⟨Z1113,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u76 76) u78 78),Z1113,Z1113⟩,⟨Z1967,(zp true [22,38,55] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R u124 Z2671 124),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z349,(R (R (R (zp true [11,25] [16] 1 0 (by decide)) u26 26) u76 76) u90 90),Z349,Z349⟩,⟨Z1188,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),Z1188,Z1188⟩,⟨Z2080,(zp true [35,41,62] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2837,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z2837,Z2837⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (R (zp true [25,35] [16] 1 0 (by decide)) u26 26) u90 90),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1500,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1500,Z1500⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,6,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1768,(R (R (R (zp true [19,25,62] [] 0 0 (by decide)) u26 26) u84 84) u90 90),Z1768,Z1768⟩,⟨bk49.1.1.1.1.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨Z3491,(zp false [29,30,54] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 18 1 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z941,(R (R (zp true [7,14,25] [] 0 0 (by decide)) u26 26) u90 90),Z941,Z941⟩,⟨Z1778,(R (zp true [19,28,55] [] 0 0 (by decide)) u84 84),Z1778,Z1778⟩,⟨bk113.1.1.1.2.1,(zp false [5,9,23] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 44 1 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1123,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u76 76) u78 78),Z1123,Z1123⟩,⟨Z1976,(zp true [22,47,62] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨bk49.2.2.1.2.1,(zp false [6,17,18] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z354,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),Z354,Z354⟩,⟨Z1193,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1193,Z1193⟩,⟨Z2085,(zp true [38,41,55] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨(R u64 Z2842 64),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (zp true [25,41] [32] 0 1 (by decide)) u26 26) u90 90),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1509,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1509,Z1509⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp false [3,9,29] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨(R u64 (R u62 Z3160 62) 64),(zp false [17,53,54] [] 0 0 (by decide)),(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 24 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z996,(zp true [7,21,28] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1852,(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),Z1852,Z1852⟩,⟨bk49.1.2.2.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z261,(zb 51 5 (by decide)),Z261,Z261⟩,⟨Z1140,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u84 84),Z1140,Z1140⟩,⟨Z1995,(R (R (zp true [25,35,41] [] 0 0 (by decide)) u26 26) u90 90),Z1995,Z1995⟩,⟨(R u62 Z2751 62),(zp false [6,29,51] [] 0 0 (by decide)),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z381,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z381,Z381⟩,⟨Z1217,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z1217,Z1217⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2867,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z2867,Z2867⟩⟩,⟨⟨Z688,(zp true [28,47] [16] 1 0 (by decide)),Z688,Z688⟩,⟨Z1583,(R (R (R (zp true [14,25,26] [] 0 0 (by decide)) u26 26) u90 90) u91 91),Z1583,Z1583⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R Z3261 u128 128),(zp false [18,29,57] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 30 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1076,(R (R (zp true [7,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1076,Z1076⟩,⟨Z1881,(zp true [21,37,62] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z298 u78 78),(zb 61 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1156,(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),Z1156,Z1156⟩,⟨Z2047,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u26 26) u90 90),Z2047,Z2047⟩,⟨Z2795,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z2795,Z2795⟩⟩,⟨⟨Z399,(R (zp true [19,35] [16] 1 0 (by decide)) u84 84),Z399,Z399⟩,⟨(R Z1250 u84 84),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2206,(zp false [29,51] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z767,(zp true [41,62] [32] 0 1 (by decide)),Z767,Z767⟩,⟨(R u96 Z1606 96),(zp true [14,35,55] [] 0 0 (by decide)),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨bk45.2.1.2.1.1,(zp false [3,23,33] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3375,(zp false [20,29,54] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 38 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1102,(zp true [7,47,55] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨bk109.1.1.2.2.2.2,(zp true [22,28,41] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2628,(zp false [5,29,54] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z332,(R (R (zp true [7,25] [16] 1 0 (by decide)) u26 26) u90 90),Z332,Z332⟩,⟨Z1177,(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),Z1177,Z1177⟩,⟨Z2063,(zp true [28,38,47] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2821,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2821,Z2821⟩⟩,⟨⟨Z472,(zp true [22,35] [32] 0 1 (by decide)),Z472,Z472⟩,⟨(R Z1383 u28 28),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u124 (R u92 Z3082 92) 124),(zp false [17,23,39] [] 0 0 (by decide)),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,11,62] [] 0 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u96 (R u92 Z1668 92) 96),(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,⟨Z2472,(zp false [3,39,51] [] 0 0 (by decide)),Z2472,Z2472⟩,⟨Z3454,(zp false [23,33,53] [] 0 0 (by decide)),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 20 0 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z960,(zp true [7,14,62] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1782,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1782,Z1782⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 47 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1127,(R (R (R (zp true [11,14,25] [] 0 0 (by decide)) u26 26) u76 76) u90 90),Z1127,Z1127⟩,⟨Z1983,(R (R (R (zp true [25,26,41] [] 0 0 (by decide)) u26 26) u90 90) u91 91),Z1983,Z1983⟩,⟨bk113.2.2.1.1.1,(zp false [6,18,20] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z360,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),Z360,Z360⟩,⟨Z1197,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1197,Z1197⟩,⟨Z2089,(zp false [3,5] [40] 0 0 (by decide)),Z2089,Z2089⟩,⟨Z2846,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z2846,Z2846⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (zp true [25,55] [32] 0 1 (by decide)) u26 26) u90 90),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1515,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1515,Z1515⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u64 (R u62 Z3171 62) 64),(zp false [18,20,57] [] 0 0 (by decide)),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 24 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1005,(R (zp true [7,22,26] [] 0 0 (by decide)) u91 91),Z1005,Z1005⟩,⟨Z1859,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1859,Z1859⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z270,(zb 53 4 (by decide)),Z270,Z270⟩,⟨Z1144,(R (R (zp true [11,21,26] [] 0 0 (by decide)) u76 76) u91 91),Z1144,Z1144⟩,⟨Z2008,(R (R (zp true [25,37,41] [] 0 0 (by decide)) u26 26) u90 90),Z2008,Z2008⟩,⟨Z2764,(zp false [6,30,51] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z385,(R (R (zp true [14,25] [16] 1 0 (by decide)) u26 26) u90 90),Z385,Z385⟩,⟨Z1224,(R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1224,Z1224⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,29] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2873,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z2873,Z2873⟩⟩,⟨⟨(R Z695 u16 16),(zp true [35,37] [32] 0 1 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1587,(R (R (zp true [14,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1587,Z1587⟩,⟨bk109.1.2.1.1.2,(zp false [3,18,29] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u64 Z3272 64),(zp false [18,51,53] [] 0 0 (by decide)),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 33 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1089,(R (R (zp true [7,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1089,Z1089⟩,⟨Z1885,(R (R (R (zp true [22,25,26] [] 0 0 (by decide)) u26 26) u90 90) u91 91),Z1885,Z1885⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,23,33] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z307,(zb 62 0 (by decide)),Z307,Z307⟩,⟨Z1160,(R (R (R (zp true [11,25,28] [] 0 0 (by decide)) u26 26) u76 76) u90 90),Z1160,Z1160⟩,⟨Z2051,(R (zp true [26,35,41] [] 0 0 (by decide)) u91 91),Z2051,Z2051⟩,⟨Z2804,(zp false [9,17,29] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨Z404,(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),Z404,Z404⟩,⟨(R Z1278 u26 26),(R (R (R (R (zp true [13,25,26] [] 0 0 (by decide)) u26 26) u78 78) u90 90) u91 91),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk43.1.2.2.1.2.2,(zp false [29,53] [46] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2942,(zp false [17,18,30] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z775,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u76 76) u84 84),Z775,Z775⟩,⟨Z1613,(zp true [14,38,41] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk109.2.1.2.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3388,(zp false [20,51,53] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 38 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1106,(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u76 76) u78 78) u84 84),Z1106,Z1106⟩,⟨Z1955,(zp true [22,35,41] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2653 u60 60),(zp false [5,39,53] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z336,(zp true [7,35] [32] 0 1 (by decide)),Z336,Z336⟩,⟨Z1181,(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),Z1181,Z1181⟩,⟨Z2068,(zp true [28,47,62] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨Z2828,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(zp true [22,55] [32] 0 1 (by decide)),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1468,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1468,Z1468⟩,⟨(R u107 Z2241 107),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 (R u92 Z3098 92) 124),(zp false [17,24,29] [] 0 0 (by decide)),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z899,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z899,Z899⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (R (zp true [19,25,28] [] 0 0 (by decide)) u26 26) u84 84) u90 90),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2483,(zp false [3,51,53] [] 0 0 (by decide)),Z2483,Z2483⟩,⟨Z3462,(zp false [23,53,57] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 20 4 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R (R Z984 u84 84) u91 91),(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(m.conC 10 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1131,(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),Z1131,Z1131⟩,⟨Z1987,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u26 26) u90 90),Z1987,Z1987⟩,⟨bk113.2.1.2.2.2.2,(zp false [6,20,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z369,(R (R (R (zp true [13,25] [32] 0 1 (by decide)) u26 26) u78 78) u90 90),Z369,Z369⟩,⟨Z1201,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1201,Z1201⟩,⟨Z2093,(zp false [3,39] [46] 0 1 (by decide)),Z2093,Z2093⟩,⟨(R u64 Z2851 64),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [25,62] [32] 0 1 (by decide)) u26 26) u90 90),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1527,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1527,Z1527⟩,⟨(R u45 Z2312 45),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,(zp false [18,23,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 26 4 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1063,(zp true [7,22,38] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1866,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1866,Z1866⟩,⟨bk113.1.2.2.1.1,(zp false [5,17,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z285,(zb 54 2 (by decide)),Z285,Z285⟩,⟨Z1148,(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),Z1148,Z1148⟩,⟨Z2020,(R (R (zp true [25,38,41] [] 0 0 (by decide)) u26 26) u90 90),Z2020,Z2020⟩,⟨Z2779,(zp false [6,51,54] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z390,(zp true [14,41] [16] 1 0 (by decide)),Z390,Z390⟩,⟨(R u96 Z1229 96),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2176,(zp false [18,29] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2882,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z2882,Z2882⟩⟩,⟨⟨(R Z747 u16 16),(zp true [35,62] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1591,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1591,Z1591⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3321,(zp false [20,23,53] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z87,(zb 35 0 (by decide)),Z87,Z87⟩,⟨Z1094,(R (zp true [7,26,62] [] 0 0 (by decide)) u91 91),Z1094,Z1094⟩,⟨Z1889,(R (R (zp true [22,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1889,Z1889⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,23,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z320,(zb 62 4 (by decide)),Z320,Z320⟩,⟨Z1164,(R (R (R (zp true [11,25,41] [] 0 0 (by decide)) u26 26) u76 76) u90 90),Z1164,Z1164⟩,⟨Z2055,(R (zp true [26,41,62] [] 0 0 (by decide)) u91 91),Z2055,Z2055⟩,⟨Z2811,(zp false [9,23,53] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [21,26] [32] 0 1 (by decide)) u91 91),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R (R Z1302 u90 90) u91 91),(R (R (R (zp true [13,25,38] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u43 Z2225 43),(zp false [29,57] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [17,20,29] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u96 Z813 96),(R (R (zp true [7,11,26] [] 0 0 (by decide)) u76 76) u91 91),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u96 Z1653 96),(zp true [14,55,62] [] 0 0 (by decide)),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,29,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3397,(zp false [23,29,33] [] 0 0 (by decide)),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z158,(zb 41 2 (by decide)),Z158,Z158⟩,⟨Z1110,(R (R (R (zp true [11,13,26] [] 0 0 (by decide)) u76 76) u78 78) u91 91),Z1110,Z1110⟩,⟨Z1964,(zp true [22,37,55] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u124 Z2665 124),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z346,(R (R (zp true [11,13] [32] 0 1 (by decide)) u76 76) u78 78),Z346,Z346⟩,⟨Z1185,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1185,Z1185⟩,⟨Z2077,(zp true [35,38,41] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z2834,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z2834,Z2834⟩⟩,⟨⟨Z512,(R (R (R (zp true [25,26] [32] 0 1 (by decide)) u26 26) u90 90) u91 91),Z512,Z512⟩,⟨Z1490,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1490,Z1490⟩,⟨bk43.2.1.2.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u62 bk45.2.2.2.1.1 62),(zp false [17,29,51] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨(R Z907 u26 26),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1754,(R (R (R (zp true [19,25,41] [] 0 0 (by decide)) u26 26) u84 84) u90 90),Z1754,Z1754⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,6,17] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3467,(zp false [29,30,39] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 23 0 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z990,(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),Z990,Z990⟩,⟨Z1837,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z1837,Z1837⟩,⟨bk113.1.1.1.1.1,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 51 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1136,(R (R (R (zp true [11,19,26] [] 0 0 (by decide)) u76 76) u84 84) u91 91),Z1136,Z1136⟩,⟨Z1991,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u26 26) u90 90),Z1991,Z1991⟩,⟨(R u62 Z2743 62),(zp false [6,23,53] [] 0 0 (by decide)),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1208,(R (R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u26 26) u78 78) u84 84) u90 90),Z1208,Z1208⟩,⟨Z2098,(zp false [5,29] [40] 1 0 (by decide)),Z2098,Z2098⟩,⟨(R u64 Z2855 64),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [26,62] [32] 0 1 (by decide)) u91 91),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R Z1540 u26 26) u32 32),(zp true [14,21,38] [] 0 0 (by decide)),(R (R Z1540 u26 26) u32 32),(R (R Z1540 u26 26) u32 32)⟩,⟨bk109.2.1.1.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3237,(zp false [18,29,39] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 29 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1068,(R (R (R (zp true [7,25,26] [] 0 0 (by decide)) u26 26) u90 90) u91 91),Z1068,Z1068⟩,⟨Z1876,(R (zp true [21,26,55] [] 0 0 (by decide)) u91 91),Z1876,Z1876⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(m.conC 2 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1152,(R (R (R (zp true [11,22,25] [] 0 0 (by decide)) u26 26) u76 76) u90 90),Z1152,Z1152⟩,⟨Z2041,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u26 26) u90 90),Z2041,Z2041⟩,⟨(R Z2784 u126 126),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z394,(zp true [14,62] [32] 0 1 (by decide)),Z394,Z394⟩,⟨(R u96 Z1241 96),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2202,(zp false [23,53] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨Z2889,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z2889,Z2889⟩⟩,⟨⟨Z752,(zp true [37,55] [32] 0 1 (by decide)),Z752,Z752⟩,⟨(R Z1597 u32 32),(zp true [14,28,41] [] 0 0 (by decide)),(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨bk45.2.1.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3353,(zp false [20,29,33] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 37 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1098,(zp true [7,37,55] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨bk45.1.2.1.1.2.1,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u26 26) u90 90),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z328,(zp true [7,14] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1168,(R (R (zp true [11,26,35] [] 0 0 (by decide)) u76 76) u91 91),Z1168,Z1168⟩,⟨Z2059,(zp true [28,35,55] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨Z2817,(zp false [9,29,51] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [22,25] [16] 1 0 (by decide)) u26 26) u90 90),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1371,(R (R (R (zp true [13,25,62] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1371,Z1371⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,5,17] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [17,20,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,11,38] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u96 Z1659 96),(R (zp true [19,22,28] [] 0 0 (by decide)) u84 84),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,29,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3433,(zp false [23,29,54] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z164,(zb 42 1 (by decide)),Z164,Z164⟩,⟨Z1114,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u76 76) u78 78),Z1114,Z1114⟩,⟨Z1969,(zp true [22,38,62] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R Z2677 u84 84),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z350,(R (R (R (zp true [11,25] [32] 0 1 (by decide)) u26 26) u76 76) u90 90),Z350,Z350⟩,⟨Z1189,(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),Z1189,Z1189⟩,⟨Z2081,(zp true [35,47,55] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2838,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),Z2838,Z2838⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [25,35] [32] 0 1 (by decide)) u26 26) u90 90),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1501,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1501,Z1501⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,6,54] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk109.2.2.2.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z932 u84 84),(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1769,(R (R (zp true [19,26,62] [] 0 0 (by decide)) u84 84) u91 91),Z1769,Z1769⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,6,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3493,(zp false [29,30,57] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
