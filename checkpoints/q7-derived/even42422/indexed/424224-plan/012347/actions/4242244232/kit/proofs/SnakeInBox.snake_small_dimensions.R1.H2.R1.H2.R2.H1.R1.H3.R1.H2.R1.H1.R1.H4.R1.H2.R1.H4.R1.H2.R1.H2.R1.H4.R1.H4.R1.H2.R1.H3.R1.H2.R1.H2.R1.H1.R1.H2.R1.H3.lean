import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s27658 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 65400553) (lf 3589) (lf 3589)) (node (lf 49100427) (lf 39860248) (lf 49100427) (lf 49100427)) (node (lf 8201201173) (lf 16383592684558) (lf 8201201173) (lf 8201201173)) (node (lf 109267) (lf 13491876431914) (lf 109267) (lf 109267))) (node (node (lf 4758337233296296964) (lf 210207) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 7394316839) (lf 54041628) (lf 7394316839) (lf 7394316839)) (node (lf 5658706694147429402) (lf 14527771484202) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 128667) (lf 8177090283216934) (lf 128667) (lf 128667))) (node (node (lf 4866635141830415366) (lf 211277) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8245948021818506) (lf 27425544236) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 42965956656) (lf 12116138418184) (lf 42965956656) (lf 42965956656)) (lf 64342693)) (node (node (lf 11416119827) (lf 45696558) (lf 11416119827) (lf 11416119827)) (node (lf 5444222897855679502) (lf 34156409914) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 14651005509) (lf 11291506264078) (lf 14651005509) (lf 14651005509)) (lf 34288293551))) (node (node (node (lf 83603) (lf 17557085600958) (lf 83603) (lf 83603)) (node (lf 25677872795) (lf 27688737816) (lf 25677872795) (lf 25677872795)) (node (lf 32930883237) (lf 28363014180) (lf 32930883237) (lf 32930883237)) (node (lf 45591) (lf 16379168218162) (lf 45591) (lf 45591))) (node (node (lf 71179) (lf 207143) (lf 71179) (lf 71179)) (node (lf 86569) (lf 17066630866974) (lf 86569) (lf 86569)) (node (lf 8809037429298330) (lf 14526162962482) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 30255981217) (lf 8597929704060976) (lf 30255981217) (lf 30255981217))) (node (node (lf 7259959083474566) (lf 221527) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8200149517) (lf 17067440370734) (lf 8200149517) (lf 8200149517)) (node (lf 30791801541) (lf 6626774849970184) (lf 30791801541) (lf 30791801541)) (lf 8671741968485542)) (node (node (lf 28635900549) (lf 114851) (lf 28635900549) (lf 28635900549)) (node (lf 25681546895) (lf 58825806) (lf 25681546895) (lf 25681546895)) (node (lf 8317833031813260) (lf 12116141563924) (lf 8317833031813260) (lf 8317833031813260)) (lf 56913))) (node (node (node (lf 43324037) (lf 220075) (lf 43324037) (lf 43324037)) (node (lf 30107057296) (lf 14178781253660) (lf 30107057296) (lf 30107057296)) (node (lf 50163379) (lf 31193907304) (lf 50163379) (lf 50163379)) (node (lf 111193) (lf 16795511613520) (lf 111193) (lf 111193))) (node (node (lf 10342373899) (lf 211253) (lf 10342373899) (lf 10342373899)) (node (lf 46486183) (lf 66665502) (lf 46486183) (lf 46486183)) (node (lf 25416001708) (lf 16246166313022) (lf 25416001708) (lf 25416001708)) (node (lf 124645) (lf 8319479992864828) (lf 124645) (lf 124645))) (node (node (lf 19499129481) (lf 216433) (lf 19499129481) (lf 19499129481)) (node (lf 23801973389) (lf 7472854959427636) (lf 23801973389) (lf 23801973389)) (node (lf 102985) (lf 6624438924614668) (lf 102985) (lf 102985)) (lf 17073762832552)) (node (node (lf 48049811) (lf 13763241588752) (lf 48049811) (lf 48049811)) (node (lf 12868113) (lf 14522125405192) (lf 12868113) (lf 12868113)) (node (lf 32132402831) (lf 8315626333429780) (lf 32132402831) (lf 32132402831)) (lf 30729779))) (node (node (node (lf 52236935) (lf 216337) (lf 52236935) (lf 52236935)) (node (lf 5263726380768838660) (lf 14042952394780) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 47534745) (lf 16795915315236) (lf 47534745) (lf 47534745)) (node (lf 47643) (lf 7331290688813092) (lf 47643) (lf 47643))) (node (node (lf 27560059533) (lf 213313) (lf 27560059533) (lf 27560059533)) (node (lf 87595) (lf 28498241576) (lf 87595) (lf 87595)) (node (lf 34275686063) (lf 16799551514734) (lf 34275686063) (lf 34275686063)) (lf 27576901)) (node (node (lf 23798817417) (lf 42803216) (lf 23798817417) (lf 23798817417)) (node (lf 6589011495) (lf 26891292726) (lf 6589011495) (lf 6589011495)) (node (lf 31329723081) (lf 6204150601765900) (lf 31329723081) (lf 31329723081)) (lf 121453)) (node (node (lf 21649238665) (lf 24465402896) (lf 21649238665) (lf 21649238665)) (node (lf 7933290003) (lf 14523468636172) (lf 7933290003) (lf 7933290003)) (node (lf 30253883085) (lf 16377289169956) (lf 30253883085) (lf 30253883085)) (lf 17075377129684)))) (node (node (node (node (lf 4650039322884967428) (lf 128635) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 9996488740972556) (lf 7470652178059288) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 15717393941) (lf 14521860114452) (lf 15717393941) (lf 15717393941)) (node (lf 109141) (lf 16790411339818) (lf 109141) (lf 109141))) (node (node (lf 27015844487) (lf 218399) (lf 27015844487) (lf 27015844487)) (node (lf 5299825683971458054) (lf 130076) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25685227187) (lf 16795916888106) (lf 25685227187) (lf 25685227187)) (node (lf 24422941) (lf 6697972791801898) (lf 24422941) (lf 24422941))) (node (node (lf 23526186631) (lf 210255) (lf 23526186631) (lf 23526186631)) (node (lf 8200149547) (lf 58808364) (lf 8200149547) (lf 8200149547)) (node (lf 101059) (lf 16239307053064) (lf 101059) (lf 101059)) (lf 27577895)) (node (node (lf 11422413333) (lf 47220276) (lf 11422413333) (lf 11422413333)) (node (lf 32124526251) (lf 27432884296) (lf 32124526251) (lf 32124526251)) (node (lf 14649952781) (lf 13078212672526) (lf 14649952781) (lf 14649952781)) (lf 17486886587598))) (node (node (node (lf 3412485) (lf 197891) (lf 3412485) (lf 3412485)) (node (lf 25677344399) (lf 66662424) (lf 25677344399) (lf 25677344399)) (node (lf 47532693) (lf 28364587050) (lf 47532693) (lf 47532693)) (node (lf 6165082517612825622) (lf 15968193531964) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 37558923) (lf 199979) (lf 37558923) (lf 37558923)) (node (lf 6587436553) (lf 24469072926) (lf 6587436553) (lf 6587436553)) (node (lf 16021037) (lf 16383602121778) (lf 16021037) (lf 16021037)) (node (lf 15491735330976) (lf 6697973865543730) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 10876100109) (lf 220075) (lf 10876100109) (lf 10876100109)) (node (lf 14645746213) (lf 28499814446) (lf 14645746213) (lf 14645746213)) (node (lf 8036082504795268) (lf 6697968228399112) (lf 8036082504795268) (lf 8036082504795268)) (lf 33481412297)) (node (node (lf 7471476828873860) (lf 127171) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 6697148857535630) (lf 65120340) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 14919441935) (lf 14315164835860) (lf 14919441935) (lf 14919441935)) (lf 28627537))) (node (node (node (lf 51714693) (lf 206089) (lf 51714693) (lf 51714693)) (node (lf 20003) (lf 12392604915740) (lf 20003) (lf 20003)) (node (lf 50163351) (lf 32804520052) (lf 50163351) (lf 50163351)) (node (lf 59093717) (lf 6626091413294116) (lf 59093717) (lf 59093717))) (node (node (lf 10342375949) (lf 213303) (lf 10342375949) (lf 10342375949)) (node (lf 61166247) (lf 7190003980462120) (lf 61166247) (lf 61166247)) (node (lf 16545327) (lf 15971289976900) (lf 16545327) (lf 16545327)) (lf 124647)) (node (node (lf 21647138441) (lf 205173) (lf 21647138441) (lf 21647138441)) (node (lf 31856089741) (lf 27427641396) (lf 31856089741) (lf 31856089741)) (node (lf 14114132489) (lf 11703822603276) (lf 14114132489) (lf 14114132489)) (lf 29152811)) (node (node (lf 6414433838244998) (lf 37763088) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25105) (lf 14525078206472) (lf 25105) (lf 25105)) (node (lf 8389164117101710) (lf 8597925945964564) (lf 8389164117101710) (lf 8389164117101710)) (lf 8813030826419378))) (node (node (node (lf 43855495) (lf 206101) (lf 43855495) (lf 43855495)) (node (lf 30781297317) (lf 14180660309020) (lf 30781297317) (lf 30781297317)) (node (lf 24474898584) (lf 14525354507302) (lf 24474898584) (lf 24474898584)) (node (lf 6237280849675981850) (lf 8177090014781476) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 14041896524426) (lf 222127) (lf 14041896524426) (lf 14041896524426)) (node (lf 5372023466279846922) (lf 23398997036) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 34275683999) (lf 6624300948789256) (lf 34275683999) (lf 34275683999)) (lf 28625445)) (node (node (lf 6203464102779016) (lf 39880216) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 6589009423) (lf 58813494) (lf 6589009423) (lf 6589009423)) (node (lf 8177095005538440) (lf 6626775386841100) (lf 8177095005538440) (lf 8177095005538440)) (lf 31871310509)) (node (node (lf 42283657) (lf 7191375148781584) (lf 42283657) (lf 42283657)) (node (lf 5516420680164066322) (lf 16795909023756) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 30253883025) (lf 12254388970534) (lf 30253883025) (lf 30253883025)) (lf 16868812368052)))) (node (node (node (node (lf 83589) (lf 66975467) (lf 83589) (lf 83589)) (node (lf 9998691925764108) (lf 23393754136) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 15717386773) (lf 14523739169812) (lf 15717386773) (lf 15717386773)) (node (lf 6128983214411523092) (lf 15966582919216) (lf 6128983214411523092) (lf 6128983214411523092))) (node (node (lf 27017945737) (lf 202021) (lf 27017945737) (lf 27017945737)) (node (lf 24607805063) (lf 6415534129699870) (lf 24607805063) (lf 24607805063)) (node (lf 25684698795) (lf 14527773057072) (lf 25684698795) (lf 25684698795)) (node (lf 58043085) (lf 6626917657633840) (lf 58043085) (lf 58043085))) (node (node (lf 27829019279) (lf 221519) (lf 27829019279) (lf 27829019279)) (node (lf 6051088909) (lf 17066635061294) (lf 6051088909) (lf 6051088909)) (node (lf 11428729413) (lf 6625950216243208) (lf 11428729413) (lf 11428729413)) (lf 64869095)) (node (node (lf 4974933052512019460) (lf 34142514230) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 25682075279) (lf 66687048) (lf 25682075279) (lf 25682075279)) (node (lf 31864494795) (lf 6626775655276558) (lf 31864494795) (lf 31864494795)) (lf 17486885526702))) (node (node (node (lf 5511685) (lf 201987) (lf 5511685) (lf 5511685)) (node (lf 7824008820894862) (lf 13765120637980) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8597930391455892) (lf 28366684210) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 111255) (lf 14319194513470) (lf 111255) (lf 111255))) (node (node (lf 40705675) (lf 216367) (lf 40705675) (lf 40705675)) (node (lf 14105727525) (lf 25005945886) (lf 14105727525) (lf 14105727525)) (node (lf 16017949) (lf 14526165583932) (lf 16017949) (lf 16017949)) (node (lf 51779) (lf 8597929972496434) (lf 51779) (lf 51779))) (node (node (lf 6581131785) (lf 207203) (lf 6581131785) (lf 6581131785)) (node (lf 23801976461) (lf 15417637628980) (lf 23801976461) (lf 23801976461)) (node (lf 20746823) (lf 7331424369671176) (lf 20746823) (lf 20746823)) (lf 33481411241)) (node (node (lf 8139287) (lf 6132545443344400) (lf 8139287) (lf 8139287)) (node (lf 8386960790473870) (lf 130272) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 6020685853485730830) (lf 6274108103346196) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 28615217))) (node (node (node (lf 6907426824589445) (lf 206093) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 85667) (lf 14591636559900) (lf 85667) (lf 85667)) (node (lf 25683650199) (lf 14523743364132) (lf 25683650199) (lf 25683650199)) (node (lf 59093705) (lf 6626366291203108) (lf 59093705) (lf 59093705))) (node (node (lf 4830535838627795972) (lf 212283) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31319216805) (lf 15417634483240) (lf 31319216805) (lf 31319216805)) (node (lf 16539167) (lf 15971293122640) (lf 16539167) (lf 16539167)) (lf 120515)) (node (node (lf 28093784719) (lf 215971) (lf 28093784719) (lf 28093784719)) (node (lf 31859235469) (lf 58812468) (lf 31859235469) (lf 31859235469)) (node (lf 31325523653) (lf 15964430192652) (lf 31325523653) (lf 31325523653)) (lf 62248651)) (node (node (lf 19253271211028) (lf 22586347536) (lf 19253271211028) (lf 19253271211028)) (node (lf 12186746441872) (lf 14311929716744) (lf 12186746441872) (lf 12186746441872)) (node (lf 10892384785) (lf 12116681580580) (lf 10892384785) (lf 10892384785)) (lf 13096641922902068))) (node (node (node (lf 9802355207) (lf 217369) (lf 9802355207) (lf 9802355207)) (node (lf 30783396517) (lf 14045636759580) (lf 30783396517) (lf 30783396517)) (node (lf 33333268632) (lf 16246160021542) (lf 33333268632) (lf 33333268632)) (node (lf 128733) (lf 6274935152992294) (lf 128733) (lf 128733))) (node (node (lf 6312697355) (lf 204101) (lf 6312697355) (lf 6312697355)) (node (lf 23533541003) (lf 24204306476) (lf 23533541003) (lf 23533541003)) (node (lf 17480431529118) (lf 6624438387743752) (lf 17480431529118) (lf 17480431529118)) (lf 62247653)) (node (node (lf 7088659) (lf 99868) (lf 7088659) (lf 7088659)) (node (lf 8468059687) (lf 26892341306) (lf 8468059687) (lf 8468059687)) (node (lf 20748875) (lf 7331287467587596) (lf 20748875) (lf 20748875)) (lf 16317982808236)) (node (node (lf 79387) (lf 27418204176) (lf 79387) (lf 79387)) (node (lf 32664021683) (lf 14522126978062) (lf 32664021683) (lf 32664021683)) (node (lf 30253879953) (lf 14315973287974) (lf 30253879953) (lf 30253879953)) (lf 65400563)))) (node (node (node (node (lf 83591) (lf 34291445439) (lf 83591) (lf 83591)) (node (lf 10069198377858062) (lf 25004373016) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 47539861) (lf 15971277393940) (lf 47539861) (lf 47539861)) (node (lf 8599858840176788) (lf 13080633310258) (lf 8599858840176788) (lf 8599858840176788))) (node (node (lf 7048438653193348) (lf 197927) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 8104935923207842) (lf 15416558115870) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 6697975103968410) (lf 16383601597488) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 114383) (lf 7331292299425840) (lf 114383) (lf 114383))) (node (node (lf 6132957785691270) (lf 217429) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 14641550861) (lf 24473267246) (lf 14641550861) (lf 14641550861)) (node (lf 5840189336935760900) (lf 6626087655197704) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 62770887)) (node (node (lf 28635900563) (lf 53577292) (lf 28635900563) (lf 28635900563)) (node (lf 23533014671) (lf 65116236) (lf 23533014671) (lf 23533014671)) (node (lf 31864494733) (lf 8386818906552334) (lf 31864494733) (lf 31864494733)) (lf 29153841))) (node (node (node (lf 18098693) (lf 206083) (lf 18098693) (lf 18098693)) (node (lf 30241275537) (lf 11979749609500) (lf 30241275537) (lf 30241275537)) (node (lf 10911423350197270) (lf 29980442686) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 126663) (lf 16244145182788) (lf 126663) (lf 126663))) (node (node (lf 53302923) (lf 202035) (lf 53302923) (lf 53302923)) (node (lf 10421727417093128) (lf 27690310686) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 25416001708) (lf 16383604743228) (lf 25416001708) (lf 25416001708)) (node (lf 58947) (lf 8176268602279996) (lf 58947) (lf 58947))) (node (node (lf 9573450028423176) (lf 203117) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 31855040165) (lf 17067441943604) (lf 31855040165) (lf 31855040165)) (node (lf 52792967) (lf 8388192490790920) (lf 52792967) (lf 52792967)) (lf 17073763371176)) (node (node (lf 41759383) (lf 11839088900112) (lf 41759383) (lf 41759383)) (node (lf 12869137) (lf 14518904167432) (lf 12869137) (lf 12869137)) (node (lf 28105870991) (lf 6626364143719444) (lf 28105870991) (lf 28105870991)) (lf 41521))) (node (node (node (lf 10231303) (lf 206095) (lf 10231303) (lf 10231303)) (node (lf 7125357093) (lf 14042147085340) (lf 7125357093) (lf 7125357093)) (node (lf 65367733) (lf 14527769911332) (lf 65367733) (lf 65367733)) (node (lf 56988313) (lf 8315628480913444) (lf 56988313) (lf 56988313))) (node (node (lf 27552717451) (lf 203069) (lf 27552717451) (lf 27552717451)) (node (lf 46486153) (lf 7472853348814888) (lf 46486153) (lf 46486153)) (node (lf 25684700847) (lf 16386429344872) (lf 25684700847) (lf 25684700847)) (lf 8530729332999330)) (node (node (lf 28089588361) (lf 211867) (lf 28089588361) (lf 28089588361)) (node (lf 8316454742348940) (lf 7471893155181622) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 31327621829) (lf 6625950753114124) (lf 31327621829) (lf 31327621829)) (lf 62772907)) (node (node (lf 21649239701) (lf 17065821887504) (lf 21649239701) (lf 21649239701)) (node (lf 23801712784) (lf 16795907975176) (lf 23801712784) (lf 23801712784)) (node (lf 21273161) (lf 13491071125540) (lf 21273161) (lf 21273161)) (lf 33484557013))) (node (node (node (lf 9808650761) (lf 212253) (lf 9808650761) (lf 9808650761)) (node (lf 8033879178167428) (lf 14183613110300) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8202774059) (lf 14523744937002) (lf 8202774059) (lf 8202774059)) (node (lf 128723) (lf 6626916315456550) (lf 128723) (lf 128723))) (node (node (lf 6316367371) (lf 213321) (lf 6316367371) (lf 6316367371)) (node (lf 31590276779) (lf 7191378906877996) (lf 31590276779) (lf 31590276779)) (node (lf 16546353) (lf 7328538151626760) (lf 16546353) (lf 16546353)) (lf 64346853)) (node (node (lf 47001235) (lf 14591120418856) (lf 47001235) (lf 47001235)) (node (lf 14914706987) (lf 17482444741690) (lf 14914706987) (lf 14914706987)) (node (lf 54367883) (lf 8317824282959884) (lf 54367883) (lf 54367883)) (lf 29152847)) (node (node (lf 41760403) (lf 65085456) (lf 41760403) (lf 41760403)) (node (lf 8527424074368146) (lf 14525348215822) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 15421267873936) (lf 12117486886954) (lf 15421267873936) (lf 15421267873936)) (lf 66973427))))) (node (node (node (node (node (lf 5639) (lf 65399529) (lf 5639) (lf 5639)) (node (lf 12803069781130) (lf 7188490004479000) (lf 12803069781130) (lf 12803069781130)) (node (lf 15719492147) (lf 16795909548046) (lf 15719492147) (lf 15719492147)) (node (lf 108227) (lf 14316510158890) (lf 108227) (lf 108227))) (node (node (lf 4758337233298133510) (lf 213279) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 5298136284355380230) (lf 55617564) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 5660817894048293930) (lf 15971283161130) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 8811378329097370) (lf 6626779413372970) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 21378702987) (lf 212301) (lf 21378702987) (lf 21378702987)) (node (lf 8245948290253962) (lf 17482172635180) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 99907) (lf 12253577372680) (lf 99907) (lf 99907)) (lf 60132005)) (node (node (lf 3898878469) (lf 51207214) (lf 3898878469) (lf 3898878469)) (node (lf 23802500775) (lf 66679866) (lf 23802500775) (lf 23802500775)) (node (lf 10891856397) (lf 12116139991054) (lf 10891856397) (lf 10891856397)) (lf 34288291535))) (node (node (node (lf 99987) (lf 17557083503806) (lf 99987) (lf 99987)) (node (lf 21650812559) (lf 28494047256) (lf 21650812559) (lf 21650812559)) (node (lf 49638053) (lf 29973626916) (lf 49638053) (lf 49638053)) (node (lf 60999) (lf 16791485081650) (lf 60999) (lf 60999))) (node (node (lf 3938827) (lf 214313) (lf 3938827) (lf 3938827)) (node (lf 6587436581) (lf 24200636446) (lf 6587436581) (lf 6587436581)) (node (lf 8809174868251802) (lf 14527773581362) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 15491736383696) (lf 8317004481071152) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 74257) (lf 212315) (lf 74257) (lf 74257)) (node (lf 14645748269) (lf 25010140206) (lf 14645748269) (lf 14645748269)) (node (lf 28642216581) (lf 7330462296989704) (lf 28642216581) (lf 28642216581)) (lf 119401)) (node (node (lf 12389946041476) (lf 114883) (lf 12389946041476) (lf 12389946041476)) (node (lf 32128196263) (lf 65117262) (lf 32128196263) (lf 32128196263)) (node (lf 8318658068976780) (lf 12253580518420) (lf 8318658068976780) (lf 8318658068976780)) (lf 56881))) (node (node (node (lf 51712645) (lf 222127) (lf 51712645) (lf 51712645)) (node (lf 15414813339792) (lf 14591099686940) (lf 15414813339792) (lf 15414813339792)) (node (lf 48064167) (lf 31730778220) (lf 48064167) (lf 48064167)) (node (lf 23374409) (lf 16386952846444) (lf 23374409) (lf 23374409))) (node (node (lf 10346568203) (lf 214325) (lf 10346568203) (lf 10346568203)) (node (lf 23800925833) (lf 23129511976) (lf 23800925833) (lf 23800925833)) (node (lf 49637548) (lf 16383605267518) (lf 49637548) (lf 49637548)) (node (lf 117443) (lf 8389848737566780) (lf 117443) (lf 117443))) (node (node (lf 21647138445) (lf 218023) (lf 21647138445) (lf 21647138445)) (node (lf 31856089765) (lf 26890768436) (lf 31856089765) (lf 31856089765)) (node (lf 14114132549) (lf 7328126371634188) (lf 14114132549) (lf 14114132549)) (lf 120427)) (node (node (lf 41758343) (lf 14038120544272) (lf 41758343) (lf 41758343)) (node (lf 25133) (lf 14522662278152) (lf 25133) (lf 25133)) (node (lf 8389164252632262) (lf 6626913899537428) (lf 8389164252632262) (lf 8389164252632262)) (lf 64349875))) (node (node (node (lf 39657095) (lf 198933) (lf 39657095) (lf 39657095)) (node (lf 5263726381305709572) (lf 14592710305820) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 65366697) (lf 14522670142502) (lf 65366697) (lf 65366697)) (node (lf 63051) (lf 8175715625236516) (lf 63051) (lf 63051))) (node (node (lf 27560057477) (lf 215361) (lf 27560057477) (lf 27560057477)) (node (lf 7931189803) (lf 58806312) (lf 7931189803) (lf 7931189803)) (node (lf 34275686047) (lf 5005819820644360) (lf 34275686047) (lf 34275686047)) (lf 27576869)) (node (node (lf 28093784713) (lf 51191824) (lf 28093784713) (lf 28093784713)) (node (lf 8468586027) (lf 27428165686) (lf 8468586027) (lf 8468586027)) (node (lf 31327621769) (lf 6626363069977612) (lf 31327621769) (lf 31327621769)) (lf 28625485)) (node (node (lf 42283669) (lf 15418165064720) (lf 42283669) (lf 42283669)) (node (lf 15450533427) (lf 14525079255052) (lf 15450533427) (lf 15450533427)) (node (lf 28105874065) (lf 16789606033444) (lf 28105874065) (lf 28105874065)) (lf 17075377129652)))) (node (node (node (node (lf 69253) (lf 32302651) (lf 69253) (lf 69253)) (node (lf 9998687764228108) (lf 22588444696) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8201194005) (lf 14522128550932) (lf 8201194005) (lf 8201194005)) (node (lf 15725791765) (lf 12255731147824) (lf 15725791765) (lf 15725791765))) (node (node (lf 27017941639) (lf 220447) (lf 27017941639) (lf 27017941639)) (node (lf 5299825684776764422) (lf 15415752806430) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 25685227163) (lf 14523746509872) (lf 25685227163) (lf 25685227163)) (node (lf 24418845) (lf 8316453919946794) (lf 24418845) (lf 24418845))) (node (node (lf 27821153927) (lf 215375) (lf 27821153927) (lf 27821153927)) (node (lf 6588487181) (lf 65099820) (lf 6588487181) (lf 6588487181)) (node (lf 102083) (lf 16789062871048) (lf 102083) (lf 102083)) (lf 29150759)) (node (node (lf 11416119813) (lf 51210292) (lf 11416119813) (lf 11416119813)) (node (lf 25682075303) (lf 28506630216) (lf 25682075303) (lf 25682075303)) (node (lf 5984586550283113540) (lf 16239308625934) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 17486886587566))) (node (node (node (lf 5509637) (lf 199555) (lf 5509637) (lf 5509637)) (node (lf 7821947101064334) (lf 11566088993820) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 64318117) (lf 29975199786) (lf 64318117) (lf 64318117)) (node (lf 111315) (lf 16243071440956) (lf 111315) (lf 111315))) (node (node (lf 40704651) (lf 203051) (lf 40704651) (lf 40704651)) (node (lf 14105727527) (lf 17479216163870) (lf 14105727527) (lf 14105727527)) (node (lf 16021021) (lf 16795918985266) (lf 16021021) (lf 16021021)) (node (lf 52837) (lf 8175717504284722) (lf 52837) (lf 52837))) (node (node (lf 6581132809) (lf 197987) (lf 6581132809) (lf 6581132809)) (node (lf 14641547789) (lf 58809390) (lf 14641547789) (lf 14641547789)) (node (lf 8036632260609156) (lf 6909074462504968) (lf 8036632260609156) (lf 8036632260609156)) (lf 33481412265)) (node (node (lf 14592727393412) (lf 130211) (lf 14592727393412) (lf 14592727393412)) (node (lf 8386960926004390) (lf 66693204) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 6020685853485732934) (lf 16239310198804) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 28627505))) (node (node (node (lf 43330181) (lf 198925) (lf 43330181) (lf 43330181)) (node (lf 22051) (lf 12530044393500) (lf 22051) (lf 22051)) (node (lf 48058007) (lf 32807665780) (lf 48058007) (lf 48058007)) (node (lf 56994505) (lf 7329778860313636) (lf 56994505) (lf 56994505))) (node (node (lf 10346576397) (lf 214327) (lf 10346576397) (lf 10346576397)) (node (lf 31317118601) (lf 7471478959269928) (lf 31317118601) (lf 31317118601)) (node (lf 16545311) (lf 16246167885892) (lf 16545311) (lf 16545311)) (lf 118467)) (node (node (lf 23794622089) (lf 207221) (lf 23794622089) (lf 23794622089)) (node (lf 25412586125) (lf 27696077876) (lf 25412586125) (lf 25412586125)) (node (lf 5912387943877872708) (lf 12116139466764) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 28087851)) (node (node (lf 78361) (lf 21244165136) (lf 78361) (lf 78361)) (node (lf 23802501801) (lf 14525346642952) (lf 23802501801) (lf 23802501801)) (node (lf 107089) (lf 8319474624155668) (lf 107089) (lf 107089)) (lf 125557))) (node (node (node (lf 52252295) (lf 211225) (lf 52252295) (lf 52252295)) (node (lf 24337795717) (lf 47737884) (lf 24337795717) (lf 24337795717)) (node (lf 33333799080) (lf 14526159816742) (lf 33333799080) (lf 33333799080)) (node (lf 114397) (lf 8317827504185380) (lf 114397) (lf 114397))) (node (node (lf 14041895736452) (lf 198981) (lf 14041895736452) (lf 14041895736452)) (node (lf 5372024290913567754) (lf 7049267027929132) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 34275679903) (lf 7327988395808776) (lf 34275679903) (lf 34275679903)) (lf 30722629)) (node (node (lf 7329364009621640) (lf 51195928) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 14911036967) (lf 65104950) (lf 14911036967) (lf 14911036967)) (node (lf 8177644761352328) (lf 7330462833860620) (lf 8177644761352328) (lf 8177644761352328)) (lf 31869737645)) (node (node (lf 56967833) (lf 7261743893483536) (lf 56967833) (lf 56967833)) (node (lf 5516420955041973266) (lf 14519711049742) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 30253882057) (lf 12941583743014) (lf 30253882057) (lf 30253882057)) (lf 17075373451444)))) (node (node (node (node (lf 99973) (lf 66975419) (lf 99973) (lf 99973)) (node (lf 81439) (lf 24199063576) (lf 81439) (lf 81439)) (node (lf 10844766129644564) (lf 14525081352212) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 8600134121530564) (lf 16241460828208) (lf 8600134121530564) (lf 8600134121530564))) (node (node (lf 27022140041) (lf 204069) (lf 27022140041) (lf 27022140041)) (node (lf 31052357287) (lf 6556271619103774) (lf 31052357287) (lf 31052357287)) (node (lf 25684698779) (lf 15971284734000) (lf 25684698779) (lf 25684698779)) (node (lf 48719) (lf 8315767530480688) (lf 48719) (lf 48719))) (node (node (lf 23529856651) (lf 211285) (lf 23529856651) (lf 23529856651)) (node (lf 14641550885) (lf 24204830766) (lf 14641550885) (lf 14641550885)) (node (lf 13576213061) (lf 7329637663262728) (lf 13576213061) (lf 13576213061)) (lf 61198023)) (node (node (lf 4974933053048890372) (lf 48842298) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 32128197295) (lf 27702369356) (lf 32128197295) (lf 32128197295)) (node (lf 28105348749) (lf 7330463102296078) (lf 28105348749) (lf 28105348749)) (lf 29153897))) (node (node (node (lf 9705989) (lf 203659) (lf 9705989) (lf 9705989)) (node (lf 7824008685366414) (lf 14039999593500) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 93751) (lf 29977296946) (lf 93751) (lf 93751)) (node (lf 108231) (lf 16243339876414) (lf 108231) (lf 108231))) (node (node (lf 44899979) (lf 220463) (lf 44899979) (lf 44899979)) (node (lf 14103628297) (lf 17479753036830) (lf 14103628297) (lf 14103628297)) (node (lf 16013853) (lf 14527776202812) (lf 16013853) (lf 16013853)) (node (lf 54887) (lf 8316592432643122) (lf 54887) (lf 54887))) (node (node (lf 10876099081) (lf 209251) (lf 10876099081) (lf 10876099081)) (node (lf 31856089771) (lf 24474840116) (lf 31856089771) (lf 31856089771)) (node (lf 27041351) (lf 7331836686534664) (lf 27041351) (lf 27041351)) (lf 31332864681)) (node (node (lf 14430743) (lf 7469551592681488) (lf 14430743) (lf 14430743)) (node (lf 90673) (lf 130296) (lf 90673) (lf 90673)) (node (lf 32132931275) (lf 6625951826855956) (lf 32132931275) (lf 32132931275)) (lf 53841))) (node (node (node (lf 69127) (lf 208141) (lf 69127) (lf 69127)) (node (lf 87715) (lf 45111324) (lf 87715) (lf 87715)) (node (lf 8668436843023510) (lf 14525085546532) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 65389273) (lf 8315216164049956) (lf 65389273) (lf 65389273))) (node (node (lf 4830535840238408708) (lf 215355) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 44386953) (lf 24471694376) (lf 44386953) (lf 44386953)) (node (lf 8471211551) (lf 16246171031632) (lf 8471211551) (lf 8471211551)) (lf 120483)) (node (node (lf 28097979023) (lf 199555) (lf 28097979023) (lf 28097979023)) (node (lf 6626779844921484) (lf 65103924) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 31327621831) (lf 16239308101644) (lf 31327621831) (lf 31327621831)) (lf 62248619)) (node (node (lf 9857674860046344) (lf 17477333438480) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 23802239144) (lf 15971274248200) (lf 23802239144) (lf 23802239144)) (node (lf 21274185) (lf 12254120535076) (lf 21274185) (lf 21274185)) (lf 25579375077428))) (node (node (node (lf 5509485061) (lf 218393) (lf 5509485061) (lf 5509485061)) (node (lf 30783392389) (lf 14183076237340) (lf 30783392389) (lf 30783392389)) (node (lf 95803) (lf 16383598976038) (lf 95803) (lf 95803)) (node (lf 113307) (lf 6626778876502054) (lf 113307) (lf 113307))) (node (node (lf 6316368399) (lf 206149) (lf 6316368399) (lf 6316368399)) (node (lf 31587130027) (lf 24472742956) (lf 31587130027) (lf 31587130027)) (node (lf 17480431525022) (lf 7328125834763272) (lf 17480431525022) (lf 17480431525022)) (lf 64344805)) (node (node (lf 13380115) (lf 42810398) (lf 13380115) (lf 13380115)) (node (lf 6319525391) (lf 27429214266) (lf 6319525391) (lf 6319525391)) (node (lf 54368971) (lf 8175712404011020) (lf 54368971) (lf 54368971)) (lf 31871047852)) (node (node (lf 8141339) (lf 27686640656) (lf 8141339) (lf 8141339)) (node (lf 6556824359486610) (lf 14522663851022) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 14390073069712) (lf 16240118650918) (lf 14390073069712) (lf 14390073069712)) (lf 66974455)))) (node (node (node (node (lf 99975) (lf 34291441343) (lf 99975) (lf 99975)) (node (lf 10069198377856014) (lf 7472851201331224) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 64318131) (lf 16246155302932) (lf 64318131) (lf 64318131)) (node (lf 8600133718083732) (lf 13492950173746) (lf 8600133718083732) (lf 8600133718083732))) (node (node (lf 7048439726935172) (lf 200999) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8104385361822854) (lf 23395327006) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8809175004832938) (lf 16795918460976) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 130783) (lf 8175717235849264) (lf 130783) (lf 130783))) (node (node (lf 7258857692533894) (lf 221525) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8200149541) (lf 7190417102631982) (lf 8200149541) (lf 8200149541)) (node (lf 28642218693) (lf 7329775102217224) (lf 28642218693) (lf 28642218693)) (lf 62770855)) (node (node (lf 24333593221) (lf 54101582) (lf 24333593221) (lf 24333593221)) (node (lf 32123999911) (lf 34156419148) (lf 32123999911) (lf 32123999911)) (node (lf 31863442061) (lf 11291507836948) (lf 31863442061) (lf 31863442061)) (lf 56937))) (node (node (node (lf 18106885) (lf 207763) (lf 18106885) (lf 18106885)) (node (lf 30241272465) (lf 12392068042780) (lf 30241272465) (lf 30241272465)) (node (lf 10915272581735462) (lf 28371402820) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 102039) (lf 16793901000772) (lf 102039) (lf 102039))) (node (node (lf 7118946179815563) (lf 205107) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 23800925861) (lf 28495620126) (lf 23800925861) (lf 23800925861)) (node (lf 25416001708) (lf 16795921606716) (lf 25416001708) (lf 25416001708)) (node (lf 6381115388755739682) (lf 8177093236006972) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 9575653213215756) (lf 207213) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 31859235499) (lf 25011713076) (lf 31859235499) (lf 31859235499)) (node (lf 60661447) (lf 8599298724896776) (lf 60661447) (lf 60661447)) (lf 16042568028328)) (node (node (lf 40185479) (lf 11976528377872) (lf 40185479) (lf 40185479)) (node (lf 25135) (lf 14519709476872) (lf 25135) (lf 25135)) (node (lf 32132931215) (lf 6626776460582932) (lf 32132931215) (lf 32132931215)) (lf 12955422593949744))) (node (node (node (lf 37556871) (lf 211217) (lf 37556871) (lf 37556871)) (node (lf 5262036981152760836) (lf 14179586563100) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 48059033) (lf 15971281588260) (lf 48059033) (lf 48059033)) (node (lf 65385113) (lf 6626916047021092) (lf 65385113) (lf 65385113))) (node (node (lf 27560057483) (lf 205117) (lf 27560057483) (lf 27560057483)) (node (lf 61170345) (lf 26887622696) (lf 61170345) (lf 61170345)) (node (lf 25684700831) (lf 16798746208360) (lf 25684700831) (lf 25684700831)) (lf 117349)) (node (node (lf 23798817421) (lf 99875) (lf 23798817421) (lf 23798817421)) (node (lf 8316454338906252) (lf 17067442467894) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 28104297097) (lf 7329638200133644) (lf 28104297097) (lf 28104297097)) (lf 65918635)) (node (node (lf 20574972553) (lf 23391656976) (lf 20574972553) (lf 20574972553)) (node (lf 91699) (lf 14519710525452) (lf 91699) (lf 91699)) (node (lf 21273105) (lf 14315704852516) (lf 21273105) (lf 21273105)) (lf 33484556981))) (node (node (node (lf 9808654857) (lf 215325) (lf 9808654857) (lf 9808654857)) (node (lf 8034428933981316) (lf 53516316) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 8471209515) (lf 14525087119402) (lf 8471209515) (lf 8471209515)) (node (lf 108187) (lf 6697972254930982) (lf 108187) (lf 108187))) (node (node (lf 10611334663) (lf 214345) (lf 10611334663) (lf 10611334663)) (node (lf 6556273527833738) (lf 7472853885685804) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 32317) (lf 11291504691208) (lf 32317) (lf 32317)) (lf 62245573)) (node (node (lf 7400970914441363) (lf 30108894760) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 14910510607) (lf 28502960186) (lf 14910510607) (lf 14910510607)) (node (lf 8247326714725514) (lf 8319473550413836) (lf 8247326714725514) (lf 8247326714725514)) (lf 29150799)) (node (node (lf 41760395) (lf 66658320) (lf 41760395) (lf 41760395)) (node (lf 8527424342803602) (lf 14526153525262) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 108115) (lf 12254925841450) (lf 108115) (lf 108115)) (lf 66973415))))) (node (node (node (node (node (lf 9735) (lf 65393369) (lf 9735) (lf 9735)) (node (lf 8194894349) (lf 17063676492824) (lf 8194894349) (lf 8194894349)) (node (lf 7126927893) (lf 28361959444) (lf 7126927893) (lf 7126927893)) (node (lf 124627) (lf 15965777612842) (lf 124627) (lf 124627))) (node (node (lf 4758337233298133508) (lf 215327) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 5299825684777029154) (lf 114716) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 5660817894048293914) (lf 16246161070122) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 113245) (lf 8315629286219818) (lf 113245) (lf 113245))) (node (node (lf 23526186635) (lf 216397) (lf 23526186635) (lf 23526186635)) (node (lf 88621) (lf 27693980716) (lf 88621) (lf 88621)) (node (lf 35395) (lf 12940772145160) (lf 35395) (lf 35395)) (lf 118375)) (node (node (lf 7121154581) (lf 47212579) (lf 7121154581) (lf 7121154581)) (node (lf 25682075307) (lf 7262026287585352) (lf 25682075307) (lf 25682075307)) (node (lf 14651005453) (lf 12253578945550) (lf 14651005453) (lf 14651005453)) (lf 34288291503))) (node (node (node (lf 6836920372497540) (lf 17556546632894) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 25677872791) (lf 58798104) (lf 25677872791) (lf 25677872791)) (node (lf 49638037) (lf 28363538470) (lf 49638037) (lf 49638037)) (node (lf 36375) (lf 13081975487548) (lf 36375) (lf 36375))) (node (node (lf 11278859) (lf 216361) (lf 11278859) (lf 11278859)) (node (lf 5513169417) (lf 6556821374921758) (lf 5513169417) (lf 5513169417)) (node (lf 96829) (lf 15971285258290) (lf 96829) (lf 96829)) (node (lf 7931769028452512) (lf 8387373225773104) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 2285640201) (lf 221531) (lf 2285640201) (lf 2285640201)) (node (lf 14642600461) (lf 26889195566) (lf 14642600461) (lf 14642600461)) (node (lf 8036632798268098) (lf 8174887233413128) (lf 8036632798268098) (lf 8036632798268098)) (lf 27562537)) (node (node (lf 14588969297028) (lf 66699459) (lf 14588969297028) (lf 14588969297028)) (node (lf 32123997839) (lf 66690126) (lf 32123997839) (lf 32123997839)) (node (lf 8318657665534092) (lf 12940775290900) (lf 8318657665534092) (lf 8318657665534092)) (lf 29139505))) (node (node (node (lf 39131781) (lf 198921) (lf 39131781) (lf 39131781)) (node (lf 30107054224) (lf 44060700) (lf 30107054224) (lf 30107054224)) (node (lf 48064151) (lf 31733923948) (lf 48064151) (lf 48064151)) (node (lf 23374361) (lf 16799269709932) (lf 23374361) (lf 23374361))) (node (node (lf 3896777221) (lf 219445) (lf 3896777221) (lf 3896777221)) (node (lf 31319216807) (lf 15416560737320) (lf 31319216807) (lf 31319216807)) (node (lf 97855) (lf 16795922131006) (lf 97855) (lf 97855)) (node (lf 117411) (lf 8390123615475772) (lf 117411) (lf 117411))) (node (node (lf 23794622093) (lf 199029) (lf 23794622093) (lf 23794622093)) (node (lf 25413638797) (lf 7473129837336628) (lf 25413638797) (lf 25413638797)) (node (lf 10890807817) (lf 11291505739788) (lf 10890807817) (lf 10890807817)) (lf 29153899)) (node (node (lf 48053911) (lf 14175560022032) (lf 48053911) (lf 48053911)) (node (lf 12866065) (lf 14523467587592) (lf 12866065) (lf 12866065)) (node (lf 7825252091006094) (lf 8597238751192084) (lf 7825252091006094) (lf 7825252091006094)) (lf 64874163))) (node (node (node (lf 43851399) (lf 202005) (lf 43851399) (lf 43851399)) (node (lf 24338846373) (lf 33333209116) (lf 24338846373) (lf 24338846373)) (node (lf 65366681) (lf 14523743888422) (lf 65366681) (lf 65366681)) (node (lf 38427) (lf 8316453114640420) (lf 38427) (lf 38427))) (node (node (lf 11839114384516) (lf 217409) (lf 11839114384516) (lf 11839114384516)) (node (lf 5370334616419582986) (lf 65097768) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 25683648159) (lf 11013942417416) (lf 25683648159) (lf 25683648159)) (lf 30726757)) (node (node (lf 28097979017) (lf 39863832) (lf 28097979017) (lf 28097979017)) (node (lf 6589011471) (lf 27696602166) (lf 6589011471) (lf 6589011471)) (node (lf 8177645701663940) (lf 6696731814679564) (lf 8177645701663940) (lf 8177645701663940)) (lf 28613165)) (node (node (lf 40184457) (lf 25002275856) (lf 40184457) (lf 40184457)) (node (lf 5514450355327091730) (lf 14526153000972) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 30253883081) (lf 11704633152550) (lf 30253883081) (lf 30253883081)) (lf 17075377121460)))) (node (node (node (node (lf 71301) (lf 32298555) (lf 71301) (lf 71301)) (node (lf 9998691925767188) (lf 6345027140737048) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 15719492133) (lf 14522665423892) (lf 15719492133) (lf 15719492133)) (node (lf 6128983214411523140) (lf 12942925920304) (lf 6128983214411523140) (lf 6128983214411523140))) (node (node (lf 20573393541) (lf 198949) (lf 20573393541) (lf 20573393541)) (node (lf 24607806119) (lf 22590017566) (lf 24607806119) (lf 24607806119)) (node (lf 25416263339) (lf 14525088692272) (lf 25416263339) (lf 25416263339)) (node (lf 59095765) (lf 8316591358901290) (lf 59095765) (lf 59095765))) (node (node (lf 23529857679) (lf 216399) (lf 23529857679) (lf 23529857679)) (node (lf 14642600491) (lf 66672684) (lf 14642600491) (lf 14642600491)) (node (lf 104131) (lf 5851894024521736) (lf 104131) (lf 104131)) (lf 27037223)) (node (node (lf 11422415381) (lf 47793718) (lf 11422415381) (lf 11422415381)) (node (lf 23802498703) (lf 58822728) (lf 23802498703) (lf 23802498703)) (node (lf 5984022775292528652) (lf 16789064443918) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 16455422287022))) (node (node (node (lf 9703941) (lf 199939) (lf 9703941) (lf 9703941)) (node (lf 7824008820896918) (lf 11840967949340) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 64318101) (lf 28366159920) (lf 64318101) (lf 64318101)) (node (lf 111303) (lf 16380510395452) (lf 111303) (lf 111303))) (node (node (lf 44898955) (lf 204075) (lf 44898955) (lf 44898955)) (node (lf 14103629321) (lf 15418168734750) (lf 14103629321) (lf 14103629321)) (node (lf 8202775069) (lf 13081955302460) (lf 8202775069) (lf 8202775069)) (node (lf 54885) (lf 8316454993688626) (lf 54885) (lf 54885))) (node (node (lf 10876100105) (lf 200035) (lf 10876100105) (lf 10876100105)) (node (lf 14645746189) (lf 65100846) (lf 14645746189) (lf 14645746189)) (node (lf 8036632797480068) (lf 7331286930716680) (lf 8036632797480068) (lf 8036632797480068)) (lf 31333388969)) (node (node (lf 14592728181380) (lf 130243) (lf 14592728181380) (lf 14592728181380)) (node (lf 8385998717799566) (lf 127200) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 6020121941324106766) (lf 16376749153300) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 55889))) (node (node (node (lf 51718789) (lf 203021) (lf 51718789) (lf 51718789)) (node (lf 26147) (lf 12804923349020) (lf 26147) (lf 26147)) (node (lf 64843431) (lf 14522132745252) (lf 64843431) (lf 64843431)) (node (lf 65385173) (lf 8174203796737060) (lf 65385173) (lf 65385173))) (node (node (lf 4829408839209325572) (lf 219447) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 46486181) (lf 15417366046760) (lf 46486181) (lf 46486181)) (node (lf 16543279) (lf 16383606840388) (lf 16543279) (lf 16543279)) (lf 118435)) (node (node (lf 28089589385) (lf 209269) (lf 28089589385) (lf 28089589385)) (node (lf 31859235493) (lf 15421664176180) (lf 31859235493) (lf 31859235493)) (node (lf 5911824443228325896) (lf 12940773193740) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 62773995)) (node (node (lf 19244814706696) (lf 7470651104317456) (lf 19244814706696) (lf 19244814706696)) (node (lf 23802501777) (lf 14526151952392) (lf 23802501777) (lf 23802501777)) (node (lf 10892384841) (lf 11429486808100) (lf 10892384841) (lf 10892384841)) (lf 25579378755636))) (node (node (node (lf 6977933276680327) (lf 213273) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 30780246661) (lf 33334785052) (lf 30780246661) (lf 30780246661)) (node (lf 33333799064) (lf 14527770435622) (lf 33333799064) (lf 33333799064)) (node (lf 113363) (lf 8319476771639332) (lf 113363) (lf 113363))) (node (node (lf 14041896524420) (lf 200005) (lf 14041896524420) (lf 14041896524420)) (node (lf 5372024291182003210) (lf 7190004517333036) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 13150432353438) (lf 11014210853896) (lf 13150432353438) (lf 13150432353438)) (lf 30722597)) (node (node (lf 7330463521249416) (lf 83484) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 14914708015) (lf 66677814) (lf 14914708015) (lf 14914708015)) (node (lf 8177645701663880) (lf 8315625259687948) (lf 8177645701663880) (lf 8177645701663880)) (lf 31871060172)) (node (node (lf 56963721) (lf 7472850127589392) (lf 56963721) (lf 56963721)) (node (lf 25146780339) (lf 28361956366) (lf 25146780339) (lf 25146780339)) (node (lf 28105347729) (lf 13079022697510) (lf 28105347729) (lf 28105347729)) (lf 126583)))) (node (node (node (node (lf 71303) (lf 65922747) (lf 71303) (lf 71303)) (node (lf 10069194215795726) (lf 7471614250740760) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 49638067) (lf 14525349788692) (lf 49638067) (lf 49638067)) (node (lf 7755433910044820) (lf 16791216646192) (lf 7755433910044820) (lf 7755433910044820))) (node (node (lf 5921439234722948) (lf 207141) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31050256007) (lf 7189590321421342) (lf 31050256007) (lf 31050256007)) (node (lf 25684694683) (lf 15972895346736) (lf 25684694683) (lf 25684694683)) (node (lf 48671) (lf 6697973597108272) (lf 48671) (lf 48671))) (node (node (lf 23529856647) (lf 212309) (lf 23529856647) (lf 23529856647)) (node (lf 8199099917) (lf 6556823522405422) (lf 8199099917) (lf 8199099917)) (node (lf 5840188786643076100) (lf 8174062599686152) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 61197991)) (node (node (lf 4974933053049678340) (lf 51213370) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 32124526223) (lf 28507678796) (lf 32124526223) (lf 32124526223)) (node (lf 31864494789) (lf 6626913094231054) (lf 31864494789) (lf 31864494789)) (lf 56941))) (node (node (node (lf 18094597) (lf 204035) (lf 18094597) (lf 18094597)) (node (lf 21650813585) (lf 14589757504540) (lf 21650813585) (lf 21650813585)) (node (lf 8470160935) (lf 28369305660) (lf 8470160935) (lf 8470160935)) (node (lf 126675) (lf 16380778830910) (lf 126675) (lf 126675))) (node (node (lf 53288587) (lf 197939) (lf 53288587) (lf 53288587)) (node (lf 14105727497) (lf 26885001246) (lf 14105727497) (lf 14105727497)) (node (lf 11122461266434076) (lf 15971287879740) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 58987) (lf 8175856285416508) (lf 58987) (lf 58987))) (node (node (lf 10884489741) (lf 209257) (lf 10884489741) (lf 10884489741)) (node (lf 25412589221) (lf 7190417907938356) (lf 25412589221) (lf 25412589221)) (node (lf 54366919) (lf 8177086256685064) (lf 54366919) (lf 54366919)) (lf 33481396905)) (node (node (lf 14433815) (lf 20438855696) (lf 14433815) (lf 14433815)) (node (lf 12869165) (lf 28362980900) (lf 12869165) (lf 12869165)) (node (lf 28105873039) (lf 8596276678510612) (lf 28105873039) (lf 28105873039)) (lf 53809))) (node (node (node (lf 3936775) (lf 197903) (lf 3936775) (lf 3936775)) (node (lf 91811) (lf 34136414236) (lf 91811) (lf 91811)) (node (lf 48065193) (lf 14525353983012) (lf 48065193) (lf 48065193)) (node (lf 59093657) (lf 6626778608066596) (lf 59093657) (lf 59093657))) (node (node (lf 4830535840239196676) (lf 219451) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 61166245) (lf 25008567336) (lf 61166245) (lf 61166245)) (node (lf 8471207455) (lf 16795926849616) (lf 8471207455) (lf 8471207455)) (lf 124611)) (node (node (lf 21647137417) (lf 201607) (lf 21647137417) (lf 21647137417)) (node (lf 8316454742348964) (lf 66676788) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 28104298121) (lf 5992632050796556) (lf 28104298121) (lf 28104298121)) (lf 65920747)) (node (node (lf 19253271211016) (lf 23123220496) (lf 19253271211016) (lf 19253271211016)) (node (lf 23802239120) (lf 16246152157192) (lf 23802239120) (lf 23802239120)) (node (lf 10892382737) (lf 12941315307556) (lf 10892382737) (lf 10892382737)) (lf 33484564181))) (node (node (node (lf 5509489161) (lf 220441) (lf 5509489161) (lf 5509489161)) (node (lf 6345029317903492) (lf 14595394670620) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 8471737907) (lf 16795915839526) (lf 8471737907) (lf 8471737907)) (node (lf 128735) (lf 6697147621204006) (lf 128735) (lf 128735))) (node (node (lf 10611335695) (lf 209221) (lf 10611335695) (lf 10611335695)) (node (lf 25144153739) (lf 25009615916) (lf 25144153739) (lf 25144153739)) (node (lf 17480430476446) (lf 11015016163336) (lf 17480430476446) (lf 17480430476446)) (lf 61196997)) (node (node (lf 40708755) (lf 51199006) (lf 40708755) (lf 40708755)) (node (lf 14910510631) (lf 15420860439610) (lf 14910510631) (lf 14910510631)) (node (lf 61709003) (lf 8316449893414924) (lf 61709003) (lf 61709003)) (lf 31869474988)) (node (node (lf 15481371) (lf 28491950096) (lf 15481371) (lf 15481371)) (node (lf 8527424343074466) (lf 14523737596942) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 15421268400272) (lf 16377557605414) (lf 15421268400272) (lf 15421268400272)) (lf 65400551)))) (node (node (node (node (lf 75403) (lf 34290392767) (lf 75403) (lf 75403)) (node (lf 5155429569463331854) (lf 26883428376) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25414690469) (lf 16383594257428) (lf 25414690469) (lf 25414690469)) (node (lf 45639) (lf 14317583900722) (lf 45639) (lf 45639))) (node (node (lf 7048439728771718) (lf 202023) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8104935117636742) (lf 6556683935967262) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8809175004832922) (lf 14525089216562) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 114335) (lf 8316454725253168) (lf 114335) (lf 114335))) (node (node (lf 7259957204161670) (lf 210263) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 6588484109) (lf 7471892081439790) (lf 6588484109) (lf 6588484109)) (node (lf 30791799493) (lf 8174200038640648) (lf 30791799493) (lf 30791799493)) (lf 64868007)) (node (node (lf 28628560517) (lf 55658068) (lf 28628560517) (lf 28628560517)) (node (lf 32128196267) (lf 66689100) (lf 32128196267) (lf 32128196267)) (node (lf 8318658068976836) (lf 11428946791444) (lf 8318658068976836) (lf 8318658068976836)) (lf 29151825))) (node (node (node (lf 37032581) (lf 208131) (lf 37032581) (lf 37032581)) (node (lf 21650550928) (lf 13766462820380) (lf 21650550928) (lf 21650550928)) (node (lf 10915272581735446) (lf 28374548560) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 126615) (lf 16245755795536) (lf 126615) (lf 126615))) (node (node (lf 72205) (lf 207155) (lf 72205) (lf 72205)) (node (lf 44388005) (lf 58801182) (lf 44388005) (lf 44388005)) (node (lf 49640628) (lf 14526166108222) (lf 49640628) (lf 49640628)) (node (lf 118501) (lf 8317830725410876) (lf 118501) (lf 118501))) (node (node (lf 9575653213215752) (lf 209261) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 31855040141) (lf 17479758804020) (lf 31855040141) (lf 31855040141)) (node (lf 54365831) (lf 11014211902476) (lf 54365831) (lf 54365831)) (lf 8741766846058664)) (node (node (lf 48050839) (lf 12526286288912) (lf 48050839) (lf 48050839)) (node (lf 12869137) (lf 28361953288) (lf 12869137) (lf 12869137)) (node (lf 32132404935) (lf 6697145205284884) (lf 32132404935) (lf 32132404935)) (lf 124531))) (node (node (node (lf 39654023) (lf 213265) (lf 39654023) (lf 39654023)) (node (lf 5263726381306497570) (lf 14591904996380) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 65367721) (lf 16246159497252) (lf 65367721) (lf 65367721)) (node (lf 47691) (lf 8597240898675748) (lf 47691) (lf 47691))) (node (node (lf 23257750149) (lf 209815) (lf 23257750149) (lf 23257750149)) (node (lf 61166217) (lf 7473128226723880) (lf 61166217) (lf 61166217)) (node (lf 34275686071) (lf 16386966215788) (lf 34275686071) (lf 34275686071)) (lf 28627557)) (node (node (lf 28093784717) (lf 21915252752) (lf 28093784717) (lf 28093784717)) (node (lf 8316454742345868) (lf 25012237366) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 31329718981) (lf 8174063136557068) (lf 31329718981) (lf 31329718981)) (lf 61707947)) (node (node (lf 42283671) (lf 17066627196944) (lf 42283671) (lf 42283671)) (node (lf 7933291059) (lf 28361955340) (lf 7933291059) (lf 7933291059)) (node (lf 21271057) (lf 15964972306468) (lf 21271057) (lf 21271057)) (lf 33484548789))) (node (node (node (lf 4757210232804084740) (lf 217373) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8034429470852228) (lf 14596199980060) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 7932237339) (lf 14525355555882) (lf 7932237339) (lf 7932237339)) (node (lf 128715) (lf 8175715893671974) (lf 128715) (lf 128715))) (node (node (lf 10615537167) (lf 216393) (lf 10615537167) (lf 10615537167)) (node (lf 8245948290520738) (lf 26888671276) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 32305) (lf 11428943645704) (lf 32305) (lf 32305)) (lf 62245541)) (node (node (lf 76309) (lf 30115975208) (lf 76309) (lf 76309)) (node (lf 14910508559) (lf 58815546) (lf 14910508559) (lf 14910508559)) (node (lf 105037) (lf 11015017736206) (lf 105037) (lf 105037)) (lf 29138479)) (node (node (lf 49102491) (lf 11565283686424) (lf 49102491) (lf 49102491)) (node (lf 92725) (lf 15971275821070) (lf 92725) (lf 92725)) (node (lf 43603) (lf 12942120613930) (lf 43603) (lf 43603)) (lf 66973367))))) (node (node (node (node (node (lf 9739) (lf 17144231350488) (lf 9739) (lf 9739)) (node (lf 12489861645) (lf 21246262296) (lf 12489861645) (lf 12489861645)) (node (lf 15717393957) (lf 29972572180) (lf 15717393957) (lf 15717393957)) (node (lf 108179) (lf 16240655521834) (lf 108179) (lf 108179))) (node (node (lf 20573393543) (lf 217375) (lf 20573393543) (lf 20573393543)) (node (lf 5299825134215644166) (lf 127004) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5660817894048289818) (lf 16383600024618) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 24422989) (lf 8315766725174314) (lf 24422989) (lf 24422989))) (node (node (lf 21378702983) (lf 218445) (lf 21378702983) (lf 21378702983)) (node (lf 6588487205) (lf 28499290156) (lf 6588487205) (lf 6588487205)) (node (lf 38467) (lf 15964429144072) (lf 38467) (lf 38467)) (lf 29151847)) (node (node (lf 11416121877) (lf 47269428) (lf 11416121877) (lf 11416121877)) (node (lf 23802500751) (lf 7473132521691208) (lf 23802500751) (lf 23802500751)) (node (lf 12502469133) (lf 12940773718030) (lf 12502469133) (lf 12502469133)) (lf 34288279215))) (node (node (node (lf 68101) (lf 8989227831901374) (lf 68101) (lf 68101)) (node (lf 25677872783) (lf 65089560) (lf 25677872783) (lf 25677872783)) (node (lf 64322229) (lf 29974151206) (lf 64322229) (lf 64322229)) (node (lf 60951) (lf 13494292351036) (lf 60951) (lf 60951))) (node (node (lf 11279883) (lf 197931) (lf 11279883) (lf 11279883)) (node (lf 14103629349) (lf 17066899303454) (lf 14103629349) (lf 14103629349)) (node (lf 16021045) (lf 16246163167282) (lf 16021045) (lf 16021045)) (node (lf 15491736383648) (lf 8601228238968880) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 6581132813) (lf 207763) (lf 6581132813) (lf 6581132813)) (node (lf 8199096845) (lf 27694505006) (lf 8199096845) (lf 8199096845)) (node (lf 7473132551373956) (lf 7330599735944200) (lf 7473132551373956) (lf 7473132551373956)) (lf 12673603213496360)) (node (node (lf 14592728181394) (lf 127139) (lf 14592728181394) (lf 14592728181394)) (node (lf 32128196239) (lf 58828884) (lf 32128196239) (lf 32128196239)) (node (lf 8318658068973708) (lf 13078214245396) (lf 8318658068973708) (lf 8318658068973708)) (lf 55913))) (node (node (node (lf 43326085) (lf 204041) (lf 43326085) (lf 43326085)) (node (lf 18979) (lf 11980286482460) (lf 18979) (lf 18979)) (node (lf 50163367) (lf 31999213678) (lf 50163367) (lf 50163367)) (node (lf 23368217) (lf 6203878945082404) (lf 23368217) (lf 23368217))) (node (node (lf 6047408653) (lf 210231) (lf 6047408653) (lf 6047408653)) (node (lf 44387977) (lf 23397948456) (lf 44387977) (lf 44387977)) (node (lf 16545335) (lf 14527778299972) (lf 16545335) (lf 16545335)) (lf 120551)) (node (node (lf 28089589389) (lf 202101) (lf 28089589389) (lf 28089589389)) (node (lf 31859237549) (lf 17069857871924) (lf 31859237549) (lf 31859237549)) (node (lf 14112033289) (lf 11428944694284) (lf 14112033289) (lf 14112033289)) (lf 28628523)) (node (node (lf 48049799) (lf 33323759632) (lf 48049799) (lf 48049799)) (node (lf 25129) (lf 14523736024072) (lf 25129) (lf 25129)) (node (lf 8389164252632206) (lf 6697969839011860) (lf 8389164252632206) (lf 8389164252632206)) (lf 65922739))) (node (node (node (lf 52240007) (lf 205077) (lf 52240007) (lf 52240007)) (node (lf 23264053893) (lf 47212572) (lf 23264053893) (lf 23264053893)) (node (lf 65360537) (lf 14525086070822) (lf 65360537) (lf 65360537)) (node (lf 63003) (lf 8597928093448228) (lf 63003) (lf 63003))) (node (node (lf 14038137640068) (lf 219457) (lf 14038137640068) (lf 14038137640068)) (node (lf 5372024291182269986) (lf 66670632) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34275684015) (lf 6202088480577544) (lf 34275684015) (lf 34275684015)) (lf 28625477)) (node (node (lf 28097987217) (lf 42807320) (lf 28097987217) (lf 28097987217)) (node (lf 14911036971) (lf 28501911606) (lf 14911036971) (lf 14911036971)) (node (lf 7614145052117128) (lf 8315212942824460) (lf 7614145052117128) (lf 7614145052117128)) (lf 12814616116631596)) (node (node (lf 56963733) (lf 17479749366800) (lf 56963733) (lf 56963733)) (node (lf 5516420955310679586) (lf 15971275296780) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 28105872017) (lf 12116950016038) (lf 28105872017) (lf 28105872017)) (lf 8742593090398388)))) (node (node (node (node (lf 75397) (lf 66975475) (lf 75397) (lf 75397)) (node (lf 9998691925767180) (lf 23125317656) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 15719492117) (lf 14523470733332) (lf 15719492117) (lf 15719492117)) (node (lf 6128138514200037396) (lf 13492681738288) (lf 6128138514200037396) (lf 6128138514200037396))) (node (node (lf 22722978441) (lf 199973) (lf 22722978441) (lf 22722978441)) (node (lf 31052354215) (lf 23126890526) (lf 31052354215) (lf 31052354215)) (node (lf 25416259227) (lf 14526162438192) (lf 25416259227) (lf 25416259227)) (node (lf 59095757) (lf 8317828309491754) (lf 59095757) (lf 59095757))) (node (node (lf 27824824975) (lf 218447) (lf 27824824975) (lf 27824824975)) (node (lf 8199099941) (lf 6556686083450926) (lf 8199099941) (lf 8199099941)) (node (lf 100933) (lf 6203737748031496) (lf 100933) (lf 100933)) (lf 62771943)) (node (node (lf 4973805503337735172) (lf 51211318) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 32124526247) (lf 65114184) (lf 32124526247) (lf 32124526247)) (node (lf 5984586550283113484) (lf 6626088460504078) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 17486886575278))) (node (node (node (lf 18092549) (lf 201607) (lf 18092549) (lf 18092549)) (node (lf 7824008820896910) (lf 12528165338140) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 32930876053) (lf 29976772656) (lf 32930876053) (lf 32930876053)) (node (lf 126681) (lf 16792827258940) (lf 126681) (lf 126681))) (node (node (lf 53287563) (lf 207147) (lf 53287563) (lf 53287563)) (node (lf 6587435529) (lf 17067436176414) (lf 6587435529) (lf 6587435529)) (node (lf 8202770973) (lf 14525360274492) (lf 8202770973) (lf 8202770973)) (node (lf 58981) (lf 8386823738390578) (lf 58981) (lf 58981))) (node (node (lf 10884489743) (lf 202083) (lf 10884489743) (lf 10884489743)) (node (lf 23801976485) (lf 66673710) (lf 23801976485) (lf 23801976485)) (node (lf 101959) (lf 8175711867140104) (lf 101959) (lf 101959)) (lf 33481411273)) (node (node (lf 77335) (lf 5921439209238544) (lf 77335) (lf 77335)) (node (lf 8386960926004366) (lf 66711776) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 6020685853485732878) (lf 16789066016788) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 55857))) (node (node (node (lf 51726981) (lf 204045) (lf 51726981) (lf 51726981)) (node (lf 84643) (lf 14041878648860) (lf 84643) (lf 84643)) (node (lf 25683650215) (lf 14522669618212) (lf 25683650215) (lf 25683650215)) (node (lf 56994457) (lf 6204153822991396) (lf 56994457) (lf 56994457))) (node (node (lf 4830534739116168196) (lf 210235) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 23800924809) (lf 24203257896) (lf 23800924809) (lf 23800924809)) (node (lf 16543263) (lf 16795923703876) (lf 16543263) (lf 16543263)) (lf 124651)) (node (node (lf 23798817423) (lf 203659) (lf 23798817423) (lf 23798817423)) (node (lf 31855037069) (lf 28501387316) (lf 31855037069) (lf 31855037069)) (node (lf 5912387943877872648) (lf 13490529011724) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 65919723)) (node (node (lf 9857674860046344) (lf 15415749136400) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 23801975441) (lf 14311926571016) (lf 23801975441) (lf 23801975441)) (node (lf 21274189) (lf 11704364717092) (lf 21274189) (lf 21274189)) (lf 13096641922902068))) (node (node (node (lf 70153) (lf 214297) (lf 70153) (lf 70153)) (node (lf 24338844293) (lf 48788508) (lf 24338844293) (lf 24338844293)) (node (lf 33333792920) (lf 15971282112550) (lf 33333792920) (lf 33333792920)) (node (lf 113355) (lf 6204154091426854) (lf 113355) (lf 113355))) (node (node (lf 73231) (lf 202053) (lf 73231) (lf 73231)) (node (lf 25144679083) (lf 7471479496140844) (lf 25144679083) (lf 25144679083)) (node (lf 17480431529134) (lf 6202225919532040) (lf 17480431529134) (lf 17480431529134)) (lf 26511909)) (node (node (lf 6040083) (lf 34332) (lf 6040083) (lf 6040083)) (node (lf 14911036943) (lf 7472855764734010) (lf 14911036943) (lf 14911036943)) (node (lf 8177645701662856) (lf 6697968765270028) (lf 8177645701662856) (lf 8177645701662856)) (lf 31871060140)) (node (node (lf 7610840062175368) (lf 7262018771392528) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 25146254995) (lf 14521858541582) (lf 25146254995) (lf 25146254995)) (node (lf 30253882001) (lf 13491339560998) (lf 30253882001) (lf 30253882001)) (lf 31247927)))) (node (node (node (node (lf 75399) (lf 65918651) (lf 75399) (lf 75399)) (node (lf 10069198377858070) (lf 24467500056) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 47539877) (lf 14526155098132) (lf 47539877) (lf 47539877)) (node (lf 8600134121530516) (lf 12943194355762) (lf 8600134121530516) (lf 8600134121530516))) (node (node (lf 7047339141565572) (lf 208165) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 6415535501558918) (lf 7259959066123294) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 33738815147) (lf 16246162642992) (lf 33738815147) (lf 33738815147)) (node (lf 115423) (lf 6909079831214128) (lf 115423) (lf 115423))) (node (node (lf 27829026447) (lf 214357) (lf 27829026447) (lf 27829026447)) (node (lf 14645746219) (lf 17066903497774) (lf 14645746219) (lf 14645746219)) (node (lf 5840189336398889988) (lf 6203875186985992) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 64872167)) (node (node (lf 24333593235) (lf 52528712) (lf 24333593235) (lf 24333593235)) (node (lf 25681548967) (lf 58824780) (lf 25681548967) (lf 25681548967)) (node (lf 28105345677) (lf 6697969033705486) (lf 28105345677) (lf 28105345677)) (lf 29153873))) (node (node (node (lf 9710085) (lf 205711) (lf 9710085) (lf 9710085)) (node (lf 30241275545) (lf 41434140) (lf 30241275545) (lf 30241275545)) (node (lf 7395364375) (lf 28369829950) (lf 7395364375) (lf 7395364375)) (node (lf 108183) (lf 16793095694398) (lf 108183) (lf 108183))) (node (node (lf 44906123) (lf 199987) (lf 44906123) (lf 44906123)) (node (lf 10421727417093156) (lf 27421874206) (lf 10421727417093156) (lf 10421727417093156)) (node (lf 25416264365) (lf 16246165788732) (lf 25416264365) (lf 25416264365)) (node (lf 54851) (lf 8316593774820412) (lf 54851) (lf 54851))) (node (node (lf 10884489737) (lf 199021) (lf 10884489737) (lf 10884489737)) (node (lf 23264578189) (lf 15418174501940) (lf 23264578189) (lf 23264578189)) (node (lf 60658375) (lf 8317823746088968) (lf 60658375) (lf 60658375)) (lf 17073763371208)) (node (node (lf 40185491) (lf 11564209944592) (lf 40185491) (lf 40185491)) (node (lf 12869161) (lf 14518635730952) (lf 12869161) (lf 12869161)) (node (lf 32132931271) (lf 6626089265810452) (lf 32132931271) (lf 32132931271)) (lf 27566641))) (node (node (node (lf 10228231) (lf 200975) (lf 10228231) (lf 10228231)) (node (lf 84517) (lf 13767268129820) (lf 84517) (lf 84517)) (node (lf 48065177) (lf 14526159292452) (lf 48065177) (lf 48065177)) (node (lf 65385161) (lf 8174890991509540) (lf 65385161) (lf 65385161))) (node (node (lf 23257750155) (lf 198973) (lf 23257750155) (lf 23257750155)) (node (lf 31317117577) (lf 17479755658280) (lf 31317117577) (lf 31317117577)) (node (lf 8470158879) (lf 16248990390376) (lf 8470158879) (lf 8470158879)) (lf 100003)) (node (node (lf 23794621065) (lf 213919) (lf 23794621065) (lf 23794621065)) (node (lf 8315629705185420) (lf 7190418176373814) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 31325523593) (lf 6203738284902412) (lf 31325523593) (lf 31325523593)) (lf 62772939)) (node (node (lf 19253271209992) (lf 15416554445840) (lf 19253271209992) (lf 19253271209992)) (node (lf 23802237072) (lf 16383591111688) (lf 23802237072) (lf 23802237072)) (node (lf 21274129) (lf 13078754262052) (lf 21274129) (lf 21274129)) (lf 33484564149))) (node (node (node (lf 9804456457) (lf 211229) (lf 9804456457) (lf 9804456457)) (node (lf 8034429471640226) (lf 52465692) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 8471737899) (lf 14523476500522) (lf 8471737899) (lf 8471737899)) (node (lf 108235) (lf 8174891259944998) (lf 108235) (lf 108235))) (node (node (lf 10615529999) (lf 211273) (lf 10615529999) (lf 10615529999)) (node (lf 31590275755) (lf 17479756706860) (lf 31590275755) (lf 31590275755)) (node (lf 8949980942916766) (lf 6624850704607240) (lf 8949980942916766) (lf 8949980942916766)) (lf 61196965)) (node (node (lf 47000211) (lf 11979755117608) (lf 47000211) (lf 47000211)) (node (lf 8468059663) (lf 27697650746) (lf 8468059663) (lf 8468059663)) (node (lf 53843595) (lf 8316587332369420) (lf 53843595) (lf 53843595)) (lf 122479)) (node (node (lf 15482395) (lf 58794000) (lf 15482395) (lf 15482395)) (node (lf 8527149196461202) (lf 14525079779342) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 15421268398224) (lf 16789874468902) (lf 15421268398224) (lf 15421268398224)) (lf 65400503)))) (node (node (node (node (lf 99979) (lf 17557085609182) (lf 99979) (lf 99979)) (node (lf 21650814607) (lf 27420301336) (lf 21650814607) (lf 21650814607)) (node (lf 24340417173) (lf 16795911120916) (lf 24340417173) (lf 24340417173)) (node (lf 61017) (lf 16241729263666) (lf 61017) (lf 61017))) (node (node (lf 7048439728771716) (lf 204071) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 8104935922943110) (lf 15417363425310) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8809175004828826) (lf 14525357653042) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 30257029793) (lf 8386823469955120) (lf 30257029793) (lf 30257029793))) (node (node (lf 7259959083474570) (lf 214359) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 14642600485) (lf 15418172929070) (lf 14642600485) (lf 14642600485)) (node (lf 28641168005) (lf 7330049980126216) (lf 28641168005) (lf 28641168005)) (lf 60657319)) (node (node (lf 28635902613) (lf 55674452) (lf 28635902613) (lf 28635902613)) (node (lf 32123999887) (lf 28508203086) (lf 32123999887) (lf 32123999887)) (node (lf 7754883078391948) (lf 11703824700436) (lf 7754883078391948) (lf 7754883078391948)) (lf 29151793))) (node (node (node (lf 39129733) (lf 209815) (lf 39129733) (lf 39129733)) (node (lf 30107057304) (lf 14041341775900) (lf 30107057304) (lf 30107057304)) (node (lf 10915272581729302) (lf 29985161296) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 8670640303869078) (lf 16383194750032) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 6047406603) (lf 208179) (lf 6047406603) (lf 6047406603)) (node (lf 22726658697) (lf 65092638) (lf 22726658697) (lf 22726658697)) (node (lf 49640620) (lf 15971288404030) (lf 49640620) (lf 49640620)) (node (lf 120549) (lf 8388199470112828) (lf 120549) (lf 120549))) (node (node (lf 9575653213214728) (lf 205711) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 25413638821) (lf 7191379980619828) (lf 25413638821) (lf 25413638821)) (node (lf 8106588688450694) (lf 6202226456402956) (lf 8106588688450694) (lf 8106588688450694)) (lf 17073763356840)) (node (node (lf 41758355) (lf 12801165244432) (lf 41758355) (lf 41758355)) (node (lf 12868137) (lf 14521856968712) (lf 12868137) (lf 12868137)) (node (lf 32132404879) (lf 8174888844025876) (lf 32132404879) (lf 32132404879)) (lf 32303731))) (node (node (node (lf 43848327) (lf 215313) (lf 43848327) (lf 43848327)) (node (lf 5263725831013024772) (lf 45636636) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 65367705) (lf 16383598451748) (lf 65367705) (lf 65367705)) (node (lf 63069) (lf 6697971986495524) (lf 63069) (lf 63069))) (node (node (lf 27552717445) (lf 211265) (lf 27552717445) (lf 27552717445)) (node (lf 8174891678910600) (lf 27692932136) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 25684696735) (lf 16799283079276) (lf 25684696735) (lf 25684696735)) (lf 30724709)) (node (node (lf 28097979021) (lf 19344930832) (lf 28097979021) (lf 28097979021)) (node (lf 89647) (lf 17479759328310) (lf 89647) (lf 89647)) (node (lf 31325522569) (lf 8314800625960972) (lf 31325522569) (lf 31325522569)) (lf 8812479994762410)) (node (node (lf 40185481) (lf 24196966416) (lf 40185481) (lf 40185481)) (node (lf 15450532403) (lf 14522663326732) (lf 15450532403) (lf 15450532403)) (node (lf 28105874121) (lf 16239850215460) (lf 28105874121) (lf 28105874121)) (lf 32943483573))) (node (node (node (lf 4758337232222555140) (lf 218397) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 85543) (lf 33340038172) (lf 85543) (lf 85543)) (node (lf 16524273195) (lf 14526160865322) (lf 16524273195) (lf 16524273195)) (node (lf 104091) (lf 8386822127777830) (lf 104091) (lf 104091))) (node (node (lf 4865508142411944966) (lf 221513) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8245123388097674) (lf 7473128763594796) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 31281) (lf 11703821554696) (lf 31281) (lf 31281)) (lf 64342725)) (node (node (lf 3898878483) (lf 14041901471788) (lf 3898878483) (lf 3898878483)) (node (lf 5444222897855681574) (lf 65107002) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 10354461197) (lf 6202639041701902) (lf 10354461197) (lf 10354461197)) (lf 34288293583)) (node (node (lf 49100435) (lf 13764315330584) (lf 49100435) (lf 49100435)) (node (lf 8201201189) (lf 16246153730062) (lf 8201201189) (lf 8201201189)) (node (lf 58963) (lf 13079559568426) (lf 58963) (lf 58963)) (lf 64868023))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ef8e0213e801e025851667c9a4e20089811efc5aa69a9e56415883e1279a761ef9a4e7989a5a799881e68f8b4267c47bf16a9a6a36f857a68d8e127958542415883e1fe84e612787be1ee881267c809613e8dfa3819a6e6998a0a2d09a3e7838e8e1428d7644d92aa4964b431fe9d9e025905620f88e612786020569e6e2d05e631fe9e56415883e2398971795d05620f84e6691849e7989a3e7959a4e16a9a6a7999a5a1a68ee9799c8e61fe88ee69888821fa87e63e182ee69d881e67c5e577989a3e182905620f87ba23c9a5a1a5869a6759a6e0528e8e68f8542139857a16a9a367839a6a384850a79585d149ed07e49e505f4a99131415c49268d857a1259a3e1fe849e4bf8dfa19c84ed20fc7fa1399a461279e5a20f860a13b84ea37e808e69b864a675483f1fe9e5a79e9a661399a4612792fe37e84ee13d869a1a786720078026013809669699d668f99f2052881e2009a766938f861fb8866799888678a9a364539152415905e44d883e3f185564019a69797da6e1399e5e6915e7b127809e38184f579dda6e1fe84e6691849e13b9e5f37b9e5d4bfc4e669b8f5e691513b41991392d0c49e13e8e066998dfa69b84e669199d62d08b124bf526735d907e4995e733a98edd79bc60a1399a46127801a05684fa6758dfa1929a6d79aca160338b8238c8a7d173ce8e1734ea33a78ea23415e2b18284e678a9a45799da3e6919e0e1b1889e6985e6319c9a6e1399a4616a9e5f3d59a69796c5aa69a84e63da9a4578ade2a17399d63a3869e69b5e2b0528616172483f282850a3558e0a3859e2a36c9a722c48e9a69b44e720f84e5795d1364aa9151794c016006853636385fd793cf9e45a92a64a251770b987c941bd06e45d5e4b7909095791ca120278e0629450d3284809e3818a5541dd0764345e434a9914d78fcea63b8526f44d916f4aa916d383c49a00280a61f4886614e4b4f00a85fd2d0cb4e3378b4120fc49e1a1867e1a0865e69b9a5a6759a3e383883e6998e0649b859a13d526f20f9a66381868669b867e6968682675865e68f8e0e3a3860a1fe885267c925620b9a4d428d24e4285257018840a284814a12588f20b985d6453905642590c606983262be8c12296483f1a099d61979a3e052868669b8e8e125867e696860a3738b12495883e69388f2175914e415926e3b3483f01a8a0a20f884267c9a761028c160698a32788d09a49cd29e47752571a099d601a868669b8b123738a0a19f9a5a1979a3e383814a3a38496182849e16684f63608e0269d8ece49b9272415906645391de1758a3223988f23059a4e78899f1383c14a3a38496182849e007804e02784de0259a6667c8a0a3738b1210281a6425909a415906645391de1758a3223988f23059a4e69d85173e187f1139c59a1279e3a6999e3e006804e023809667599f213984ee1fe882e21588466939a76696849a0b98f82305840a0c990c6415916a1f588e623c88ea68f9a621c285f5139c09667c808e675804e007801a282849e35f8d8236d8dee37e8e021399a6a69b9a762c48c1628c91d6477905641991324539256426851668f84963a3814a18c85d606988e610289832609a59145c5fe1af87121c3870669c99e668d8e8a38380b21248d761458f8221987ee6935e3f1669e3a699849e13a84f21fe885220b88562118d7e36d99f26939a7669682e6305849a3e08fa24a2905645a87d623988f223a9a3e698870a17e5e3b127809e38184f178dd29e4485e33374806e1315e2f3ae81721805e230bb87f14bfd2fe78884f978ad09647581a60c68a31497d0664978d75789c1663ac85fd788cdfa3bacf5669b4ee73b98d7e3ba5e1f1a38edd5c2c49602c86e614353df1c987a94f5d0b6090d2b2440423f08f802a09053d34f58bba2ec93d14f5d3de4f48b9e4f553df2ed8bae5c253d34f78ba64f45e1b02b8e121435e173798fc1784cd2e350903e33e8b8547ed28647e5e0f68d9a461b09a3d3a0cd2e3288be23524e7f3a08d7a39f5e0b34b8c023248c7d68ac5561519a29781cd2e3298d4d2aec7367804aa32ae8aa231f5e033ac8f1977fc75a1d489ce3aa8f1140bc94240ad02e40a8db12b7c3f60124ad32b78c5a2b44eab3ab8eaa3415dfb4ab922977dc3f605d5df348b92a243d5def2588a0177adbb21669c1d779da8a1669a95487cd3631f90323415083420921d778cca234b8bca7768cde3514bbf34c8a6a2b98bbe2e25ddf17787961d75ddb29a8d2e2f28b89775d0264115dd334b8bd63478d45773cd363fe9026413873e24f5dcb4098f8e1fc4f233ac86053c7cf223638f1d771c3aa770d1024ac90d5279cffa27949370fa895a242493324d8d0224c5dbf0df83f21195dbb1d2853d76dc7922ed819209d5da734a83e67695db30fe845976bc98e76ac7ba21e48271ee894e2095da7267815d768cf3a3cb9d81057c36a10b4157055815e3415d9f3698d7e02584f9766c4961bc88ee1735d970bb87ed764c48e12f5d8f02281cd) (ReplayFast.packedGroup 6 0x7e9c3620e843ab03a83a97a8cd367a8415f34a89ae0575fa343c90b97e7d1fa43850bf0e690de42f5edf0338239484d2b24844c4301e81c90ebc4a67b7439b0eb8c420e65f6334b846e7d85f9b3338cbe1065f9743791c57e4cc4230f887d28dcc0228d5f8f0648ba209d4e3f3008e3d7e2c99a28052834a192817cbcd363f99041773cffa7739f2d7e1c21a1225ceb1409ce97d4cc8a7d451674749165789c50221f51634a1916130bcc0230b5dcf40989ba0fe9f7e24f9dce7895f830d083320125f7f34e838a0fe84657dec3ea256830a1065f7706484157dccae63415f6f22188617b6cd3a7b65f6b34b9f617b8cb7608f4cd73398cd67b85f67046810e012519321e890a46491a34ab91a1306cbfa2888c19463d2b24635f6332a8d4d7d7cf027d6523b4ac923a3145f5b3fc8ff636c51af46b8969486d2864865f5703b83a97d4c30e0e85f4f1ee893576ccd3a2719db130bc33e30b5f4b38a8e757d1cdee13b5f430888bbd78acc0278a511747491157cfcd1e2f78d49465d2a246550df4a890dd7cecfea3f88db14a3d29e4a35f37408901e36c5f33302901e3e45f2f34d9026271904d7cac21e2e25f273008d2230b4c273008c2d28dca363095f234739eba10c5f1f3788edd7c6cc023095f1720a89717c4c2ee1f95f0f0fa89561065f0b1069f0743c90d97c0c3e60d89eae10b5dc377083a104fc3627b4413b04e801604f5eff3879efb3788e757bdcf023c28db17bccfae3ed8db148bc30e2fe922d7bbcde63f45eeb1ee911224d925246a5ee71ee9d517b8c38a11643f70fd82061155ecb3228bfa7b2522b49491cd440cbfa32283620c483a243590da4ac92ae440922a10b8cc23085edf3a985fd7b6c9b60e29db17a8c9ba7a85ed729a8ad97b4cd2a26583ee10b51f348a92ae47c5ecf21389857b2cc220e89ec748a92ae436522f308922e4a890f61065ec3387903d7afcc023ec8eaa36c5ebb494911143cd2ae43c5eb744092b246f5eb30f99da67abc41a44092b243b5eab0dc9db1776c3f611644bf01d84bd38fcd2228d8c292bccaf27764e3b38f8e3a31f5ea73ac8f157a8d026766cffa410505b1288e3e416505312890522268c7e38f9d99414c4a214c88d63fa9051439d2524395e9f17789857a6c2e24465e973788e717a4cdea2a88e797a3c60a3b75e8b12388f618985cd7a1d0067a0cde639c50cb1c28ea617e41db12a90c9074c1d200681d92d3ce363ac8b4e14f5e7f3788e2a1628e7179dc4aa2278e2a162871614c5e6f37f8fc5454ce9a1ad51333a486f605385d1355c71a38a858a41544bb02c86e612391321438d5635984ba6939e6144cc48e44c91364a992aa446915212e8d5a7985e133168c5e78451b749f91b5799d14e3e65e6305386e61745e5b11389d978acd1a30b5d9b03585351c3c1661c35a77102896969bc5b61eb5a632828b1228c5a5b1828985693de424465a4712a88363e187ed479d24e479470f1c385fd68dcde23b659f34179119675c54e68d57a33a38ecd5e7c7221eb570b1af87ad29cca72012529b2828c1628b5123123860e05385ca455929e44884c5477c4aa3638d9e14f802e1fd51b33a49d9945ac40a41f50cb00a803a14f8d921fd507f051824e066506722188d5416c0d614e505338f8c7d3dfd07e4a6440310083fe0124eeb455913a5c242df79682dd2c3d0520044aff4168011296cdfa3b7483f1148231139c08e12784e51efca122cd8a59145ca0a3758c1628c44e721184f90b7c4e6691849e0b7860a14584f213b808e67586422119a59145c2de1399a4637e9a6e19286466759a5a21192fd0b7ceea696883e69d87be007804e02399d60279a6602582de67c42e34a991690b7cc16375840a14584e6691849e5e8979e0b7896a27c88e669882e268f82e6693882e22087e50b8c49e3de8f82693882e22087ed0b7cc163758a0a46c906643291de4a383260ca8a2e28c8fa20b782e23238b0e2bf8f7e334924a0ea908742190e91efc4e669187be3d79a6d68fcfa20c9925b41d92951efd25a67c8eea696883e69d85161278dfa13c84f619c882e68f87be693849623c8f820b987d678a9e5f45c929e455525b127885249684f5795ca122965e0f0358c7d767ce1e39d5a732828a32679cfa24a4d1e2453d27e4a44eeb21184e6691914e37b8dfa3ba52ff127808e1a584e9453c83e69d9e7a6998dd6282849e13b84f619a86961a6804e0259a3e1ef99d669b99f2125814a3a38b1230585d228c914e4a991d5415c0ca14d4983380849e260483f380849e20f898321584ed20fc83e4bf47bf68f84e66919e0e1b287be03299e520fc69a69684e627f9a451efda3e1399a4612786be78386ce14d8e3669c451712787fa415883e23987be260925a13d801e7679a764bf851619c869a6939a3e23c9a59767c7fa1ef849e49684f602599f2260881e696869a4bf525b37e9e5d3baceea69a4b4300b8355260c7be1fe849e13b8dfa79d47bf795905620f88e61fe849e)) (q (ReplayFast.packedGroup 6 0x843ceb21cd85fd296cea6296610b80e8b61841c15a17f487b21e918e4354a1b2868d05840ce023f060ff07e842983eca6207b8b6183dce1e7cd60f331e846583bce1e3798db183ac9ae0798435839c0ea15c60e30fb89aa10c60df02384f9396ce5a3998db1836cdf2835ce9a36c60d34098939833c74a3c660cb07a8429831c4c6830d1ea44b60bf3c18efe36c60bb37d8a5182dc31a47c60af40f90423bb898a82b8b6110bc3e610b60b329f8c7d82bd2224458431312cc4a10a60ab7e38f322c760a70908431828cd923f1609f37f8a49826c1520726097409904d3f8cfe23e460930248a4d823ca6278c608b119a087089822a01252430329241820cfe640f607f34e8c72319904e1108d0581ece6236c60773819e55312cc4a2d66073135804981bc9a60fb9ffd81ace9a3b852b332492b1819cc722e4606327484594a8d0de4a8605f31e84597afdebe308605b3288d4d3ffca1e0be8c29147c51e3ff8e41815cc963ec8a3a7c660533fe89d2413604f02d812d812c9c6810604700b8345810d026410603f410903e2628eee10d8b5e80ed21a44360370c49ec9105cd1643c92061058b1b3328b1980cc3fa119602f00e83454a8d10a48592a180acb0e4464b7f3aa8b7e2bd602729a8b890e3caea34143830e38381808cca635152332889fce2c5920a48c51f33438a2247c9fcd807c37e01249df11583fa277601b05d8049805cdfe2944fd73be8b613f2cfd63608fc9804cca6354600f0df82f5421cd160c39085802d07235d60077a687d17fccca23515f0337a8a517afdec60e75e633468c923515e530278e0613e5e332b88b55787df1a309834229452370268a51421ca227f392364219f51786cd1e3515dbb0d99f5169cd0de7d44ad339a8ad1698cdea2925a2b41890994accd1a35352af01f808630a52ab2909f190e0c38201252032c58b5648492014a9cfaa7af525720092554a8cd267fc529f34a9f0148bcd1248b52873759a71448c6ca4484e0f1288e0d440cd2a44044bf37784bd432c4a6432527f1249e6149acdce6984b4f1298b4d498ce9e78752531549a2945dc49a45d524f1569e19173c496173524b1299e51491c48e78c443334a8431141c49214152431289db91f4c49a1f447cf12687cd1f5c49a1f547cb12687c9143c492143450b1248509174c49617445cb12585c9175c49617545db12585d928aca0a28a4a2f2828a2d28cca0a28c44c712384c52d6cd262d64c232fe8c2110ecd2a10e442b34a842910dcd2a10d4b633498b612d5cd262d54b5f3498b5d130c48e13044b712384b543fd25243f50634a790612bfd2aa2bf51db4aa91d9447d2aa447520b4a19209430d286430514b4a1914941ed2a241e51474a89145461d2a2461523f4ab923d481d2ae481519f4ac919d46ed1ba49a51eb46e91e942cd24e42c50934939091433d27e4334b0f4a98b0d42ad2a642a4d774988d75334d24a334523f4918cd1314d242314507b48f8c51004d07a004506b41a8011418d0620046003384851312485117ffc36a10bcd2a10b5fe720d8f860bc888a1fb4a373258d2228d4ff734d8ff57cfcd2e7cf5ddb34e9dd97c4c4aa7c4451701c851544cc49644c470f129870d415c4a24154abb38d8ab9775cd367755dcb12a9dc93c8c4a63c844fb12784f913dc49e13d4a4b2848a49295ca122954f933028f910bdcc0e0bd44ef12784ed13cc49e13c44eb12784e914ec4a214e453f128853d17dc4a617d4d4f34b8d4d352cd2e3524d4734b8d4514dc4a214d4533128853114bc4a214b4c373008c3530acc0230a4c333008c312bdca1a2bd4a4f2848a4d294ca122944b8b34c8b89354cd2e3544a7f2858a7d181c4a618145fb12985f9180c4a618045ff12985fd2e3cd322e34b8734c8b852e4cd322e4504f34d904d40fcd3640f504734d9045689c2de68947f312a87f11fdc4aa1fd47ef12a87ed1f9c4aa1f947eb12a87e9765c4aa765446334e8461115cd3a115445b34e8459117cd3a117504334d9041412cd364125f7f3289fe526dc9b67df5f333fc9f31355c4a23555e2f1299e2d774cca27745dbf34e9dbd7fec38a272846734e84657fdca6e31f5ff310a8cca2d65ec30b18139335c9d23354ff73fd9ec17fbd1a244143f734e83f57facc1664d5fe734b8d1e2f58d49483d2524835fe337b8e7547cd1f22a54207081820e0125fdf0dc9db17f6df0a0e65eab34b846e7aa5fd72f784797efcd2a0d8842d7d1cd120c39f0d7c8c49e7d151f74a891f5307cbfa0c39f0e77c8c1d48ac8be2765113444922a28051ff7c391d37ef8a0143ac76e3499f212a6d0ea2a691d247f5fd3344830e0e69f067c35f2307e9f2145cd29e45c5f2b34e8a6a2f39f29766cd3a2749d9947bd21247b41bf06f80497f3cbfa3075fcb064841d7f1cd127f0c30e7b25fbf43c91c17c8df222805fbb2988a9d7edd21242d5f773459f753a0c4763a05fb32888a957ebc31a106487f442919621f5073004924e41c5fab3788db1) (ReplayFast.packedGroup 6 0x795400304180020424a272ec8ec62898b158bcd2e64ba8049855c37604583dd809c45e1188ce68554bcf2f3a0258bbc38a272846133fcbd23528c5a3188b8a33f845584ecd0e84e5557263955588cc4a288c5fcb3459fc9849c36684951f332191f18b0cea68b061f7185a1f52abcc5a2ab614f183a14d83ac36a83a5c9b34d9c998bace1e7a561e338da1e1876cd1e8765a2f3ac9a2d723c15a72352430209241818c38a81844bf12384bd432c666432526b01a92692d3c7362d362a7324a2a5851c85e85162e71f89f318b8de0a7988b722dfce323c64b7b7828e322de8f1905acd0605a8b7d480cae248062df0fe8455845c0ee8455c9b3018a1632d8fe631f5a4b3248d1a7c65a3b3478d4d686c59e13c52536869a4a4949c9a1579a398b6c4ae6bb86526b7492b24a8d0573be1d21aa5a4b6869a4a72b854a73b62d7168a2918b4cc9a30a62cf32d8c062858fee0de8c7d8b2c8821fb62c725683ea10662b3258a2b18b0c6663b862bf4d18db18aec39231f62b72589b498acc31a3449eb18abd1d27d162ab04d8eda3a7903d8a9cd1a30a4ccf25b85de13886a5241c9c281049032418cce240607b395a07948bcc8a48b61fb0598eb287e530707e84311efc09237d87bd4c0d3024c18db18a6c5f617e801a8a643af05683ad3e4cf9236c62a33af8db1493c4924935e9b7a687d58a7c0be04a61e7023a1e58a6cd7e13c629705685f58a4cdee8a3c08e13c628b69388758a1c29e1c8823d7d9c88e38a85314becf821f552f74be92f67d962830fb9fbd89fcdee16ba25702084f1165c596895627b2c2949d89dc0fe89cd09244a626f3638ee189acc1654155f32c495f1893cdda893622f34d8d2e5d8452b17985e214aa22e14e516b0189169857e15e131452b365852a012626738a8539898d1324559e36491625f69384c5896cf820b987d1895ce2a02f8539894ce8e17460073e082e680184c5893c066131624b38d8531891c0ca14b622b018840a88a623338aa231890c0be14d623f02f852d88ec24a02a80f9886d9f288662373768f823e6615f857819988cc53688bc03636c622b4288199889c0ae883622338d8535887ce92174621b02c86fa883621702f8049884c8aa14f620f385850d882ced236c62070598f21313ce36415487701984b521cc8763138871880c1661cc85fd067c06a28a9e22067470f3a986661c360cf3a68e362dda0cd87fc06676461fb1cf85fd87dc14a1b085d1228ccaa11d9f3d0edc2f222887ed04dce9a3b640bb02e83b604d5f772af8dea0218a55308cc2277c9f752abcc762ab83dd0cecde237c900d046cc9e046833a0f761f36b49caa1959d39874c5fa181815a1ae4a530218dea2af8a51723c66e02381d568bc71217f5a1f1fd8861686da1e158855615a9a19687da1e159854e68b5a1f7239a1d841ceb2841413701f81356bbdaee8749ac61899ab1874c6328745aef6ba9cca1889d156b7dade18a864e7295adf6b3861e6af443f153855672a416310f816208c5acb6b79aca746862a6bb5acb18b865a6b25adf75b9d1218c9add87bc03200d9f5987ac082879cdfa13c61e31cd8531877c19209f61db2f08d45875ce0213b61d31959ca1873c712872ceb217e61c71899b55723c55a723524316784e9330cdfa13b442338d9241104c4123308421870c09205481cd86fc15a0734c370258c3586ec0960278c2986dcd963688f1986ccd7e3c65d973248d1a86d8f86765a1b93e3df1a86c8c253e2c7ea3e38f8a41061bb3f18dfe30a61b73099f1a0bba1b3026834586bcce2339893d86acbee2fa8e3f3258e3d869c08a0248c29868cde216f4adf865846211783862b742137d69049082c20a0848049850c08e850619f7cd9f5f4109f5e411619b37f8db142bd1da42b421729e82162e26163866a16220288026ea619b6d19c2e2059ba5865c3f20df8459864e0c228a600f0fca00d863d42e1ee9431862cb762fa618701e81cd860cae22d7617f177893185eccfa41143ff0ff87ed807c3868075dc30c38c8a0f99dc1517c3660d8945d85dc21a11861733288be22b6616f3288be23545fc334483667f0616b0f99fbd859caf6341610b8428439858db4a1ff9b35770c36a7709ffd857de36426615b3389041855cc62353614b852a15a8559d061939ac1856c60e18e86366b1615718786226b4614b8529caa6ab862a727614b8529aaa1909ca1854c60e18f8636745614f187862674e614b18586126ac61470258e0213e61330d89dc27ef52333438ae247c8f4e48c540b0da83665024ac32b08aa631f612f3898e2231f467b84c867a201a12d850cdfa1a784f927bcd3a34d89ed84fc3660e86133717a132711613b2889fcd84dc14e1b285c984cc7fe6f1612f2069ba519edc2e2039ba90ebc67a0eb612b177893d69ec5ee36c5267499912d676da7a67682626c161270c283a1848cae20d6c1fa80f434f0d6801e0d3611f69c910904bc01a04b611b02381c9845c77a09e61132dd8bed))) (q (q (ReplayFast.packedGroup 6 0x5f801241a91ea4338516065832505fc17e061a49e0c964bf3058a0a446912644a8b0e43391e60c9818214543230b9832192ecf821f464b7376882201b84c189cc05e89c80fd44cc14e44c820242c915d92cc02a006853617884f192bcdc613064ab3408465929c47285b64a307e836a10d5ff32f89ff17d5c4767da5a0f3239f5541ecfda41e4cff6808f6a68343772f48cfd083c37611a820e115525b0b98c163e083224968fa1927dd0228c52873058f824a1649b0b9831d925ca6e2b5649300b803a08e61b71d2842238d823e86d8f1e3c69d9a35f9f35923c7e67c482f20f763772b8a37589ce27212f648b345972d921c166181648327183fa8109dd631ea1fa119647f8cf86b213a647b020a47737b84f591ccc0e300835591bcb2a1ac646b3e187e98d5c85e8d5646702a805209280fd918cdc249391db28a91da44d645f16ca1f30f4812983cc01a08e5ab387c9ab105ac16a83c4c2f3278c2d916c40a0c9587f61e987e3414e9f3a98e9e24f64573f4a2d23f16453018840a066644f215a311912c84613a61ff158a1fd911c0b21b4850d87ce44687c863618e9ae987ce4466b6864e87c6447194865618f9ad16ace4466ac9aae196a1f16acc6466ac644772c9abe1909cc9910dbc66cd8c166ec4eb738ea0b117eceb617e5f8f0c2929d312d2120908c492e8cae22e881ee2d79fb67e342eb0ba83458facc023028fd1277c46e0dc89de90f61172eea11582acffa4134cff0878cfe11c8cde3398b8a31d845510acae22e881ea34581920f9842a8fa91064439206430a0a990fc37211b846190ed02640f60a34018de68288e7990dc01e00587ee364853990cc05236e8b1290bca8e28a642b2488f21909c57a14b61570c3a13184ec30e4a75d6f3978e527cd56f326596f14aacfb232692a9559cb9e75b410b559810933fc47233f52f7321a139477ccb285541db227872e24881da477860514ac4a214a4c233448c2148ccba648c525718a9255047c11e4bd60b7321a0b5421cc8a4215ebf3229ebd819e06641264232108f863f4641f26789a258b63eb07aa3ea2d7641b3808fd1905c6b28cf86a56acc64a6ac539b4e680ee56c5b2737c8fd16a1da860989b252b9cc0e30287ed29ecae629e5f273269f25904c36210d63bf37e84ca3b85e2b0799e297dccaee05d4a1b3018a19740d0ce4785cd334c9f71291ca4630a53e707e93e569ac9c27d74c4b07a8c490dbda6a734854a740432f0db832e0f7404300880420d1495f257a3bd903cdf6795640b1899bf9901c0960d5562b267962946bc2e246b601730aa01630964030da899e10d63ff12a84a222963fb22a84218fdc55288963f312a84a624c5f9f259a3bd789c36a26b9e2521fcdf637c9f19057c36a26b815e140887d0e9c3a67e79fb98fbc08a0d263eb488911610a49ab2e98a6207e89a98f9cd8e3b749ab26a8efa842518746191a53f5ca623f55fef7fb890d8f8c0b601263df0d8836a50b63db01684c18f5d50653b8a2253d63d31dd87924ed63cf1e3941532eccba10760932cba0918f2c77658c63c71dd878e56363c301f83498efcd16065841d4c1c9a24c19441593d64e07a93b58dee37a10c63bb3fe89ce410562b26896298edcdc613163b31e3948585fc9c285f63af1f58d5e13163ab22a853585fc96e85f608f86981cd2e6cb9a82353631e487764d863a72f08d498e8ccaa3524a432909a498e7c96253760a782991bd2dbcb6e31f5e6f30a9e6e309639b51c878a4dd508342091cd8e5cb9e54060973fe89ba825639337d8a498e3c502595638b44e90998e1d2525615fb32ec9fb13aeceba2bd5e2b1dc8275328cc6a40f4a733249e2929acca229a8bca2b34a172858a718e0cc92869a3498dfcffa273904d8ded3d609d637748f9105085cbd208563733788e6d8dbcc462d5558b1dd878e562636b4798a2d8d9cb9e07e9d6d10ecb9e07e843a80e9d6d049c1262b66363023a311828cd7a828633b14f8a7638d8b91504cd7a8ce536750480f24d96077027a0758d7c8363f3635b214a35702584f58c6c0968c642ef0bb87f18d4cd8a3698ee18d3c52e14c80d238e634b3249e2a805a2a58d1cea6180634312784a61a95f032ac9f018cfcdfa13d4edb3a98ed98cecd8e3b6633702d81298ccce021a0a28d8cbc89e1fd632b3fe90498c9c6923b95e2f34d9e2e0568d0640886018c8c7523c6631f2b8a03d8c6cdfa13e631717a893d8c4ce0213d4a7b29e8b912e3c2222e3630f381a0dd8c2c9aa8a063075b080ee4f06303467890d8bfc0ea09f62fb3808fc58bdcb8e2e48a6a2fc618307984317b5c78e5afc7924e8556726789965af410b042956575bcefa8604233005801a08c5d673288bca7b5535f1e387924d7495325389525785d5b72ca14e7425d1b64b99ae3cf99b9743dd0e7469d6623c9d6d743dd5a74588ea7435d5b23d88ee756626f2858c0631f41bb06b81ba01255577a58de289b40a316a8ab2028410b2659555041cada2b38dea) (ReplayFast.packedGroup 6 0x416a26603487c9432d1b26f19c6e7049b666939e893dfc2e63e08f7e92e47cb46c82e643294123e08f7e1f288f64a29b9d3dfcdca3df5413624989631f517f4028e2a14c85367d9889622c80d645f51b320288126f1517f45f8c7e34d96a945fccf241096a9432d87261b8c7d1c2ce2a1ed9a2e432a16246c853214d9f6622580d61c2987261b9c6631f900a79f470b7d99a2e0b9917e504870a54e541350486661e9553b3559f6638a853222584621ed893259e88b254e89a2587567b68b917d46cc7b668b90ca85887161c1871e24c91b279f9006218904a59e870b1c29c1671247cb1f587ca3e0886662498964775c1723a88f66fe51b30b987b66ef9c567199d0e7039c8601b861e46c9bdb4559e3645ca3ad68bcd5638a82e636d8dea3798de271c9c8a6ef9b162088f8268b86be1c587061c79c667039c863a49b4305388f61769e5e1f55a2f2088c1601c82e614c853621980be92e9a1245e82e247990764468a2e0c880f692d50cb38a82e64329bbe2028e72504cd566c5988a6218e2a401900a72291de21988b2225888e92e9052719906e1af87061c7915a7039c863a4814e23d85d9432c68e4328ee54a2dc12615985288d91de4a288660b8a4b9432dade38a8e762f69e7e402868e35590ca0b5859622c8985432cbda1a38b360ab8ace26188b24164e3f6e2817e3888e3e6f590ca6f98de26b7868e3b994123b78d8e39d54131a38bda6f88ede3a68f426fa52631a38de24988e7e7a595567df8ff65d750cb6e28e2205f804e6e6806e504985e4325413374880a0b990066fb8f823e6928a45382e244987d66d992462399bca182a1ce432cf2a6fa4e3f0139b9a20282e638f90066fb8dda3e08f9a4a2914e0b891261f59aee4329be538fc04e6e6880a01b8e7e2a08e3e36d8dea3798de26f79bee6f98c166bba0c228b4e3f0139b9a25287b668b886201b985e6fa8e7e39c8d923ca9be63f08e3e5045aef194924568bc04e6e6880a01b985e23588666fa984a6138f2a6f98e7e2a090ca45d917a0b891e64469a2e3779bde2a8837a2385a2f131860a19395566a38afa2cd8a2a6f750cb23988ea23c9bda4329bc9617ce1e68b404f6179aee6ce804e6d05aef37b9aee6d09b46221882e90d84f56bbce2a6178dee6bb980e602917e40291de22389f66d35aef617804f6bb804d617cdee6ff9b4a6f59b426bb985d6ffc67e21184ed013cdee45f804d1c2c8ea23c9bfd013c8020b98dee1c29c16219917645e906e41d915a013860a1a0865e1a19a8e6f29be60528e8e175404f37b84ee13c9e3a8a488560139bde6a39bee305a459705c70a20082e623788d60e588566fb8f821f5917a41d9c161a09a8e018840a9265c1713c9e3a0139bde30583216bbc2e637b90064029c166bb87fa211a22e70a9c326fb8f8271a8f9a4a282e21f5870b23988ea23c9bda6f2870a197a29971acd5a3759d626f75c3338a8532477871627d986d70adbd661a8e2a4775aef37b84f679e84ee005804e02386868999aed705d00637b88b213d9e7a13b8016013808e197867e1a19c166bbdbee6f79a8e6f988126bb5c171ed8e2a223853624c871e4129c2a7059c5a3ca9c55705c8027055c2b7198f2a71a5c1723a96796d0cdee6d090064029c2a70588b2223888613b9c3219f89f670b5c2b6f49bee20b84f613b808e19f9a8e6f5840a20794cd705cdee38a853a00584f688b882e61891dd6d0cdee6d09c1645f9bd1705c82e2355b4337b985e6f4888220b9bda13d9e7a13b804e0239bde182865e19f86866a39bca6f59be61028b120528e8e23b81a679285d5617cdee45fce2a39c4e2305f9b8a6d09bce3888dee38a8e7238a985e61690064029c2a477886622188b27059e7a20482e63e09c1e92e8dd63059e4d388dbce38a985e6169b4205f9b8a6e88e22401900a70a8dda20891de219888670582e63e0a4ba3dfd17e3df8f99477d05a14e80d231f4e236d09ba26f38e2a05f9b8a388853a400c8de4778e7d388ce2a617985a21988962219e927059c1e3889e8270a4e2337782e62028c163e0889b793a4b905fdb8a3178c7a4008e22226817e0f788dd72dd12a305a369388db8a6ce9bce72d8e21758c09e79e9e3a211882e1a0865e6f59bd26a392566f25ccf2089245388d9fa0158e224009e966f98c723178e7e39c8a8236d8dee37a8de66e69bde2b39bee2088c1628b91e644a924618286566a39cbb0af87b168bde966f98e7e39c8a8236d8dee37a8de66e69bde6fb88223058a2e479912a4919b6618286566f29a8e0569a2d72ddb8a4008e227a59be639f8ac66e4cf5a6f85b8b16d85926f35b6b88684c16d9c6264915b6301c9bf64a19c116bbcb124a15adf1a387b141ac02a0068131206daee41a9ade20687fe6e25aef6bb9b62733881272d5b63200881e72e5aef6d89b662019b696b7d06a6e1880e6e4506b20888162029d61123c95657a41876bb9ade196862e6aa417f2268595004c822305848e3758a0a92f84c6)) (q (ReplayFast.packedGroup 6 0x8994f7b0f583ba31f4ee30f28ee13bac59a6ff4ee301f85b20a5a33538fe34e2259051388c37211ba2dd356cd1e8e94d4b01f8355335c46e32a838a34b8ffa274a062335a43e7768cf63528c7e2dc9edd1bbc8aa1bb4cb32668a027ada4a1325d0724574b373298fe64034ac34449ffd2abc7da2514aa706d81c6012491b1169f8611946ef82a8ffa31388a5199ceea49f46633f9904917fcd5a35a9e9a13145cf1cc8e2a415431f3018c0a33b8cf28a841d7375866505fc17e4e680f603a93d905fd36650d414337a8a55013cb022a28a29003db8a05f8e220138012050800e0c7866207585ce38a900640286ee2089c4662585fd1bbd8461bb45ff22191dd173c1d61fe85ce4199ba5173c7fa1988e2a20888e2235837a22198667118de617f8e79075c5ce075900289941d717386623558e2a22188966199ba66c281d67a4806e3749c3a70d8b02246853600a80be6818a8a28a91e644a92466d98f2e1829bf68439c41246c7061c78919173c66238a900a45f87161c7904a17396a9246dbf6710862689845cf22ca22e477431f00381420139b9a6f48dd20c790066fb8822173882a6f586526bb912644b914e49e8f9a3e98d6a3048c163b39bde3d68afa37a9be21c2cab229245cf0c790066fb804e6e6882217390066fb900a612984e234888a1c2a12e39d8dea6f78c32226cc165a745cf0c790066fb804e6e6900a22f9b9222688e624687b21eb860a17786be7339bca4469e42173491b2088dd20af82ca6a383de19582f273387ee4498f7a799489b1f9a48e00b801e2b182ca04c47f732a8d5117fccb22ab8c7d0c7c04e6e6806e6179bea612984e39f8a820c79bee17f80d66f78ab23cb9be117fc60a19486266f59bca20a891a25c431f39f8de67f988363e18e7284b8c963f340d7374806e72d9ccd003c14201380d6613984a6e69bd26f9806e37885fe39f9e962a08d8e36492626f588161fd889a6f78abe2a88ab267e888a7f99be26fb8dda131912644a90ce428831e6a3800e0e588dd0c7c6922cd9555003c40a099a452003831d226c06e377a0c628b929a304a35e6fb47f73789e8d17fcde20139b9a01b984a61390064029bee2088dda17f8e763638d9284b888a0bc87f61fb88e620a9bd62269bde3058fa64a5914e479912614584c62be860a3b8489b376882201b889a131912646d914e25a8fa61028c121ef9a8d17fd0066fb8dda208900a378806e612984e2a0870a17f882a6f586666f78aa20bc889a131912646d914e3e68fa63de8c121fd87be2399a766a3489b187864e6f29a8e2cda2c1199cc164a692923e945ff2a09bee376882201b984a61385fe6f88ac22ac82f26f787ee3de87c917fca826fb8dda2088de201b8b9635485fe0bc87ee3de87ca6f78abe67e889a18286661a4868e1319bca6a39bd644a8266052a229226cd9e3b747cb30599e64a645ff6fb984a6138aa217f470b4019bee402984a61388b22228ac22a88d5217fdbde30c8c165a640d717f866288b80d51bbd1de2219ba5198ce2a3038c0a33c8cf6618888679d85322b987f61c1882a24f40d74028e2a5878c7e47780d6221853670f871e3789c4239d8aa63d09c3917fcd5638a9e7e6ef9c3e621988a6c5806e221961e165853289981d67a49a121af87061c7802e0299c7a71c9c0e7219a462a2825a377814e2d49c8a08090ae4a64143013980e6029b366d19b3a2218e2a47781424029e7e6d540136e2817e388804e004980e6029b366ce8e2a58785fe6d58de279f900a39d8c7e2a980d66d485361c78f426d645ff355980a6038e2a587814222385fe14d80d631f900a0759b523cb9b5a39c8d7e3c58f1a2e28cfa41045ff050888e6d38dd2602980e38a961e1af87061c79b3e6d69e8a455928e17f90066d78f822038f9917fd80a60381d63cb9b51050cd566be980a6038e2a587859614ca26647799ea1af87061c780a64029b3e6d681d61899b520968b5244c40136e2817e388804e38f870a00487ca38a9e81004c70a1f28d5638a82e612691b200498926f19b1a625961e7a4806e3749c7628281d67208b0217f9a1602a8a8a28a91d647982e22c3912a050814e4919c12182870617d8532239886645d45ff38a859602f888e14d86be1c190c9075cac239f401346c870a1f28d5638a82e6372801214c85367d98866225801600a80be92e917a0b891e644686ee075924618285fe35f8e71075d84661099f67a480569109bb228c926a2be9a8a19881d51bbcf8246c82e61ed889a6d99b026eb86ee4a2489b6e798566149aee7a49bfa54e9c01004cdca3e087ca3558e2a0b986be1c587064a2941261598525879e927008c1600488662264013614985638a961e7a49c0201b82e6899801600a80a60049a924a18afa2c09c060af81cd587cc6222591dd54edb622be8b122c09a92701868a0af81d1504db663a386264469e427a285d20539b114a2db026eb9b9e3a39b411f2ce2a401900a46c917e1af87161c190ca3df8866) (ReplayFast.packedGroup 6 0x54795ea81b89520fb87ba441910a4438ac24689196486890a2409dae21c90124068c463f7903e1998eee3c38f722d89609244c91220a87e91f2cab255245db2cb9f01144c42607f43231c7a2210a2c2be176400f0a2851218c861a18b9a5a3b0860a0039b8a7139b56706400f00383226a79de678e4323211a0de4bf8e0677a400f0039ba26a29bb20c88f526ed85db2cb81d10c8c2be3d49bb5003c3226e89a8a6ee85b672e9bb626187fa213884a20a9bc66cd800e6e987a63cb9bc21c99bae21a8f7d0c8c8461769c1e8c39a950a2c51218c861a696860a0c88f4e1f2828a21185da6a59b9a70845db211859a41492fe6a8428b0178dce3a39ba26a29bba16d9cba6ed804e4759e421ec87a60a286be6c0814e3cb85da6f088e61c99bae23d9f166e94fa3125814e02a8b0d32ecdce49647cb0c8851218c861a696860a1f29ba26a29b6267d47cb21187ca4bf84ea02099c91f2c59a1f24c4b18287a530dc88e89247cb1699a010c8c512186862e6968ec26e29c1a1668ec26969b8a68f808e144862e1869c1a373860a13aa2928cc87fa7149c5e30d9b4a01c882e70b8f820c88a821f243233e080723058dce0758f9e2a3929668290760ab83220e58139075c0720754c37182808e3e845136968ec21829b9e30d8a823129c021449a3e6fe808e1919bf21668cba13a88526cf45133129c0230d9a5a6e78ec218288466a985121669b91144dc122118dce2a084ea4bf84ee005801e02580826a48d7a3608dee6cf99fe2c49c0a305929a475905e0b8851270495921569bca14e8866221a25a6fd55935648a365654cbb01c8cb94a6c0724a64c4b6969b9e027860a38184fa78e859a2119bf21919bf930dda5a6e78c4a1668c4a6969b9e3b0860a30d9c0a414a2926d94c376969b9e1828c36478c0963e8c85213a4c376d799fe6969b9e1829e3a7008a8e0178c4a3b09b3e32e9a3e6a48b1290c91d6417a44a007884687584ee7048d823058c36144c8126fd87ee21988866f280ae384855a1444c375a0967e3488c3532ede3a7008dce023a33213a9c121fe8c164a691e24538fa23e0882e6fd4c4b6969b9e3b0860a32e9bf231286460239bfa9129a5a6e79b936e49bf16e6cdee8375b9316a8f567025b5f6969b9e6d79bf21919bfa169860a020a4496d7da5a6e7860a0208ec2490859e6d79b672119a3d6d7c2ae6d750b7145807230590b5696c60a18f86261959bf26a49a5a67f9b630ab85b21ec5b5f41a81c9162c58a7d25a5b1828ec26d7863e1899b926e69b627b39b66208a4b644682e2696882a6fd92fa6efc8e625f5a5b3b09a5a6d752fb0b992f96e6c60a3b09b9a6d75b936e49b9b21289856e4c566152800e7025aa7182a1d6380a0de6a9859a32e5aa71668c4968fda3e6a69a9218b9aa56e2db9e6ef862e6ea5b6770486267225b638719b3d6d7db5e194a4096d7dc0e1879c55686c0826865adf16d9add6d5c59a78e5a3f68f9c0e18a9c5568fc65a18c9bf942ec60a07450b774083293adcc1601c82e63e0881268f4cbb32e864a18c9bf132edc0e1859c25312da966a9861a6a4427707a83e6063878209d90b642e8c4a43c8cb9148c5223ad5b4311c9b416d4c4727b65b4f7e58a0169cda724bd4c370278c356d1e0623409d996d0c21a8bb5b3b2679dc16c6cd120c38996255929d6c5e01e31f5b132988baa2d85b0b33ca0816becf323d599b16bbc9be7aa5a8f0c39fcd69dcc8e84c5a7348992122e65a4f2629a473f9a04168bcd1a3248fba69298567875a17403a07a2344a9b3238fba67e9f1a0be8a1e2a65a133c39a0785ea065308c30e3228c2167ecfba7c959eb00a81cd679dfa21044a9b2a68399625cfe681247f711d87f530bcfba30b588b84b8e7561cd1d210753d761793d678a58673ea8fb27bd585f268a1813abceaa81e4af73ab8af5419c362419585737a900d613cd7a3878fd2403584769c90f5603cb2e870569b2dd8f1d59ece028d5562b3f9a15a781561f370a42d555c3fa40989c624f554b16d8e7554ed53a725855a0db553b12b85660db5527275822e4138cfa3408b9231d8465548c71e8ca54374ac83c629c5413032873214b53db26789965ad539b551894e558536712a84a625152936a5824a680528b4a2929255289925485293263899a549528f78881a5067ca8e067528b265962949fc656374a15d49ec632727526335ea3e5030caaa0308a7d48ecdda8f651b312884a61d6517f31f8eaa2df4d27323a13d0e7ca623498c8e2fe830e3449ebe0e78f9643590e248e91fa3f69fba391900d17edea217ea1ca40f513327e9c49432d0ca7689d763c99d79432dd7e7618f5276250af42ba1528539d0542bdcaa732861a728506703a8c8a771a281414c5a27c8440301284028c543bf2988baa07aa109043c10e04883be82c50033449fad3f8c46a7f74fcf32d8fe60dc8d3a11b9f6a3368ce23398c7e8209e6a1154e7311b87f51f8cdb239c902a3eb87e23f84fa7113a2853e6c592)))) (q (q (q (ReplayFast.packedGroup 6 0x43460318f810d13bc4ee13a8d7e0068601464dd2672c880a6e04da31cfa20532fdbd670686d67164a173c39525269c9d63c3822e68140db807804a28580d9256c95a1ee89a60fb836a7e3967e32f9191365cc7a812485f7c6885e30a4027009932a4d693523688d963f9928690e52b7347847278152872418f193bcc1ee8454dab3929fb9361cd228b44b5f3f98905281c3620f9a0fd101c46a0dc840526ac1ea3e24407275a175009c0264d443bf01c880a4a142778a9a146692423b0fb89a9062c1ee2d741871d28239038cfba28d403f043a2da06140274c892d60098d8634ba2ce4c740274cd932200f802636192d636a836a3298d2e0fb89962398a064ad92e24cc895676988a23479dd2786910644392c6101932e2e591a243081ea1e4827640483be243890a8de827a3be8ef21f0814a06280e24ea4dab36a9f561fd8be24d692e2338932e769a0824438daf3bb961536ac36a4b8842a4b14d873688daa36b8d96361a2bd00fd3224b593464d6402700d803e00980468bc53470dc9c994c8cdaa36b8d863688d964d193228af533f1ee9b854c8c39619993226d5933d4c8c35e0d99b0a3f993211e8ca1200980463268d221e89f194d1c3964ba934619992e26c6933d4c8d34a4c8838a6cf5b572d892e1199ca1200980468a986666925b4f7c29fa56cfcfee6c25b377a8a04a0e44a1b34e83fa2865b0b34b8ca689b5b0316ba4796a9cd3a0e2a26d33accf233a8c7d6a8c2ba0745a9f37c8db16a5c71a4155a9336f8a8e4a65a8b380a421696c65e68659cb169a44d587ce8e87d561b09399c952ee44e40354af52b94b228894b90d5c356005a0f1585d21a2e65613298a0b5582c7b624d4aaf26d83fa8259026773a1fa2ab8985580df8286a55fb0d99da957ac33e67e55e71ca87a9564d9f2493551f0c49fa5529c9d28ca52a307a8baa29883624a89a0d526cbd21fd49770f981e625d541f00880428d2541b7989a4a37a8ab239d53ab32585d130ec1527634b636119f452d0c05e58749771de81928de47a330a86673ee83450e4c036011839289b452303b8a6207b8baa09e9fb62d8448f6d39a0d0b4cfe6198a0f6410410f5849616586848e1e88fe6241810e23289760b4410f0438666585961a12387a214888d257e84761ec410f585961a3f9848e19987a21488ca634d958604382d2232959230092b250d8f7a0f4900641693a90b4d616586848e1e88fe6241847a4ac82d1043d616586848e1e88fe6241810e232897725d9e620b4497758588ca586848e1e88fe62418be22f79a2e0b4cc3a547410f585961a3f9848e19987a21488ca634d88d27d584761fd8cda3388d1a58aa16e2f4a0823c2874e04382d25808c7e0f78a7e0228b41148cca63f9890634d88b222f89ce25d8662410962a3c38ce233c847a3519ff22f782c60b382a25068896148541b2738fe64108d0233c8ce21988f023c28f0e22f88b2329890634d95864ea9dfe4018e761808dee37a802a006803a6928a7e0d19dca31f881a0d7941a52694911e8d616329961a3f9848e2418d361999586275897e198904258a8f0e3c28ce233c8d0211c8d461e387b21e888b20e2a26e8ff8c7e11980c279aa1b675b93a91e8d6165868fe6123890657995ea529898e2559d29123d6165868fe619995865848ca657487a2680941e232876e5798502582a04a529897e12387a6739560b3299a0256187a657495e6140876e3f99bce529847a5828d1a7989ff22f79a2d578ca027ad9da5507c666585961a5848ca61e89a0257495861db89861e995e657894a6140896273953ab403a1d649447a358588be507961658688b222f961219987a14a5de6a11947a356195d21db9ea225d95e257a9296253899228091be090a30a54793aa11c87a274a5a3f4a9900d680cd368929b0a8d359ff7379ce623c9ce1583c0ea7f455df0f98c8a85543ab0d983a9576deba81b440700f80461018a1939ecde63f08d9239e55d703a9fd9526d5d657790865764f8b8298a0130ed41e57a94a66c6960d199c66622e961525ccd1284e46675799616231866630e897267f949252694aa263894e1ee8f8a75459ff58588c61998c3a25c961a57a95e21238f8a67dc98e7b94c3b69196192c7cb1e30e8f2a2d5439f03b839d44cd132706568376e9f067d1567f0f9a131582d41e579951e6ce960d580c3ba0dc95fb4ac9593547960e57895e68ac94a5199c66658553ab58689d2547525b40090ee43c918e46791c221c89021b08a01199c66623188ba233925a584519330f9191496d61a578941e579898a1dd925a58294a6262830a2588a0232c91be470951e46790f22719f9a7d395e94a5d2b2583831252989860d3a2b5496c366329925a798960e5299f522589b4d496e1da58083662e58bca2f495fa4ea80ee68390e2430a1de52950832e68fdf4208a013dfcbd211e4ec33459f8d254c7922b0466757486662339615199c54258588c622e941e58695e60d995e226289d62708fe6) (ReplayFast.packedGroup 6 0x12f98fd399cc0a3008e6639a8ab263f929a3f099114e8c05a157880e44a91e64e88ab263f929a7a199114e8c55e016880e44a909245493a14f7c59231353232a093214e8d7e648e8b322f98b764ee532363b805a157880e449914e3d0990e387932212ad3d28dc84aa40198f26d599114c8d8ee48ecf5e6424f43016855e203911a4178d4a631859238a9efa3cc9909352c6d68fd49e73368c5635143bf5e181620ef854216d8796160990663180ae016880e44a90920588cf231a8cda3158d463d38f36642990e1a497be130a46603f97e62e190425a644c33008a822a398fe2caa3910efd7860ef84c1203c1621829d9212d8dda37187fa644863e641468b1af872a1c6990e88998c5130c7ae058868e4e884c25ef868a1a498f66428f2a27d990e1c998f9130cb8609298fa5f9872a130990d1a8ce1e4f4468f058854a631871e1c5990e63e84c33ca990a1a389f663d43bf3368c5666342bf30086a10a2cc162c495fd074cc02303884a35241630588f961308c6a315810e074828a5d7900e16d82be1ec990a1959aa10afc28a07482be63d81623e584c231a8c565d7900e0ce85b66b787a60ef8a2e20349131529b69203d90e3d099011d7c29e61443bf3a68e1e81a954a7d08f110a2c1620af98f63028cf231a904224498f2203903e13087263e58c561e9854216d85b240397865a9923a212911a60682e258841d31308cf231a8cda3158d4e35182ce074903e4f79041017ca8e01741d31308c563368d4635382ce0af98f604381621d7990a19597be07489860a28afa20a884a63f98f20ef98191d7cc563368d4635382ce3e58c6a6b7900e5d942bf04381623e584c23368c56279864e5ef82be1d78d462cca3251d7cc6a315975e614900e0ad85b61ec42bf04389e619397be33c84c231a903e410872668e87aa0af9905058d912550968e05898f637c84c24c8810e19397be1d798523028c0212288ca3f05aa31d797bd4c8c4c23368c564c8998f35395930b38d454c8c1621fe95424c884c21ec87aa15085b616c85821af99065e198c6564a4ad058d91205895410afc2be3d999015a3c84e0585543644810e2799ece63d475f0ad985118fcc0a3009eed180c3d261444c363b9542130991221381621809909130d8ee043863a18f97be64284c21508562151855e64198c65e184a238a85968908b724f4888e1d744c35a384c1603cc16606568f1fe882240c9819130d3223769542130911a0b8898620a884a63c981a588dbbe4be554363d86360434c73911850e31c97e54f4cc0a3018de283553bb3d1990d4c8cc0201d806663f87be5ef521f1a9810d374ce9a3c64a2f0b398511a8ca822a38a9263fa09264041873018c0e12880ca054804a022981a38a86a26428dd2603818663f831e28b8de63059911454c0aa09580fd1a8c6a22cc9aa140ec6ae0434003300809205085da2a0990209b800140cc08a91c4fa70aa985131cc44e1af89d92e1c24a09897e6614803263b49eb27a98512dcc07a3018c0e054a3e12dacbe64f4990127acc0230383c20d249e7194861e642492f3008c0e8fb49271849ae9245c9162499ac218b9ad1249c65a18c9d05245dada742862a74e460f183863a1928616729460f2459abe1839acd245c61a18f9aa91e0c7824fc472318e864a62e42332c4998d058cdf28fa40372c2999500ccb86113829e1c8847a1eb88ce31c803222d89e900cc44e1c88fa634c8b720a7848234f8c6a11e8caa2da8c7a279892e1eb87aa2f28bc27b88232262921e40c8162249891600c803640e83c6230a0164548fca206503b1a184d23af9f5931cc44e0a787222e19ee231c89ea90e89d931cc44e1c8829e11e88b61eb4c1b3218c192e1c29e113847a4c8844e0a78fa634c84826d98caa3518cde3388b8640f8b823de4b8731c903a2e149772ed89754c8c44e1c889ea0a788b65e7515353293225a396224ee89765504f173c59ea6454521f4878b6a3515b6733c8c6a336829e113847a1208caa1c8903e7b88d456d8cbc212049e71618c7e24bc9e6276492b3478135161c92e24a432316183214ebc7921dd93ad615c8c622e87e9593c3fa83453e759381e64f94a4b292a09e6154187054828e2dd80ca061428b1a2828969ad02669a527f019927d017c05e9185233298923112fc07612f5b5f014a2393adcdd63ad5a8f3229a8d17ecffa17e404f373804d6d5c80e88d5b3f0b0a45d6c2c63a87f53331869331296c6722964c371d18c354bec8124be5a3b3a69f1d244c882244580f0a3980d4a6cdd64a65a071649f65672c73a90a561702099c9549c6828b54ebb1a7a1e505cc1723ae52ab34892a94eac7324158d8e88043a732383a5028c5ba028523332192314d4cd1a8e049ef0f485bd034c9ee14f80d2783534b6ac93471ae810d4cdce8e3b3d1e649d8ecd12fcdde86484bd0c8c0be0c84c4f1d28c4d4ccc6ca053a2514cbc0662c2825206853235a38bb64ee4a473488a454b1cbe668e8bed4a1c63a)) (q (ReplayFast.packedGroup 6 0x3598fe4a68a8664082c661440d7000816233d8cee3018c0e021818663184a202f81ba80640930028092000400b058860a01b804e6418dc620884c6446905e000800a63f80d6631818616c8141061c04e6418e121538002021911a417816212b8c0263ba4465f981862958ab60c9cf6e64041873628df62dc86ad050c04e6418e1215381425f980b2911850e5c298ed050c0020218141035c002021858e02f860204a400b058860a01b804e6418dc620884c644a91e644990ce446905e00084ae3028c023038c16145929a4fa8a82035854216c858e63b98c6384a4465f98186813807a5ef81920c9800a0b9a00263c88661fb882a1a94187000858e16c804e12b89ee61440d72be8c0206193e9013c002058860a30085ba7dd98fe01d8dde035807e606804e040991230593ea20884c644a91e641d85164a68afa2a0818704e906a0e5832a064a1865ef4103213863d01fc00201f89e9013c0d600085ba01399022b1860204e404f035804e0008c027dd98fe05884ae302810263b86a606197e609793ea30599124018fc1061c00201e80d616e8143180a335040cb96058860a0008c027dd98fe01d8dde63d8816131912a47990a20358cee336810205097be2cf840a2c193862ee8a29050ccee336807a1a481522ce81cd040cb9663f860a33b8c6633697e62e281025ef86926428b3a2c08a2a2a08b69040c252051a451035c0020358c027dd98fe61484ae0588002040981a5ef824601d860a0b182c20a499021ab86a65f98b065a3814664481a27888515040cc0230383ca8f040d73e98001013c002378804e3e9800205884ae1ab80930b09851013cde66448de264280023009f7663f8dde01d85ba058860a0138ac604e906a0f2981a7338c1644a91e649a8a325ef8afa861404f3799912378990a36280023009f7663f85ba058860a12b804e5f98b721ab8ee2614981a0f480d62a08139013c0023009f7663f8de23798cda33b8b3a64299022c093e264485ba058860a09497be61483d224b813a6068a82035400300081420244003050810264097860ef97e6096800263b804e16d81864e7414304099025e183be5f9825a02a805a0508a82121a27620344870138c5631981020508ace37a816200098ee1e68cee0ef8b8a16d978633c8c0a3008c6a15298c638a9a0688c853641080163c79e563b48ebd050c16200098ee1e6810264097860ef97e609680aa3198cee2e2804e1828cf231a814263f8a8a89c854a6319a0616290423788f1e6428f2e6434143013800263b85b639f90066448dda0ef97e65e1805a3008dea050858a552809a6318e1e606854a64388226da43bf00098ee1d79786013800263b8d56631854a016880e446905e1a29a6d040c00263b804e16d978601681020a98d56631854a203911a417868a1eb41035e197e602a804e00098ee16d818601681621828cf633b8c6631b83be1eb8092614880e44a909212a98fe0408a822fc8bee2e487261199b61040c05a33d8cee3198c6e04084be0e58afa1218bea11987262e444ab33b8c662ac8dea1f28bee3878b910efc00228b98ed024d78600098ee01385b61a387ad013c1865e1805a6418566203912a424804e09180922a08a920af80ee64097be6d784c25f9990a3c98bee2dd990d041cf366434093641804e09197860168566203912a424818602497e602a81026148396122409300098ee641804e09197860168566203912e46e911a4178dc61a287ae16098c63848e4d013d7860168566203912a42490a200098ee0618162182804e6408f36643809203f80aa02b97e6631858238d9a95024d7862a082be5ef80922be81a205197e60a9a111024ca8228b8bf1013ca9203f80aa02b97e663185823138f3a64340030ef99020008f4a64340030ef99020008f6e64140035e183be640826e016855e203912a4248c0238780024f484a200898c602b80fe2a08a8a05098fd000d7860ef9902016855e203912a42491e61d9818605884ae3008c66315990a1ab804e63f8dea024800229581060e581c212298510efd786016855e203912645387662798a820ef8e6648e990638784a9399d7861d989e60ef99062a08f4264349e75e1805a157880e44a90921d9816212b91525f989e65ef86ae09880fe02b98c683393b9279d786157805a203912a42491525f981860a389e686293b9279c16218295410efc16212b82be13086ad061d7860ef818664185933da98ed061d8ee279805a157880e44a9092446905e33c932245497e6399990e35298c61648e2a032853a14da37e0618be24e897be09893a54e8c05a157880e446905e399990e35298c61648e2a44a909245497e603284a22798c063038152012808a4e89819061d8ee016855e203911a4178d4a6318e2a164912a42491525f991e605884ae7be86aa1ab81866144e67157805a203912a42491525f989e647981621828e1e2dd93de63180ae03f810209182620e597be24b981a4e88e662da95432be8b2e) (ReplayFast.packedGroup 6 0x3e6409364181061a68091041d9060418002627800621197863198c5679498fe2b58a8e05f968e8c6991204a981905fd8fe5ef804e63b8cee336990a2d2864a57c412b5e1800262780062119e5263f8a8e01398ee15a8c023059a9256c95f6475857a41798c61da924d041c04e63b80026278006211a142024cf566424007000989e024885201398ee63d8106642864660680026278006023809233d8cf2300882e21598f2250991204384ca061817e25598523ad83d20aa98fe04a9f7602f990663181ab155948905fd81a041990a01398ee63d86460248002627882e63c8cf233d8942215991204384ca06180065e1817e6418956000989e023804e63b8c023ad98fe81d85da070990209b9391061c04e63b878e56a417f5e1804e63b80026278e4615a82be0a095b5041d81a001809263d80026278cf633c8c023ae87be63f882e21585a616a98f225099125e199060a08eb63058a8e25596dd035c4ca043400701398ee63d97be1908092000989e0018016137808213595865e1856a15489f264198c663e888e89940073008c0e001834a03540fb0a4a335035d8f65ef981a102809201398ee000989e300882e21598f26448eb663f90d20359f762ad832664140d7300800262798f66068cf65ef840a024882e63c8cf225088566448eb663fa0762be90d23e082e61268062001804e63b86421fe849e5e1826206a909a42591721f5a4ba23a886663e80fa035985103ec04e63b97be5e182625f980aa0518b0e4af8bda0b640d73018c0e113847a08289d9001c04e63b98f65ef864202487fa000989e33d8cf231b8c560e580d66068062102882e21588ae63c894264482e69268f8243190ce0b8909e42387d641f88ea5f998fa18097860f78262113a45227680061d080fa15498c5035c0026278852024cc0e3028cf233d80920358941024d8f601398ee02489f263e40933028c0e1fc98f263d804e63b8002627809221981625ef864222398c6041808202597866068552102880252484ce51d41075ef804e63b8002627a47e0ca85a6641978609880520414163000989e850990a023804e63b832a3d59905024cc0a30387f263c98f6000989e30081625ef808e06188022018092606817e64441873028c0e1fc98f205897be0618002627808e0c8832b16aa4750c8d786000989e64182be5a182833008c663158ad62b68b2e81d418763d8186000989e30085a6585800a79e9912606889a63f4187000989e1698091058c04e000989e05e81625e18082169a47d058c17a3028c0e1fc98f263d804e000989e05898c6061857a0a08297025a4164784283000989e15e804e63b98f6190817a606840a5249476905856a005a26664141973008c0e9014187000989e15e8091058c05201398ee09898f605e8c0a30387f263c80026278c02058880220180926069912025817f0d488ce840416301398ee15480de000989e3008c66315816205fa0764349e5291b8ad905fd906384804e63b855202b98fe2a380fe42298524178c71058c0026278c0237b816216a863e8d698fe565980e64441630138002627849e3028c06300a0764349e5279e8e5a3b486b1041c04e63b855202b80026278c02800914242480fe2a08a8e43498fd013c002627859a013407b2a090d1013c002627807a19f8cf633c8c0a303804e20b87f2035c7ee220893d013c002627807a1a1867e63d86825ef804e5e18cf633c8cee3008cda63c89420358852215981a644840a5378eb623a98fe63ea0764348b862d18bda4e440d7000989e01e867e63d98f20248cf233d89421a1990a1a097be33b8cda79e98fe2d28b1259a8cda33b9e7a2d289565304093000989e2008806606967a644407b000989e01e8982000859a627407b000989e644807a1668002478989d01ec002627981a1669e3a63f807a6418dee8a490523ba97be20b98f663c807f1028eb501ed81a000989e1669e3a63f8c1601397860158c6631b8c563918a8e2b5807a0e583de01f97be0238eba13a990a1fe882e32e98f101fcc0257d8cee336817a01f970e2cf82ce1ec407f06594e901ecc66315804e3918ad65e198fe2a38cee3008cda05f98520ad82ce5ef99022cf8b065c3404f000989e020859e33d8cf2300a44e644800a606804e4909e3a211882e63f98f663c89423058eb601bc9565bd404f000989e002981a020859e913991233b8c02336868219f86865ef98f6102950630598fe81d90d22ad8b45002c0823008c0e21483ca0d44003000807e606400361480d65f9806e0139906000800a16c82c201e98c61538e1202c880e446905e5c2850d01ec00201399060c88105002c0020f480d65f9800a644806e013990605884ae63b8092158807a0aa880e446905e05098c6163a29d050ce1291140d700299120139906164800212b8162035804e64185b21eb872a04140d70a58282024c6a65a386ad002c00200280920a49851024c00a058860a01b804e6418dc620884c644a91e60008092))) (q (q (ReplayFast.packedGroup 6 0x40982660a884e60f8dda131911a79090aa001983a061981615186c212e97d61d38485061c14a30d874638d888e163818614f89da5dd97d6029842609886ca07f410304a8066185814a12587fa0b9810200191564579e3645c84b6131854215885463578d6237687d241c886602984aa213840d12ad8ce8999969103d9b63e698e9040c2e604a810623d88e618587fa33c8c6a12f810265c9986639884e15199c221d84ba44698020b8a4ba219988e11384a9040c8f623984d61fe810212b85c21d9817a103804f1a9804d103c6161fe88764469e42417884e10398ea662989260186c287d844e1d38d662768866142440f019861605287fa21d911a0b89e420b9849692e886610386c2587a1f635b8b0e02b84e65fc986e66097960f48f6a65f85ba1a8802203e44e7121874e5ff9772139850f3da97f9139cc0216e9f761a897f630592f1121d58e2319659103d8d25f8848661241030b98066185856215198de63398d25f881021d398ea37684c644682e292e886610344d701986161fe8c0213585621578546637978263381027dd98ea6358f823768c1613191264538f9d135c6161fe887612e9126633914e2139b5663a44bf0b9812a019810623d86161fe84a21359986657884e6628dda131911a79082e292e886612f933266086a23da997d135c2e604a806604186161fe8cee13987461448876143912a42490a21d186160528496300888e30d818616384d65dc8016029826241c80fe0688a0a2a08afa29397f5144c54230d450f1b281de38d8066185814a12588764469e420b885d23a18d6e35a8b0e1f48f1a02988668ce44e70b98066239861605284961fe9972223884e6708dda131911a790988e13998021b285d235b8b0e0298f9a3da99b1139c74279644d738d874614f44cf3028c0683644c315fa24112fd7f21089985103de5a612412b185814a04a840e12f8e92001915645790a2185814a17084961d9817a1fe8c02211885615e982665d80620b984c2658a07678e8afa1ac81a22ca826a65944c33e091722828dd641c925e3828e0d12fc10623d884615e995e30d9971103c12a04188f623998aa1039a063da98b5103d8aa223861605286be1d1874262f97de001824e45790b20c989e210981fe0298f9a0efcf3e62d432733c8ca104ac10623d88e6185814a33c8c6a0c9989a629981262a86c221382e663083be10398be001915e42c984204a84ab40f89e1103cf820b980621b088f662a976a23e88fe239861605287fa2fd84aa455915e45c90a242c87d221b984204a89da1d397de09380b2080907e06881fe103a37610b412b109844e04a97dd12ac0621b086160528496894a1f662e8e8635b8d6612a91363da98b63788e1e12f874e5f780b29118b0e15085524758e765df8a822af929a62b44bf3878c0a4c044ab018814a1258afe02c98425f784871d39e590efc6c2185814a1fe886622a88b292e906e44f915a894800687d98ba62f8d668ba850a0d4c55662d432704188f6239861605287fa211885660998ce65d82e61b0832621988aa22ca4ba41b913e456a252001a1f665b9972359a2ea142855665a432721198ce1b0995e185814a17087660c98eee0019156457913a42c8d4a074986a02085a60f480fa1d697ee276824e02c85110c9c49e170876605e997201386b20c8c6a23da99690afc4e2043412b09380b207f4107185814a04a81060af8846215982663399761b092fa79785c90afd89a62998121b0884e17298c245591724be4107185814a1fe84ae019817e0b9810504ac12a185814a1fe810601882e605f82be629915621391724be98c10afc5ca84d86be5f7818600198bd061ce368fe905505fc5fe6f685d5041c61605287fa6099812213806660f8dda131911a7908106001983904ac12a211982504ac616052849601882e604a917a41b915a17585ca35b86be1b19072029a426211888e657412b0b980621ed861605285c2125817a1fe87d645d8d7235a85d64559062029817e15e817a1708866029812a128861633d8cf23018c0e31a852e1d0904e251818608295ae1e293cd074c8465e4418713795ed05fc4a233d8cee3018c0e05d804a137810d04ac4a233d8cee3018c0e38d842214e817681c410779082e217585ca84d8d6a1b087ce1f588660b997d61089815024c17a3368a1e33b8b4a30097aa0a29775013c61604340071b3a21d000c0026278006024804e2119b01013c0026278092020800601398ee33b8c0a3008c0e336990604198fe04a97be58599120748846169981a8cf8c166428b4a2c495ba5a2855620498c663c88861fb416302085a687c412b000989e00188460584107000989e0018e0604186961394107300800262790d20248ab681d800633b8cda2d1869a2119e51024c00601398ee000989e02480026278006211978601398ee33b8c023368dee04085aa0ca99124bf9f2279ea35a00597be1a698fe2d2981a6428b1230595ba5a2855220498c663c8886) (ReplayFast.packedGroup 6 0x50c94a3ac84a61d98c0a30197e238d80fe36c86ba37c886227c81da5fc4103190894a01e800600084a61d9817a0408006000807a008864212981421fe854612d8eee44a90a2446905e42a80b21434143190876605e97de41f909a44e81aa62d855605041ab25281031a89345029c07a008800600080a604081aa62986763d798b906ac60a3bb87fa15184b6446912a41790aa42880b25fb86763d797fd02cc14609386d202ca44641f81a214181fe0808e1a7698ae22e7a03a2d54103029860a01e802200180021d9817a040867625b8eb220a884e061989a63a98ca5f898e2051824e733911a44a90aa0b890a242492fa068932e2be8b1263698d606a801a02186065e086be1ce80aa634899607f41ab3009f0229398de2a08ab615891525e0418738d87363c8802a8848535040c60a3ac84a61fe8c0a30198a663386ba38d87361a88db2133996a0198df6218997644a996222191e66a485321639791029c07a001800202980fe4a1989903fce361cda10e2d3802a8ea40a701e80220018002129817a33b8c0233680a6151855215598a662d977e21386a27dd98c21c880fe62e40a73ac84a602981024a198a5040c17a33b8c0a3018c02336884e4a198c262d8e1e1a88db21c898ba37a80ff2d2828a62b40a71fe8e12029882a21380fe5f797ea601863a12d82e644682e24bea4ba239898e872873a5fc40ff0408e129119136447916e6c298a263082e64be848623998aa1cea1c9029d8a65fb863a12d99f2911407b00180023ac84a6103882e2158846061873a13581aa64e9976609996a633849a0b980621558e1201e97ee05186d202ca44644d916e2bf92fa4bb88e6132a1c901ec0621298eb2103996a3018c02303816687e8da213788e601292fa02980b645e81d247990920989a9203f807a65841ab061800600084ba06a84a63ac840e12fcf6a60c41ab190873a215882e1298eb2103840a06a810e132948a15597fa1b494bd06ac40a1298eb210387fa87e8da213288e612f81aa66d44bf10284be06a994912fc40a19084bd12ec64206184d600180021ce885620b87fa63a9816632840a12e8da223984bf46b92f912ec40a19084ba23984bd135c57a30d44bf01898ea63297e24be907e428917912ec40a87284ca52f876e5224187211885620b800600084a63ac840e1fe8cf633c893a36884be12e818627c98d1061c64227c97f265f8186155a38a05044bb64e9976609996a65797ee12e98cd12fceb21298c0a3018e361cd8db2138a1c912ec2e6121c86a155814249ba4b9103cc0a3018e1e066cdee36c4187657982a45a97f104dd8362c4982d04ac63a19098a5041cc0a301a0ed019e3b61318dda66d402301980626044007001882a00841033718dbe63040372c18035008c006185817a04385c21d9882e1a94007001810218585c21d9817a608802264e840a041994604a810e1a9849e1a88f6e652412b651817a33b8cda65386b22d1a279041c1026088006008993a27c993e1028062185814a170876605e8106914909a04a927260885c204d81862f68afa2ca9942145995637c819a6528b425e382c6618419b3878e6e2319ef9061c5c21d9818665286a212786a68d4418744e9e361fe81868ed98a1061ce9a3028c061278dfa8ef8db238d98ca1b0855605094721d397e904dce9a1d98c0a30193724ae86a613284e21a88db24db994a38d85566324107091824e5fa98621d3844e7b840230188616052818644a90a2008907e069819a5fa8afa091826a09899465e38b762f98ac63da9949008c616018814a061912a4288c023198c560418136651826a0688afa2c2994e903a39200880861a88ad904dc106185884605e840e1218df604d4487170876640e440f18585c21d9817a2ca9039041c61621198a201887fa6508dde131911a44a91e642481062139955041ca0a61880623008c1614581922c193ea65182c60a8978e5fa855e3e882fe6d740071038846103810604086160528486654982264e98ca00180621029156457913a4288d4a914907e5e3986209197ea02d8161121c82e103c1060408616170876605e87fa103882a487440f185814a65498ca6288006151a289041c4860418102185814a1fe8062103882e20d882a65c98a665d8006376a25d12ac84220e9975103c616052995264e80064559e36061c7fa211884e628840e6554107040861605289f212180621028186654993e618800645790a2914907e09897ea5e383d20414187102806227c894a13f8616170876605e87fa12a9986061988e22788e620b88361a998be67094963768872448919a6009eba113a40251644ab102806227c894a185814a170876605e87fa1b38006455915e78d90a2914907e1e2887620b98aa1a997de1d0948d121c102185814a1fe982260e800620b8836455981260f9e36893440f37684c50a4c82e60441873028c0e654a32e661412b1ac810d041c44e0a48479040c9fe185814a1fe810623988f604a8066)) (q (ReplayFast.packedGroup 5 0x24c022150800600084a605e8cee3008cda03f81aa05080921308202178a4b278e8e022d2884665b9976658864a0a24093050800600080fe06a854221581fe5e497aa5ec866a1929e3a024979907fc142215800600080fe06a8022150856a211806205e996e65d996a20b85ce076993a5fb996212682e605180aa2828c162c391d649a4143001800203f8022150807a07f885610286421298c0a30182be36ca4b208097ae5ec8142179905652f86de5dc42033018c0e020a21507fc1aa150856a215840a190806205e81fe66d882e17381da6559806667849a0b9814602a907e2829a2907fc17a06185ce076840a300882e07fa26a65041ff102806212682e63ad86425fd814602a907e4b79a29076ccee3008cda81d90d22ac8b45061c18666c41ab1298c0a3018ea637e8db103fc022150807a00180023008e2a03f856a66c885621199b665a8642102818619c9e3a5288c1666441873cc99ad03fce2a008854201e800600080fe5eb97a6074864210288565ec814219c8f265ea41433009e3a5288c165e640ff38a8d7a150807a00180021d9808213c86727468e2a02cc07a6be4023150807a00180021fe983a00880b235e8e2a60c856a5dd808213c86723c9983502cc7fa001800200884ae01e983a15084a63028c0602c977615a829260c884660885ce37b98265f58db219086de04385ee1799a0659188ea60a40b3129817a33c8cee3018c0e31a8cda02084c202f804a1cb85e292c904e78e8dfa60d81362d2864a581402315084a63028c063008022604863a158855e60c97761738e2a7dd97d660b81460938dde131912a42881a204d80a73a99fa901ec006000807a029981202c8542151855e605977638d873689040b3001800201e8022029981218e81425f58eee129876605e87fa33c8c6a12d911a44a905e42a90a202c981638d873603f818625b85ea1ae84ce3c588626729041050c07a029800600084a61d9a1fa05e8da225b86ba1a884bd029c07a001800202989fe129876687e817a368896e0c886b9040c5460d440a701e800600080a625286421028102050854206a97de5f8855e38d8736890977106ac07a0088006000876605e87fa051824e41f909a78d81aa1ae80fe626927e63841ab15084a61a881aa1338e36626856263741ab1fe8862019989a221a1e1050c102190894a01e802200180023ac84a61d9817a1fe8c0a301814241f909a78d88766268e3603f8db21ae8df221889f207698a9) (ReplayFast.packedGroup 2 0x150807a00180021d98cf231a872e41380fe14e80be05094aa10281ff07f98a5050cc0a30385de0509a1d080d8aa157979503fc006000872e01e8c6a33c904e02480227db817a1d9814222c80fe190840a52a41ff1579791050c4a63028c061799a9e1ae40ff3028c0262985627859969))))) (ReplayFast.packedGroup 1 0x50c142158855e5e941435df856a62d40ff024854203fa24214c81fe27c888e08040ff024812a05e8022))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,7436360613123597),(2,28363270793),(3,22859012653),(4,8208973690593318),(8,1949397991873782753293),(9,105667),(12,25682068111),(13,8318037950503437),(15,8316454204688524),(16,24201998485),(19,1737170469698419316237),(23,3699591022661129),(25,2697628325279033215492),(27,14593515616797),(30,8423589071053325),(31,4121321378949645),(36,1949397993055303520781),(40,4204722221812357253),(41,4367839178038793890),(44,4186776814828675597),(46,13766483585673),(48,15833585258121),(52,1163827428866355940121767),(53,24337795628),(54,486905852586452683133096068),(56,17139791925941),(62,5922058785329796),(63,1088093815646581917241869),(64,8177296158773799),(65,8636626584839842),(66,17479759379519),(67,88108),(70,7505286945907333),(71,4040618527594975784),(73,4186954599251923601),(74,7436843796945421),(75,7047339142091398),(77,4258835439650351117),(78,13766483845257),(79,38401752601),(80,8177296181584425),(85,8811378329066123),(87,4155541796699674),(88,11360360534662),(90,605631542721451687497252506),(92,27702433451),(95,274377791637752134505476),(97,8390129547530289),(98,6020684891277516305),(101,28367211157),(102,4367733624922524322),(103,496772189428932916024329),(106,16317441463973),(110,3500891359399975558),(111,1894291770786889143430),(116,7436362917640200),(117,8049860569109),(118,8319551822711436),(129,3500504125148569220),(130,3500961728144154244),(131,10947106513543),(132,4602061611485199522),(133,15489718362759),(140,3808369918563359245),(142,2784589848002070),(143,14179607584911),(144,211743),(157,15490522110117),(160,8177301155289736),(165,1737242738814795197068),(180,4602448570858699938),(183,14315832778760),(184,199475),(186,12390349482628),(187,16655125145237),(189,12252775786643),(199,4295746193206367394),(201,66968787),(202,31320001156),(203,7612284111496840),(206,17144229513944),(211,28501422229),(213,1959072183070367490191),(214,1206513730503195106229782),(219,2143575159334322085929),(221,30253334161),(224,6838365632402564),(227,4511883240118262426),(228,4439367833563511960),(230,37587527688),(231,603065874758944771600034833),(233,960674628298933282824),(234,9857678891561489),(235,31855302285),(237,16655796233879),(239,8177296175030820),(253,11016496292491),(255,8527493062551195),(256,605380804738976608546262148),(257,17546996429457),(260,19524392069132),(261,7514824228755220492),(264,32125832847),(266,2784860963089425),(267,19662099986966),(268,19662099985422),(269,19662099983374),(270,1425850945823847446),(271,3392910653373043239),(277,11016497343630),(278,13078217176214),(279,13078217176206),(280,13078217174158),(281,13078081645710),(291,1317236651879312401),(298,7436364804319292),(305,10280715588487684),(307,8636626986706594),(314,12392635386500),(315,6556685844697253),(316,15691170269828),(317,15692244011652),(318,15692245060228),(325,22280833894933),(327,8389854532038313),(328,1984368424414622225),(330,586198478063903916389377156),(334,15829951401606),(335,15829952974470),(353,4006951489216804523),(357,31320526473),(371,16034633436815),(372,10492233332577802),(381,12805221734026),(382,17548074113195),(385,16105367754378),(387,8315216172442157),(399,32944531124),(408,34290916542),(409,17141404632728),(414,8597929985130549),(424,16455825729186),(443,1206512725327892279012495),(450,8213655246444741),(451,31856088719),(456,8318033647131149),(480,33323770413),(488,17139791922840),(495,31865277069),(504,1107186954023134884614306),(505,12806297577106),(506,16655125670067),(507,16654588274322),(508,16655125145234),(509,30253593233),(518,8597929985124405),(521,10844765995952660),(527,3446882592060413062),(535,7755433906367141),(540,21311373730854),(542,9894925791159318),(543,16317309628629),(550,7471472110233621),(552,30252806801),(576,11052161512006698),(577,34290103983),(580,1025597568214206517764),(581,4258024827672092717),(582,4041922344110338198),(585,2180107440857894114828),(586,16455824425693),(588,13081982624938),(589,5660817893912503325),(596,2185561628226577),(598,1064788298824954388),(599,9997661003594266),(604,2994940296313369),(605,2713463574772241),(617,34279874207),(618,1425323042937779217),(621,25146769038),(631,4583586235468821134),(641,10068165572442649),(645,17556538482335),(646,17209448298143),(649,11688164568896585),(650,11406618723912196),(653,32805067465),(656,16798347274957),(657,14872049166469),(658,4494255456309579973),(660,31326309001),(662,62215845),(666,15489718126728),(668,32808217236),(670,16383072345223),(671,15833181032070),(678,308780019142127994553352335880),(680,4439755275991616150),(681,3699789372880132742),(683,4600369525763949727),(686,32132126375),(688,2185561632685594),(692,8775229330510472),(695,3501489495608204420),(697,28367743155),(700,15489718099083),(701,16451657373322),(710,5984022775290934796),(711,1580334225256277456753676),(717,17556950864097),(726,11757088458443790),(727,34290890415),(728,5849081983510),(731,2273262788112292355734),(732,14521590422153),(734,2273263210943633775766),(735,16455415991982),(738,14321487285390),(739,8388202044415633),(740,16383071587470),(742,22967089928777),(744,1984368699292531217),(751,27836912270),(755,14252096430734),(774,11970670339856969),(775,1660426737913969177),(776,2092666194026312209),(777,16797136956052),(778,15147331848340),(779,17140733536921),(780,16796599290004),(781,32128192679),(782,14038809517709),(784,11839114384521),(786,23802236973),(788,7786378383466204182),(805,5388629661773728772),(812,2783695958203935),(815,4294053624159434799),(816,16310720352421),(819,4131889198145559180),(820,7786519121491432474),(821,4601600702697779856),(826,17281662946454),(831,15966582935560),(841,19251265810964),(849,30256771280),(851,30256771232),(852,30255718560),(853,31319215759),(854,15490927663776),(861,7281835314229838882),(865,17139791923348),(869,34274623127),(872,32126883471),(874,5911824444034404872),(875,29237876398665),(884,16455824940206),(904,15487022740110),(910,8142874722520726),(911,4006810748771192999),(924,30253596313),(926,8742591878238376),(927,33347178664),(928,15491462935185),(935,8354870812833434),(936,8354875116201114),(938,8425243860378778),(939,308833320677395210890945840282),(944,1389294246589905433),(947,11442425605167148),(950,31869474987),(953,62232748),(956,9575587857052177),(967,34154060974),(968,16448965138058),(990,8670639495398041),(991,7930873915980952),(994,2185560688702478),(995,4403268670215762066),(996,1182864974000693092902050),(1010,33350330548),(1011,8989156283858585),(1013,11757088458169870),(1015,44979222576),(1016,17548607042193),(1021,34291176167),(1023,15147331783189),(1024,9998210895723034),(1034,8847113526539938),(1035,1088250721305268557792410),(1036,28367202957),(1039,34291182830),(1040,34291182782),(1041,34291178686),(1042,34290130110),(1043,17557085609150),(1044,16035843758245),(1046,26757124263),(1049,1533409364335669777),(1052,7298155903778819076),(1054,7592758783861361686),(1055,4829585862192536068),(1056,1984368702651922480),(1057,2995972832768534),(1064,207629),(1067,4258024827678390317),(1069,2110363386518712341),(1070,27418237485),(1071,36648003592),(1072,217873),(1074,8390129546786876),(1076,28506688165),(1079,215833),(1081,219929),(1082,1425323042806185498),(1084,213789),(1087,219933),(1088,4087236653235737),(1092,38536771632),(1093,221983),(1100,13081979732028),(1105,215849),(1106,217897),(1112,217903),(1113,221999),(1119,595922200399177536163624086),(1121,161589),(1123,211767),(1124,2179928567371789265456),(1125,215863),(1127,211771),(1128,213819),(1132,16378903742094),(1133,204605),(1140,38268336176),(1142,10386271933336068),(1143,2273100658525699920039),(1145,207685),(1146,208709),(1147,171849),(1148,1876493624525753364),(1149,215881),(1150,217929),(1151,1659510225041898004),(1152,1016519721563463126084),(1153,213837),(1154,217933),(1155,219981),(1156,211791),(1158,217935),(1159,6626779440683052),(1162,8774059080367257),(1163,4087236378506265),(1164,5851778945556),(1165,15695473642133),(1167,7516303143849202714),(1168,12393307523721),(1169,10281334063778325),(1170,6133923488812677),(1172,8174891275718697),(1173,1078518944019884937062925),(1174,205810730523535390369659418),(1176,62246572),(1177,5282237079677338658),(1178,22279762250253),(1180,203589),(1182,1626381703966952278029),(1184,217969),(1186,12806295993407),(1187,5857356555278881796),(1188,3176173276195987983),(1189,4312491818902959254),(1191,1659510221278818836),(1192,5438644695569),(1193,603204246493442935081223322),(1194,33480354509),(1195,15147331818117),(1196,59091616),(1197,17141402517137),(1201,7614214443188368),(1213,23376050819604),(1214,21043878585877),(1217,5159376406038983704),(1228,20493046666767),(1229,11442424793552939),(1231,1737205717281556687380),(1234,16243075664012),(1236,7931148401453197),(1239,11565310960152),(1240,11977627820568),(1241,17205419656858),(1254,12806023313950),(1258,11842745355919),(1259,30110457905),(1269,2817983750087180),(1270,17067442470431),(1273,14179603856911),(1282,17063676505623),(1284,12529940123279),(1286,8601029356923560),(1287,4060747981552436888),(1293,32808217241),(1303,12528158519831),(1318,30253331089),(1321,34288004767),(1323,3826243863183645724),(1326,4494256556348623492),(1351,9857682921242137),(1352,8985096191565479),(1353,31319214733),(1358,2143575159334315774473),(1362,16042568028337),(1365,17548748608671),(1369,22962928639502),(1378,30110470193),(1380,7931631042380433),(1397,849632535856824985617),(1398,57594899999),(1399,5849485163033),(1400,2185561632685597),(1401,16447756640399),(1402,17139791915673),(1406,5588619562386745881),(1408,542606562650765128491930758),(1410,5662827526694398493),(1411,2994731587219985),(1412,960764735895162350109),(1413,64309897),(1414,2887238926039522824),(1418,17556945861792),(1427,8985096865277087),(1438,32927468181),(1439,3100489519739412),(1440,5849088801305),(1455,22586352168),(1468,8951011707747871),(1511,13149220708495),(1512,12814615305017387),(1553,19596466991638),(1555,2301059710283233208500),(1557,17143679248041),(1559,19660086719505),(1561,2356454091250584870562),(1564,1659510223560520716),(1567,4511354510035203152),(1570,2153160793249573589142),(1573,34290890399),(1650,16449637537418),(1653,1921456566119264700936),(1654,3176173414194881038),(1657,18768477825036),(1658,14038137638532),(1661,3429362618889694773),(1662,17139791915668),(1663,1737206710017479958566),(1664,4602447396448325799),(1667,19251257945105),(1668,17551299534478),(1669,308843015779010921547768611992),(1670,15691842407049),(1673,14311925762056),(1675,4494256074919088309),(1677,31871062732),(1679,158127611942334946372847542027418),(1681,34290891963),(1682,32808217284),(1683,34290890303),(1686,15691842144905),(1688,16040145817797),(1690,8987709010697890),(1692,3876132708717076),(1693,2572723937620500),(1694,2236207379969595496098),(1697,1921636923615767436297),(1698,32939009701),(1699,11969020128410137),(1701,15829280312975),(1705,16934033518239),(1708,8316454739974189),(1714,4258096021049998381),(1723,15487026937497),(1728,31320001161),(1732,11759150042456590),(1733,595841864647958121852769412),(1734,5849082509849),(1737,16868814727348),(1741,4602342260217837208),(1742,5848545638937),(1743,12184992418948),(1744,15486490066577),(1745,34273575071),(1747,850137607656002040340),(1748,15487029034641),(1827,27425327757),(1830,17556937978518),(1844,8811239547181722),(1850,1755617066013845118505),(1851,2180937797416389270180),(1862,8390129547567212),(1878,2180108711771348426797),(1881,15973171958408),(1883,4602520039787431074),(1891,14038809516682),(1892,10280714513697284),(1893,4475501975794968216),(1894,34291150495),(1895,16455287541928),(1897,38400704029),(1899,10915272179083798),(1900,17548607307414),(1901,18702040048142),(1902,19252876425753),(1903,25543124622),(1906,17557202495122),(1908,59087561),(1909,34288008379),(1911,4294124750029279886),(1912,30253355662),(1915,21998567972893),(1916,174877),(1917,7118946850904203),(1918,213845),(1920,16454879108267),(1921,33479309472),(1922,16935246204054),(1924,8988400374095521),(1926,30255718605),(1929,10915271640109599),(1931,2355930438593145549965),(1932,11759150178277958),(1933,203557),(1934,26486067365),(1935,16317171194027),(1936,199467),(1937,27432946341),(1940,26488166565),(1944,59091664),(1946,32130567823),(1947,4476100595728869524),(1948,31869458603),(1950,26488164517),(1959,13013127093931),(1960,66942647),(1963,10104245042033684),(1964,3241092790893076),(1968,7367300252774537),(1969,174873),(1970,4087720769235988),(1972,38401752598),(1973,44113969),(1978,5174429134157015581),(1980,4494221511301360290),(1981,4602202692570930850),(1982,16317849112744),(1983,16455825723560),(1984,16039743163012),(1985,146201),(1987,19528694905364),(1988,12806297577109),(1990,16797136956100),(1992,16035842445477),(1993,17143954774676),(1994,14252096437905),(1995,34291184318),(1996,34289608370),(1997,8989294401258658),(1998,8777913827689634),(1999,15490927116433),(2001,19527755381273),(2003,5660817893913029149),(2004,19252869607958),(2005,30256738961),(2007,4602483407068946082),(2008,30256742041),(2010,30256742553),(2012,7224499296082059),(2013,31328406153),(2014,9998691797842457),(2018,21998300061743),(2019,1659510224232135193),(2020,21314999447078),(2023,19526677969434),(2024,146193),(2028,5912387944550011462),(2031,19662099985433),(2032,7982882241049),(2033,7982875423254),(2034,9997661133616145),(2035,11969020535539732),(2036,5849081983496),(2037,7930873647545496),(2039,17548607307417),(2040,16042560671909),(2042,4402949244878872597),(2043,5174429134292276250),(2044,30256763537),(2045,4439684908055106198),(2046,12599194104974),(2049,553440190310051436833284),(2050,276136600307031751799606276),(2051,23932512403),(2052,33479303328),(2055,6836922120737924),(2056,33479309520),(2057,15487425658510),(2058,5280543270716836868),(2059,12389946037892),(2060,13081841052814),(2061,4087720776577558),(2062,171807),(2063,1206513730503195102030862),(2065,12389946035844),(2066,34290103967),(2068,17557083483807),(2069,17141943347913),(2070,30256763552),(2071,16999254146714),(2072,17548070436506),(2075,38401764895),(2077,28507736741),(2078,4494115958587740834),(2079,2356471858051344581279),(2080,34291184366),(2081,3500961729889246852),(2082,917894696594268122326148),(2083,3970782161124006538),(2086,11839114910340),(2088,16867597052072),(2091,1206513730503194565161998),(2094,16313948932740),(2095,4602202692574348450),(2098,10068163423644689),(2103,15692245060237),(2104,19661701529102),(2105,5335924437551690257),(2106,19661164658193),(2110,6020684891277254161),(2113,16447354001037),(2118,11841933744778),(2119,19733905945110),(2120,1206513730503195508882966),(2121,9857678894709273),(2122,4510297602473679514),(2123,8213862748890262),(2124,3100489518952980),(2127,19253279076884),(2130,6626779440683053),(2132,8316453904472613),(2136,6626916073285685),(2137,1182753896725525078029450),(2138,19662099986969),(2139,30251761809),(2140,8178263236616840),(2143,8984889764961965),(2145,14038137640073),(2147,6556820568303128),(2149,25543392915),(2150,4422058364147958946),(2151,4601779719627169442),(2152,4277481785309874312),(2153,15147331820165),(2155,15212555105962),(2156,16454885153966),(2158,15147331832453),(2159,14041762306692),(2162,16448965138603),(2164,2180937797416389269156),(2165,16860476166309),(2166,30255718093),(2170,16309645560457),(2171,17556679805063),(2178,2236333553466789681826),(2179,10351839440555526),(2191,12530342776457),(2192,15828877659785),(2193,12530342776463),(2194,16448428265639),(2196,10492439491008010),(2197,15691170269833),(2198,10774465299375637),(2203,16934844335766),(2207,31317904009),(2208,19662107328025),(2211,15691170269837),(2212,16034767653517),(2213,12805221734029),(2217,30254925972),(2218,17556546373836),(2219,1533409435475524121),(2220,5848551407133),(2222,595841864647957296680346758),(2224,16317171196587),(2225,9998691797842452),(2226,16655796233874),(2228,17140733544596),(2232,2273263210943626161295),(2233,17556279490229),(2237,4295322396969738382),(2238,17075377105061),(2239,4902734448390578700),(2240,7444243346487006234),(2241,7049400704053769),(2244,16860475116164),(2247,1206513730503195504684046),(2248,1130808009035187422317710),(2250,34288008375),(2255,16310719302276),(2256,12942929381004),(2257,16311525660298),(2258,7931148401453188),(2259,4006810749039628455),(2262,30645766805),(2264,16860475116173),(2265,22962928639519),(2267,11759772680363594),(2270,738988346639628114956),(2273,2142998909967171391532),(2275,15416531112487),(2277,27670125084),(2278,6133644955769884),(2279,24980517941),(2280,15491464773785),(2284,14591099691548),(2286,34291150511),(2289,45699121),(2290,24473267249),(2291,22588449304),(2292,45686833),(2293,14595961948700),(2295,24467488279),(2298,32943220404),(2299,14588969297037),(2300,25550747299),(2303,16930540701334),(2305,14592731589266),(2308,19662099984910),(2309,1737242739021222844548),(2310,16868808157349),(2311,17066903502367),(2318,34290130107),(2319,15487425393294),(2325,4422057950488651924),(2330,16861284100275),(2332,28367202948),(2333,16035841395332),(2335,1737242738814795192452),(2336,17548610459295),(2337,16105367754383),(2338,30118296093),(2340,14179604701327),(2341,8178677567555720),(2345,30251761297),(2346,17274131786894),(2350,10774465299375634)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27658,get4 s27658 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27658 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2669b8e0d38c9a3e38fb233a9f3638c8211030d022407a07a3f98d021198ce2285891a8218ca64128cea35184227bd872a3c280c213685bd050c8d201e902650c830a5ae901e1fa803625e88da050834e5bd9b8e6e19fc221a8f966db857a206414303f84460df8c7a318807a40994320c293264ca803625e901e3388f8e3ec814241291c24719ef643c90de59184120e6899a5be9b2e11c824a4f2414340993264ca901e3ec904a7bd96461dd9f8903fc07a409803625e901e4088d02338a06203f932a4c98142116a1963188c760dc94320c29b4a23688d20d3834681e92ae0269c526829c4e2b58a8e5b84143340a062408902640d89d65919c5a05084566c383721b786fa2349c1a1609bd5050e4866fe86ea1b39bd6706858289140ff409901e340a0621fa803625e8ce270b87ba5b49e067da88d901ed02600d897a40794de01e87ea535898e1ee9d5240d9d5e03f946e27594be70b812b26387ba754844e6ca86de1bd8a02240919e46f40ff40994de1ee898e00d90120fb890a57691a901ed02600d897a338807a52f950e04a950a3299e0635188be11e82a22f480fe540412b40994de01e94be00d8992274897a4088d020e284668188ffa8ca950a11ba2e2500834e54183126e340ff40994de2648d0240480fe274903651b83ee07e9b322239b1e83886ea7fb40ff6cb81fa51b838a11940a71ba890d01ec07a52288ba543407b3fe89ce407902601e92da4b894de00d897a340901202993921e280fe51b838a1168466229822a77282ee007812a7399b7604d81620ca9a421569d3504dc5424079caa10f882274d9d428289d6e3798fc504ac9ce3fe9012409897a53793921e280fe51b838a3408466040c72a8ca40ff10989960fb8a0271291be11e919e0de890a1ed88a5029c542537803625e80b251b8996024879a04384b272f84ee02940b30e2821a119409373d9d2a15185561549cbe75a9b02694407b2739026537803625e8d0214685265228896221807a51b899602480b21e39d2902cc79a1c1810e12c9cbe029c4ea330808e6b2409340994de34089ce1468526225888601e946e265948a4e4878a5489d2901ed48a1199a9608687324e4878a74a9d2223d9d0500dc94e8e7402300d82326694007001807a27f8f4665c4007008800600080a63d7807a3d199b901fcdea1c240230088006000860a1c88092008807a18e8289008c84601f802201e80060008cf633c8c023198c6a31580fe02c860a190810278e982665a8dfa06a996213c8e420068082492a3465e4a4961cb8a8e24e95b230584a902cc0fe01f802201e800600087665618672746807e02c40ff21184ca03f810e040c642192996d03fc07e01e80060008c6631a81aa15e8e4102fd83666f8c16665407f211817a01f81da008807a02f810204d840a03f999630085aa5218c1621599bd040c07a008807e02f864205e8cda33b81da2d28102102983a3cc9835040d47e132949d02fd96e3cc997101fc006019ca5a00040230018002019807e0218021029c6760434023008854601e8f4662f407f008854601e80be0298022155807a20b8856061817a3368cee0768b4a040983665399be01f9995040c1023cc9839040c40a53d80ff2c48f3266640a70088556124807a05e8846609996e65c996a20b88563a28e16076993a65d99623e08dca3058a0a35d91e649a4067190864a0198722211996d019c6421828022154854200180020198102024cde279c406787a81d1008c0220198092190884663340930088092638807a3cc98e5024c0660018002021c6720434067008807a63985420018002300989a18e856215798de5e09f766358f326388ea60198afa68d40671fe989a605806237784c644a91e63008a2a1458a8263a900639e4023150807a00180021fe8c020088062024808601985ce38a80a61c880fe157812a1659f7621981424918f3244a980266690a2051824e2c481a1050c7fa665882a2138dde653a00666f412b5eb8f325ea40ff38a80a602fd8be3cc98b9029c4a63028c0602940671df809205080be0218022018854201e800600084a63028c06019853a21980fe36c8db60a287fa15884c6446882a21382e2652a25a66d40ff024814215080668908086001800217c85e625f406702481420218022018854201e800600087fa33d8cf231a8c6e03f856220a884e652806666d82e644682e24bea4ba2398866504a23e1cb904e65f846604240ff363814215098be61083d203f852622398aa1b6812a05993aa25b860504ad8aa31a8cf241398be33d8cee3198c6e2e497de119847a0b198b25748b5225b96f254b40ff0f48cf631b8cda504a23e237872e119847a11f82c68084087024802201e800600087fa04a80fe35e8e2a080840a05080621508cf231a81fe88f872e41380860a2c3be62f4087150941288f8c0a30385625fe907e52a909a14a9e3602184c63779991080d8a6158996907fc1fe22389f262a41ff158888e27c997d) (ReplayFast.packedGroup 6 0x1fa99f65b5422702488b601e83ea4098046338901e25e80360688102712847e11e957e513830a84c81cb3239ff25c741a3596964622e985667d9631040c9a22649561024c07a409803602487660688226040964650c89a2444a169040c2262348ffa01e81a20f980921d98046409803625e901233c8d362658f8a28091be090919e04f9ed224d890e508835e1ed810240d888e072422701e81a20f980921d98046409803625e901233c8d3608988be32d89da4a2a34e73d8f8a2b08a025ae963246f86e68c0422740996fe235837a3fe807a06883e60248766011902600d897a4048cf234d89963e28a0246f919e24d890e1ed810240d888e59681cb1b986f673f4103229810271241a30248046409803625e901e5589536264813606881aa22f957d06ad5621fa955227699f5068cce22389e0655e413701e804640995620fa876600d901e4048ce228091be470919e43c9f4e400955255d812a11f847a0b39e6104ac3d60f188be79b4093011807a409803625e901e33c8d3604a81a206a83d20f1822a08992e64ba953654689921db80926dd9ce60729d22276813620488be8be9d41089c22a0fa901e409899608995ca22f87ea27699f65694227409809240d89da22f965a1db8f8a0899ce508ad02659195aa55889a21db83e60248f8a7399036089c6fa74f41ab068804601e902600d897a338847e11e88e23298d467fc8bd22f782c606a822659194325b995622688ec1089c3ea089940e508944226590e9089c1fe54d956a1db820303d9a4107fc30a2659f8e59f8d16323971106ad5aa546958e50595b656f836208e41a334d8cf2409897a00d807a011812a33881a22389e065629c19068c1a240790263389c1a6f581aa0f29a0a15495aa546958e2658cbe40d9c4906adb4a0c681aa30a8c2679e8dfe8588fc6074c8be1fa41ab570876e59441a30f68c9e0f39c1a6829b4a6f5831a15495c104ace3e040812a32d8c9e0f388d63f28886050dc2e6d28812717412b04088d22239131040ce3e0f5820211f40ff1a9a14a04340c337ea1a102cc6aa42b810d011c0c22748d020e2846603f807a409803625e804604a814202c89d20e281a102ccd02409897a00d807a03f80c2011812a05089a600989d20e2846602c8ffa8ff888606a891a4fb88b60f495c61e28102072ddca007902640782ee6dd9a42739855a04d832a74d41ab772801e34089a600980c2274838a119822602c8ffa8ff80fe409897a4078ce211b81aa2388ca633a8d468ca9e6a2f58da27bd872a073833a905a47e6ac810d06ac0c22748ffa221902634089a6009838a119822602ca3fe22e810206a8da28ca41ab772801e409901e25e87567bd81ca06a810d072c4d21a986aa3b581cd06ac60a072a14a37e878224541432748d020e284664079022409a486591965611b847250893b60c2814277282ee00b801e924a3d26dd9b3e1eb99ee16d80ee7599649050cffa33c8d362298202160814223d89fa741414327e9d2104ac04603089d2340838a1198ffa03f807a409803625e901e4088cf234d86be264a4865be846e11c94324f2830a1dc812a22982021609b76741834e1bca2e274f412b0bb9b721b888866db404703089d2340838a1198ffa8ff80fe01e902600d897a407902233881aa05081d204a9dca0bb80466e3830a0c6944a51184723249e0a30a8c269248a76866412b409897a00d807a03f80c206a814207490222748d020e284669218ffa33c8d3622981fe11c812a080ce3e32988e107fc97a744944a5be848a0c285c60a1829e6e3810e1a9857a0a541d3274838a3fe8cf234d846e11a93ee1dc81d222983d622d8e3d074d0265be90121ed893646891c277b41ab03089d2340838a1198ffa03f807a409803625e901202c81aa11b88b65be93ee571878a2809d2a46f871a467960a22941ab34080c227480b20e2846601e902600d897a40781a20bb9b8e0c2936a1e4810274a41a33fe88a61d2a329050c0c2274838a3fe80fe01e902600d897a4078cf234d965611b8472508830a6e382ee0d388a63248e3e04ac5828f49d29030c0fe01e902600d897a40790121fa80c22629036275814204a96465959f4e11b91a650890de46581878498c3e57e412b04a96fa11b847250c93ca0d9830a1dc8a0247091c643c90de1049a0e06496e277496e504ac7ba04a9d5d050d632050942e11b96d1050d0265ae83ea0c296d211c93c21dc8a0247091c643c90de4009fca0e696ce5b1a3062f59e61030d02640787ea03f807a00d897a40880c267d931a4c7814250b88da234a07a5b48fe64c7931a0fa901e11c8b364f086623e5922e5b38fb2619818682f963278296ca26481ee1119b2d050c46e409901e1fa99f65b440c340980fe030846e5be40c3409807a00d94320c2814240993264ca901e1fa902234088da2348fe681e80c20bd834e3268cea41281873268fe63408ce234d8e3268f40c32368fe623490265ae93264ca897a4088ce20309646)) (q (ReplayFast.packedGroup 6 0x42f827d12ad32625592d9124c7ee2064487023a47510fd4ce2559675108cce6250440f04390ae10384221848646729442372c862e727440f42ba1521949d590f6c3da04343ef3438c190f6c9160f683ee18589250fbc3da74586426b343db191864a1869ac50f5e0862b7434718383450f3c16e11543470d183ce19592790f3daae1899ac10f2c3ee7fba06d0efce0283742eb1d9826e0959a85050c1420baa1650ecc9765b143a73f98046410435792483550decd167ac435340989450d1c60e72c9d0a1889ad90c8c19243f920e2c69fc90c4c19234598710c1cdce3b382910bfc2fe258894e53642ff532895659c42ef4f6954e263955d0b8e34e8e1416b31a81690b1da4a48d8a710afc9620c6900277c92f50a5c9c65934293373806a28a428b37e86866868b2a1a190d278e85a22b6423b4038233231a3e908ac4a66728f91089cc9a31f40c731f80c620f42130098f1a8678f11080cfbe30941ff2f48b8d078da4a2908a3a2f941d340790227bd8211072c01681141ab0c295d5066d67a06641a36f581ca7144143006a02d04acc9a04a8fb2403412b37a8de67c640d322f9319030ca1272683b28b4405b07b877a6c8404701196a2011805a4ef8ce2030847278196a5030c04601693be4099676533901233895462658d2a0fa89564c4930a7d59ff2509968625ca2825a791064439e6243c91a2481921a2e58bde2f4890e5a496963458ae22e68a623bd9f0e107923e2d68a263a482fe0c181462ff81f6802405b01194ce4099676255805a03089d655189ce5999da609091be262879228040c30168046533902659d83ea25580c255189965a987921988f0e26a9695030c046533805a5a989a6091902659d930e4c5901e33886627bd96a27d88ca65098d4603096862f980ee4aa9fd25a740c340996760fa930e4c58ce275b9dd28158b365a4969e3e58c21016c0465a9805a01194ce4099676255962626496a21dc82460fa8ce278180c248a8479030c9d211b9666509836628091c247190f24379fca68396927749685016c046533902659d895658989925a88772091930e4c593124c2897a40790227129d2a1ea87ae18285425a9985681e88ce22e859a16c9d5275a847a5999cbe69487c2030805a3719d9202a81e280a40c33388ca63519e063f9902233c8d361989b2e1118b762df8c7d029ce3a034409738c8a7d024c37211b845901edff211e40474098142011898a04d81a1011c09605088d2409901e1fa804604a847a11f80c23298ce23518bd200982a22f782ce7fc809201e803625e902240481aa40d91b281e8b363e580a68639d5e3cd9d55029c30a02995625549f4e461882506ad02640781421fa8046025812a11f847a0308ca63388d462f79ff201e803625e81a2754a18e029c1fe0299f8d050c046025812a11f847a0308ca63388d462f782ce2f48b967fc809201e902600d897a27388ba068814226581fe8f39d29050d43256a96e25bb830a0d880f639283a504ac0c2024902600d897a3389e0604a89ce0689c4a26596f904ac09601e80460308fe6409803625e901e34d87ea2349c2e863830a6d280420d38c9a0e4812a0689c4a04dc99626796b904ad022407a07a71490363cd9c59025c0c2409812a025898a068899626788be5ae412b40790260744097030807a0119026404809622f88ce569951a04a95a9025c5420308cb63f98092409803625e901e4088cf23388d3622f80960f183ba0f48f7a89b905a050813673e9a32159900e0669c9104dc54201e80c2409803625e8ce206a855a155854e69099ee68881360c69e7a0f98ac28b496cd06ac5423f9901e3389a5e152900e731819b79e8e029154143401a12e206849e06640971508fe633c9c4a40d9c5a06a9c1a1c59bd60729c52401814219e809691d41cb391855a153900e68296166ea41ab1508d3606a9bd64778e2a3cf9c5106ac55215585466829c526c09ba9068c046409956200d897a40781a21fa99f655441a3030804606888ba54641a301181a250380c2409803625e8ce21e3957a7818ca611e8d467fc82ce0b1820255a41a322f80c301180c255f899640996fd030c092011807a409901255f96fe03089ce5b5812b7ba9da5030d0265bf807a25e8036011957e4078ce271280c208a901e33883c604a9b8e0c69751030d44e11f847a0c281ca59f40a734596e5024c046409809206889da22e957e024902601181a227688ba22d888e40d898a01e803625e90120f980c27169bd602994221b586fa3e240a70f9a16a441965a5bf91a202940c3024902601181a227688ba22d8882223903601e803625e901e408847e06a8c5a3249e12350834e3f28026206849e16685a616a851e36c80c243241ab11f8ce211e9ff240980363518bde51381fe5bf41a3024804601e902600d897a4078ce2068810208988ba61588ce06a9d520f9a18e712830a84c9f8e11f847a3208c8e3458d467fc8bde5c4422740996fe409901e25e8036089822b) (ReplayFast.packedGroup 6 0x1680f22d784aa255896206044ab23283a626288be12a83e615a8316598456b0f983a62628ac112ac40623283a62628b5e556953e113c3ea0c54183232966d03cc05a22f80f21e388ca23395a28ac9599040c8ce57140f31e384062339515016c10206084aa016847a58a9e062628d1e03c940e508936a25d943d03cc47a7818ce2820962a1c9874e3c380f26c1940e4da81ea51040f31e49369016c4aa15a93621379896508857e50b9432160805a0c69425016c4aa137856a4d8942250b899a15e989650c83ea4b5936a4b3857e3298fe634480f23ed8fae163903e3389f36781844e1128cea29d88c621394421eb8059163c99a4b592ce3bba0be51081ee2e8943e774943a3f79b1103cc99a2cd88c63918a0261c94164718192140914650f857277480f250e4583266858d15ed42e3f983a641288c61eba24a73a941515ac4de62584aa3298fe634489d628583a641290420098f0a3c08ce233e8d4615f856a4b3942e50c81d27bc898e0fa833a2cd98723978dea160456b231935d12ac4aa11e9e06347962a262857a577956d12ac4de12a98960c38c8a8f4856a16e898a1648956258843e59196ba7f0a13e3e590e22cd914a2318e4656a85028394593164a2ae5ae45bb12aa3d213798963f983a641285ba25589f659196ba23187ae8929cea56a45bb3f99042408904a16496ba4c785ba0fa8e1e48b8f962cd45930c38c8a0d9a13e2d890de59191c67e244ab6258fe627584da285904a3c28f023298fe64108ce23518b9600983a60c38c8a16e836684f85927f18b6243884aa3e596ee47e8b362319d6e56a84ba5b845bb3f990420e996ba4c69ef22cd9fd275ba305164cca63f990423388d4633e8026412830e322836684f9fc62d890da3e5932643c8b36084841237a9d6e378858305e8b4a2f9456b4f296824f0418306094490c5d1d24004183040856a0c581827a885826c695de268963d160d532556899216041830608316691898a577957915acb5e0c5830e3f98d1216e8866273904a15a8f0e1649b1a55e45bb2d7818115ac95615a459355693c65ba83e60d89eae83243171228fe68129b46060410334481020c5989632984720dda4a61578d5258a9e062e589d62748ce28208eee164944250e943e2e68a623218a22485920247d8f4e2a545b38208b362318ff6165e1b239d45937818ce28208eee58a898a322830e1649f4625590f643c90de470a13e8f28a01164d6ee5b89a725b943170408316512458f34491fd162cd9e3c643171378fe681281835be96825b441030608316329855e040956e329855e50f9b1a6ce95de69396ad040cca615784da7a8858a501810254a458b329855e50f9b1a57789a258d43170c59579160d55a54c9f46255877647443170c5944915fc95650c455f2f79e1914cc96255143170c588b26ce96d10c5c31610bc9625a843170d883e60c38d1261184190c0d1d28b141f725391d27de418315e940e15e944a10b81f606041ff22c89d907dc9a21dd943225581f622ca3de4449ed107dd43225583e6304834e25e94260c690020af9b766d290ee50e829e0909de24c1418315e944a3298fe634d942213683925129422136842e0f98d2a2be8fe63448bfa50c92ce4b492ca8f7942e07f89567b4a2b22b88b9e7ac910644391165098cd20c0831643c921a404901640685321579042820a03e0608eee3c28f021ce81f62e69e327bc907250e8a662cd915e2f88d7668d85d23b19d1d10bd44a2d79422691898a34d8ca63f99b3690e9ea20f992ce8f7942e10b843a8ac910a510942647d91963c18efe7bc8b368b988c6391a0be5058e5e140815e50e9f923119fb115ec57a15f85821369536040c77604095627d189564744583558968255444db27384d915fc57a2d7953634d8fe655e8ca66cd9a46262a43a7a890260c38c8a34487764b995520d9a13e7b2908643590de3e5956a46391c62cd807a2808ff639a8e5e339894a54688d21f885023ac88721ed902d15ec3e60d8857a691898a8479fbd07fd44a50894423c381fe33ea08115ec3e63448c8a0c39b3a6c69b4e15ac96210f88b25ae45672589425024c9d67d88ce6024427303b8271158c0ee2ea8279157c3ea255841d156c966043407b01ea059155e36680e8a05153db46274838a3fe8bd63509d9a5298d024a58ce9151e1be1aa454300599e914ec9ae25d45373f9833a8aa45330fa895d14bc1ea2988baa82b452b1049fa209f42e30b885f6852452711a9b45147c01a181451b2328045144c046820450f07e8fd5142c9625a745071f690261bb44ff7a8975d06fc362268842d06cc1b206f44f3769957513bc18e10444eb3659db1139d02605a44df27484db22c83a505ac3fa34e89c6812816a77544d70f9830a69d44d313484d6731865a6ae44d719486566b944d36bd9cda1939d81132c6ba1a9887e3b644c305c858512fde4621744bb32380f636a44b75d28efa59744b3247817234143df32a846e0dc83dd12bc0ee))) (q (q (ReplayFast.packedGroup 6 0xbfc8ca0dc88ce0dd842611d88a25ce974a57383ce5aa8b9e08684563398e825c88e4a584420f06f8ca60bf805a34497065149b1a7d18c8a56090f6307837611c90de5d29f3e76e973a5b68a222e79b425c88f1e12d820d101c78e57143cf5b695825ce965e0dd89de2338776266974a12d81de5739566140922245987010bfc2fe22f805a06f82fe6d4833751495820cd88b25aa43370f98c8a25885050bfc1be329805a15796da0bf8476526a16e5ce974a5c892320c6832f23296a90bfc2e292982bf5ce94520af97210b8d4526ce95810afc366421420f2f89c7d06fd762016c05a08383360bf832e06f83e640090ee09082be01182e28ee83ce61793f10f3c05a59642e38ac805a5b541bf0af805a08383360bf83ce01181be25e957e11b82e24fc8792274a0523359c1a1caa43d0b8c336016832e08382fe25e83ce06f96fe101841a5b582e2596440711b89d671296fe26396d50afc32e01683360f381be22884765bf97320fa82be85b971d0cdc32e06f83ce116805a0cda2b27a896d50cdc05a55f432f083805a5a942e31ee83ea25892590a3c1926799db5083c1be22b81be0f38caa016820e16496d6409845a10e957e4fc83e6769836a442828e5cc9da644390c20da9db614e842a077965a5d189c2684428f34a8bfa774a1da5c797463218a6241e852d083c05a5b585d20f3805a083828e0bb82a74fc957e1e495e10a3c1be016837211b9f623398d1e11581de5bf93f25cc83ea7f29fa276d420f0f381be01688a211d949a7d587f685b80263368ce62e5820e344957e5cc97465c79da62b88c862888a624418432442420f11d8caa34d8372101820e11583f60a382a60a683de0cb83362128852230804a39fa3420b845d30f3805a5b581be116805a10e93f255f8792769899e444443b06f845a2288476526a16e0168bfa55f97325d1971e34a83e6769836a2678a62321911610e8c525968fda24145cb2f08bd65d183c65c7459325596fd143ced6882445b11b9fdd113c6ae21186b1106c44e5ad899a59042971dd87924ec427307e8a622e9a0ad06fc05a5138296016827211682fe164841a43b824214381be55f450f09c8296011a3b9141d51e7c1900109cc05a09c85d6116dea20a541bf6c681be590441b0c38d127d1841a0f9955d09ccc8a0a583ce0168d12274838a11696fe7d18c1e43e8a1e43085064fc87927668ce233e8d0211981de76d97321539dd22cf971e05e8271141c4726d1445b2748ffa0e2a3fe1f6850685f8aad0a5c05a0a588d910cd20647d8a963d38b150a5c05a0a5944d0f1cba614342970a5805a174429701685ca0c38c8a0f3805a11685da13aa04a10c83c611c8fda579896e5b5965a0a5836684f899a1ed8879176c4321ca83c5116c9c60c383ce01684ea11c845a5b5965a8f4899a6de884a20c8295116c3c610c90261cf845a55545d755f9b1a5bf45d355f9b3a5b545cb5b596825bf45070e2850626d45c71229b45118cd127d49ec66a3445b20a8205113c992263962d0f5c9d6113a19600983d5113c9d6285822e31e846103ccc5e31880f110cc9c6775440f412904631ea4a90f3c05a5d643c781289c631ea031081c9c60fe8945036c20677d80d90eccf2236883cd08fc6aa8d886b1062c6aa10340f34108d02116405b01680f208f818a23283a6304809248a897a15e87920e9898a3f9804640f84da1d387263c39b220ec81ea5a5a2b25b243b315e9562113954508fc05a03c818a23283a6304809248a805a03c818a232897a15e823e3f9804640f83a613687263c085ca22884767068f6a3d79c5268d9c5508fc18a3f988ca011903e0e98c12024922a3c39396551957222884760c6956e85b923255a418b06283e617187920919ea22d788ca0e9898a304809232d83b22bea1da347823e4f985ba78184328de824246f88ce0f18a021eb840a6bf43b3173a2b20ec45cf58989765a443b30ec9631062c5c62d78fe6232804640f8eee0e9898a304809232d879214c9536551831a0c58a0233291be470921243c8412064956e876957216e8189171dea22d788ca0e9898a17185ca2288476526a16e17396665b196ca5b0831a48c45cf0f9836a8ac96265a4843a5a545cb4efa2b24f045c72d78fe6232804640f8c1202485ca23385c5172cfe6011903e35e8d7e3c6949a4e545c74e585c6526858b3648589171ccb63f993963f4984e11d8b3685b8e7516ecb962eb9e1a5c9458f3c380267bd458325d96ca5b1852e77496c1024ccb63f98d360dc8fce11b809239c9f629298bca3368ce631f84562aa88ca0d583dd15adf3682044ab232858103cc0f201684aa22f856a16385930119d99163d89610b93ee5be96a25b487920fa898e0c5458327583a515fc9565be457b258843d149cce611540f301680f212a857a0e9842e25e96a20c6922a5a896fa5958cb6233852668095c65b487ba1409cf27c49b6d15ecfe27a8856b55e96d28ac96a112ac8ca01641833fd8cf284b40f3) (ReplayFast.packedGroup 6 0x3df85b1040deb24a79429038c98a265899e69196b1029c0420169575024c9320ff893d004c092004804210b976255e83a60f9898a0298ac222f96d1029c78e04040935d88042004847e10b957a024897a51296fa5a8813e265830a256824271296d246f88ba273958a280409355e83e610b8fe60e99ea2241898a5b49656014c7762b040130468fba32680425d8957a22c8fe65b4900e23188ca2679da611f944a09091be0048b5e15f84062804013769910a465899e56296565719e261408c3e21c80120be967d010c052016804211b92b20249755010c05a0108052029811e0638ca607d80e222e88b215e970651495ce5aa83ea03a81aa0c2839a34590e25ce9e6247ea1da7748b9610c40e306381f60b8970651496da0fa87920d9898e28091be47091c646390f243781867f29a0e5aa973a038972107dd3f6063c6660638d1a3008d3a3f99e0607d80460e9903e110844a3aa8b7a34141f73468fe604a9e063008ca634e8fba2318b365068d9a84b844a0b4418f27583a61988fba2318f0a5068b35047c05a010805202993ea511811e59496f6264877206396f60fa806e0d98a0247091c643c90de7f29a0e06cd72a7749715047d446047818f5b384de5d5411f1e496f60fa806e329836626397562808fe627591c2471904243c90de3389fca6838d465ca8bd65c540bb9249dbd029d896029846e4ac9755029d89651480a604786667988b96625879202e973a345819206396aa258830a0a3841212b81de43b90f643e972226d9de248490de48296da5d2a13e2b88b1d063d8965ce81927988b963ee8a7269282fa287841643688c60e680ea57340bb1e498964d59e622e58d1a30083fa3298d3a4aa9dd202ea1da5c8974a03b8c8e2988a9a5aa89620c2852a0e6818e43590e2043921247e90c210e84ba2a7827a26f85de5738e460779dde1e5900e1d48e364a9411f62593f5029d8965d54053014811a5d88042029811e232804676696d1068df32163411f17196d1029c57e02988ca12a820e5be96565a8898e1ee8a0246f918e21c850204040a7047857e01081a24eb96fa51283ea263836628091be47091c646390f24379fca0299a0e5cb96a20389719068c042122811e15f8fe62758a1600996fa4d0974226383d62eb9c4a005801a718960225e411f01093ed046c05a5d340bb3fa9f3a40a838d014d8965d8404301484724ac805a01080525d584720dd989658aa4a64ac89d602e9729036c30a5a740bb3f99e06338903e3bb962a26292b201b97165cf96522e687763f740530149761029c98e0614053010805a3f9a04a922974e3008c9a01480460e99d9a27596d2262897a15f8d3a5be80ba5128372233846a02982be6f540bb59596a21dd81f5014cc9a3f98fba23188b240396d20149a02300a04a15fa48a34e96fa56283ea2639872280817a47090f27c382fa3098c323378ce22848a5237a903e3fd8e767ca8aa228f8f1a780837e36980d9014cc9a3f98fba403821a27590421038ce23409022407812a309845e68d858e2128852129830e1e682b600f404301692b65d892b634e8fe681283163008c9a4aa8d2215f805201183a625e9d9a40f89d60108372233846a029811a0ec84f634e837231f8e3211a83f623392b60839c1a1e981c21ad8dd20878bc62ef9cd20b58e760fc81a204740431e88fe6812804676696d225e857e348944a5be80427c9a46a02e830a5a840bb4cf96a1010c3a626282fa0108f965a88826460918a46390e6061404301080467668fe68129f1240f8c9a3008d3a4038f8e7cc88d20fc8ead014d2aa3268c023f98d3a1fe99fa3ee95ea231833228d900e1e888522128e76366a12e3878e2a0b4838602e844a11481b27169a0a7179bd66ea9b0e6a6805237689110c5d2b65d3430f12884a61d4430325896a906fcea23b7405b06f805a5d9420b00982090b8c9565c142bf8e395c509fc9560c0420f233958906fc27e06f820e01682be4fd830e0b889560fa879226383160cb430f016827e5c142bf01693f60af8956514839e5b688ba58395cd0afc05a5c1427f09f81be083805a4fd8ca630488ca5aa831a0af95828ac82e322f96d90afd6aa2589aee388846e077828e5ce8d5a3c784b60d59b5909fc05a514805a08381be09f830e32993f60cd879226d88b207796aa258828e5ce9dd287697225d280ee42f856109fc1be083805a32994525b693f60c39dba0d982e21e490d643690e2118921243c91fa4308a1e0f3839e25289625aa842a597843a5ce82be0648bb676d827e07b80de29a974910ed65e2bea1da774974a12d85ba83e972110ac3fa4d6935651489be177a1ae0bf893233e87de10a88c606d95ce2cf8b962f08bd610cd74a12e972110ad4525ce88c60648bb68bf95cd0e7ddba43690f20d9830e3298412064973a8769dd25d285ba0e797210f3c55a13b810d06dc1b6071a01e82242ff0fe89be84a420f016820e06f88be0bf83cd106c8ca25e43cf56096da8ac832d)) (q (ReplayFast.packedGroup 6 0x3c3802640992b27988d1a3248c0234b806e139847a01e82ce0a882ba0c39a6a21f88da12f8cce043834612c9ab101bd2b27988bde01b8479029c3fa3468c0240989c673480ba2368d2e3468c020fe90263418aea2bb89c64d98a1a32480a6807804a80c80ce782a1ee038cfbe290406f26f83fa3469026286936626f9aee0fe8d1a3248c0234b902601b8d060298aee807a08a0cc80e1039c06200496d5038c7de803406f765806d030c84a034406f40989c20d49e9e24e406301680125d48042030801201b8061029c3422914063018804232480c200492b2157847a0299765034c84e29c406301080c2018801201bd7663248d1a3519b42272838a3fe806e7669aa68ff80460138fbe078406f3fe8a15018c012034806201080c201b92b211e80e2029cffa27380a641040e3004806e4fc957e0f997025cd87922658311036d1c247390f20c88ffe104406f0108d1a3248d467fc9f562f4801201b80d37a8976501bc0120309732513806e5d1971e5d9910e2738dae8ca40c3004805a5d480125968042030801203440c303080423468c92004957e0f98d4615785ca4fc9222445985d030c012596804200480c2034c38a5d98ffa2749d9a5298d02408a2e211940c30108d1a324801255f973226889764fc8d467d58bd251385565d140b380e83c5029c8ae011406f5bf813e55f40630048591014c79e043404f0749f5d010d75a004c05222f8042004804e01480620298fb23ea8fba01b8fee34692b2798847a0ae8bde0b38bd203088ba7a8a2aa066897a15e80b21ae85f9030d65e514973a1559749029c4da3ee806e0f98d1a5aa8302514830a4ac9e6201e847a2f797225ce8c8e3459b4d018c04e00480420188051026c892622406f22f8d1a22c806e503954654d830a1dd95820e99ea27819e62262956211e8bde09f8d1655b406f1369581018cfee3298a72692809a4ac9e62403847a2f79f01014c0120138042014806201b96da0f98d1a30b8fe60e9804678180c250d903e04a9f56034898a3ea986682f93c2160963101bc06e26783e63468c2e02996aa2588ac21e493f5029cd1a7d5406f769910e486899e0f98d1a30b8fe60119e06030943640f812a7d58faa01b80a6258857a4c393be2d7a0be17396265a59dd20f19685029c99e2b0406f1e4a3d24b09865018d58250d8faa3f98d1a30b804640f8eee0e9898a14c9f5604a9e0603092e64e5986682f879254d95722808ba207b91be55b92127749b1255a4053004804e010806e0188d1a01496da769910a437807a5aa94520c280a5014c6663468c023298d2e3f983a60119e0604a9e6201e898a40f847a2f482ba15782ce507a2aa0b1986627684c2014966650b84d65b0405301480da0bea2a679186ae26180fd036dda644290de34985660de943d014c3e65a1964a2588051029d452349972101bc06201380121998d1a32980424ac807a11e855e50795823f983a6011806e04a89da40f98660b1406f79892b211e8bd2329855e346807a3f983a690e898a3bb8b5e14c95361dd956e55a908255c406301380120108fba29c83426928d1a32992b2798807a11e855e0ae82ce12fa0ba2129349013c012010805a01388be01888b2142406355d8ca65119756136818e7a8806e4a788b2018406f26589a258e404f010805a013975601b88ca142406f55d88ca5b38fe6011903e3bb80e20f9836a7699106442910e4689196486806e2d78f0e5bd969e5cf8ac27d39dae3dc8cc68db406f0f98052594404f0048ca6010805a0299756038804e063850a04080630369445013c3e63298d2e3f98392038804e255896601b96ce13c933a51190262d7a43a442910e5948eee45190de46591621dd80623eb8fb682f973e09c855606c40631fe8b3639188c6570815e1408c3e1bf870221c857215ba13e07c82e6039817d013d6ce0478fb63eb811a0388ca6063810234b8fe60e487fa0f99da6441824243c91be107817a0188a025bd87664ce884e215883640181aa276858e82090120f285c201341ab34a90426569d5272f9d6a4049f361e1923e12687c637184c60f28e0a2838e96499411f5b388c62cd811a0388ca606381020be8fe60f99da6441824243c91be1078a0205e876600196f604789da06a8ce2347903e5ca873a0619f9e113810d06adda609091be280876606383e644190f2107817a01e8d4e11e855e5ca9f9e04381aa40490220f29a36170844d06ad03e3fd873a7bf8e7637b86ad047cfe63298d2e58a8662410847a3878ce240490224778d460f28bd20a885c28c8411b329818e0388fe604696ce3ed811d063cd0a3458d4e3519fd65ca411f0f99da6441824243c91be107817a28087661e493ea157972a8aa9f9e043896e21586b9046cfe690e9a4640980e23298d2e0e48b363fd811a3428d1e5ca81865b383e6769910609090f246f9f9e1078a02043817a1d9811d061cfe6329833a24a411f25b86ba1ac84e217a85ee08a411b2d79026329807a3538d46) (ReplayFast.packedGroup 6 0x25e80e654383a68208b5e2628eee03694f653394be1dd80f25009f56526827234680ba53b8e4a233948903cca0232c91c60dc90de2f49e6205a9505036c06e25e832e03080da51b40c34e4832e01b897a030894a039946e54383a62d7898a0558a0246f824283a94bd039c32e01b897a7a894d5030d896543406f0da80c24ac806e85b832e5438352391a0122f49e06338a0823bb80bb54194ee5408c862988b9a47b9fb101bc0e603080ba0cb950e0d488ca7818ce2820962a8048ca64ac842601b8f0e07f406f4b18e6a53795064e4940201b9489039c10225b80e63b9832e030950e2d781560c240c302e894a030847654380f222c9402537813604f824246f8a021e3818d03cc32e543835239181023f980c211d80ba0da894a7a8896e2d79a4690e80e62628eee50094d652f830e2808cb246f91ca0dc82424a0a4123dd81de2ec9de253b40c302e842611e88ca54340bb02e950e030946e8048bd285b832e0d48fe67818ce240f8ff603c8f1a35f88c639d40c354380ba51b832e13a88ca03040f3275811e03c8d4d02ec0ba11c946d02ed50e02e946e11b80c30cb80c20d4894a4e494de5419402322879222c94d6263832228094ee4718e6a43783aa52240bb25b832e02e83550dac10253d433f232847909ccbe21fd41eb5db80065e2418f2319489040c0120cf81021068319040d5120de8d1e0cf8caa3518b968769f567749ea240981024e0938a4e3937a3f98b5e0da818e09c81fa0df41035449ea20de833e32aa1da25281ea53f94d22d787920da899e040911210d41eb544837a347833e32a8d462e59dd207a90267a8831a3f994ee535836a14b837f332a03d0decd1e0cf9f6251b433f0cf855e32983190dcc0125404357004946d0d4c84e2cd43471de8efa148433f00494020cf834300493910cfc31a0cb8d1e3298d46353847a1539dd2625894a1e483360cf832200494d50cfc012537433700494ed0ccc012500432f00495110c8c366263848d0c6c01254341e70799b050c5c01251843130049381099d9225e282665f0430f00487861dd948d0c2c7aa709426b097826a67143030999a7d022c01e02284910bccc0a40782ee410405f1b9805d09ecf0e00984a609e42ef34d903605b412f0bc87e500ac02a04b42e3169a33d07dc1f664642d723180450b1c8ba27641ef19ba295038c1ee03842bf05682aa8614263056866e846416f341858605b8f21064c192706418f004937504cc26274e40b7020818e2b18bee04c80b629e42a73f9a0821c990410a8c012542429b37b9d9d0a5c29675c8a92695419f052819d0a5ca862a29a5d0a4c8ca3f44227300822500fc6b600f428f75e9cc21959ae109fc2ba3388d4509ec73a013417f52294be14094d5051c146092817d09dcb1206742633d39d35038c0e26b442578c4851e08f424f2f48595091c78e522411b0469455087e39a1dc876e4db421b3648e2e231984d083cd92613420734e9b15080e01e11941930649b0d034c46e03441f700197c507bc1ee674824e67841f31ac83d907bc2560989a81078c85601141d365d99623059825064c25668240af0b2872a1eb4077377807615280ae2a291da88340b702d8191063cac606341b30f4848906acdfa1a19a19067c06a4a38a29064c29a04c418f38785ae7f8417f36e8b12067417b52c94f207e946503bd36e4fe80ee51e416b322951d057c60a1ec411f3398ce2275811d055c7761e49375047e05e41040d30dc80d1046d36e4fe94824a89479040c1e607a94b503fd4665188a2251a40e70438eca53d404318280423248d1a79892b215782ba0b3860a6aca14a21f9e3d016cc0201640e3690824a6c840bb20aa48202e40df11c89d6086a025036c47213a40d31499f61033c03610f40bb4098205029cb120a4407b037953901bc996419406367692920959619016c15682340437948275004c04201680125d4404301b801201880424ac807a11b82ee11d85920a996d501ec0424ac807a091847a004806e1649e622e58d1a32480625bf96d626388da02997321e480cd029d34e5d98c92774a1da038802602482460a58a0247290c2596944e5d18ef25c74093275804d01ec01201b80424ac9e623468c9201896fe5b583ea4fc84722f78be20b382ba502957e7b4910643c88da12f97323459f9e7c3810e0be80d2132406f01b80125d9406f02e82460048042018806e252855a01e9e622e580a65b5965a116957e0f99da64f5910e064921a172973101ed0264ac8d1a32489c2241807a0bf85de775a3f23fc824611e8092163833e08040cf34581920368a0101bc06e02e8246010806200480a6116801209180620a596d655fa41e57840a740992b2346847a029816901bc0ba0188042004806e6bb957e0f996d6267895102ec0ba01092b211d80124fc40bb0048042018807a79892b234680ba139847a55f8bd20399da6443921a59697468d9973102ed2b27988bde029847901ed2b201b84764fc406f2709dd6)))) (q (q (q (ReplayFast.packedGroup 6 0x2f2823608e893e01387f2097871e229810a657982a0e39989097c31e38a876108ec63e1c9831e39488d622089b208bc3c20338311077ccf633b8c6e0f78bea08ba2f61c9846505dc2ce1eb8cf633c847a0bf81767fe88d105dcc0a30387f231a8c6e355803222988d102bca825ee988661d986a602814a1028239009c0826c0859e0098c6a31594ba2384027020859e13d8d7a33d83fa0ec8cee01d849e303811601281766a58c663159b022b280ae0308cf20b28c0a31a8c6e1eb979e00981de41387f2229810a657982a64f880210f40773198c5640c807654983c60fe8ad501dc08e3198c5601d832a2b540771698075067c48a621985a3d5988101dcc663159b022b282b200390ba0f3a3627b58057300981e6468322015406b300996a60c99b6664881e22640673d599bd015d936207969d003c00e0c38bda33b8c663368c5601a8b4a37e80562b585a610b40570308076015806501ac0c2003830e2f68b3201a840e168819d01ac30e2cc80c20038bda3198c562b5806a067c262094406b167815d015c0565f186125f0405718a8616646400f003819633b8cda0158b4a3008c0a0039b2606780860008afa5ee9876624980a0528069003ccee33680562d2849e30283920c38bd62f68a823198c565d688ca394800e2b5419f33b8cda0158b4a1278c0a0e4830e2f58bda3198c56067825e2b58e525d6419f0c38bda2f5848a0e5848233b8cda0158b4a0f98c0a0308afa33c8c02303819e6c9830a00481560f082fe1fc80360c4d82665d881264e430b607991e64d991a5f0881e10290b5067c0b612240570c38bd61278c0e3198c56023839e01581162b5832a02dc8ca5d640570f280020fa830e2f58bda2be8a823008c0e122a3ee003988661d980a5de8dce0158a2a47992760c2400f12298762be849e3008c0e02080b60d298826028dc201c8a2a4759e42003819e0fa82620f18b72621800261693325f6419f61d8afa33b8cda2d297ba030808661a8002102819d003c00e030805d0c3ccee3198cda3158b3a2cf8ace2b284120fa405f3008c6631597ba61a865a18a864262180026168dfa0399a5a1c3977a5f6824a0178077168815d017d77a61d8c6631598822b58a8e0c4400f30090ba2be8076023826200383fe00087be37e97da61d80c261a8612616952606a830e620977a017984901dc0c261083ae10c986a000863601d985910cc43661a43af114800f098800e621407742e8b3230087be2be8cf633c8cee33683ae05687121af870610c977a61f9876610988e01d984904bd00a31f888a04b445362198421949869113d8766028c16624443718798410f0c012533425b00483c2096408b0238089108e1d206242870a18c39032c4a203242731298271022c7fa022416f1ce816d0bccff20bc40b716b80b5083ce2e08343c328894f90bacce2108426b346806e8a993528d29e466ac810d096c01253942530008252184862e64b4253646861a65b41a706982de09a825267741e71dc81e5069c25a06940cb05480ca012426b09a82ea0b74303649992a341426b0ba826909cce1e09c426f2d98af5097c3c212242530978252673425b0968435069da8609b8301060cd3622088927cc81820e4406b01a851647a90a600481a5111cd322db443b004896910dc2ea6a1824a6b5438f207843d0c2cdce5e842270e3822508ac60a0c2410f08a810d07fc1fe0434243090810d0e7c39e043418f063810d077c1de04344331828c4110bc60a89543930e4810d06dc1b604341bf18281bd0bfc2fe043423f08f810d0efc60a0ef442b1829f21109c60a794441f1829051106c60a87544171829e2d06ec1ba0434413182a27d103c60a8a44407182a105100c60a87243ff182a0990fec60a49043f71829e390fcced204343eb1a7810d0f9c68604343db18284f90f5c67e04343cf1a5810d0f2c66e04343c71a0810d071c1c604343b3197810d0eac60a1ea41af06b810d070c1c204343534de87ba4df42733ac8351090c272090439f09c8aa5077c272077420309c82010e6c27215a409309c80910e4c27214341b709c81b50e3c2727ce411f09c811d013c27201342d309c82d10e2c27275b41bb09c81b90e0c2720e0438709ca0790dfc27282f437b09c9ef10dbc2724a9436b09c9f350d4c27236c404b09c80490c1e39653d428f0a38306194865a6ad420709c8c7e081844677d43236479fea607430f1a085768a3430b09c92623b78da63a685690c1dcd61939af10bbc272685828b00492d909dcd7a86c427300492e1095cb3278642431299a79088c01251c407b01e836e6759a25082c222082423b373827508ae1ba86986b907fc25673b416b32b8169077e3f2100418f15186b905acfea7fd41431ce82ed040cc6a040404301b804104fc0c2218413791c8141047ceb208a4103315823903cc6324cd40e70a2a075036cb120c1402708b802682140c3004806e54240bb6e09d463059d4d01bc012030806e0cb8046040894a) (ReplayFast.packedGroup 6 0x1b8d3601a805e01c88c616a8e5639888ba0b4836a0e6809a0e1808a3029f321f9812e00b803a29f811e8768081026ceb23a68189022cb5e0a28b3601c8e56398839a0b485aa0178ca601b83863c69f328768922020c5360624073017806a2cd8ca601b807223288be146a0823fd80a27679efe0a68b5e35f8d824d2818a3c68406876818e02283c101cc05e01a8b363f98ca601b80727cba0823fd80a27679efe0a68b5e7a88d7e360934a0628f1a0bb815a248a1da763813d01cc05e01a8b360a28ca601b8ce233c8d0240990227818d4601c8ca63389e0640890263408cf2017806a2cd828a01b8d3640d80a602a808202640ab34d853637881be7be818284b844a27640a73389e062758479028c06e7cba0827679efe0a68d7e062873a108409f1128479026c4222768dee026408334d89d6112842284b8dee0e640731989efe0a6934a06284221cf84160568f0e2f981c60808479017c06a2cd8fe632985b601c833a37a805e3388cfa340851a78187ae057847a3298d460a289d626986622f9872a2d29dbe06d40732cd85b601a828a3f98ca60b4954a1eb8ff638989d63388cea78183ba11e406b2cd828a0e28e6a0178fe62cd8e5e394828a0e282d20e6807639a8c363299dd214d806e06281f2003807222c882e78181a20ba806901dc73a780811e0598af101ccb360a2838a39a8e5e0b4805e394839a30d8ca677485363f9806e019818a00388b2232882e068847a625806b004821e537801205f99fd019c15a047405f0a987ad015c25614d402764e98a62029825008e0360d88355006c01205e80fe52b81fa096400f8d884862cd400b0048f964b6940253595060de836680d83c1001ce028fa4003030800e02780062ac832a16a885220b83f601c800200299166468012006400b300800e81d800616a83f6027832a214882e00081c216a9ed5000c00e0fd80260008ab201c8c027dd809e381849e30381da02886a200282da082a3c6645981e5f099323a49255002c0a27b5981e5f082661029391001c00e300a0763198c5600184260fd88c216980220a08ada0178bd612240070038c020158ab601c85a679e800a019806a64999a20018f625f387be66b406b300800e81d85a60278ab601a80fa01c849e33d8c0e01d87be0219f72012811277481b101dc0763d58f6e66940776488f5264b4073300a07633b8c663368c5603983c62d1406b3008c66315987a6208f6e3d4985a0399885019ccda0f488ca8e89759015c00e3818c0281d8c6631582822b68bda2f5805679ea35a02d848a602977a5ee986a102948a4e480ea50040570038c0281d8c663158ada2f58bda2ca859a5d688ce06740270f2808607640233198c562f68125006ccf633c83ca000894223c94dd003c01a214801a2158022003802601980560ae9891019c00e009802201d800264d801a030997618483ea66f80d66678a0a60f807202380665ec882e0008c0e65582e601a980603298ea15496bd01ac496053933202a8c95019c00e009999e00880760009936030997618483ea66f8dce60f80722a0849e2dc98064cc915649c8a2a2c099aa2b1806666d400f008800e3198c5654983c62b582ae42e40270068a82009991e60787fa075402700880c200981d201a80560ae9869015c49e3038c663158ace2b28412015406b3008069009c02201d8002006849e18480d60099ed63038c6631580562b382ba11340770039c8d009c01a035802501ac7924fa405704481b9009cc02004a3b1008c022300801254140233158c660088ad637b801a0038a8201d80262a0800e0068c5631980222b58dee2b3806a0c885a203081d21fe808201580be0ec800202b8e8e05282ce03687ae60b979a1af840a8949392456824a46d97f610e803223b997901dc06a0c880c207497d2020805601d80bd020e2c20f9862a000406b1d98081008c01a00881aa004806a0c8808302080065f440a303081f5020c3220018025008c012300950600680c20158a8202f8076009800e02f94f60088b122b18f4e664407766797d20298dce2c4800603c83220ec8001015c01201a81d202f805619697d101acc02541405707480be19680275ed8c165f2401b0308026585802602082e201d801a065810a0099b0201a80a204881160588055028cc560099b0231a900e16988e1015cf5662140270308c563198ad637ba3ea06580263158c662b5801a01d8c0204285aa004844e8ec40270158c563198ad637b8ace065807600940570308c563198ad6065800e0158086028410b300981e64697c20c89936207840a53140a318f9a360428cf633c8c0a3038e9e8b28941015cc563198ad618f80c2065801a01d81f201580a2042cc0e30287f208b40a33028dee16a824239488e223580a211d9ed5028c8be13f40270f680a210a401b3008c0e9018076003849e33d8cf23028c0e3198c6a31b8c560098ad62b38dee10785a20f583b20f984f6000801600680ae0b387ae05d863e0778482)) (q (ReplayFast.packedGroup 6 0x2783a5008c00e2158ca63519e060068d368d88b2623383a60118d061108479001d0060034003005800e0a2806e30283260018de604182728fa809a09480d60008299001c00e0088856001402333c8cf633b801600883023d3992d008c326005806e062801a33c9f2e1cea3d1005c0220058ca60154023329a1da14d401700b8ca600e8d46008806e34d801648785362c8802a232851a01083a500acca6003803a00b801614d9dd24018d460068d3600a813a004804e0148e3e23492521538119014c13a40188b268092524fe822251e936e0d19481013c03a7818ca63f9833a006828a012402b329803a351828a003802e01b8022005921e14d8b2277490067818fe60ce801a231802a012c09211e402b006804a1989a462ae8f2200a85bd012c142144404305ba081005c01600ecce2061a081005c00e2158022021802e329801a7818d460058faa86e85360669dd22ca8b222338d8611e9e060a28fe63298d360818046072809681f40177818ca6351800e585885600b80223f9833a0068f960a2806e34d85366c99dd20fc8b22364901e341839a3c682120f884421d38b5e262804a29f80168cf88ce00e8b5e0068fe601b8041012cb5e006800e3e58fe601b8d363de803a010d3be03896964e6852e5a1403b010803a4da80e22539431010d3ea038894e5bd403b44093964e680e100bc00e3008c0a00b8856906402f0c98ca6003828a133801a3f9833a3369e0638d86a214d8ca63368d46774a3ea040885a2329ec207a925200480ed008cca63f9833a08a401b0068ca61578536008800e01b8d363469e623ee9ff27d5803a2f48046010826a07ca0820438eb204d401b329855e14d8022003806e006989611c80de0dd9e06338a08216282763f488560268421006cca61578536008806e006802e4d2818a00e8ce27cb873a820403b3299e060ae8d4500bc01a003828a380804e00b873a078a08100bc00e329855e14d802201b81f2215800e8d888ce00e8be20ae82b2006828a0038e02013898a329855e81d8b5e0088f9601b900600480ce71483c233f80522a3802d00ec01a0a2800e380804e8d8898a329855e81d8b5e14d80223e5806e80482aa2b480120f080ce00b90060a59d7a74c8f5675d401b329855e14d8022003828a01b803a006949a2f48d463378ce233982168208f063bf837a0d3805e27684226a2806607c808e0ef81ae01283820bd406710881ee36884020b685a607f405f0a2801a3298bd23518ce28208f060038efe0de8cde0858d0a336a012526855e14d80223e58fe601b8d367a8853e40188d20179a8a58582ea72382da2e08c7e0d780120f0940280d9505017d34a06282be16f401b00e800e3f9801a22f89da90e858a09d8291006c01200e898a006940100ecca61578536008800e01b9f2e69183a64088856108401b329855e0068d46338946e3f9836253d837252f8306848401b0088ca61578fe601b8b962f88a4a00e9e06338946e0d8805252b801a017a41253880b253c405f8c78259014dc1e27f9c4d00ecca61578536008800e01b8d3e0ae934a07c8172215800e90680460bca08100bc31653a91024ff4023329855e14d800e329803a798a01235182c20a782b611c8cde3389f2e82082a60088bce16282763f4806e40188b221588c685c89da00f8c4a29b8241008cca600e8d463389f2e8208d0a80484720b087f6798855e0038f960a28fe601b8a4a401802e014885616688d226e801200883360338295008c3c20b783360cc80f6008948500bde623298d46338a0823c1802d014c06e80482b600f8eb240182c21fd9e620de805230d834e00483c2522807a3d68f667609cda2059b95014c0520a38f66134403b2f482ce7818ce282092b22f8802f0038eee329855e3e5801253d80120cd95060fb92264848b9a0dc400f0a28ca601b8b3600b855e14d803a003805e338a0823fd82a60198d5285b824d019c05e338800e0a98b363468cde01b828a00b8ca6157853600e8fe60b084760b3829e11c80662f380120cc94f651b950252f83062b883620d6406769880120cd9402004948a53da3d603d8bb2699405f003802e3299592781400f01b828a2cd802e329855e14d803a3f9800e8208ce20e280467818d4668b82ba01f934a37ba35a0049506004824600480ba3caa3d6752400f01b828a2cd802e329855e14d803a017818a07c829a37b800e9299ff20b488b220b82ea06889d9017cb36387806e0a2802e329855e14d803a3f9805e0a68dee0e280760b4405f329802e157853601b934a017962a09f9f2d017cb360a2806e329802e15785364d2815a0178e5e3ac803a387941a39190361ce99ca0288f1a2719ea25268bd2234a012351813e0a18cde34282fa2e28a5e0048072019945e01a9505019d44601993fd01cc01253d406b0048c8a0e890da77ea3d67f340672ec91f1017ce1e3f982d20da811d00ecfe623185aa16d8e5639880460e9934a06280660e6402f2cd828a3f98ca6) (ReplayFast.packedGroup 5 0x2c01a00080161eb88ba0a2800632982d68208efe0038f060de9f2e3f9800a0048ae63e183b61114013002801a00080161eb88ce0a2800632982d68208efe0038f060de834e3f9859a01b8012111802a858400b0058006329800200687ae00388ce22e82d68208efe3c18d463428009005c002006800e0a282a633880467818fb6024804d004c026004982220598a1004c8021ff9811001cca600680021eb82d6820858a09d9f2e0ea800e3f9806e34d801600c801e00880d2004844a0018cda3478d1a00e8c7e0868fd20259e02035854200f40230b187ad007c00e00680021eb82d6820827616280166258049005d2b22318fd1004cca60038fe634d9f2e820844a110827608c917d001c01a11e80021eb800e0a28d3639a88c60e9804600a8442820827616281023f4816a346836d000c01a003828a329806e00580023368ce2347a0820018fae3ed858e0df88563f98d364d2818a0268422056854278098967a881ce38c801e232a2b9001c002338a0827cb8d1a3368016006800e3f98ca601b8d3608380225858006106a36208f873a780803600b8341001c012001402f0698d3e01840070058002338a0823468ca6083806e00181f27cb873a7808d363f9801a3368036347802281d800e055802e6258042012c8ce11e40430d594be079939100dc73a2e08166031402f0f081f236890065858036690802e6b440070008d1a005800e0089a8a3808ce23478ce6006828a01b808e09881ce2508152001961622e88ce010a3d20338131010c04a0f0801200d81920d49c2d008c0160008ce28208d1a329820e7cb8d1e006800e01b934a062809a056a1867638542672873a1089ea214f900649485be8f480565674003005800e0a28ca601b8d4600080224d2818a0568052010809a062934a34d8fae3ed837e163805d010c05a09b8041017c42269184c22c98585016c052005806e008818a4d280023298d462c98041015d1923d39b7e72b881674d4053005806e008818a4d2815a781801a3f9904a90ea0824088606275804f0cf8045008c00e21585120038ca63f988560008d46781801a00884460ee8029008c01a0008022005806e003804e07c828a7818e02215a362233804a329800e215801601b801a000802201381f23808d361628fd20118059013c85605c804305083a5008c00e2158e020009e06005801a0a2806e34d802207c8eb209e858a3c68fd20668e32233802a089402f74e9d366c8814674b402b))) (q (ReplayFast.packedGroup 1 0xa8831a0cb8002006800e0a280161eb80060b5a0823bf8f060de801200283c1004c00e0a28fe6346812a3ea837d) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z155:=zu 3 0 [1,11,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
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
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z689:=zu 13 0 [9,5,45] (by decide)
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
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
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
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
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
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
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
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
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
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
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
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  intro h16 h32 h56 h64 h78 h92 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u63 := (R u64 (R u56 (R u32 (zu 63 0 [62,55,31] (by decide)) 32) 56) 64)
  have u62 := (R u64 (R u56 (R u32 (zu 63 0 [61,55,31] (by decide)) 32) 56) 64)
  have u60 := (R u64 (R u56 (R u32 (zu 63 0 [59,55,31] (by decide)) 32) 56) 64)
  have u48 := (R u64 (R u56 (R u32 (zu 63 0 [55,47,31] (by decide)) 32) 56) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27658 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u92 (zu 59 1 [58,51,27] (by decide)) 92),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨bk109.1.1.1.2.2.1,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1313,(zp false [6,54] [40] 1 0 (by decide)),Z1313,Z1313⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩⟩,⟨⟨Z165,(zb 14 0 (by decide)),Z165,Z165⟩,⟨Z941,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z941,Z941⟩,⟨Z1487,(zp false [20,39] [40] 1 0 (by decide)),Z1487,Z1487⟩,⟨bk109.2.1.2.1.1,(zp false [18,39,51] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z323,(zb 37 0 (by decide)),Z323,Z323⟩,⟨Z1093,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1093,Z1093⟩,⟨(R u32 (R (R Z1646 u16 16) u28 28) 32),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u32 (R (R Z1646 u16 16) u28 28) 32),(R u32 (R (R Z1646 u16 16) u28 28) 32)⟩,bk113.1.2.2.2.2.2⟩,⟨⟨Z466,(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),Z466,Z466⟩,⟨Z1173,(R (R (zp true [28,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1173,Z1173⟩,⟨Z1955,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z1955,Z1955⟩,(zu 54 1 [52,62,22] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z753,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z753,Z753⟩,⟨Z1342,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1342,Z1342⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩⟩,⟨⟨Z194,(zb 18 4 (by decide)),Z194,Z194⟩,⟨Z989,(R (zp true [14,25,59] [] 0 0 (by decide)) u60 60),Z989,Z989⟩,⟨Z1517,(zp false [24,33] [40] 1 0 (by decide)),Z1517,Z1517⟩,⟨Z2479,(zp false [23,29,57] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z351,(zb 42 5 (by decide)),Z351,Z351⟩,⟨Z1109,(R (zp true [22,28,59] [] 0 0 (by decide)) u60 60),Z1109,Z1109⟩,⟨Z1774,(zp false [3,23,29] [] 0 0 (by decide)),Z1774,Z1774⟩,(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨Z505,(R (R (R (zp true [47,61] [16] 1 0 (by decide)) u48 48) u62 62) u126 126),Z505,Z505⟩,⟨Z1191,(R (R (R (zp true [38,47,61] [] 0 0 (by decide)) u48 48) u62 62) u126 126),Z1191,Z1191⟩,⟨Z1992,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z1992,Z1992⟩,(R u64 (R u56 (zu 55 0 [54,63,39] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 10 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R (R Z827 u78 78) u96 96),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u92 Z1387 92),(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2242,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z2242,Z2242⟩⟩,⟨⟨Z256,(zb 25 0 (by decide)),Z256,Z256⟩,⟨(R u92 Z1020 92),(R (R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u63 63) u126 126),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R (R Z1570 u78 78) u126 126),(zp false [30,53] [40] 1 0 (by decide)),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨bk113.1.1.1.2.2.2,(zp false [29,51,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z380,(zb 55 3 (by decide)),Z380,Z380⟩,⟨Z1133,(zp true [25,35,41] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨Z1837,(zp false [5,6,29] [] 0 0 (by decide)),Z1837,Z1837⟩,(R (zl 51 1 [49,55,59,35,19] (by decide)) u120 120)⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u32 Z1215 32),(zp false [3,18] [40] 1 0 (by decide)),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2041,(zp false [9,23,53] [] 0 0 (by decide)),Z2041,Z2041⟩,bk49.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 7 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z907,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨(R u92 Z1453 92),(zp false [17,57] [40] 1 0 (by decide)),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨bk45.1.2.2.1.2.2,(zp false [17,29,39] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z289,(zb 31 1 (by decide)),Z289,Z289⟩,⟨Z1042,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1042,Z1042⟩,⟨Z1613,(zp false [54,57] [40] 1 0 (by decide)),Z1613,Z1613⟩,bk49.1.2.1.2.2.1⟩,⟨⟨Z396,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z396,Z396⟩,⟨Z1149,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1149,Z1149⟩,⟨Z1880,(zp false [5,20,23] [] 0 0 (by decide)),Z1880,Z1880⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z602,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z602,Z602⟩,⟨Z1266,(zp false [5,23] [40] 1 0 (by decide)),Z1266,Z1266⟩,⟨Z2077,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z2077,Z2077⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.sepC 60 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z692 u16 16),(zp true [11,19,41] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1317,(zp false [9,17] [40] 1 0 (by decide)),Z1317,Z1317⟩,⟨Z2155,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩⟩,⟨⟨Z174,(zb 14 4 (by decide)),Z174,Z174⟩,⟨Z960,(R (R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u63 63) u78 78) u126 126),Z960,Z960⟩,⟨Z1493,(zp false [20,57] [40] 1 0 (by decide)),Z1493,Z1493⟩,⟨bk45.2.1.2.1.2.2,(zp false [20,29,30] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z332,(zb 38 0 (by decide)),Z332,Z332⟩,⟨Z1097,(R (R (R (zp true [21,47,61] [] 0 0 (by decide)) u48 48) u62 62) u126 126),Z1097,Z1097⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk49.2.1.1.2.2.2⟩,⟨⟨Z475,(R (R (zp true [25,61] [32] 0 0 (by decide)) u62 62) u126 126),Z475,Z475⟩,⟨Z1178,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1178,Z1178⟩,⟨Z1962,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z1962,Z1962⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 0 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z767,(R (R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u63 63) u126 126),Z767,Z767⟩,⟨(R u92 Z1347 92),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2225 43),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 20 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z995,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z995,Z995⟩,⟨(R u32 Z1521 32),(zp false [24,54] [40] 1 0 (by decide)),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2486 u128 128),(zp false [24,29,30] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z357,(m.conC 10 (by decide)),Z357,Z357⟩,⟨Z1113,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1113,Z1113⟩,⟨Z1780,(zp false [3,29,30] [] 0 0 (by decide)),Z1780,Z1780⟩,(zu 51 1 [50,59,35] (by decide))⟩,⟨⟨Z509,(R (R (R (zp true [59,61] [32] 0 1 (by decide)) u60 60) u62 62) u126 126),Z509,Z509⟩,⟨Z1195,(R (R (R (zp true [41,59,61] [] 0 0 (by decide)) u60 60) u62 62) u126 126),Z1195,Z1195⟩,⟨Z2006,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z2006,Z2006⟩,(R u56 (zu 55 0 [53,51,39] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 3 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u92 Z1392 92),(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk107.2.1.2.1.2.2,(zp false [17,18,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨Z262,(zb 26 1 (by decide)),Z262,Z262⟩,⟨(R u92 Z1024 92),(zp true [19,25,37] [] 0 0 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u32 Z1574 32),(zp false [33,51] [40] 1 0 (by decide)),(R u32 Z1574 32),(R u32 Z1574 32)⟩,bk113.1.1.2.2.1⟩,⟨⟨Z384,(zb 57 3 (by decide)),Z384,Z384⟩,⟨Z1137,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1137,Z1137⟩,⟨Z1856,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1856,Z1856⟩,bk49.2.2.1.2.1⟩,⟨⟨Z559,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z559,Z559⟩,⟨(R u56 (R u32 Z1221 32) 56),(zp false [3,29] [40] 1 0 (by decide)),(R u56 (R u32 Z1221 32) 56),(R u56 (R u32 Z1221 32) 56)⟩,⟨Z2048,(zp false [9,29,57] [] 0 0 (by decide)),Z2048,Z2048⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 9 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z922,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z922,Z922⟩,⟨(R (R u92 Z1460 92) u96 96),(zp false [18,30] [40] 1 0 (by decide)),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u45 Z2312 45),(zp false [17,39,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z297 u78 78),(m.conC 11 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1065,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1065,Z1065⟩,⟨Z1617,(zp false [3,5,29] [] 0 0 (by decide)),Z1617,Z1617⟩,bk49.1.2.2.1.2.1⟩,⟨⟨Z400,(R (R (zp true [11,61] [32] 0 0 (by decide)) u62 62) u126 126),Z400,Z400⟩,⟨Z1154,(R (R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u62 62) u126 126),Z1154,Z1154⟩,⟨Z1886,(zp false [5,23,29] [] 0 0 (by decide)),Z1886,Z1886⟩,(zu 53 1 [52,37,21] (by decide))⟩,⟨⟨(R u92 Z608 92),(zp true [7,35,37] [] 0 0 (by decide)),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1278,(zp false [5,57] [40] 1 0 (by decide)),Z1278,Z1278⟩,⟨Z2084,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z2084,Z2084⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,bk109.2.2.2.2.2.1,bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z697 u16 16),(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1327,(zp false [9,24] [40] 1 0 (by decide)),Z1327,Z1327⟩,⟨Z2178,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩⟩,⟨⟨Z185,(zb 17 2 (by decide)),Z185,Z185⟩,⟨Z979,(zp true [14,22,26] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1503,(zp false [23,39] [40] 1 0 (by decide)),Z1503,Z1503⟩,⟨bk109.2.1.2.2.1,(zp false [23,24,29] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z336,(zb 38 5 (by decide)),Z336,Z336⟩,⟨Z1101,(R (zp true [22,25,59] [] 0 0 (by decide)) u60 60),Z1101,Z1101⟩,⟨Z1742,(zp false [3,17,29] [] 0 0 (by decide)),Z1742,Z1742⟩,bk113.2.1.2.2.1⟩,⟨⟨Z483,(R (zp true [26,62] [32] 0 1 (by decide)) u63 63),Z483,Z483⟩,⟨Z1182,(R (R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u63 63) u126 126),Z1182,Z1182⟩,⟨Z1972,(zp false [6,23,29] [] 0 0 (by decide)),Z1972,Z1972⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 0 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z775,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z775,Z775⟩,⟨Z1358,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1358,Z1358⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 22 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1002,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1002,Z1002⟩,⟨(R u32 Z1531 32),(zp false [29,33] [40] 1 0 (by decide)),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨bk49.1.1.1.1.2.1,(zp false [24,29,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z365,(zb 48 4 (by decide)),Z365,Z365⟩,⟨Z1124,(R (zp true [25,26,47] [] 0 0 (by decide)) u48 48),Z1124,Z1124⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(zu 51 1 [49,59,19] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,11,22] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1200,(R (R (R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u62 62) u63 63) u126 126),Z1200,Z1200⟩,⟨Z2021,(zp false [9,17,24] [] 0 0 (by decide)),Z2021,Z2021⟩,(R u56 (zu 55 0 [53,39,23] (by decide)) 56)⟩⟩,⟨⟨⟨Z87,(zb 5 4 (by decide)),Z87,Z87⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1398,(zp false [17,24] [40] 1 0 (by decide)),Z1398,Z1398⟩,⟨bk107.2.1.2.2.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z270,(zb 28 1 (by decide)),Z270,Z270⟩,⟨Z1028,(R (zp true [19,26,47] [] 0 0 (by decide)) u48 48),Z1028,Z1028⟩,⟨(R u32 Z1580 32),(zp false [39,51] [40] 1 0 (by decide)),(R u32 Z1580 32),(R u32 Z1580 32)⟩,bk113.1.1.2.2.2.2⟩,⟨⟨Z388,(m.conC 8 (by decide)),Z388,Z388⟩,⟨Z1141,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u62 62) u126 126),Z1141,Z1141⟩,⟨Z1866,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z1866,Z1866⟩,bk113.2.2.1.1.2.1⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1248 u96 96),(zp false [3,39] [46] 0 0 (by decide)),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z2053,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z2053,Z2053⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62)⟩⟩,⟨⟨⟨Z148,(zb 11 3 (by decide)),Z148,Z148⟩,⟨Z927,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z927,Z927⟩,⟨(R (R u92 Z1465 92) u96 96),(zp false [18,53] [40] 1 0 (by decide)),(R (R u92 Z1465 92) u96 96),(R (R u92 Z1465 92) u96 96)⟩,⟨bk109.2.1.1.1.1,(zp false [18,23,24] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z303,(zb 33 3 (by decide)),Z303,Z303⟩,⟨Z1071,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1071,Z1071⟩,⟨(R Z1621 u96 96),(zp false [3,6,29] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,bk113.1.2.2.1.1⟩,⟨⟨bk1.2.2.2.2.2.2,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),bk1.2.2.2.2.2.2,bk1.2.2.2.2.2.2⟩,⟨Z1159,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1159,Z1159⟩,⟨bk45.1.1.2.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u120 120)⟩,⟨⟨Z618,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z618,Z618⟩,⟨Z1287,(zp false [6,18] [40] 1 0 (by decide)),Z1287,Z1287⟩,⟨Z2093,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z2093,Z2093⟩,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zu 62 1 [60,58,30] (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z748 u16 16),(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1336 92),(zp false [9,51] [40] 1 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2205,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z2205,Z2205⟩⟩,⟨⟨Z190,(zb 18 0 (by decide)),Z190,Z190⟩,⟨Z984,(R (zp true [14,22,47] [] 0 0 (by decide)) u48 48),Z984,Z984⟩,⟨Z1513,(zp false [23,54] [40] 1 0 (by decide)),Z1513,Z1513⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [23,29,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z347,(zb 41 3 (by decide)),Z347,Z347⟩,⟨Z1105,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1105,Z1105⟩,⟨Z1756,(zp false [3,18,29] [] 0 0 (by decide)),Z1756,Z1756⟩,bk113.2.1.1.2.1⟩,⟨⟨Z495,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),Z495,Z495⟩,⟨Z1186,(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u60 60) u62 62) u126 126),Z1186,Z1186⟩,⟨Z1985,(zp false [6,29,54] [] 0 0 (by decide)),Z1985,Z1985⟩,(R u56 (zu 55 0 [54,53,23] (by decide)) 56)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 0 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z812,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z812,Z812⟩,⟨(R Z1381 u28 28),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 24 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1014 u28 28),(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R (R Z1566 u78 78) u96 96),(zp false [29,54] [40] 1 0 (by decide)),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨bk49.1.2.1.1.2.1,(zp false [29,33,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨(R Z374 u16 16),(zb 53 2 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1128,(R (zp true [25,28,59] [] 0 0 (by decide)) u60 60),Z1128,Z1128⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(R (zl 51 1 [50,49,55,59,19] (by decide)) u120 120)⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u32 Z1209 32),(zp false [3,6] [40] 1 0 (by decide)),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2029,(zp false [9,20,29] [] 0 0 (by decide)),Z2029,Z2029⟩,(R u64 (R u56 (zu 55 0 [63,39,23] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 6 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z894,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z894,Z894⟩,⟨(R u92 Z1443 92),(zp false [17,39] [40] 1 0 (by decide)),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z277,(zb 29 2 (by decide)),Z277,Z277⟩,⟨(R u92 Z1032 92),(zp true [19,35,41] [] 0 0 (by decide)),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1609,(zp false [51,54] [40] 1 0 (by decide)),Z1609,Z1609⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113)⟩,⟨⟨Z392,(m.conC 6 (by decide)),Z392,Z392⟩,⟨Z1145,(zp true [26,28,41] [] 0 0 (by decide)),Z1145,Z1145⟩,⟨Z1875,(zp false [5,17,29] [] 0 0 (by decide)),Z1875,Z1875⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z592,(R (zp true [7,22,59] [] 0 0 (by decide)) u60 60),Z592,Z592⟩,⟨(R (R Z1253 u96 96) u120 120),(zp false [3,57] [40] 1 0 (by decide)),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R u56 Z2061 56),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(zu 57 1 [59,49,41] (by decide))⟩⟩,⟨⟨⟨Z160,(zb 13 1 (by decide)),Z160,Z160⟩,⟨Z932,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z932,Z932⟩,⟨Z1471,(zp false [20,24] [40] 1 0 (by decide)),Z1471,Z1471⟩,⟨bk109.1.2.2.1.1,(zp false [18,24,29] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z314,(zb 35 1 (by decide)),Z314,Z314⟩,⟨Z1083,(zp true [21,35,37] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨(R u32 Z1627 32),(zp false [3,9,39] [] 0 0 (by decide)),(R u32 Z1627 32),(R u32 Z1627 32)⟩,bk113.1.2.2.2.2.1⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [19,41] [16] 1 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1163,(R (zp true [28,38,62] [] 0 0 (by decide)) u63 63),Z1163,Z1163⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,39,53] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R u56 (zu 54 0 [55,52,38] (by decide)) 56)⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [7,59,61] [] 0 0 (by decide)) u60 60) u62 62) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1305,(zp false [6,30] [40] 1 0 (by decide)),Z1305,Z1305⟩,⟨(R Z2101 u120 120),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,bk107.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u92 (zu 59 1 [57,51,27] (by decide)) 92),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z665 u78 78),(zp true [11,14,37] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1314,(zp false [6,57] [40] 1 0 (by decide)),Z1314,Z1314⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩⟩,⟨⟨Z166,(zb 14 1 (by decide)),Z166,Z166⟩,⟨Z957,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z957,Z957⟩,⟨Z1488,(zp false [20,51] [40] 1 0 (by decide)),Z1488,Z1488⟩,⟨(R u109 Z2328 109),(zp false [20,23,29] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z328,(zb 37 1 (by decide)),Z328,Z328⟩,⟨Z1094,(R (zp true [21,37,62] [] 0 0 (by decide)) u63 63),Z1094,Z1094⟩,⟨Z1678,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z1678,Z1678⟩,bk113.1.2.1.2.1⟩,⟨⟨Z470,(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u126 126),Z470,Z470⟩,⟨Z1175,(R (R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u63 63) u126 126),Z1175,Z1175⟩,⟨Z1956,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z1956,Z1956⟩,(zu 54 1 [50,62,38] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z755,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z755,Z755⟩,⟨(R u92 Z1344 92),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 19 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z990,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z990,Z990⟩,⟨Z1518,(zp false [24,39] [40] 1 0 (by decide)),Z1518,Z1518⟩,⟨(R Z2482 u128 128),(zp false [23,33,53] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z353,(zb 44 1 (by decide)),Z353,Z353⟩,⟨Z1110,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1110,Z1110⟩,⟨Z1775,(zp false [3,23,39] [] 0 0 (by decide)),Z1775,Z1775⟩,(m.sepC 51 (by decide))⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1192,(R (R (R (zp true [38,59,61] [] 0 0 (by decide)) u60 60) u62 62) u126 126),Z1192,Z1192⟩,⟨Z1993,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z1993,Z1993⟩,(R u64 (R u56 (zu 55 0 [54,63,23] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 11 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z828 u96 96),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u92 Z1388 92),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z257,(zb 25 2 (by decide)),Z257,Z257⟩,⟨Z1021,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1021,Z1021⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(zp false [30,54] [40] 1 0 (by decide)),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨bk113.1.1.1.1.2.2,(zp false [29,51,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z381,(m.conC 9 (by decide)),Z381,Z381⟩,⟨Z1134,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1134,Z1134⟩,⟨Z1849,(zp false [5,6,39] [] 0 0 (by decide)),Z1849,Z1849⟩,(m.sepC 52 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u56 (R u32 Z1216 32) 56),(zp false [3,20] [40] 1 0 (by decide)),(R u56 (R u32 Z1216 32) 56),(R u56 (R u32 Z1216 32) 56)⟩,⟨Z2043,(zp false [9,24,29] [] 0 0 (by decide)),Z2043,Z2043⟩,bk113.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 9 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z908,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z908,Z908⟩,⟨(R u92 Z1454 92),(zp false [18,20] [40] 1 0 (by decide)),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z292,(zb 31 2 (by decide)),Z292,Z292⟩,⟨Z1044,(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u62 62) u126 126),Z1044,Z1044⟩,⟨Z1614,(zp false [3,5,6] [] 0 0 (by decide)),Z1614,Z1614⟩,bk49.1.2.1.2.1⟩,⟨⟨Z397,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z397,Z397⟩,⟨Z1150,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1150,Z1150⟩,⟨Z1882,(zp false [5,20,29] [] 0 0 (by decide)),Z1882,Z1882⟩,(R u56 (zu 53 0 [55,49,37] (by decide)) 56)⟩,⟨⟨(R u92 Z603 92),(R (zp true [7,28,47] [] 0 0 (by decide)) u48 48),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1267,(zp false [5,29] [40] 1 0 (by decide)),Z1267,Z1267⟩,⟨Z2079,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z2079,Z2079⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,bk45.2.2.1.2.2.2,bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z693 u16 16),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1324,(zp false [9,18] [40] 1 0 (by decide)),Z1324,Z1324⟩,⟨Z2175,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩⟩,⟨⟨Z176,(zb 14 5 (by decide)),Z176,Z176⟩,⟨Z962,(R (zp true [14,19,47] [] 0 0 (by decide)) u48 48),Z962,Z962⟩,⟨Z1495,(zp false [23,24] [40] 1 0 (by decide)),Z1495,Z1495⟩,⟨bk45.2.1.2.1.1,(zp false [20,29,53] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z333,(zb 38 2 (by decide)),Z333,Z333⟩,⟨Z1098,(R (R (R (zp true [21,59,61] [] 0 0 (by decide)) u60 60) u62 62) u126 126),Z1098,Z1098⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk49.2.1.1.1.2.1⟩,⟨⟨Z477,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),Z477,Z477⟩,⟨Z1179,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1179,Z1179⟩,⟨Z1964,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z1964,Z1964⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z772,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨(R u92 Z1348 92),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 20 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z996,(R (zp true [14,26,62] [] 0 0 (by decide)) u63 63),Z996,Z996⟩,⟨(R u32 Z1522 32),(zp false [24,57] [40] 1 0 (by decide)),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨bk49.1.1.1.1.2.2,(zp false [24,29,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z359,(zb 48 0 (by decide)),Z359,Z359⟩,⟨Z1114,(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u62 62) u126 126),Z1114,Z1114⟩,⟨Z1781,(zp false [3,29,33] [] 0 0 (by decide)),Z1781,Z1781⟩,(zu 51 1 [50,59,19] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u63 63) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1196,(R (R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u63 63) u126 126),Z1196,Z1196⟩,⟨Z2017,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2017,Z2017⟩,(R u56 (zu 55 0 [53,51,23] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 5 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u92 Z1394 92),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z267,(zb 26 2 (by decide)),Z267,Z267⟩,⟨Z1025,(zp true [19,25,41] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R u32 Z1575 32),(zp false [33,53] [40] 1 0 (by decide)),(R u32 Z1575 32),(R u32 Z1575 32)⟩,bk113.1.1.2.1.2.1⟩,⟨⟨Z385,(zb 57 4 (by decide)),Z385,Z385⟩,⟨Z1138,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1138,Z1138⟩,⟨Z1858,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z1858,Z1858⟩,bk49.2.1.2.2.1⟩,⟨⟨Z565,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z565,Z565⟩,⟨Z1228,(zp false [3,30] [40] 1 0 (by decide)),Z1228,Z1228⟩,⟨Z2049,(zp false [9,51,53] [] 0 0 (by decide)),Z2049,Z2049⟩,(m.sepC 57 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 11 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z923,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z923,Z923⟩,⟨(R (R u92 Z1461 92) u96 96),(zp false [18,33] [40] 1 0 (by decide)),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨bk109.1.2.2.2.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨(R Z298 u78 78),(zb 33 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1067,(zp true [21,25,35] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1618,(zp false [3,5,39] [] 0 0 (by decide)),Z1618,Z1618⟩,bk49.1.2.2.2.2.2⟩,⟨⟨Z401,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z401,Z401⟩,⟨Z1155,(R (R (R (zp true [26,59,61] [] 0 0 (by decide)) u60 60) u62 62) u126 126),Z1155,Z1155⟩,⟨Z1887,(zp false [5,23,39] [] 0 0 (by decide)),Z1887,Z1887⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨(R u92 Z610 92),(zp true [7,35,38] [] 0 0 (by decide)),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1279,(zp false [6,9] [40] 1 0 (by decide)),Z1279,Z1279⟩,⟨Z2086,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z2086,Z2086⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,bk109.2.2.2.2.1,bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z724,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨(R Z1330 u28 28),(zp false [9,29] [40] 1 0 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2202,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z2202,Z2202⟩⟩,⟨⟨Z186,(zb 17 3 (by decide)),Z186,Z186⟩,⟨Z980,(zp true [14,22,28] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1504,(zp false [23,51] [40] 1 0 (by decide)),Z1504,Z1504⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [23,24,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z340,(zb 41 0 (by decide)),Z340,Z340⟩,⟨Z1102,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1102,Z1102⟩,⟨Z1743,(zp false [3,17,39] [] 0 0 (by decide)),Z1743,Z1743⟩,bk113.2.1.2.1.2.1⟩,⟨⟨Z484,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),Z484,Z484⟩,⟨Z1183,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1183,Z1183⟩,⟨Z1973,(zp false [6,23,39] [] 0 0 (by decide)),Z1973,Z1973⟩,(R u56 (zu 55 0 [54,53,51] (by decide)) 56)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z776,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨Z1360,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z1360,Z1360⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 22 5 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1005,(R (zp true [14,28,62] [] 0 0 (by decide)) u63 63),Z1005,Z1005⟩,⟨(R u32 Z1533 32),(zp false [29,39] [40] 1 0 (by decide)),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨bk49.1.1.2.1.2.1,(zp false [24,30,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z366,(zb 48 5 (by decide)),Z366,Z366⟩,⟨Z1125,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1125,Z1125⟩,⟨bk43.1.1.2.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,(zu 51 1 [49,35,19] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,11,41] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1201,(R (R (R (R (zp true [59,61,62] [] 0 0 (by decide)) u60 60) u62 62) u63 63) u126 126),Z1201,Z1201⟩,⟨Z2025,(zp false [9,17,29] [] 0 0 (by decide)),Z2025,Z2025⟩,(R u64 (R u56 (zu 55 0 [51,63,39] (by decide)) 56) 64)⟩⟩,⟨⟨⟨Z88,(zb 5 5 (by decide)),Z88,Z88⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1412,(zp false [17,29] [40] 1 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.2.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩⟩,⟨⟨Z272,(zb 28 2 (by decide)),Z272,Z272⟩,⟨(R u92 Z1029 92),(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1584,(zp false [39,53] [40] 1 0 (by decide)),Z1584,Z1584⟩,bk113.1.1.2.2.2.1⟩,⟨⟨Z389,(m.conC 0 (by decide)),Z389,Z389⟩,⟨Z1142,(R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u60 60) u62 62) u126 126),Z1142,Z1142⟩,⟨Z1869,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z1869,Z1869⟩,bk113.2.2.1.1.1⟩,⟨⟨(R Z589 u28 28),(R (zp true [7,19,62] [] 0 0 (by decide)) u63 63),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R Z1249 u96 96) u120 120),(zp false [3,51] [40] 1 0 (by decide)),(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨(R u56 Z2055 56),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R (zl 57 0 [59,61,49,41,25] (by decide)) u60 60) u62 62)⟩⟩,⟨⟨⟨Z155,(zb 11 4 (by decide)),Z155,Z155⟩,⟨Z929,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z929,Z929⟩,⟨Z1466,(zp false [18,54] [40] 1 0 (by decide)),Z1466,Z1466⟩,⟨bk109.1.2.2.1.2,(zp false [18,23,29] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z308,(zb 33 4 (by decide)),Z308,Z308⟩,⟨Z1072,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1072,Z1072⟩,⟨(R Z1622 u96 96),(zp false [3,6,39] [] 0 0 (by decide)),(R Z1622 u96 96),(R Z1622 u96 96)⟩,bk113.1.2.2.1.2.1⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1160,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1160,Z1160⟩,⟨bk109.1.1.2.1.1,(zp false [5,29,51] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R (R (zl 53 1 [52,55,61,37,21] (by decide)) u120 120) u126 126)⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1301,(zp false [6,20] [40] 1 0 (by decide)),Z1301,Z1301⟩,⟨(R Z2098 u120 120),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,bk107.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zu 62 1 [60,54,30] (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z749 u16 16),(zp true [11,35,41] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u92 Z1337 92),(zp false [9,53] [40] 1 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2206,(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩⟩,⟨⟨Z191,(zb 18 1 (by decide)),Z191,Z191⟩,⟨Z985,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z985,Z985⟩,⟨Z1514,(zp false [23,57] [40] 1 0 (by decide)),Z1514,Z1514⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [23,29,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z348,(zb 41 5 (by decide)),Z348,Z348⟩,⟨Z1106,(zp true [22,28,37] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1768,(zp false [3,18,39] [] 0 0 (by decide)),Z1768,Z1768⟩,bk113.2.1.1.1.2.2⟩,⟨⟨Z499,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z499,Z499⟩,⟨Z1187,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u60 60) u63 63),Z1187,Z1187⟩,⟨Z1988,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z1988,Z1988⟩,(R u64 (R u56 (zu 55 0 [54,51,63] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z821,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z821,Z821⟩,⟨(R Z1382 u28 28),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z244,(zb 24 3 (by decide)),Z244,Z244⟩,⟨Z1016,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1016,Z1016⟩,⟨(R (R Z1567 u96 96) u126 126),(zp false [29,57] [40] 1 0 (by decide)),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u49 Z2505 49),(zp false [29,39,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z377 u16 16),(zb 53 4 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1130,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1130,Z1130⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u120 120)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u56 (R u32 Z1210 32) 56),(zp false [3,9] [40] 1 0 (by decide)),(R u56 (R u32 Z1210 32) 56),(R u56 (R u32 Z1210 32) 56)⟩,⟨Z2032,(zp false [9,23,29] [] 0 0 (by decide)),Z2032,Z2032⟩,(R u56 (zl 55 0 [54,53,51,39,23] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 7 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z904,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z904,Z904⟩,⟨(R u92 Z1447 92),(zp false [17,51] [40] 1 0 (by decide)),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk107.2.2.1.1.1,(zp false [17,24,29] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨Z283,(zb 29 3 (by decide)),Z283,Z283⟩,⟨(R u92 Z1033 92),(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1610,(zp false [51,57] [40] 1 0 (by decide)),Z1610,Z1610⟩,(m.sepC 49 (by decide))⟩,⟨⟨Z393,(R (R (zp true [61] [16,32] 0 1 (by decide)) u62 62) u126 126),Z393,Z393⟩,⟨Z1146,(R (zp true [26,28,59] [] 0 0 (by decide)) u60 60),Z1146,Z1146⟩,⟨Z1876,(zp false [5,17,39] [] 0 0 (by decide)),Z1876,Z1876⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z593,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z593,Z593⟩,⟨Z1254,(zp false [5,9] [40] 1 0 (by decide)),Z1254,Z1254⟩,⟨(R u56 Z2065 56),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(zu 57 1 [59,49,25] (by decide))⟩⟩,⟨⟨⟨Z161,(zb 13 2 (by decide)),Z161,Z161⟩,⟨Z933,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z933,Z933⟩,⟨Z1477,(zp false [20,29] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk109.1.2.1.2.2.1,(zp false [18,29,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z318,(zb 35 2 (by decide)),Z318,Z318⟩,⟨Z1089,(zp true [21,35,41] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨(R u64 (R u32 Z1629 32) 64),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u64 (R u32 Z1629 32) 64),(R u64 (R u32 Z1629 32) 64)⟩,bk113.1.2.2.2.1⟩,⟨⟨Z455,(R (zp true [19,47] [16] 1 0 (by decide)) u48 48),Z455,Z455⟩,⟨Z1164,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1164,Z1164⟩,⟨Z1939,(zp false [5,51,53] [] 0 0 (by decide)),Z1939,Z1939⟩,(R u56 (zu 54 0 [55,50,38] (by decide)) 56)⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u63 63) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1306,(zp false [6,33] [40] 1 0 (by decide)),Z1306,Z1306⟩,⟨Z2102,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z2102,Z2102⟩,bk107.2.2.2.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u92 (zu 59 1 [51,43,27] (by decide)) 92),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z688,(R (zp true [11,14,59] [] 0 0 (by decide)) u60 60),Z688,Z688⟩,⟨Z1315,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1315,Z1315⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩⟩,⟨⟨Z167,(zb 14 2 (by decide)),Z167,Z167⟩,⟨Z958,(R (R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u48 48) u62 62) u78 78) u126 126),Z958,Z958⟩,⟨Z1489,(zp false [20,53] [40] 1 0 (by decide)),Z1489,Z1489⟩,⟨Z2329,(zp false [20,23,53] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z329,(zb 37 3 (by decide)),Z329,Z329⟩,⟨Z1095,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1095,Z1095⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,(m.sepC 50 (by decide))⟩,⟨⟨Z471,(R (R (zp true [25,61] [16] 0 0 (by decide)) u62 62) u126 126),Z471,Z471⟩,⟨Z1176,(zp true [35,37,38] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1959,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z1959,Z1959⟩,(zu 54 1 [50,62,22] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z756,(R (R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u62 62) u126 126),Z756,Z756⟩,⟨(R u92 Z1345 92),(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 19 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z992,(zp true [14,26,28] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1519,(zp false [24,51] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨Z2483,(zp false [23,33,54] [] 0 0 (by decide)),Z2483,Z2483⟩⟩,⟨⟨Z354,(zb 44 5 (by decide)),Z354,Z354⟩,⟨Z1111,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1111,Z1111⟩,⟨Z1778,(zp false [3,23,51] [] 0 0 (by decide)),Z1778,Z1778⟩,(R u56 (zu 51 0 [55,35,19] (by decide)) 56)⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u63 63),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1193,(R (R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u63 63) u126 126),Z1193,Z1193⟩,⟨Z1994,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z1994,Z1994⟩,(R u56 (zu 55 0 [54,39,23] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 3 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R (R Z829 u78 78) u96 96),(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u92 Z1389 92),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk43.2.1.2.1.1,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z258,(zb 25 4 (by decide)),Z258,Z258⟩,⟨Z1022,(R (zp true [19,22,47] [] 0 0 (by decide)) u48 48),Z1022,Z1022⟩,⟨Z1572,(zp false [30,57] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.1.1.2.1,(zp false [29,53,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z382,(zb 57 0 (by decide)),Z382,Z382⟩,⟨Z1135,(zp true [25,37,41] [] 0 0 (by decide)),Z1135,Z1135⟩,⟨Z1850,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1850,Z1850⟩,bk49.2.2.1.1.2.2⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u32 Z1218 32),(zp false [3,23] [40] 1 0 (by decide)),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2044,(zp false [9,24,57] [] 0 0 (by decide)),Z2044,Z2044⟩,bk113.2.2.2.2.1.2⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 9 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z920,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u60 60) u78 78),Z920,Z920⟩,⟨(R u92 Z1455 92),(zp false [18,24] [40] 1 0 (by decide)),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨bk45.1.2.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 31 3 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1063,(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u60 60) u62 62) u126 126),Z1063,Z1063⟩,⟨Z1615,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1615,Z1615⟩,bk49.1.2.2.2.1⟩,⟨⟨Z398,(R (R (zp true [11,61] [16] 0 0 (by decide)) u62 62) u126 126),Z398,Z398⟩,⟨Z1151,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1151,Z1151⟩,⟨Z1884,(zp false [5,20,30] [] 0 0 (by decide)),Z1884,Z1884⟩,(R u56 (zu 53 0 [55,37,21] (by decide)) 56)⟩,⟨⟨(R u92 Z605 92),(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1275,(zp false [5,33] [40] 1 0 (by decide)),Z1275,Z1275⟩,⟨Z2080,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z2080,Z2080⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,bk45.2.2.1.2.2.1,bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z694 u16 16),(zp true [11,21,25] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1325,(zp false [9,20] [40] 1 0 (by decide)),Z1325,Z1325⟩,⟨Z2176,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩⟩,⟨⟨Z178,(zb 17 0 (by decide)),Z178,Z178⟩,⟨Z967,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z967,Z967⟩,⟨Z1497,(zp false [23,29] [40] 1 0 (by decide)),Z1497,Z1497⟩,⟨bk109.2.2.1.1.1,(zp false [20,30,53] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z334,(zb 38 3 (by decide)),Z334,Z334⟩,⟨Z1099,(R (R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u63 63) u126 126),Z1099,Z1099⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,17,18] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk49.2.1.1.1.1⟩,⟨⟨Z478,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),Z478,Z478⟩,⟨Z1180,(R (R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u62 62) u126 126),Z1180,Z1180⟩,⟨Z1965,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Z1965,Z1965⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z773,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z773,Z773⟩,⟨(R u92 Z1349 92),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 20 3 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z999,(R (zp true [14,28,47] [] 0 0 (by decide)) u48 48),Z999,Z999⟩,⟨Z1525,(zp false [29,30] [40] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk49.1.1.1.2.1,(zp false [24,29,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z360,(zb 48 1 (by decide)),Z360,Z360⟩,⟨Z1115,(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u60 60) u62 62) u126 126),Z1115,Z1115⟩,⟨Z1782,(zp false [3,29,39] [] 0 0 (by decide)),Z1782,Z1782⟩,(zu 51 1 [50,35,19] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u63 63) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1197,(R (R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u60 60) u62 62) u126 126),Z1197,Z1197⟩,⟨Z2018,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Z2018,Z2018⟩,(R u64 (R u56 (zu 55 0 [53,63,39] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 5 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u92 Z1395 92),(zp false [17,18] [40] 1 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk107.2.1.2.2.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨Z268,(zb 26 4 (by decide)),Z268,Z268⟩,⟨(R u92 Z1026 92),(R (zp true [19,25,47] [] 0 0 (by decide)) u48 48),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u32 Z1577 32),(zp false [33,54] [40] 1 0 (by decide)),(R u32 Z1577 32),(R u32 Z1577 32)⟩,bk113.1.1.2.1.1⟩,⟨⟨Z386,(zb 57 5 (by decide)),Z386,Z386⟩,⟨Z1139,(R (zp true [25,41,47] [] 0 0 (by decide)) u48 48),Z1139,Z1139⟩,⟨Z1859,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z1859,Z1859⟩,bk113.2.2.1.2.1⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [7,19,41] [] 0 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1230,(zp false [3,33] [40] 1 0 (by decide)),Z1230,Z1230⟩,⟨Z2050,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2050,Z2050⟩,(R (R (zl 57 0 [56,59,61,49,25] (by decide)) u60 60) u62 62)⟩⟩,⟨⟨⟨Z139,(zb 11 1 (by decide)),Z139,Z139⟩,⟨Z925,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u60 60) u78 78),Z925,Z925⟩,⟨(R (R u92 Z1462 92) u96 96),(zp false [18,39] [40] 1 0 (by decide)),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨bk109.1.2.2.2.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zb 33 1 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1068,(zp true [21,25,37] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨(R Z1619 u96 96),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R Z1619 u96 96),(R Z1619 u96 96)⟩,bk49.1.2.2.2.2.1⟩,⟨⟨Z402,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),Z402,Z402⟩,⟨Z1157,(R (R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u63 63) u126 126),Z1157,Z1157⟩,⟨Z1888,(zp false [5,23,53] [] 0 0 (by decide)),Z1888,Z1888⟩,(R (R (zl 53 1 [52,55,49,61,37] (by decide)) u120 120) u126 126)⟩,⟨⟨(R u92 Z611 92),(zp true [7,35,41] [] 0 0 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1281,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),Z1281,Z1281⟩,⟨Z2088,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z2088,Z2088⟩,(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,bk109.2.2.1.2.2.1,bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z746 u16 16),(zp true [11,26,41] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1334 92),(zp false [9,30] [40] 1 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2203,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩⟩,⟨⟨Z188,(zb 17 4 (by decide)),Z188,Z188⟩,⟨Z981,(zp true [14,22,37] [] 0 0 (by decide)),Z981,Z981⟩,⟨Z1506,(zp false [23,51] [46] 0 1 (by decide)),Z1506,Z1506⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [23,29,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z343,(zb 41 1 (by decide)),Z343,Z343⟩,⟨Z1103,(zp true [22,26,28] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1754,(zp false [3,17,51] [] 0 0 (by decide)),Z1754,Z1754⟩,bk113.2.1.2.1.1⟩,⟨⟨Z485,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),Z485,Z485⟩,⟨Z1184,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1184,Z1184⟩,⟨Z1981,(zp false [6,24,29] [] 0 0 (by decide)),Z1981,Z1981⟩,(R u64 (R u56 (zu 55 0 [54,53,63] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 0 3 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z808,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z808,Z808⟩,⟨Z1371,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z1371,Z1371⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 24 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1008,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1008,Z1008⟩,⟨(R Z1544 u62 62),(zp false [29,51] [40] 1 0 (by decide)),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨bk49.1.1.2.2.2.2,(zp false [29,30,51] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z369,(zb 51 5 (by decide)),Z369,Z369⟩,⟨Z1126,(zp true [25,28,37] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(zu 51 1 [59,35,19] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u32 Z1203 32),(zp false [17] [40,46] 1 0 (by decide)),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2026,(zp false [9,17,57] [] 0 0 (by decide)),Z2026,Z2026⟩,(R u64 (R u56 (zu 55 0 [51,63,23] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 6 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [13,21,62] [] 0 0 (by decide)) u63 63) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u92 Z1441 92),(zp false [17,30] [40] 1 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk107.2.1.2.2.1.2,(zp false [17,23,29] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨Z273,(zb 28 4 (by decide)),Z273,Z273⟩,⟨(R u92 Z1030 92),(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1586,(zp false [39,57] [40] 1 0 (by decide)),Z1586,Z1586⟩,bk113.1.2.1.1.2.2⟩,⟨⟨Z390,(m.conC 1 (by decide)),Z390,Z390⟩,⟨Z1143,(R (R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u63 63) u126 126),Z1143,Z1143⟩,⟨Z1870,(zp false [5,17,20] [] 0 0 (by decide)),Z1870,Z1870⟩,bk113.2.2.2.1.1⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1251 u96 96) u120 120),(zp false [3,53] [40] 1 0 (by decide)),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2056,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z2056,Z2056⟩,(zu 57 1 [56,59,41] (by decide))⟩⟩,⟨⟨⟨Z158,(zb 11 5 (by decide)),Z158,Z158⟩,⟨Z930,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z930,Z930⟩,⟨Z1467,(zp false [18,57] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨bk109.2.1.1.2.2.2,(zp false [18,23,30] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z309,(zb 33 5 (by decide)),Z309,Z309⟩,⟨Z1076,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1076,Z1076⟩,⟨(R Z1623 u96 96),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R Z1623 u96 96),(R Z1623 u96 96)⟩,bk113.1.2.1.2.2.2⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1161,(R (zp true [28,38,47] [] 0 0 (by decide)) u48 48),Z1161,Z1161⟩,⟨bk109.1.1.2.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R (R (zl 53 1 [55,49,61,37,21] (by decide)) u120 120) u126 126)⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1302,(zp false [6,24] [40] 1 0 (by decide)),Z1302,Z1302⟩,⟨(R Z2099 u120 120),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zu 62 1 [58,54,30] (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z750,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z750,Z750⟩,⟨Z1338,(zp false [9,54] [40] 1 0 (by decide)),Z1338,Z1338⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩⟩,⟨⟨Z192,(zb 18 2 (by decide)),Z192,Z192⟩,⟨Z986,(zp true [14,25,28] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1515,(zp false [24,29] [40] 1 0 (by decide)),Z1515,Z1515⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [23,29,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z349,(zb 42 0 (by decide)),Z349,Z349⟩,⟨Z1107,(zp true [22,28,41] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1771,(zp false [3,18,51] [] 0 0 (by decide)),Z1771,Z1771⟩,bk113.2.1.1.2.2.2⟩,⟨⟨Z500,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),Z500,Z500⟩,⟨Z1189,(R (R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u63 63) u126 126),Z1189,Z1189⟩,⟨Z1990,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z1990,Z1990⟩,(R u56 (zu 55 0 [54,51,39] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 0 5 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R (R Z824 u78 78) u96 96),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R Z1383 u28 28),(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z247,(zb 24 4 (by decide)),Z247,Z247⟩,⟨(R u92 Z1017 92),(R (R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u62 62) u126 126),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(zp false [30,33] [40] 1 0 (by decide)),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨bk113.1.1.1.2.1,(zp false [29,39,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z378 u16 16),(zb 53 5 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1131,(R (zp true [25,28,62] [] 0 0 (by decide)) u63 63),Z1131,Z1131⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(zl 51 1 [50,49,59,35,19] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u56 Z1211 56),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2034,(zp false [9,23,30] [] 0 0 (by decide)),Z2034,Z2034⟩,(m.sepC 56 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 7 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z905,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z905,Z905⟩,⟨(R u92 Z1448 92),(zp false [17,53] [40] 1 0 (by decide)),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨bk45.1.2.2.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z285,(m.conC 5 (by decide)),Z285,Z285⟩,⟨(R u92 Z1035 92),(zp true [19,37,41] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1611,(zp false [53,54] [40] 1 0 (by decide)),Z1611,Z1611⟩,bk49.1.2.1.2.2.2⟩,⟨⟨Z394,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),Z394,Z394⟩,⟨Z1147,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1147,Z1147⟩,⟨Z1877,(zp false [5,17,51] [] 0 0 (by decide)),Z1877,Z1877⟩,bk113.2.1.2.2.2.1⟩,⟨⟨(R u92 Z597 92),(R (zp true [7,25,59] [] 0 0 (by decide)) u60 60),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1255,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Z1255,Z1255⟩,⟨(R u56 Z2068 56),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(zu 57 1 [59,41,25] (by decide))⟩⟩,⟨⟨⟨Z162,(zb 13 3 (by decide)),Z162,Z162⟩,⟨Z934,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z934,Z934⟩,⟨Z1483,(zp false [20,30] [40] 1 0 (by decide)),Z1483,Z1483⟩,⟨bk109.1.2.1.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z320,(zb 35 3 (by decide)),Z320,Z320⟩,⟨Z1090,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1090,Z1090⟩,⟨(R u64 (R u32 Z1634 32) 64),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R u64 (R u32 Z1634 32) 64),(R u64 (R u32 Z1634 32) 64)⟩,bk113.1.2.2.1.2.2⟩,⟨⟨Z459,(R (zp true [19,47] [32] 0 1 (by decide)) u48 48),Z459,Z459⟩,⟨Z1167,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u62 62) u126 126),Z1167,Z1167⟩,⟨Z1943,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Z1943,Z1943⟩,(R u56 (zu 54 0 [55,38,22] (by decide)) 56)⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1307,(zp false [6,51] [40] 1 0 (by decide)),Z1307,Z1307⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk107.2.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z689,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z689,Z689⟩,⟨Z1316,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z1316,Z1316⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩⟩,⟨⟨Z172,(zb 14 3 (by decide)),Z172,Z172⟩,⟨Z959,(R (R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u60 60) u62 62) u78 78) u126 126),Z959,Z959⟩,⟨Z1490,(zp false [20,54] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk45.2.1.2.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z331,(zb 37 4 (by decide)),Z331,Z331⟩,⟨Z1096,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1096,Z1096⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,bk49.2.1.2.1.2.1⟩,⟨⟨Z472,(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),Z472,Z472⟩,⟨Z1177,(zp true [35,37,41] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1961,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z1961,Z1961⟩,(zu 54 1 [62,38,22] (by decide))⟩⟩,⟨⟨⟨Z35,(zl 62 1 [60,58,54,46,30] (by decide)),Z35,Z35⟩,⟨Z758,(R (R (R (zp true [11,59,61] [] 0 0 (by decide)) u60 60) u62 62) u126 126),Z758,Z758⟩,⟨(R u92 Z1346 92),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 20 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z993,(R (zp true [14,26,59] [] 0 0 (by decide)) u60 60),Z993,Z993⟩,⟨(R u32 Z1520 32),(zp false [24,53] [40] 1 0 (by decide)),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2484 u128 128),(zp false [23,53,57] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z356,(m.conC 4 (by decide)),Z356,Z356⟩,⟨Z1112,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1112,Z1112⟩,⟨Z1779,(zp false [3,24,39] [] 0 0 (by decide)),Z1779,Z1779⟩,(R (zl 51 0 [50,49,59,35,19] (by decide)) u60 60)⟩,⟨⟨(R Z508 u78 78),(R (R (R (zp true [59,61] [16] 1 0 (by decide)) u60 60) u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1194,(R (R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u62 62) u126 126),Z1194,Z1194⟩,⟨Z1995,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z1995,Z1995⟩,(R u64 (R u56 (zu 55 0 [53,51,63] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 3 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u92 Z1391 92),(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z261,(zb 26 0 (by decide)),Z261,Z261⟩,⟨(R u92 Z1023 92),(R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u32 Z1573 32),(zp false [33,39] [40] 1 0 (by decide)),(R u32 Z1573 32),(R u32 Z1573 32)⟩,bk113.1.1.2.1.2.2⟩,⟨⟨Z383,(zb 57 2 (by decide)),Z383,Z383⟩,⟨Z1136,(R (zp true [25,37,59] [] 0 0 (by decide)) u60 60),Z1136,Z1136⟩,⟨Z1853,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z1853,Z1853⟩,bk49.2.1.2.2.2.2⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u60 60) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u56 (R u32 Z1219 32) 56),(zp false [3,24] [40] 1 0 (by decide)),(R u56 (R u32 Z1219 32) 56),(R u56 (R u32 Z1219 32) 56)⟩,⟨Z2046,(zp false [9,29,30] [] 0 0 (by decide)),Z2046,Z2046⟩,bk113.2.2.2.2.2.2⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 9 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z921,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z921,Z921⟩,⟨(R u92 Z1459 92),(zp false [18,29] [40] 1 0 (by decide)),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨bk45.2.1.1.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨(R Z295 u78 78),(zb 31 4 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1064,(R (R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u63 63) u126 126),Z1064,Z1064⟩,⟨Z1616,(zp false [3,5,23] [] 0 0 (by decide)),Z1616,Z1616⟩,bk49.1.2.2.1.2.2⟩,⟨⟨Z399,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),Z399,Z399⟩,⟨Z1152,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1152,Z1152⟩,⟨Z1885,(zp false [5,20,53] [] 0 0 (by decide)),Z1885,Z1885⟩,(R (zl 53 0 [52,49,61,37,21] (by decide)) u62 62)⟩,⟨⟨(R u92 Z607 92),(R (zp true [7,28,62] [] 0 0 (by decide)) u63 63),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1276,(zp false [5,51] [40] 1 0 (by decide)),Z1276,Z1276⟩,⟨Z2082,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z2082,Z2082⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,bk109.2.2.2.2.2.2,bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z695 u16 16),(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1326,(zp false [9,23] [40] 1 0 (by decide)),Z1326,Z1326⟩,⟨Z2177,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩⟩,⟨⟨Z184,(zb 17 1 (by decide)),Z184,Z184⟩,⟨Z971,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z971,Z971⟩,⟨Z1500,(zp false [23,33] [40] 1 0 (by decide)),Z1500,Z1500⟩,⟨bk109.2.1.2.2.2.2,(zp false [20,39,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z335,(zb 38 4 (by decide)),Z335,Z335⟩,⟨Z1100,(zp true [22,25,28] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1731,(zp false [3,17,23] [] 0 0 (by decide)),Z1731,Z1731⟩,bk113.2.1.2.1.2.2⟩,⟨⟨Z480,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z480,Z480⟩,⟨Z1181,(R (R (R (zp true [35,59,61] [] 0 0 (by decide)) u60 60) u62 62) u126 126),Z1181,Z1181⟩,⟨Z1967,(zp false [6,18,29] [] 0 0 (by decide)),Z1967,Z1967⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z774,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z774,Z774⟩,⟨Z1353,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1353,Z1353⟩,⟨bk107.2.1.1.1.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 20 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1001,(R (zp true [14,28,59] [] 0 0 (by decide)) u60 60),Z1001,Z1001⟩,⟨Z1527,(zp false [29,30] [40] 1 0 (by decide)),Z1527,Z1527⟩,⟨bk49.1.1.1.2.2.1,(zp false [24,29,54] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z363,(zb 48 2 (by decide)),Z363,Z363⟩,⟨Z1122,(R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u63 63) u126 126),Z1122,Z1122⟩,⟨Z1784,(zp false [3,29,51] [] 0 0 (by decide)),Z1784,Z1784⟩,(zu 51 1 [49,59,35] (by decide))⟩,⟨⟨Z512,(zp true [7,11,19] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1198,(R (R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u60 60) u63 63),Z1198,Z1198⟩,⟨Z2020,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z2020,Z2020⟩,(R u64 (R u56 (zu 55 0 [53,63,23] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 5 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1397,(zp false [17,20] [40] 1 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.2.1.1,(zp false [17,20,23] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z269,(zb 28 0 (by decide)),Z269,Z269⟩,⟨Z1027,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1027,Z1027⟩,⟨(R u32 Z1578 32),(zp false [33,57] [40] 1 0 (by decide)),(R u32 Z1578 32),(R u32 Z1578 32)⟩,bk113.1.2.1.1.1⟩,⟨⟨Z387,(m.conC 2 (by decide)),Z387,Z387⟩,⟨Z1140,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1140,Z1140⟩,⟨Z1862,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z1862,Z1862⟩,bk113.2.2.1.1.2.2⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,19,47] [] 0 0 (by decide)) u48 48),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1239,(zp false [3,39] [40] 0 0 (by decide)),Z1239,Z1239⟩,⟨(R u56 Z2052 56),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R (zl 57 0 [56,59,49,41,25] (by decide)) u60 60)⟩⟩,⟨⟨⟨Z141,(zb 11 2 (by decide)),Z141,Z141⟩,⟨Z926,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z926,Z926⟩,⟨(R (R u92 Z1464 92) u96 96),(zp false [18,51] [40] 1 0 (by decide)),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨bk109.1.2.2.2.1,(zp false [18,20,23] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z300,(zb 33 2 (by decide)),Z300,Z300⟩,⟨Z1070,(zp true [21,25,41] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨(R Z1620 u96 96),(zp false [3,6,23] [] 0 0 (by decide)),(R Z1620 u96 96),(R Z1620 u96 96)⟩,bk49.1.2.1.1.2.2⟩,⟨⟨bk1.2.2.2.2.2.1,(R (R (R (zp true [13,61] [32] 0 0 (by decide)) u62 62) u78 78) u126 126),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1158,(zp true [28,35,41] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1889,(zp false [5,29,30] [] 0 0 (by decide)),Z1889,Z1889⟩,(R (R (zl 53 1 [52,55,49,61,21] (by decide)) u120 120) u126 126)⟩,⟨⟨Z613,(zp true [7,37,38] [] 0 0 (by decide)),Z613,Z613⟩,⟨Z1286,(zp false [6,17] [40] 1 0 (by decide)),Z1286,Z1286⟩,⟨Z2090,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),Z2090,Z2090⟩,bk43.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,bk109.2.2.1.2.1,bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z747 u16 16),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1335 92),(zp false [9,33] [40] 1 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2204,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩⟩,⟨⟨Z189,(zb 17 5 (by decide)),Z189,Z189⟩,⟨Z983,(zp true [14,22,38] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1507,(zp false [23,53] [40] 1 0 (by decide)),Z1507,Z1507⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [23,29,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z346,(zb 41 2 (by decide)),Z346,Z346⟩,⟨Z1104,(R (zp true [22,26,59] [] 0 0 (by decide)) u60 60),Z1104,Z1104⟩,⟨Z1755,(zp false [3,18,23] [] 0 0 (by decide)),Z1755,Z1755⟩,bk113.2.1.1.2.2.1⟩,⟨⟨Z488,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),Z488,Z488⟩,⟨Z1185,(R (R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u62 62) u126 126),Z1185,Z1185⟩,⟨Z1982,(zp false [6,29,30] [] 0 0 (by decide)),Z1982,Z1982⟩,(R u56 (zu 55 0 [54,53,39] (by decide)) 56)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z810,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z810,Z810⟩,⟨Z1374,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),Z1374,Z1374⟩,⟨bk107.1.2.2.1.1,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 24 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1011 u28 28),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1550,(zp false [29,53] [40] 1 0 (by decide)),Z1550,Z1550⟩,⟨bk49.1.1.2.2.2.1,(zp false [29,30,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z372,(zb 53 0 (by decide)),Z372,Z372⟩,⟨Z1127,(R (zp true [25,28,47] [] 0 0 (by decide)) u48 48),Z1127,Z1127⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,39,53] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120)⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u32 Z1206 32),(zp false [3,5] [40] 1 0 (by decide)),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2028,(zp false [9,18,29] [] 0 0 (by decide)),Z2028,Z2028⟩,(R u56 (zu 55 0 [51,39,23] (by decide)) 56)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 6 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z883,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨(R u92 Z1442 92),(zp false [17,33] [40] 1 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.2.1.1.2.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨Z276,(zb 29 0 (by decide)),Z276,Z276⟩,⟨Z1031,(R (zp true [19,28,62] [] 0 0 (by decide)) u63 63),Z1031,Z1031⟩,⟨Z1589,(zp false [51,53] [40] 1 0 (by decide)),Z1589,Z1589⟩,bk113.1.1.1.1.1⟩,⟨⟨Z391,(m.conC 7 (by decide)),Z391,Z391⟩,⟨Z1144,(zp true [26,28,37] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z1873,(zp false [5,17,23] [] 0 0 (by decide)),Z1873,Z1873⟩,bk113.2.2.1.2.2.2⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [7,22,47] [] 0 0 (by decide)) u48 48),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R Z1252 u96 96) u120 120),(zp false [3,54] [40] 1 0 (by decide)),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨(R u56 Z2059 56),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(zu 57 1 [56,59,25] (by decide))⟩⟩,⟨⟨⟨Z159,(zb 13 0 (by decide)),Z159,Z159⟩,⟨Z931,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z931,Z931⟩,⟨Z1468,(zp false [20,23] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.1.2.2.2,(zp false [18,23,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z310,(zb 35 0 (by decide)),Z310,Z310⟩,⟨Z1077,(R (zp true [21,28,62] [] 0 0 (by decide)) u63 63),Z1077,Z1077⟩,⟨Z1624,(zp false [3,9,29] [] 0 0 (by decide)),Z1624,Z1624⟩,bk113.1.2.1.2.2.1⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [19,22] [32] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1162,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1162,Z1162⟩,⟨bk109.1.1.2.1.2,(zp false [5,30,53] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(m.sepC 54 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u48 48) u62 62) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1304,(zp false [6,29] [40] 1 0 (by decide)),Z1304,Z1304⟩,⟨(R Z2100 u120 120),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z752,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z752,Z752⟩,⟨Z1341,(zp false [9,57] [40] 1 0 (by decide)),Z1341,Z1341⟩,⟨bk43.2.1.1.1.1,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩⟩,⟨⟨Z193,(zb 18 3 (by decide)),Z193,Z193⟩,⟨Z988,(R (zp true [14,25,47] [] 0 0 (by decide)) u48 48),Z988,Z988⟩,⟨Z1516,(zp false [24,30] [40] 1 0 (by decide)),Z1516,Z1516⟩,⟨Z2476,(zp false [23,29,54] [] 0 0 (by decide)),Z2476,Z2476⟩⟩,⟨⟨Z350,(zb 42 2 (by decide)),Z350,Z350⟩,⟨Z1108,(R (zp true [22,28,47] [] 0 0 (by decide)) u48 48),Z1108,Z1108⟩,⟨Z1772,(zp false [3,20,39] [] 0 0 (by decide)),Z1772,Z1772⟩,bk113.2.1.1.1.2.1⟩,⟨⟨Z501,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z501,Z501⟩,⟨Z1190,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1190,Z1190⟩,⟨Z1991,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z1991,Z1991⟩,(R u56 (zu 55 0 [54,51,23] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R (R Z826 u78 78) u96 96),(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R Z1385 u28 28),(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2241 107),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z255,(zb 24 5 (by decide)),Z255,Z255⟩,⟨Z1018,(R (R (R (zp true [14,59,61] [] 0 0 (by decide)) u60 60) u62 62) u126 126),Z1018,Z1018⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(zp false [30,51] [40] 1 0 (by decide)),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨bk113.1.1.1.2.2.1,(zp false [29,39,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R Z379 u16 16),(m.conC 3 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1132,(zp true [25,35,37] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1833,(zp false [5,6,23] [] 0 0 (by decide)),Z1833,Z1833⟩,(R (zl 51 1 [50,55,59,35,19] (by decide)) u120 120)⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u56 Z1214 56),(zp false [3,17] [40] 1 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2038,(zp false [9,23,51] [] 0 0 (by decide)),Z2038,Z2038⟩,bk49.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 7 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z906,(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z906,Z906⟩,⟨(R u92 Z1449 92),(zp false [17,54] [40] 1 0 (by decide)),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨bk45.2.1.1.1.1,(zp false [17,29,30] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z286,(zb 31 0 (by decide)),Z286,Z286⟩,⟨Z1038,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1038,Z1038⟩,⟨Z1612,(zp false [53,57] [40] 1 0 (by decide)),Z1612,Z1612⟩,bk49.1.2.2.1.1⟩,⟨⟨Z395,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),Z395,Z395⟩,⟨Z1148,(R (zp true [26,28,62] [] 0 0 (by decide)) u63 63),Z1148,Z1148⟩,⟨Z1879,(zp false [5,17,53] [] 0 0 (by decide)),Z1879,Z1879⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨(R u92 Z599 92),(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1261,(zp false [5,20] [40] 1 0 (by decide)),Z1261,Z1261⟩,⟨Z2076,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z2076,Z2076⟩,(zu 57 1 [49,41,25] (by decide))⟩⟩,⟨⟨⟨Z164,(zb 13 4 (by decide)),Z164,Z164⟩,⟨Z936,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u60 60) u78 78),Z936,Z936⟩,⟨Z1484,(zp false [20,33] [40] 1 0 (by decide)),Z1484,Z1484⟩,⟨bk109.1.2.1.1.2,(zp false [18,29,54] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z321,(zb 35 5 (by decide)),Z321,Z321⟩,⟨Z1091,(zp true [21,37,41] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨(R u64 (R u32 Z1640 32) 64),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u64 (R u32 Z1640 32) 64),(R u64 (R u32 Z1640 32) 64)⟩,bk113.2.1.1.1.1⟩,⟨⟨Z460,(zp true [21,37] [16] 1 0 (by decide)),Z460,Z460⟩,⟨Z1170,(R (R (R (zp true [28,59,61] [] 0 0 (by decide)) u60 60) u62 62) u126 126),Z1170,Z1170⟩,⟨Z1950,(zp false [6,9,23] [] 0 0 (by decide)),Z1950,Z1950⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1312,(zp false [6,53] [40] 1 0 (by decide)),Z1312,Z1312⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,bk107.2.2.1.2.2.1⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
