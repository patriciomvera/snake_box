import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s28017 : Store4 := (node (node (node (node (node (node (lf 9733) (lf 218465) (lf 8317828309491754) (lf 9733)) (node (lf 5372023466279846922) (lf 12802240574488) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8177644761352328) (lf 15417615608878) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65393383) (lf 7327988395808776) (lf 65393383) (lf 65393383))) (node (node (lf 3938827) (lf 27423184924) (lf 3938827) (lf 3938827)) (node (lf 7664323093) (lf 12531118139420) (lf 7664323093) (lf 7664323093)) (node (lf 54894281) (lf 8950873744513078) (lf 54894281) (lf 54894281)) (node (lf 126583) (lf 13490529011724) (lf 126583) (lf 126583))) (node (node (lf 4973805503337735172) (lf 30115938350) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 8471209515) (lf 13765120646174) (lf 8471209515) (lf 8471209515)) (node (lf 23368217) (lf 15346490689544) (lf 23368217) (lf 23368217)) (node (lf 199555) (lf 15964432289812) (lf 199555) (lf 199555))) (node (node (lf 81439) (lf 17072537792608) (lf 81439) (lf 81439)) (node (lf 34275686047) (lf 14045636759592) (lf 34275686047) (lf 34275686047)) (node (lf 15491736383648) (lf 16247770109988) (lf 15491736383648) (lf 15491736383648)) (node (lf 208179) (lf 16792827258940) (lf 208179) (lf 208179)))) (node (node (node (lf 83603) (lf 214393) (lf 16792815695928) (lf 83603)) (node (lf 14641547789) (lf 8950594840072216) (lf 14641547789) (lf 14641547789)) (node (lf 14651005509) (lf 15421642156078) (lf 14651005509) (lf 14651005509)) (node (lf 62772907) (lf 6696318960945160) (lf 62772907) (lf 62772907))) (node (node (lf 4830535840238408708) (lf 26213908510) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 32932981397) (lf 17066889341980) (lf 32932981397) (lf 32932981397)) (node (lf 108227) (lf 8740317803096122) (lf 108227) (lf 108227)) (node (lf 16271069753) (lf 6626363069977612) (lf 16271069753) (lf 16271069753))) (node (node (lf 8139287) (lf 14044993460278) (lf 8139287) (lf 8139287)) (node (lf 8809175004828826) (lf 7471889933956126) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 48667) (lf 28356669452) (lf 48667) (lf 48667)) (node (lf 199949) (lf 7331288541329428) (lf 199949) (lf 199949))) (node (node (lf 59064991) (lf 17062862796824) (lf 59064991) (lf 59064991)) (node (lf 104131) (lf 24979725356) (lf 104131) (lf 104131)) (node (lf 124647) (lf 14527771484202) (lf 124647) (lf 124647)) (node (lf 213313) (lf 6626916047021092) (lf 213313) (lf 213313)))) (node (node (node (lf 51712645) (lf 26212326424) (lf 8387374836385852) (lf 51712645)) (node (lf 7395894803) (lf 12528165338140) (lf 7395894803) (lf 7395894803)) (node (lf 8318658068976836) (lf 14180391878708) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 66969295) (lf 15961199505416) (lf 66969295) (lf 66969295))) (node (node (lf 73357) (lf 26220194856) (lf 73357) (lf 73357)) (node (lf 25683650215) (lf 14183076237340) (lf 25683650215) (lf 25683650215)) (node (lf 45639) (lf 15420836846656) (lf 45639) (lf 45639)) (node (lf 65922747) (lf 8316587332369420) (lf 65922747) (lf 65922747))) (node (node (lf 9857674860046344) (lf 26894700608) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16017965) (lf 8951420279105566) (lf 16017965) (lf 16017965)) (node (lf 128715) (lf 16385203297294) (lf 128715) (lf 128715)) (node (lf 215325) (lf 16789606033444) (lf 215325) (lf 215325))) (node (node (lf 24202527876) (lf 13764315336728) (lf 24202527876) (lf 24202527876)) (node (lf 8036082504795268) (lf 24981304364) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30722597) (lf 28371355704) (lf 30722597) (lf 30722597)) (node (lf 216397) (lf 8176265381054500) (lf 216397) (lf 216397)))) (node (node (node (lf 52240007) (lf 17068642594840) (lf 52240007) (lf 52240007)) (node (lf 8527424074368146) (lf 34124353564) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 8389164252632262) (lf 7049680686969910) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 31779381) (lf 8317823746088968) (lf 31779381) (lf 31779381))) (node (node (lf 6040083) (lf 27423184940) (lf 6040083) (lf 6040083)) (node (lf 16255315481) (lf 21217955870) (lf 16255315481) (lf 16255315481)) (node (lf 108183) (lf 8951426453121100) (lf 108183) (lf 108183)) (node (lf 17557085609182) (lf 6697281838933006) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 15481371) (lf 17069324955720) (lf 15481371) (lf 15481371)) (node (lf 17062723127) (lf 15417347172392) (lf 17062723127) (lf 17062723127)) (node (lf 59095757) (lf 25274924604) (lf 59095757) (lf 59095757)) (node (lf 200999) (lf 16790411339818) (lf 200999) (lf 200999))) (node (node (lf 15829951136902) (lf 17062862806040) (lf 15829951136902) (lf 15829951136902)) (node (lf 14114132549) (lf 15420836846636) (lf 14114132549) (lf 14114132549)) (node (lf 62771943) (lf 16247776925758) (lf 62771943) (lf 62771943)) (node (lf 210263) (lf 8316453383075878) (lf 210263) (lf 210263))))) (node (node (node (node (lf 69253) (lf 199017) (lf 16791473516594) (lf 69253)) (node (lf 31455794850) (lf 8738526533284888) (lf 31455794850) (lf 31455794850)) (node (lf 20748875) (lf 17067426214958) (lf 20748875) (lf 20748875)) (node (lf 33481411273) (lf 11015016163336) (lf 33481411273) (lf 33481411273))) (node (node (lf 40704651) (lf 28496930844) (lf 40704651) (lf 40704651)) (node (lf 15719492133) (lf 14042952394780) (lf 15719492133) (lf 15719492133)) (node (lf 30253882057) (lf 8741141899952182) (lf 30253882057) (lf 30253882057)) (node (lf 66974455) (lf 16376747056140) (lf 66974455) (lf 66974455))) (node (node (lf 28628560531) (lf 24201953332) (lf 28628560531) (lf 28628560531)) (node (lf 5660817894048289818) (lf 6415946446563358) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 65385173) (lf 14525078206472) (lf 65385173) (lf 65385173)) (node (lf 205711) (lf 11289873106964) (lf 205711) (lf 205711))) (node (node (lf 10069198377856014) (lf 17488084270200) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17480431529118) (lf 14595931543592) (lf 17480431529118) (lf 17480431529118)) (node (lf 51779) (lf 14525086070822) (lf 51779) (lf 51779)) (node (lf 213303) (lf 16248977021032) (lf 213303) (lf 213303)))) (node (node (node (lf 3412485) (lf 201607) (lf 16243326221368) (lf 3412485)) (node (lf 6319525391) (lf 7895475986406424) (lf 6319525391) (lf 6319525391)) (node (lf 5984586550283113540) (lf 17484844941358) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 121453) (lf 6626087655197704) (lf 121453) (lf 121453))) (node (node (lf 73231) (lf 14044987168798) (lf 73231) (lf 73231)) (node (lf 16792832795796) (lf 14593515615260) (lf 16792832795796) (lf 16792832795796)) (node (lf 15725791765) (lf 14045636759616) (lf 15725791765) (lf 15725791765)) (node (lf 17144231350488) (lf 8315212942824460) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 41759383) (lf 17068650459190) (lf 41759383) (lf 41759383)) (node (lf 8740173341) (lf 13765120655390) (lf 8740173341) (lf 8740173341)) (node (lf 63003) (lf 14526153000972) (lf 63003) (lf 63003)) (node (lf 208143) (lf 7331838297147412) (lf 208143) (lf 208143))) (node (node (lf 20003) (lf 6344065068055576) (lf 20003) (lf 20003)) (node (lf 5840188786643076100) (lf 27669322796) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120483) (lf 16383600024618) (lf 120483) (lf 120483)) (node (lf 222127) (lf 14315683868708) (lf 222127) (lf 222127)))) (node (node (node (lf 43330181) (lf 21917368344) (lf 8389848737566780) (lf 43330181)) (node (lf 5516420955310679586) (lf 14177439071260) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 8318657665534092) (lf 17478939344948) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 122577) (lf 7331286930716680) (lf 122577) (lf 122577))) (node (node (lf 54870671) (lf 51150888) (lf 54870671) (lf 54870671)) (node (lf 16929599868054) (lf 14595931543580) (lf 16929599868054) (lf 16929599868054)) (node (lf 42519) (lf 17070915889216) (lf 42519) (lf 42519)) (node (lf 32303677) (lf 11291506264078) (lf 32303677) (lf 32303677))) (node (node (lf 9857679021582344) (lf 27700010048) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 49640628) (lf 24172845096) (lf 49640628) (lf 49640628)) (node (lf 113245) (lf 14525081352212) (lf 113245) (lf 113245)) (node (lf 210207) (lf 13079022697510) (lf 210207) (lf 210207))) (node (node (lf 15692243223684) (lf 17475181236248) (lf 15692243223684) (lf 15692243223684)) (node (lf 20746823) (lf 27400372268) (lf 20746823) (lf 20746823)) (node (lf 61196997) (lf 31733897272) (lf 61196997) (lf 61196997)) (node (lf 216399) (lf 6626366559638566) (lf 216399) (lf 216399)))) (node (node (node (lf 70153) (lf 26213891100) (lf 70153) (lf 70153)) (node (lf 7664330277) (lf 30089959452) (lf 7664330277) (lf 7664330277)) (node (lf 8389164117101710) (lf 8949636793922614) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 33484564149) (lf 11014211902476) (lf 33484564149) (lf 33484564149))) (node (node (lf 47000211) (lf 28496930860) (lf 47000211) (lf 47000211)) (node (lf 7664325145) (lf 15414394376222) (lf 7664325145) (lf 7664325145)) (node (lf 126663) (lf 7895895551027278) (lf 126663) (lf 126663)) (node (lf 8989227831901374) (lf 6909075267811342) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 49102491) (lf 14595960645708) (lf 49102491) (lf 49102491)) (node (lf 8471211567) (lf 17479207775272) (lf 8471211567) (lf 8471211567)) (node (lf 48719) (lf 29985161296) (lf 48719) (lf 48719)) (node (lf 197931) (lf 16791485081650) (lf 197931) (lf 197931))) (node (node (lf 7661178377) (lf 7260370577680408) (lf 7661178377) (lf 7661178377)) (node (lf 5912387943877872708) (lf 17070915889196) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62770887) (lf 16246171031632) (lf 62770887) (lf 62770887)) (node (lf 221527) (lf 6626916852327466) (lf 221527) (lf 221527))))) (node (node (node (node (lf 99973) (lf 205711) (lf 8386823738390578) (lf 99973)) (node (lf 8199099941) (lf 14176633782296) (lf 8199099941) (lf 8199099941)) (node (lf 53843595) (lf 27669332014) (lf 53843595) (lf 53843595)) (node (lf 29153899) (lf 21510516744) (lf 29153899) (lf 29153899))) (node (node (lf 44899979) (lf 33337176092) (lf 44899979) (lf 44899979)) (node (lf 25414690469) (lf 17066620905500) (lf 25414690469) (lf 25414690469)) (node (lf 59089613) (lf 14043757707322) (lf 59089613) (lf 59089613)) (node (lf 64874167) (lf 11288799365132) (lf 64874167) (lf 64874167))) (node (node (lf 28635900549) (lf 17066620905507) (lf 28635900549) (lf 28635900549)) (node (lf 25416263339) (lf 7893690085304350) (lf 25416263339) (lf 25416263339)) (node (lf 59093657) (lf 16246152157192) (lf 59093657) (lf 59093657)) (node (lf 209815) (lf 12251945788436) (lf 209815) (lf 209815))) (node (node (lf 25677872783) (lf 12389920552984) (lf 25677872783) (lf 25677872783)) (node (lf 8740698681) (lf 15421642156072) (lf 8740698681) (lf 8740698681)) (node (lf 58947) (lf 16247770634278) (lf 58947) (lf 58947)) (node (lf 210235) (lf 6696460157996068) (lf 210235) (lf 210235)))) (node (node (node (lf 5511685) (lf 215421) (lf 16799258171448) (lf 5511685)) (node (lf 8468057615) (lf 8740313239693336) (lf 8468057615) (lf 8468057615)) (node (lf 31863445189) (lf 7190143030029364) (lf 31863445189) (lf 31863445189)) (node (lf 31871060172) (lf 6626362533106696) (lf 31871060172) (lf 31871060172))) (node (node (lf 9505146761122822) (lf 15415081746462) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 8470687283) (lf 26862452764) (lf 8470687283) (lf 8470687283)) (node (lf 6128982939130169364) (lf 17069305270336) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 33484820696) (lf 14312462643212) (lf 33484820696) (lf 33484820696))) (node (node (lf 48049811) (lf 13770116599866) (lf 48049811) (lf 48049811)) (node (lf 8202770973) (lf 15414394388510) (lf 8202770973) (lf 8202770973)) (node (lf 113355) (lf 16385202773004) (lf 113355) (lf 113355)) (node (lf 211225) (lf 12254120535076) (lf 211225) (lf 211225))) (node (node (lf 85667) (lf 7469964983286808) (lf 85667) (lf 85667)) (node (lf 30789702341) (lf 34124356652) (lf 30789702341) (lf 30789702341)) (node (lf 117349) (lf 14525089216562) (lf 117349) (lf 117349)) (node (lf 204101) (lf 6909078220601380) (lf 204101) (lf 204101)))) (node (node (node (lf 69127) (lf 13770107686936) (lf 7331843934292030) (lf 69127)) (node (lf 24609384083) (lf 17475986537500) (lf 24609384083) (lf 24609384083)) (node (lf 14918915599) (lf 7895479744502836) (lf 14918915599) (lf 14918915599)) (node (lf 32005804240) (lf 8597924335351816) (lf 32005804240) (lf 32005804240))) (node (node (lf 82573) (lf 34142485544) (lf 82573) (lf 82573)) (node (lf 7664855593) (lf 15420836846620) (lf 7664855593) (lf 7664855593)) (node (lf 6165082517612825622) (lf 17488066179136) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 30726717) (lf 16239308625934) (lf 30726717) (lf 30726717))) (node (node (lf 11015690987656) (lf 30115938368) (lf 11015690987656) (lf 11015690987656)) (node (lf 96948) (lf 30089959464) (lf 96948) (lf 96948)) (node (lf 25475613) (lf 16795911120916) (lf 25475613) (lf 25475613)) (node (lf 218399) (lf 12254925841450) (lf 218399) (lf 218399))) (node (node (lf 5299825134215644166) (lf 14176633772056) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 60661447) (lf 33317486636) (lf 60661447) (lf 60661447)) (node (lf 62245541) (lf 15971287879740) (lf 62245541) (lf 62245541)) (node (lf 203089) (lf 14315952304166) (lf 203089) (lf 203089)))) (node (node (node (lf 9293627404848132) (lf 24201947164) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 8201201173) (lf 24441805852) (lf 8201201173) (lf 8201201173)) (node (lf 13040393801) (lf 14592978747446) (lf 13040393801) (lf 13040393801)) (node (lf 33484548789) (lf 11015017211916) (lf 33484548789) (lf 33484548789))) (node (node (lf 11415071251) (lf 33337176108) (lf 11415071251) (lf 11415071251)) (node (lf 16257413673) (lf 21223200798) (lf 16257413673) (lf 16257413673)) (node (lf 111193) (lf 8741145926484052) (lf 111193) (lf 111193)) (node (lf 33354337) (lf 8386956345506830) (lf 33354337) (lf 33354337))) (node (node (lf 3899402765) (lf 14596229081166) (lf 3899402765) (lf 3899402765)) (node (lf 17062196783) (lf 17479744648232) (lf 17062196783) (lf 17062196783)) (node (lf 114383) (lf 32002359406) (lf 114383) (lf 114383)) (node (lf 216365) (lf 31717382200) (lf 216365) (lf 216365))) (node (node (lf 14107824677) (lf 8949220450527256) (lf 14107824677) (lf 14107824677)) (node (lf 5912387943877871624) (lf 17488066179116) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 8671741968485542) (lf 16386966215788) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 217435) (lf 6697972791801898) (lf 217435) (lf 217435))))) (node (node (node (node (lf 99975) (lf 205173) (lf 14318905096248) (lf 99975)) (node (lf 14645746219) (lf 17475181248536) (lf 14645746219) (lf 14645746219)) (node (lf 105037) (lf 34124365870) (lf 105037) (lf 105037)) (node (lf 65919723) (lf 16239307053064) (lf 65919723) (lf 65919723))) (node (node (lf 72205) (lf 26213896222) (lf 72205) (lf 72205)) (node (lf 32930883237) (lf 13768341875740) (lf 32930883237) (lf 32930883237)) (node (lf 107209) (lf 17067426218042) (lf 107209) (lf 107209)) (node (lf 8953906156129462) (lf 8174063136557068) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 7471476828873860) (lf 13425310200886) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 25145726619) (lf 7893827524258846) (lf 25145726619) (lf 25145726619)) (node (lf 48733) (lf 15346491738124) (lf 48733) (lf 48733)) (node (lf 200969) (lf 14313536385044) (lf 200969) (lf 200969))) (node (node (lf 7824008820894862) (lf 14039194286104) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 21998972991544) (lf 17484844941352) (lf 21998972991544) (lf 21998972991544)) (node (lf 124645) (lf 15349720840234) (lf 124645) (lf 124645)) (node (lf 220475) (lf 7330053738222628) (lf 220475) (lf 220475)))) (node (node (node (lf 18098693) (lf 219519) (lf 8598068753628220) (lf 18098693)) (node (lf 10633247847109646) (lf 8953893374980120) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 31867640517) (lf 7894105354957876) (lf 31867640517) (lf 31867640517)) (node (lf 66969323) (lf 7330599735944200) (lf 66969323) (lf 66969323))) (node (node (lf 54337159) (lf 42752040) (lf 54337159) (lf 54337159)) (node (lf 15986353703) (lf 30089969692) (lf 15986353703) (lf 15986353703)) (node (lf 8600134121530516) (lf 15420568410176) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 63035) (lf 7331287467587596) (lf 63035) (lf 63035))) (node (node (lf 6414433838244998) (lf 15418170064954) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 17070645) (lf 7473126884546590) (lf 17070645) (lf 17070645)) (node (lf 114331) (lf 29967806478) (lf 114331) (lf 114331)) (node (lf 218393) (lf 14315704852516) (lf 218393) (lf 218393))) (node (node (lf 7125357093) (lf 20412649496) (lf 7125357093) (lf 7125357093)) (node (lf 30788651653) (lf 17066620905516) (lf 30788651653) (lf 30788651653)) (node (lf 27576869) (lf 16795918985266) (lf 27576869) (lf 27576869)) (node (lf 214345) (lf 8386821859342372) (lf 214345) (lf 214345)))) (node (node (node (lf 37556871) (lf 14182424550424) (lf 8390123883911230) (lf 37556871)) (node (lf 32664022707) (lf 16797724) (lf 32664022707) (lf 32664022707)) (node (lf 6020685853485730830) (lf 8951423231895604) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 65922739) (lf 7331836686534664) (lf 65922739) (lf 65922739))) (node (node (lf 107145) (lf 42762284) (lf 107145) (lf 107145)) (node (lf 8739122713) (lf 17483234322460) (lf 8739122713) (lf 8739122713)) (node (lf 126681) (lf 8952250549977160) (lf 126681) (lf 126681)) (node (lf 6885977045520137278) (lf 6626088460504078) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 14864921996424) (lf 34142485568) (lf 14864921996424) (lf 14864921996424)) (node (lf 8740697631) (lf 16800808) (lf 8740697631) (lf 8740697631)) (node (lf 47693) (lf 29975199786) (lf 47693) (lf 47693)) (node (lf 204069) (lf 13491876431914) (lf 204069) (lf 204069))) (node (node (lf 24471487622) (lf 12389920562200) (lf 24471487622) (lf 24471487622)) (node (lf 14112034373) (lf 17481623703596) (lf 14112034373) (lf 14112034373)) (node (lf 118375) (lf 16792815707708) (lf 118375) (lf 118375)) (node (lf 214357) (lf 6697972254930982) (lf 214357) (lf 214357)))) (node (node (node (lf 40178309) (lf 26221245468) (lf 40178309) (lf 40178309)) (node (lf 15717393941) (lf 28476202012) (lf 15717393941) (lf 15717393941)) (node (lf 30253883085) (lf 7191380249055286) (lf 30253883085) (lf 30253883085)) (node (lf 17075377121460) (lf 11703822603276) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 11415071237) (lf 42762286) (lf 11415071237) (lf 11415071237)) (node (lf 95803) (lf 12390725868574) (lf 95803) (lf 95803)) (node (lf 23374361) (lf 58540115) (lf 23374361) (lf 23374361)) (node (lf 62017) (lf 12253580518420) (lf 62017) (lf 62017))) (node (node (lf 9998691925767188) (lf 15421659725908) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 17062194719) (lf 28476211240) (lf 17062194719) (lf 17062194719)) (node (lf 12391577405141072) (lf 14525085546532) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 197939) (lf 14318926078012) (lf 197939) (lf 197939))) (node (node (lf 87595) (lf 7190139271932952) (lf 87595) (lf 87595)) (node (lf 31325522569) (lf 17066620905518) (lf 31325522569) (lf 31325522569)) (node (lf 12674634408839208) (lf 11013942417416) (lf 12674634408839208) (lf 12674634408839208)) (node (lf 211297) (lf 8316453919946794) (lf 211297) (lf 211297)))))) (node (node (node (node (node (lf 5639) (lf 220075) (lf 8319477576945706) (lf 5639)) (node (lf 5372024290913567754) (lf 7049676660438040) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8177645701663880) (lf 17066889341998) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33481412297) (lf 8313150821636104) (lf 33481412297) (lf 33481412297))) (node (node (lf 11278859) (lf 27431573532) (lf 11278859) (lf 11278859)) (node (lf 15718443557) (lf 12805997094940) (lf 15718443557) (lf 15718443557)) (node (lf 59089615) (lf 7895480012938294) (lf 59089615) (lf 59089615)) (node (lf 31780407) (lf 14315162738700) (lf 31780407) (lf 31780407))) (node (node (lf 4974933052512019460) (lf 33337176110) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 5658706694147429402) (lf 15414394379294) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 31765017) (lf 15346759126024) (lf 31765017) (lf 31765017)) (node (lf 199939) (lf 16239310198804) (lf 199939) (lf 199939))) (node (node (lf 10069194215795726) (lf 17072546181216) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 34275683999) (lf 14183076237352) (lf 34275683999) (lf 34275683999)) (node (lf 15491736379552) (lf 16385209064484) (lf 15491736379552) (lf 15491736379552)) (node (lf 214325) (lf 16244145182788) (lf 214325) (lf 214325)))) (node (node (node (lf 99987) (lf 215971) (lf 13494536666168) (lf 99987)) (node (lf 14645746189) (lf 7473126079240216) (lf 14645746189) (lf 14645746189)) (node (lf 10891856397) (lf 17070915889198) (lf 10891856397) (lf 10891856397)) (node (lf 65918635) (lf 6907425195051016) (lf 65918635) (lf 65918635))) (node (node (lf 53811851) (lf 13765814292510) (lf 53811851) (lf 53811851)) (node (lf 32930876053) (lf 17479207775260) (lf 32930876053) (lf 32930876053)) (node (lf 124627) (lf 8741142436823098) (lf 124627) (lf 124627)) (node (lf 31773241) (lf 6696731814679564) (lf 31773241) (lf 31773241))) (node (node (lf 14430743) (lf 14182432414774) (lf 14430743) (lf 14430743)) (node (lf 8809037429298330) (lf 7894102402167838) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 42571) (lf 14525079255052) (lf 42571) (lf 42571)) (node (lf 203021) (lf 8175713477752852) (lf 203021) (lf 203021))) (node (node (lf 59064985) (lf 17475181230104) (lf 59064985) (lf 59064985)) (node (lf 100933) (lf 16800812) (lf 100933) (lf 100933)) (node (lf 118467) (lf 15971283161130) (lf 118467) (lf 118467)) (node (lf 215361) (lf 8597240898675748) (lf 215361) (lf 215361)))) (node (node (node (lf 39131781) (lf 12528862129176) (lf 8177093236006972) (lf 39131781)) (node (lf 7933290003) (lf 21223193628) (lf 7933290003) (lf 7933290003)) (node (lf 7754883078391948) (lf 14592710311988) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 17486886587598) (lf 16236078460936) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 42278537) (lf 25007256616) (lf 42278537) (lf 42278537)) (node (lf 13081309170838) (lf 15420031537180) (lf 13081309170838) (lf 13081309170838)) (node (lf 61017) (lf 17070110579776) (lf 61017) (lf 61017)) (node (lf 65918651) (lf 8317824282959884) (lf 65918651) (lf 65918651))) (node (node (lf 9857679021583380) (lf 27423184960) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 16017949) (lf 8741138678726686) (lf 16017949) (lf 16017949)) (node (lf 104091) (lf 14522665423892) (lf 104091) (lf 104091)) (node (lf 217373) (lf 11704633152550) (lf 217373) (lf 217373))) (node (node (lf 30648912546) (lf 14588952203288) (lf 30648912546) (lf 30648912546)) (node (lf 8036632260609156) (lf 15418152481836) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 26511909) (lf 27939086392) (lf 26511909) (lf 26511909)) (node (lf 210255) (lf 8317827504185380) (lf 210255) (lf 210255)))) (node (node (node (lf 43855495) (lf 17476664491032) (lf 43855495) (lf 43855495)) (node (lf 8527424342803602) (lf 12081180) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 7825252091006094) (lf 7260786921075766) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 30714421) (lf 8388192490790920) (lf 30714421) (lf 30714421))) (node (node (lf 13380115) (lf 27431573548) (lf 13380115) (lf 13380115)) (node (lf 8739121705) (lf 21218480158) (lf 8739121705) (lf 8739121705)) (node (lf 114375) (lf 8741144852742220) (lf 114375) (lf 114375)) (node (lf 17557085600958) (lf 12938336301070) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 15482395) (lf 17481641819208) (lf 15482395) (lf 15482395)) (node (lf 8740691487) (lf 24444431400) (lf 8740691487) (lf 8740691487)) (node (lf 58043085) (lf 29979918396) (lf 58043085) (lf 58043085)) (node (lf 204071) (lf 23932727346) (lf 204071) (lf 204071))) (node (node (lf 7661178405) (lf 6415945641256984) (lf 7661178405) (lf 7661178405)) (node (lf 10890807817) (lf 17070110579756) (lf 10890807817) (lf 10890807817)) (node (lf 64869095) (lf 14527778299972) (lf 64869095) (lf 64869095)) (node (lf 213335) (lf 8386822127777830) (lf 213335) (lf 213335))))) (node (node (node (node (lf 71301) (lf 201065) (lf 6697973865543730) (lf 71301)) (node (lf 31451858058) (lf 8949632767390744) (lf 31451858058) (lf 31451858058)) (node (lf 28089931) (lf 17479744648238) (lf 28089931) (lf 28089931)) (node (lf 65393353) (lf 7328538151626760) (lf 65393353) (lf 65393353))) (node (node (lf 44898955) (lf 28505319452) (lf 44898955) (lf 44898955)) (node (lf 15719492117) (lf 14180391872540) (lf 15719492117) (lf 15719492117)) (node (lf 54893257) (lf 8952248134058038) (lf 54893257) (lf 54893257)) (node (lf 65400551) (lf 16789063919628) (lf 65400551) (lf 65400551))) (node (node (lf 28635900563) (lf 26219675700) (lf 28635900563) (lf 28635900563)) (node (lf 25685227187) (lf 6556683935967262) (lf 25685227187) (lf 25685227187)) (node (lf 56994457) (lf 15349711927304) (lf 56994457) (lf 56994457)) (node (lf 206083) (lf 6625951826855956) (lf 206083) (lf 206083))) (node (node (lf 5155429569463331854) (lf 10878086297624) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 34141467806) (lf 17069842143272) (lf 34141467806) (lf 34141467806)) (node (lf 51747) (lf 15349719791654) (lf 51747) (lf 51747)) (node (lf 214327) (lf 16798732839016) (lf 214327) (lf 214327)))) (node (node (node (lf 5509637) (lf 211325) (lf 14319978842168) (lf 5509637)) (node (lf 14910510631) (lf 8739900922829848) (lf 14910510631) (lf 14910510631)) (node (lf 5984022775292528652) (lf 17488066179118) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 28613165) (lf 6696456399899656) (lf 28613165) (lf 28613165))) (node (node (lf 10611334663) (lf 14182426123294) (lf 10611334663) (lf 10611334663)) (node (lf 16791892478100) (lf 15418152481820) (lf 16791892478100) (lf 16791892478100)) (node (lf 6128983214411523140) (lf 14183076237376) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33484826856) (lf 12938067865612) (lf 33484826856) (lf 33484826856))) (node (node (lf 40185479) (lf 17480967322678) (lf 40185479) (lf 40185479)) (node (lf 17070651) (lf 14039999610910) (lf 17070651) (lf 17070651)) (node (lf 6237280849675981850) (lf 14527763619852) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 198933) (lf 8599300335509524) (lf 198933) (lf 198933))) (node (node (lf 22051) (lf 6414433812757528) (lf 22051) (lf 22051)) (node (lf 5840189336398889988) (lf 28476202028) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124611) (lf 16385210637354) (lf 124611) (lf 124611)) (node (lf 198981) (lf 16239836557348) (lf 198981) (lf 198981)))) (node (node (node (lf 51718789) (lf 20418691096) (lf 8390123615475772) (lf 51718789)) (node (lf 5516420680164066322) (lf 14589757504540) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8318658068973708) (lf 8739492364062772) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 121577) (lf 8175711867140104) (lf 121577) (lf 121577))) (node (node (lf 107151) (lf 26894700584) (lf 107151) (lf 107151)) (node (lf 16930540702870) (lf 17069842143260) (lf 16930540702870) (lf 16930540702870)) (node (lf 60999) (lf 17483234322496) (lf 60999) (lf 60999)) (node (lf 60013) (lf 11703823127566) (lf 60013) (lf 60013))) (node (node (lf 21649239701) (lf 28496930880) (lf 21649239701) (lf 21649239701)) (node (lf 49640628) (lf 24441804840) (lf 49640628) (lf 49640628)) (node (lf 25475669) (lf 12939150784532) (lf 25475669) (lf 25475669)) (node (lf 213279) (lf 14315973287974) (lf 213279) (lf 213279))) (node (node (lf 85543) (lf 20413175832) (lf 85543) (lf 85543)) (node (lf 54366919) (lf 27669332012) (lf 54366919) (lf 54366919)) (node (lf 61196965) (lf 32804497464) (lf 61196965) (lf 61196965)) (node (lf 218447) (lf 6626916315456550) (lf 218447) (lf 218447)))) (node (node (node (lf 9808654857) (lf 42749980) (lf 9808654857) (lf 9808654857)) (node (lf 7664330261) (lf 33317476380) (lf 7664330261) (lf 7664330261)) (node (lf 107089) (lf 13768341880886) (lf 107089) (lf 107089)) (node (lf 32947153589) (lf 5780013988191244) (lf 32947153589) (lf 32947153589))) (node (node (lf 47001235) (lf 28505319468) (lf 47001235) (lf 47001235)) (node (lf 16255314473) (lf 17063668109342) (lf 16255314473) (lf 16255314473)) (node (lf 102039) (lf 8740320487450702) (lf 102039) (lf 102039)) (node (lf 65145) (lf 8175712672446478) (lf 65145) (lf 65145))) (node (node (lf 49100435) (lf 15420594372684) (lf 49100435) (lf 49100435)) (node (lf 8471211551) (lf 24981304360) (lf 8471211551) (lf 8471211551)) (node (lf 65119) (lf 31197053032) (lf 65119) (lf 65119)) (node (lf 203051) (lf 25274906680) (lf 203051) (lf 203051))) (node (node (lf 14107824679) (lf 7471476811786264) (lf 14107824679) (lf 14107824679)) (node (lf 5911824443228325896) (lf 17483234322476) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62770855) (lf 16248990390376) (lf 62770855) (lf 62770855)) (node (lf 210267) (lf 12942094397482) (lf 210267) (lf 210267))))) (node (node (node (node (lf 71303) (lf 209263) (lf 8597929972496434) (lf 71303)) (node (lf 6051088909) (lf 14588952215576) (lf 6051088909) (lf 6051088909)) (node (lf 61710027) (lf 28476211246) (lf 61710027) (lf 61710027)) (node (lf 28628523) (lf 12940772145160) (lf 28628523) (lf 28628523))) (node (node (lf 44906123) (lf 34134096924) (lf 44906123) (lf 44906123)) (node (lf 25414690453) (lf 17478939338780) (lf 25414690453) (lf 25414690453)) (node (lf 107213) (lf 14181197185082) (lf 107213) (lf 107213)) (node (lf 66973415) (lf 6625950753114124) (lf 66973415) (lf 66973415))) (node (node (lf 12389946041476) (lf 17066620913204) (lf 12389946041476) (lf 12389946041476)) (node (lf 25684698795) (lf 8738115021727774) (lf 25684698795) (lf 25684698795)) (node (lf 65385161) (lf 14519710525452) (lf 65385161) (lf 65385161)) (node (lf 220075) (lf 6626913899537428) (lf 220075) (lf 220075))) (node (node (lf 7821947101064334) (lf 12527360030744) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 17071677) (lf 17070915889192) (lf 17071677) (lf 17071677)) (node (lf 6381115388755739682) (lf 14523744937002) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 212283) (lf 8314941286140964) (lf 212283) (lf 212283)))) (node (node (node (lf 9705989) (lf 221565) (lf 6909218880781372) (lf 9705989)) (node (lf 14914706983) (lf 8951419473799192) (lf 14914706983) (lf 14914706983)) (node (lf 27567950477) (lf 7893830477048884) (lf 27567950477) (lf 27567950477)) (node (lf 122479) (lf 6907837511914504) (lf 122479) (lf 122479))) (node (node (lf 41754251) (lf 15419376713758) (lf 41754251) (lf 41754251)) (node (lf 7664854567) (lf 27400372252) (lf 7664854567) (lf 7664854567)) (node (lf 32939281045) (lf 17481623703616) (lf 32939281045) (lf 32939281045)) (node (lf 33484296408) (lf 16236615331852) (lf 33484296408) (lf 33484296408))) (node (node (lf 41758343) (lf 14044994508858) (lf 41758343) (lf 41758343)) (node (lf 16021037) (lf 17063668121630) (lf 16021037) (lf 16021037)) (node (lf 128733) (lf 16795909023756) (lf 128733) (lf 128733)) (node (lf 213273) (lf 22053679140) (lf 213273) (lf 213273))) (node (node (lf 87715) (lf 7892177451498520) (lf 87715) (lf 87715)) (node (lf 27567426181) (lf 24175994924) (lf 27567426181) (lf 27567426181)) (node (lf 28627557) (lf 12943177316402) (lf 28627557) (lf 28627557)) (node (lf 206149) (lf 7331290688813092) (lf 206149) (lf 206149)))) (node (node (node (lf 3936775) (lf 14040690628632) (lf 8176268870715454) (lf 3936775)) (node (lf 32662973107) (lf 11554844) (lf 32662973107) (lf 32662973107)) (node (lf 6020685853485732934) (lf 8739904680926260) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 30729779) (lf 6909211901459464) (lf 30729779) (lf 30729779))) (node (node (lf 107149) (lf 24201947180) (lf 107149) (lf 107149)) (node (lf 7664855577) (lf 17070110579740) (lf 7664855577) (lf 7664855577)) (node (lf 111315) (lf 7895344989902920) (lf 111315) (lf 111315)) (node (lf 13378460767533116) (lf 16789064443918) (lf 13378460767533116) (lf 13378460767533116))) (node (node (lf 7610840062175368) (lf 33328787520) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 97855) (lf 33317476392) (lf 97855) (lf 97855)) (node (lf 24422989) (lf 28363014180) (lf 24422989) (lf 24422989)) (node (lf 220447) (lf 22858985514) (lf 220447) (lf 220447))) (node (node (lf 5299825683971458054) (lf 15413589071896) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 54365831) (lf 34124365868) (lf 54365831) (lf 54365831)) (node (lf 64342725) (lf 16246165788732) (lf 64342725) (lf 64342725)) (node (lf 209233) (lf 15965226037286) (lf 209233) (lf 209233)))) (node (node (node (lf 4758337233296296964) (lf 24470383644) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 15719492147) (lf 24979725340) (lf 15719492147) (lf 15719492147)) (node (lf 13040392777) (lf 15417615614006) (lf 13040392777) (lf 13040392777)) (node (lf 32943483573) (lf 6624851241478156) (lf 32943483573) (lf 32943483573))) (node (node (lf 11416119827) (lf 26220194862) (lf 11416119827) (lf 11416119827)) (node (lf 16257413657) (lf 14039999600670) (lf 16257413657) (lf 16257413657)) (node (lf 25473621) (lf 8952252160589908) (lf 25473621) (lf 25473621)) (node (lf 33354305) (lf 11291507836948) (lf 33354305) (lf 33354305))) (node (node (lf 8194894349) (lf 15420862808142) (lf 8194894349) (lf 8194894349)) (node (lf 17062196767) (lf 26862452776) (lf 17062196767) (lf 17062196767)) (node (lf 130783) (lf 15346766466084) (lf 130783) (lf 130783)) (node (lf 215343) (lf 32791128120) (lf 215343) (lf 215343))) (node (node (lf 14103628297) (lf 6556820569615384) (lf 14103628297) (lf 14103628297)) (node (lf 28104298181) (lf 12805997094958) (lf 28104298181) (lf 28104298181)) (node (lf 119401) (lf 16386969361516) (lf 119401) (lf 119401)) (node (lf 218459) (lf 6909079025907754) (lf 218459) (lf 218459))))) (node (node (node (node (lf 75403) (lf 203659) (lf 15968178829368) (lf 75403)) (node (lf 14641550861) (lf 7191376222523416) (lf 14641550861) (lf 14641550861)) (node (lf 10891859469) (lf 14183076237358) (lf 10891859469) (lf 10891859469)) (node (lf 62248619) (lf 16789062871048) (lf 62248619) (lf 62248619))) (node (node (lf 10342373899) (lf 13424767036446) (lf 10342373899) (lf 10342373899)) (node (lf 32930883221) (lf 14043220831260) (lf 32930883221) (lf 32930883221)) (node (lf 115409) (lf 17479744651322) (lf 115409) (lf 115409)) (node (lf 127609) (lf 8314800625960972) (lf 127609) (lf 127609))) (node (node (lf 14592727393412) (lf 24470388790) (lf 14592727393412) (lf 14592727393412)) (node (lf 6697975103968410) (lf 8738252460682270) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 47691) (lf 14522126453772) (lf 47691) (lf 47691)) (node (lf 206089) (lf 16787446984724) (lf 206089) (lf 206089))) (node (node (lf 7824008685366414) (lf 14176633763864) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 35395) (lf 17488066179112) (lf 35395) (lf 35395)) (node (lf 117443) (lf 14525355555882) (lf 117443) (lf 117443)) (node (lf 198973) (lf 8174478674646052) (lf 198973) (lf 198973)))) (node (node (node (lf 18106885) (lf 21917349912) (lf 7331843665856572) (lf 18106885)) (node (lf 10633247847107598) (lf 21216902172) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 29715958413) (lf 8738530291381300) (lf 29715958413) (lf 29715958413)) (node (lf 62772943) (lf 12937530994696) (lf 62772943) (lf 62772943))) (node (node (lf 54345359) (lf 51140648) (lf 54345359) (lf 54345359)) (node (lf 5586648824694721558) (lf 33317486620) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 8599858840176788) (lf 17069842143296) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66975475) (lf 8175712404011020) (lf 66975475) (lf 66975475))) (node (node (lf 78361) (lf 15419384053818) (lf 78361) (lf 78361)) (node (lf 8740166173) (lf 8950870523287582) (lf 8740166173) (lf 8740166173)) (node (lf 108235) (lf 15349713500174) (lf 108235) (lf 108235)) (node (lf 220441) (lf 15964972306468) (lf 220441) (lf 220441))) (node (node (lf 5263725831013024772) (lf 12389920559128) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 30791801541) (lf 24444431404) (lf 30791801541) (lf 30791801541)) (node (lf 28625477) (lf 28369254456) (lf 28625477) (lf 28625477)) (node (lf 216393) (lf 8597928093448228) (lf 216393) (lf 216393)))) (node (node (node (lf 43848327) (lf 15415080173592) (lf 8319481066606660) (lf 43848327)) (node (lf 6556824359486610) (lf 27400359964) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 6020685853350202382) (lf 8741141631516724) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 8813030826419378) (lf 8176261622958088) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 107169) (lf 51150892) (lf 107169) (lf 107169)) (node (lf 16257413687) (lf 17072526508060) (lf 16257413687) (lf 16257413687)) (node (lf 111255) (lf 8953899817431112) (lf 111255) (lf 111255)) (node (lf 34291445439) (lf 6696457205206030) (lf 34291445439) (lf 34291445439))) (node (node (lf 14864921995400) (lf 14045667956808) (lf 14864921995400) (lf 14864921995400)) (node (lf 17062723131) (lf 30089960488) (lf 17062723131) (lf 17062723131)) (node (lf 24418845) (lf 58540088) (lf 24418845) (lf 24418845)) (node (lf 207141) (lf 14316510158890) (lf 207141) (lf 207141))) (node (node (lf 30917873314) (lf 12802238995480) (lf 30917873314) (lf 30917873314)) (node (lf 9816541705) (lf 14183613110316) (lf 9816541705) (lf 9816541705)) (node (lf 29151847) (lf 16795921606716) (lf 29151847) (lf 29151847)) (node (lf 217429) (lf 6909078489036838) (lf 217429) (lf 217429)))) (node (node (node (lf 52761221) (lf 42762268) (lf 52761221) (lf 52761221)) (node (lf 8202250789) (lf 30089960476) (lf 8202250789) (lf 8202250789)) (node (lf 54894285) (lf 7895067696074806) (lf 54894285) (lf 54894285)) (node (lf 8742593090398388) (lf 12253578421260) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 11422413333) (lf 51150894) (lf 11422413333) (lf 11422413333)) (node (lf 8471737907) (lf 12528165346334) (lf 8471737907) (lf 8471737907)) (node (lf 25473609) (lf 14518635730952) (lf 25473609) (lf 25473609)) (node (lf 49729) (lf 21513662484) (lf 49729) (lf 49729))) (node (node (lf 9998691925767180) (lf 15421668114516) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 17062190623) (lf 30089969704) (lf 17062190623) (lf 17062190623)) (node (lf 30255981217) (lf 15349719267364) (lf 30255981217) (lf 30255981217)) (node (lf 202035) (lf 15968193531964) (lf 202035) (lf 202035))) (node (node (lf 7931189803) (lf 7893826718952472) (lf 7931189803) (lf 7931189803)) (node (lf 8177645701663940) (lf 12806265531438) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 12673603213496360) (lf 5779876012365832) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 213345) (lf 8386822664648746) (lf 213345) (lf 213345)))))) (node (node (node (node (node (lf 9739) (lf 207203) (lf 12943168139314) (lf 9739)) (node (lf 5372024291182003210) (lf 7471889128649752) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8177645701662856) (lf 24981304366) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65393381) (lf 6624438387743752) (lf 65393381) (lf 65393381))) (node (node (lf 11279883) (lf 27691621404) (lf 11279883) (lf 11279883)) (node (lf 15718443541) (lf 24175994908) (lf 15718443541) (lf 15718443541)) (node (lf 59089615) (lf 7895892329801782) (lf 59089615) (lf 59089615)) (node (lf 33353271) (lf 15964430192652) (lf 33353271) (lf 33353271))) (node (node (lf 4974933053048890372) (lf 34142485550) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 5660817894048293930) (lf 17063668112414) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 59093717) (lf 14522662278152) (lf 59093717) (lf 59093717)) (node (lf 201987) (lf 16789066016788) (lf 201987) (lf 201987))) (node (node (lf 10069198377858070) (lf 17484854656096) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 25684438174) (lf 15420031537192) (lf 25684438174) (lf 25684438174)) (node (lf 15491735330976) (lf 14522670142502) (lf 15491735330976) (lf 15491735330976)) (node (lf 219445) (lf 16793901000772) (lf 219445) (lf 219445)))) (node (node (node (lf 6836920372497540) (lf 221561) (lf 14319173532728) (lf 6836920372497540)) (node (lf 10562741395018764) (lf 8739763483875352) (lf 10562741395018764) (lf 10562741395018764)) (node (lf 14651005453) (lf 17483234322478) (lf 14651005453) (lf 14651005453)) (node (lf 61707947) (lf 7329637663262728) (lf 61707947) (lf 61707947))) (node (node (lf 53811845) (lf 13770109259806) (lf 53811845) (lf 53811845)) (node (lf 12943601780884) (lf 24981304348) (lf 12943601780884) (lf 12943601780884)) (node (lf 108179) (lf 8952248670928954) (lf 108179) (lf 108179)) (node (lf 6777679273082794040) (lf 7330050516997132) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 14433815) (lf 15417633194038) (lf 14433815) (lf 14433815)) (node (lf 96829) (lf 8738527338591262) (lf 96829) (lf 96829)) (node (lf 42523) (lf 15349712975884) (lf 42523) (lf 42523)) (node (lf 200975) (lf 8316450967156756) (lf 200975) (lf 200975))) (node (node (lf 30107057304) (lf 10878089968664) (lf 30107057304) (lf 30107057304)) (node (lf 11428729413) (lf 26862443564) (lf 11428729413) (lf 11428729413)) (node (lf 124651) (lf 16246161070122) (lf 124651) (lf 124651)) (node (lf 219457) (lf 12941289091108) (lf 219457) (lf 219457)))) (node (node (node (lf 43326085) (lf 13425302336536) (lf 8317830725410876) (lf 43326085)) (node (lf 15450533427) (lf 13765120637980) (lf 15450533427) (lf 15450533427)) (node (lf 8317833031813260) (lf 15417347178548) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 122605) (lf 6697968228399112) (lf 122605) (lf 122605))) (node (node (lf 73353) (lf 26221245480) (lf 73353) (lf 73353)) (node (lf 16930540709030) (lf 17069305270300) (lf 16930540709030) (lf 16930540709030)) (node (lf 45591) (lf 17482429013056) (lf 45591) (lf 45591)) (node (lf 63093) (lf 8319473550413836) (lf 63093) (lf 63093))) (node (node (lf 5047131659050690568) (lf 27431573568) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16013853) (lf 8952244912832542) (lf 16013853) (lf 16013853)) (node (lf 128667) (lf 14523739169812) (lf 128667) (lf 128667)) (node (lf 218397) (lf 22322114598) (lf 218397) (lf 218397))) (node (node (lf 30644978820) (lf 15413589069848) (lf 30644978820) (lf 30644978820)) (node (lf 8036632797480068) (lf 17067426214956) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62247653) (lf 31197024312) (lf 62247653) (lf 62247653)) (node (lf 213327) (lf 8319476771639332) (lf 213327) (lf 213327)))) (node (node (node (lf 52252295) (lf 17480959458328) (lf 52252295) (lf 52252295)) (node (lf 92725) (lf 16799772) (lf 92725) (lf 92725)) (node (lf 8389164252632206) (lf 7894105623393334) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 6705586425683814452) (lf 8599298724896776) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 39660179) (lf 27691621420) (lf 39660179) (lf 39660179)) (node (lf 8739121689) (lf 12528165343262) (lf 8739121689) (lf 8739121689)) (node (lf 126687) (lf 8952251086848076) (lf 126687) (lf 126687)) (node (lf 17557083503806) (lf 13075775778830) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 41760403) (lf 14183643782220) (lf 41760403) (lf 41760403)) (node (lf 17062723119) (lf 15417615608872) (lf 17062723119) (lf 17062723119)) (node (lf 30122813644) (lf 29980442686) (lf 30122813644) (lf 30122813644)) (node (lf 208167) (lf 12943194355762) (lf 208167) (lf 208167))) (node (node (lf 5513169417) (lf 12389923711000) (lf 5513169417) (lf 5513169417)) (node (lf 14112033289) (lf 17482429013036) (lf 14112033289) (lf 14112033289)) (node (lf 61198023) (lf 16246167885892) (lf 61198023) (lf 61198023)) (node (lf 214359) (lf 8597928361883686) (lf 214359) (lf 214359))))) (node (node (node (node (lf 75397) (lf 207209) (lf 8175717504284722) (lf 75397)) (node (lf 16105366963338) (lf 13764315349016) (lf 16105366963338) (lf 16105366963338)) (node (lf 54368971) (lf 26862452782) (lf 54368971) (lf 54368971)) (node (lf 17073763371208) (lf 11291504691208) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 53287563) (lf 30107549724) (lf 53287563) (lf 53287563)) (node (lf 15717386773) (lf 14592710305820) (lf 15717386773) (lf 15717386773)) (node (lf 54893257) (lf 8953897401511990) (lf 54893257) (lf 54893257)) (node (lf 65400503) (lf 5851894561392652) (lf 65400503) (lf 65400503))) (node (node (lf 28628560517) (lf 15417364758580) (lf 28628560517) (lf 28628560517)) (node (lf 25685227179) (lf 12390729017374) (lf 25685227179) (lf 25685227179)) (node (lf 59093705) (lf 15352396292104) (lf 59093705) (lf 59093705)) (node (lf 207763) (lf 8596276678510612) (lf 207763) (lf 207763))) (node (node (lf 21650812559) (lf 20412643352) (lf 21650812559) (lf 21650812559)) (node (lf 34141465758) (lf 15420836846632) (lf 34141465758) (lf 34141465758)) (node (lf 58983) (lf 15972892725286) (lf 58983) (lf 58983)) (node (lf 219447) (lf 16799269709932) (lf 219447) (lf 219447)))) (node (node (node (lf 9703941) (lf 212349) (lf 16244131530808) (lf 9703941)) (node (lf 8468059663) (lf 8951007156935704) (lf 8468059663) (lf 8468059663)) (node (lf 5984586550283113484) (lf 6556824327711796) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62248653) (lf 7329775102217224) (lf 62248653) (lf 62248653))) (node (node (lf 10615537167) (lf 14590448019486) (lf 10615537167) (lf 10615537167)) (node (lf 16792832788628) (lf 17067426214940) (lf 16792832788628) (lf 16792832788628)) (node (lf 6128138514200037396) (lf 14595394670656) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33484826840) (lf 13075507343372) (lf 33484826840) (lf 33484826840))) (node (node (lf 48050839) (lf 25007259706) (lf 48050839) (lf 48050839)) (node (lf 8202775069) (lf 14177439088670) (lf 8202775069) (lf 8202775069)) (node (lf 114397) (lf 16246153205772) (lf 114397) (lf 114397)) (node (lf 205077) (lf 11429486808100) (lf 205077) (lf 205077))) (node (node (lf 26147) (lf 6555171302161432) (lf 26147) (lf 26147)) (node (lf 5840189336935760900) (lf 30089960492) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124579) (lf 16795916888106) (lf 124579) (lf 124579)) (node (lf 200005) (lf 16789594468388) (lf 200005) (lf 200005)))) (node (node (node (lf 51726981) (lf 26212335640) (lf 8601229849581628) (lf 51726981)) (node (lf 5516420955041973266) (lf 15414394371100) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 10892383815) (lf 7473129837336628) (lf 10892383815) (lf 10892383815)) (node (lf 121553) (lf 8316449356544008) (lf 121553) (lf 121553))) (node (node (lf 42277513) (lf 30115938344) (lf 42277513) (lf 42277513)) (node (lf 8668436843023510) (lf 17482160576540) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 36375) (lf 17072526508096) (lf 36375) (lf 36375)) (node (lf 59965) (lf 21512089614) (lf 59965) (lf 59965))) (node (node (lf 21649238665) (lf 28505319488) (lf 21649238665) (lf 21649238665)) (node (lf 96954) (lf 16799784) (lf 96954) (lf 96954)) (node (lf 25475661) (lf 14526155098132) (lf 25475661) (lf 25475661)) (node (lf 215327) (lf 16240118650918) (lf 215327) (lf 215327))) (node (node (lf 7394316839) (lf 12527360038936) (lf 7394316839) (lf 7394316839)) (node (lf 60658375) (lf 28476211244) (lf 60658375) (lf 60658375)) (node (lf 64346853) (lf 15349993995324) (lf 64346853) (lf 64346853)) (node (lf 221519) (lf 12941557526566) (lf 221519) (lf 221519)))) (node (node (node (lf 9291426234108932) (lf 42752028) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 15718443571) (lf 34124355612) (lf 15718443571) (lf 15718443571)) (node (lf 10892384841) (lf 14043220836406) (lf 10892384841) (lf 10892384841)) (node (lf 33484557013) (lf 6624438924614668) (lf 33484557013) (lf 33484557013))) (node (node (lf 7400970914441363) (lf 30107549740) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16255314457) (lf 17475986542622) (lf 16255314457) (lf 16255314457)) (node (lf 126615) (lf 8741145121177678) (lf 126615) (lf 126615)) (node (lf 65121) (lf 8316450161850382) (lf 65121) (lf 65121))) (node (node (lf 49100427) (lf 17069861826636) (lf 49100427) (lf 49100427)) (node (lf 17062196791) (lf 15418152481832) (lf 17062196791) (lf 17062196791)) (node (lf 48671) (lf 31730778220) (lf 48671) (lf 48671)) (node (lf 204075) (lf 27959271480) (lf 204075) (lf 204075))) (node (node (lf 14103629321) (lf 7893689279997976) (lf 14103629321) (lf 14103629321)) (node (lf 5912387942937561096) (lf 17072526508076) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 64868007) (lf 16248993536104) (lf 64868007) (lf 64868007)) (node (lf 212315) (lf 15965762908202) (lf 212315) (lf 212315))))) (node (node (node (node (lf 75399) (lf 218023) (lf 13081949796408) (lf 75399)) (node (lf 14641550885) (lf 15413589082136) (lf 14641550885) (lf 14641550885)) (node (lf 54367883) (lf 30089969710) (lf 54367883) (lf 54367883)) (node (lf 29152843) (lf 14315161690120) (lf 29152843) (lf 29152843))) (node (node (lf 53302923) (lf 34142485532) (lf 53302923) (lf 53302923)) (node (lf 32932981427) (lf 12806265531420) (lf 32932981427) (lf 32932981427)) (node (lf 59089609) (lf 14593515618362) (lf 59089609) (lf 59089609)) (node (lf 66973367) (lf 6696319497816076) (lf 66973367) (lf 66973367))) (node (node (lf 14588969297028) (lf 17480966798388) (lf 14588969297028) (lf 14588969297028)) (node (lf 25684694683) (lf 6556821374921758) (lf 25684694683) (lf 25684694683)) (node (lf 56988313) (lf 29972568076) (lf 56988313) (lf 56988313)) (node (lf 222127) (lf 8597238751192084) (lf 222127) (lf 222127))) (node (node (lf 7824008820896918) (lf 12802238986264) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 17071673) (lf 17483234322472) (lf 17071673) (lf 17071673)) (node (lf 118501) (lf 28364533802) (lf 118501) (lf 118501)) (node (lf 215355) (lf 11704337454116) (lf 215355) (lf 215355)))) (node (node (node (lf 18094597) (lf 211867) (lf 7331431348993084) (lf 18094597)) (node (lf 14910508559) (lf 8741137873420312) (lf 14910508559) (lf 14910508559)) (node (lf 31863445133) (lf 8738255413472308) (lf 31863445133) (lf 31863445133)) (node (lf 17074789935) (lf 7330049980126216) (lf 17074789935) (lf 17074789935))) (node (node (lf 54337163) (lf 17068644167710) (lf 54337163) (lf 54337163)) (node (lf 8470687271) (lf 27669331996) (lf 8470687271) (lf 8470687271)) (node (lf 8600134121530564) (lf 14183613110336) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 128635) (lf 6697968765270028) (lf 128635) (lf 128635))) (node (node (lf 48053911) (lf 14182433463354) (lf 48053911) (lf 48053911)) (node (lf 16021021) (lf 17475986554910) (lf 16021021) (lf 16021021)) (node (lf 113307) (lf 29972569102) (lf 113307) (lf 113307)) (node (lf 214297) (lf 12941315307556) (lf 214297) (lf 214297))) (node (node (lf 91811) (lf 8736602387921944) (lf 91811) (lf 91811)) (node (lf 30791799493) (lf 14042952394796) (lf 30791799493) (lf 30791799493)) (node (lf 30724709) (lf 14526162962482) (lf 30724709) (lf 30724709)) (node (lf 209221) (lf 8175715625236516) (lf 209221) (lf 209221)))) (node (node (node (lf 10228231) (lf 14044985595928) (lf 8317006360119358) (lf 10228231)) (node (lf 25146254995) (lf 24441802780) (lf 25146254995) (lf 25146254995)) (node (lf 6020121941324106766) (lf 7895892061366324) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 65923827) (lf 7331424369671176) (lf 65923827) (lf 65923827))) (node (node (lf 82569) (lf 26219669548) (lf 82569) (lf 82569)) (node (lf 16255315509) (lf 17482429013020) (lf 16255315509) (lf 16255315509)) (node (lf 114393) (lf 8950876160432200) (lf 114393) (lf 114393)) (node (lf 130687) (lf 6625951021549582) (lf 130687) (lf 130687))) (node (node (lf 14864921996436) (lf 33337176128) (lf 14864921996436) (lf 14864921996436)) (node (lf 8740697655) (lf 34124355624) (lf 8740697655) (lf 8740697655)) (node (lf 47701) (lf 29973626916) (lf 47701) (lf 47701)) (node (lf 198949) (lf 12942120613930) (lf 198949) (lf 198949))) (node (node (lf 5299825684776764422) (lf 17062862805016) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8106588688450694) (lf 15420031537196) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64342693) (lf 16247776401468) (lf 64342693) (lf 64342693)) (node (lf 211285) (lf 16240104992806) (lf 211285) (lf 211285)))) (node (node (node (lf 40178311) (lf 26220194844) (lf 40178311) (lf 40178311)) (node (lf 7126927893) (lf 16800796) (lf 7126927893) (lf 7126927893)) (node (lf 23100636305480) (lf 17066889347126) (lf 23100636305480) (lf 23100636305480)) (node (lf 17075377129684) (lf 11291505739788) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 7121154581) (lf 25007256622) (lf 7121154581) (lf 7121154581)) (node (lf 16255308313) (lf 15414394378270) (lf 16255308313) (lf 16255308313)) (node (lf 23374409) (lf 8953901428043860) (lf 23374409) (lf 23374409)) (node (lf 33342017) (lf 11428946791444) (lf 33342017) (lf 33342017))) (node (node (lf 9996488740972556) (lf 17070130262094) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8470158879) (lf 27400372264) (lf 8470158879) (lf 8470158879)) (node (lf 114335) (lf 14522669618212) (lf 114335) (lf 114335)) (node (lf 216367) (lf 13081975487548) (lf 216367) (lf 216367))) (node (node (lf 14107824649) (lf 12527362665496) (lf 14107824649) (lf 14107824649)) (node (lf 31327621829) (lf 24175994926) (lf 31327621829) (lf 31327621829)) (node (lf 16267907625) (lf 16799283079276) (lf 16267907625) (lf 16267907625)) (node (lf 221531) (lf 7331291494119466) (lf 221531) (lf 221531))))) (node (node (node (node (lf 83595) (lf 211321) (lf 16243057784888) (lf 83595)) (node (lf 8199096845) (lf 7895063669542936) (lf 8199096845) (lf 8199096845)) (node (lf 14649955909) (lf 17481623703598) (lf 14649955909) (lf 14649955909)) (node (lf 65920747) (lf 5992631513925640) (lf 65920747) (lf 65920747))) (node (node (lf 10346576397) (lf 13425303909406) (lf 10346576397) (lf 10346576397)) (node (lf 25414683285) (lf 14592978742300) (lf 25414683285) (lf 25414683285)) (node (lf 43603) (lf 7473130642643002) (lf 43603) (lf 43603)) (node (lf 31779433) (lf 6626088192068620) (lf 31779433) (lf 31779433))) (node (node (lf 14592728181380) (lf 26220199990) (lf 14592728181380) (lf 14592728181380)) (node (lf 8809175004832938) (lf 8949358694788126) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 63069) (lf 14522663326732) (lf 63069) (lf 63069)) (node (lf 208137) (lf 6697969839011860) (lf 208137) (lf 208137))) (node (node (lf 42286745) (lf 14588952197144) (lf 42286745) (lf 42286745)) (node (lf 101059) (lf 24172846124) (lf 101059) (lf 101059)) (node (lf 117411) (lf 15349989276714) (lf 117411) (lf 117411)) (node (lf 209815) (lf 8315216164049956) (lf 209815) (lf 209815)))) (node (node (node (lf 39129733) (lf 13421544225816) (lf 8176268602279996) (lf 39129733)) (node (lf 91699) (lf 21218475036) (lf 91699) (lf 91699)) (node (lf 31863442061) (lf 13768073445428) (lf 31863442061) (lf 31863442061)) (node (lf 66969319) (lf 13074970472456) (lf 66969319) (lf 66969319))) (node (node (lf 14177456166022) (lf 24201947176) (lf 14177456166022) (lf 14177456166022)) (node (lf 5588619561984091174) (lf 34124365852) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 8600133718083732) (lf 17482160576576) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66975467) (lf 8316449893414924) (lf 66975467) (lf 66975467))) (node (node (lf 7656974857) (lf 17068651507770) (lf 7656974857) (lf 7656974857)) (node (lf 17070637) (lf 7895889108576286) (lf 17070637) (lf 17070637)) (node (lf 128723) (lf 15349981936654) (lf 128723) (lf 128723)) (node (lf 211229) (lf 16239850215460) (lf 211229) (lf 211229))) (node (node (lf 5263726380768838660) (lf 12527360036888) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8036632798268098) (lf 15417615608876) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 28625445) (lf 29979867192) (lf 28625445) (lf 28625445)) (node (lf 211277) (lf 8175853064191012) (lf 211277) (lf 211277)))) (node (node (node (lf 52236935) (lf 15413589083672) (lf 52236935) (lf 52236935)) (node (lf 8527424343074466) (lf 30089957404) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 32132931271) (lf 8952247865622580) (lf 32132931271) (lf 32132931271)) (node (lf 125557) (lf 8316999112361992) (lf 125557) (lf 125557))) (node (node (lf 14315163293832) (lf 26886311980) (lf 14315163293832) (lf 14315163293832)) (node (lf 7664849433) (lf 17484844941340) (lf 7664849433) (lf 7664849433)) (node (lf 108231) (lf 7895895282591820) (lf 108231) (lf 108231)) (node (lf 34291441343) (lf 6626363338413070) (lf 34291441343) (lf 34291441343))) (node (node (lf 79387) (lf 14183106911304) (lf 79387) (lf 79387)) (node (lf 8740695599) (lf 34124356648) (lf 8740695599) (lf 8740695599)) (node (lf 47645) (lf 25274918460) (lf 47645) (lf 47645)) (node (lf 208165) (lf 15965777612842) (lf 208165) (lf 208165))) (node (node (lf 30913938566) (lf 20417895448) (lf 30913938566) (lf 30913938566)) (node (lf 10890808841) (lf 17069842143276) (lf 10890808841) (lf 10890808841)) (node (lf 27577895) (lf 16792815713852) (lf 27577895) (lf 27577895)) (node (lf 218453) (lf 7331290957248550) (lf 218453) (lf 218453)))) (node (node (node (lf 52769417) (lf 51150876) (lf 52769417) (lf 52769417)) (node (lf 8202250773) (lf 33317477404) (lf 8202250773) (lf 8202250773)) (node (lf 30253883081) (lf 8950598866604086) (lf 30253883081) (lf 30253883081)) (node (lf 16868812368052) (lf 21511565324) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 11416119813) (lf 26894700590) (lf 11416119813) (lf 11416119813)) (node (lf 8471737899) (lf 12803044301854) (lf 8471737899) (lf 8471737899)) (node (lf 25473561) (lf 15343269451784) (lf 25473561) (lf 25473561)) (node (lf 31769153) (lf 12940775290900) (lf 31769153) (lf 31769153))) (node (node (lf 5119330265992800268) (lf 17070935568468) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 25684700831) (lf 33317486632) (lf 25684700831) (lf 25684700831)) (node (lf 15491736383696) (lf 15972892200996) (lf 15491736383696) (lf 15491736383696)) (node (lf 205107) (lf 16243071440956) (lf 205107) (lf 205107))) (node (node (lf 6320051723) (lf 8738251655375896) (lf 6320051723) (lf 6320051723)) (node (lf 7614145052117128) (lf 24444431406) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 12674634408824872) (lf 6624300948789256) (lf 12674634408824872) (lf 12674634408824872)) (node (lf 215393) (lf 8316591358901290) (lf 215393) (lf 215393)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 209251) (lf 14317562916914) (lf 4650039322884967428)) (node (lf 25009407114) (lf 7894101596861464) (lf 25009407114) (lf 25009407114)) (node (lf 104011) (lf 15418152481838) (lf 104011) (lf 104011)) (node (lf 61197001) (lf 7328125834763272) (lf 61197001) (lf 61197001))) (node (node (lf 19682827) (lf 27700010012) (lf 19682827) (lf 19682827)) (node (lf 8201194005) (lf 13768073439260) (lf 8201194005) (lf 8201194005)) (node (lf 107215) (lf 8740317266225206) (lf 107215) (lf 107215)) (node (lf 65400563) (lf 16239308101644) (lf 65400563) (lf 65400563))) (node (node (lf 24333593235) (lf 13425309676596) (lf 24333593235) (lf 24333593235)) (node (lf 5660817894048293914) (lf 17475986545694) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 56994505) (lf 29966233608) (lf 56994505) (lf 56994505)) (node (lf 203659) (lf 6274108103346196) (lf 203659) (lf 203659))) (node (node (lf 10069198377858062) (lf 17484863044704) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 34141467830) (lf 17069305270312) (lf 34141467830) (lf 34141467830)) (node (lf 52837) (lf 29974097958) (lf 52837) (lf 52837)) (node (lf 210231) (lf 16245755795536) (lf 210231) (lf 210231)))) (node (node (node (lf 68101) (lf 199555) (lf 15968447265848) (lf 68101)) (node (lf 8468059687) (lf 8950869717981208) (lf 8468059687) (lf 8468059687)) (node (lf 14649952781) (lf 17072526508078) (lf 14649952781) (lf 14649952781)) (node (lf 8812479994762410) (lf 8314800089090056) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 27417449604) (lf 14040692201502) (lf 27417449604) (lf 27417449604)) (node (lf 16792832795812) (lf 14043757704220) (lf 16792832795812) (lf 16792832795812)) (node (lf 109141) (lf 8953897938382906) (lf 109141) (lf 109141)) (node (lf 33484559065) (lf 8174475453420556) (lf 33484559065) (lf 33484559065))) (node (node (lf 40185491) (lf 15419383005238) (lf 40185491) (lf 40185491)) (node (lf 8740173357) (lf 8949633572697118) (lf 8740173357) (lf 8740173357)) (node (lf 38427) (lf 15349981412364) (lf 38427) (lf 38427)) (node (lf 206095) (lf 8597925945964564) (lf 206095) (lf 206095))) (node (node (lf 18979) (lf 10878090492952) (lf 18979) (lf 18979)) (node (lf 13578310213) (lf 27400363052) (lf 13578310213) (lf 13578310213)) (node (lf 120515) (lf 16247771682858) (lf 120515) (lf 120515)) (node (lf 220481) (lf 13078728568868) (lf 220481) (lf 220481)))) (node (node (node (lf 51714693) (lf 20417889816) (lf 8319479992864828) (lf 51714693)) (node (lf 5514450355327091730) (lf 14039999593500) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8318658068976780) (lf 17066620911668) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 122601) (lf 6909074462504968) (lf 122601) (lf 122601))) (node (node (lf 82575) (lf 42762280) (lf 82575) (lf 82575)) (node (lf 16930540709014) (lf 17481623703580) (lf 16930540709014) (lf 16930540709014)) (node (lf 42567) (lf 15421642156096) (lf 42567) (lf 42567)) (node (lf 63037) (lf 11015017736206) (lf 63037) (lf 63037))) (node (node (lf 9857679021583368) (lf 27691621440) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 5694805928496355356) (lf 8953894180286494) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 8811378329097370) (lf 28358766612) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 220445) (lf 12941583743014) (lf 220445) (lf 220445))) (node (node (lf 15692243223684) (lf 17062862802968) (lf 15692243223684) (lf 15692243223684)) (node (lf 101959) (lf 26862452780) (lf 101959) (lf 101959)) (node (lf 64344805) (lf 31730751544) (lf 64344805) (lf 64344805)) (node (lf 215375) (lf 8601226628356132) (lf 215375) (lf 215375)))) (node (node (node (lf 6977933276680327) (lf 21918923804) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8202250803) (lf 27400362012) (lf 8202250803) (lf 8202250803)) (node (lf 8389164252630158) (lf 8738530559816758) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 33484564181) (lf 8601222870259720) (lf 33484564181) (lf 33484564181))) (node (node (lf 40708755) (lf 27700010028) (lf 40708755) (lf 40708755)) (node (lf 16257413685) (lf 21223198750) (lf 16257413685) (lf 16257413685)) (node (lf 114327) (lf 8953900354302028) (lf 114327) (lf 114327)) (node (lf 17556546632894) (lf 15962004811790) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 41760395) (lf 14595952257100) (lf 41760395) (lf 41760395)) (node (lf 17062723103) (lf 17066889341992) (lf 17062723103) (lf 17062723103)) (node (lf 49759) (lf 27959273040) (lf 49759) (lf 49759)) (node (lf 216361) (lf 15966851354674) (lf 216361) (lf 216361))) (node (node (lf 14103629349) (lf 7049264343574552) (lf 14103629349) (lf 14103629349)) (node (lf 14114132489) (lf 15421642156076) (lf 14114132489) (lf 14114132489)) (node (lf 61197991) (lf 16795923703876) (lf 61197991) (lf 61197991)) (node (lf 217431) (lf 8175853332626470) (lf 217431) (lf 217431))))) (node (node (node (node (lf 83589) (lf 209257) (lf 8316454993688626) (lf 83589)) (node (lf 16105366963338) (lf 14039194304536) (lf 16105366963338) (lf 16105366963338)) (node (lf 61709003) (lf 27400372270) (lf 61709003) (lf 61709003)) (node (lf 120427) (lf 11703821554696) (lf 120427) (lf 120427))) (node (node (lf 40705675) (lf 30115938332) (lf 40705675) (lf 40705675)) (node (lf 5552520258781471764) (lf 15417347172380) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 59089613) (lf 13768878751802) (lf 59089613) (lf 59089613)) (node (lf 66973427) (lf 5992632050796556) (lf 66973427) (lf 66973427))) (node (node (lf 28635902613) (lf 15419382480948) (lf 28635902613) (lf 28635902613)) (node (lf 25685227163) (lf 7471477617092638) (lf 25685227163) (lf 25685227163)) (node (lf 65389273) (lf 15972884860936) (lf 65389273) (lf 65389273)) (node (lf 208131) (lf 6626364143719444) (lf 208131) (lf 208131))) (node (node (lf 25677872791) (lf 20413167640) (lf 25677872791) (lf 25677872791)) (node (lf 17480431529118) (lf 17482429013032) (lf 17480431529118) (lf 17480431529118)) (node (lf 58987) (lf 16246160021542) (lf 58987) (lf 58987)) (node (lf 198969) (lf 6626091413294116) (lf 198969) (lf 198969)))) (node (node (node (lf 18092549) (lf 213919) (lf 16245742149688) (lf 18092549)) (node (lf 14910510607) (lf 7895888303269912) (lf 14910510607) (lf 14910510607)) (node (lf 5984586550283110412) (lf 12531120761908) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62245581) (lf 8314937528044552) (lf 62245581) (lf 62245581))) (node (node (lf 9502945590383622) (lf 14594742986782) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 93751) (lf 17479744648220) (lf 93751) (lf 93751)) (node (lf 6128983214411523092) (lf 15420031537216) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17144231350488) (lf 13487825776652) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 41758355) (lf 26221248570) (lf 41758355) (lf 41758355)) (node (lf 16021045) (lf 14589757521950) (lf 16021045) (lf 16021045)) (node (lf 113363) (lf 16247763818508) (lf 113363) (lf 113363)) (node (lf 206101) (lf 11704364717092) (lf 206101) (lf 206101))) (node (node (lf 84643) (lf 10878095211544) (lf 84643) (lf 84643)) (node (lf 28642218693) (lf 33317477420) (lf 28642218693) (lf 28642218693)) (node (lf 8530729332999330) (lf 12943174170674) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 202053) (lf 6697971986495524) (lf 202053) (lf 202053)))) (node (node (node (lf 6907426824589445) (lf 13765812719640) (lf 8601367288536124) (lf 6907426824589445)) (node (lf 25146780339) (lf 17063668104220) (lf 25146780339) (lf 25146780339)) (node (lf 14919441935) (lf 8739767241971764) (lf 14919441935) (lf 14919441935)) (node (lf 119505) (lf 8386818101245960) (lf 119505) (lf 119505))) (node (node (lf 72329) (lf 33337176104) (lf 72329) (lf 72329)) (node (lf 8739122741) (lf 14596199980060) (lf 8739122741) (lf 8739122741)) (node (lf 60951) (lf 17484844941376) (lf 60951) (lf 60951)) (node (lf 55869) (lf 14315163262990) (lf 55869) (lf 55869))) (node (node (lf 29167530645) (lf 30107549760) (lf 29167530645) (lf 29167530645)) (node (lf 49640628) (lf 28476201000) (lf 49640628) (lf 49640628)) (node (lf 49757) (lf 16246155302932) (lf 49757) (lf 49757)) (node (lf 217375) (lf 16789874468902) (lf 217375) (lf 217375))) (node (node (lf 5299825684777029154) (lf 20417894424) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 52792967) (lf 30089969708) (lf 52792967) (lf 52792967)) (node (lf 62245573) (lf 14526165583932) (lf 62245573) (lf 62245573)) (node (lf 201041) (lf 13078997004326) (lf 201041) (lf 201041)))) (node (node (node (lf 9293625257364484) (lf 51140636) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 8201201189) (lf 24172846108) (lf 8201201189) (lf 8201201189)) (node (lf 13040393805) (lf 14180660314166) (lf 13040393805) (lf 13040393805)) (node (lf 33484556981) (lf 8313288797461516) (lf 33484556981) (lf 33484556981))) (node (node (lf 76309) (lf 30115938348) (lf 76309) (lf 76309)) (node (lf 8739115545) (lf 21218482206) (lf 8739115545) (lf 8739115545)) (node (lf 8670640303869078) (lf 8952251355283534) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 65089) (lf 8386818906552334) (lf 65089) (lf 65089))) (node (node (lf 12803069781130) (lf 17482178690124) (lf 12803069781130) (lf 12803069781130)) (node (lf 8471207455) (lf 17067426214952) (lf 8471207455) (lf 8471207455)) (node (lf 115423) (lf 31733923948) (lf 115423) (lf 115423)) (node (lf 207147) (lf 31180509240) (lf 207147) (lf 207147))) (node (node (lf 7661177353) (lf 8738114216421400) (lf 7661177353) (lf 7661177353)) (node (lf 5912387943877872648) (lf 17484844941356) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 60657319) (lf 16798746208360) (lf 60657319) (lf 60657319)) (node (lf 215387) (lf 16240641863722) (lf 215387) (lf 215387))))) (node (node (node (node (lf 83591) (lf 199029) (lf 13494268229688) (lf 83591)) (node (lf 8199099917) (lf 17062862815256) (lf 8199099917) (lf 8199099917)) (node (lf 8247326714725514) (lf 33317486638) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29152811) (lf 15964429144072) (lf 29152811) (lf 29152811))) (node (node (lf 7118946179815563) (lf 21918928926) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 24340417173) (lf 24444431388) (lf 24340417173) (lf 24340417173)) (node (lf 59089609) (lf 15418152484922) (lf 59089609) (lf 59089609)) (node (lf 64868023) (lf 7329638200133644) (lf 64868023) (lf 64868023))) (node (node (lf 14592728181394) (lf 12806293058614) (lf 14592728181394) (lf 14592728181394)) (node (lf 33738815147) (lf 12528167971870) (lf 33738815147) (lf 33738815147)) (node (lf 65385113) (lf 14521858017292) (lf 65385113) (lf 65385113)) (node (lf 198921) (lf 12939141607444) (lf 198921) (lf 198921))) (node (node (lf 7824008820896910) (lf 20417886232) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 17070649) (lf 17072526508072) (lf 17070649) (lf 17070649)) (node (lf 120549) (lf 14525087119402) (lf 120549) (lf 120549)) (node (lf 219451) (lf 6626366291203108) (lf 219451) (lf 219451)))) (node (node (node (lf 9710085) (lf 217471) (lf 8316593774820412) (lf 9710085)) (node (lf 14914706959) (lf 8952244107526168) (lf 14914706959) (lf 14914706959)) (node (lf 31864494789) (lf 12805998670900) (lf 31864494789) (lf 31864494789)) (node (lf 12885122300288046) (lf 8315212405953544) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 41754247) (lf 17480961031198) (lf 41754247) (lf 41754247)) (node (lf 8470160935) (lf 28476211228) (lf 8470160935) (lf 8470160935)) (node (lf 7755433910044820) (lf 14595931543616) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65147) (lf 6909074999375884) (lf 65147) (lf 65147))) (node (node (lf 48049799) (lf 14594750326842) (lf 48049799) (lf 48049799)) (node (lf 8740170269) (lf 8950595645378590) (lf 8740170269) (lf 8740170269)) (node (lf 128735) (lf 14522663851022) (lf 128735) (lf 128735)) (node (lf 217369) (lf 13491071125540) (lf 217369) (lf 217369))) (node (node (lf 84517) (lf 8947708622027800) (lf 84517) (lf 84517)) (node (lf 28641168005) (lf 15417347172396) (lf 28641168005) (lf 28641168005)) (node (lf 27576901) (lf 16246163167282) (lf 27576901) (lf 27576901)) (node (lf 213321) (lf 8316453114640420) (lf 213321) (lf 213321)))) (node (node (node (lf 10231303) (lf 14178129583128) (lf 8177093504442430) (lf 10231303)) (node (lf 32664021683) (lf 24979722268) (lf 32664021683) (lf 32664021683)) (node (lf 6020685853485732878) (lf 8740316997789748) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64349875) (lf 8175849306094600) (lf 64349875) (lf 64349875))) (node (node (lf 54870665) (lf 26221245484) (lf 54870665) (lf 54870665)) (node (lf 8739122729) (lf 17070915889180) (lf 8739122729) (lf 8739122729)) (node (lf 111303) (lf 8740319682144328) (lf 111303) (lf 111303)) (node (lf 33353279) (lf 8314800894396430) (lf 33353279) (lf 33353279))) (node (node (lf 14863981684872) (lf 34134096960) (lf 14863981684872) (lf 14863981684872)) (node (lf 8740697647) (lf 24441805864) (lf 8740697647) (lf 8740697647)) (node (lf 24422941) (lf 28364587050) (lf 24422941) (lf 24422941)) (node (lf 199973) (lf 13079559568426) (lf 199973) (lf 199973))) (node (node (lf 31052353159) (lf 17475181238296) (lf 31052353159) (lf 31052353159)) (node (lf 102985) (lf 17069305270316) (lf 102985) (lf 102985)) (node (lf 60132005) (lf 16385215355964) (lf 60132005) (lf 60132005)) (node (lf 212309) (lf 16789862903846) (lf 212309) (lf 212309)))) (node (node (node (lf 52761223) (lf 25007256604) (lf 52761223) (lf 52761223)) (node (lf 15717393957) (lf 27669322780) (lf 15717393957) (lf 15717393957)) (node (lf 23102650357832) (lf 17479207780406) (lf 23102650357832) (lf 23102650357832)) (node (lf 17075377129652) (lf 11428944694284) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 11416121877) (lf 26221245486) (lf 11416121877) (lf 11416121877)) (node (lf 5624718865320142888) (lf 17063668111390) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 31765077) (lf 8953903038656608) (lf 31765077) (lf 31765077)) (node (lf 62049) (lf 11703824700436) (lf 62049) (lf 62049))) (node (node (lf 9998687764228108) (lf 17482447125582) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 17062194735) (lf 27669332008) (lf 17062194735) (lf 17062194735)) (node (lf 115297) (lf 29973573668) (lf 115297) (lf 115297)) (node (lf 219439) (lf 13494292351036) (lf 219439) (lf 219439))) (node (node (lf 10421728490834952) (lf 7049401782529048) (lf 10421728490834952) (lf 10421728490834952)) (node (lf 28104297097) (lf 15417347172398) (lf 28104297097) (lf 28104297097)) (node (lf 12674634408839240) (lf 16799286225004) (lf 12674634408839240) (lf 12674634408839240)) (node (lf 207763) (lf 8175716430542890) (lf 207763) (lf 207763))))) (node (node (node (node (lf 99979) (lf 213369) (lf 16380497262648) (lf 99979)) (node (lf 14645746213) (lf 8739488605966360) (lf 14645746213) (lf 14645746213)) (node (lf 10354461197) (lf 14595931543598) (lf 10354461197) (lf 10354461197)) (node (lf 62772939) (lf 6625950216243208) (lf 62772939) (lf 62772939))) (node (node (lf 9434638161548292) (lf 21918941214) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 32932981413) (lf 15417615608860) (lf 32932981413) (lf 32932981413)) (node (lf 109267) (lf 7895892866672698) (lf 109267) (lf 109267)) (node (lf 31779385) (lf 11701116228620) (lf 31779385) (lf 31779385))) (node (node (lf 77335) (lf 13770115551286) (lf 77335) (lf 77335)) (node (lf 8809175004832922) (lf 12803045880862) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 47643) (lf 14523737072652) (lf 47643) (lf 47643)) (node (lf 198925) (lf 6909076073117716) (lf 198925) (lf 198925))) (node (node (lf 30241275545) (lf 15413589063704) (lf 30241275545) (lf 30241275545)) (node (lf 102083) (lf 24441805868) (lf 102083) (lf 102083)) (node (lf 120551) (lf 14526160865322) (lf 120551) (lf 120551)) (node (lf 211265) (lf 12254093272100) (lf 211265) (lf 211265)))) (node (node (node (lf 43324037) (lf 21917356056) (lf 8317006091683900) (lf 43324037)) (node (lf 7933291059) (lf 12390725860380) (lf 7933291059) (lf 7933291059)) (node (lf 31867640461) (lf 14042952400948) (lf 31867640461) (lf 31867640461)) (node (lf 62770895) (lf 14311925772296) (lf 62770895) (lf 62770895))) (node (node (lf 42278541) (lf 24470383656) (lf 42278541) (lf 42278541)) (node (lf 5588619561984085014) (lf 14045636759580) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 48729) (lf 14596199980096) (lf 48729) (lf 48729)) (node (lf 66975419) (lf 8386818638116876) (lf 66975419) (lf 66975419))) (node (node (lf 9855475836790792) (lf 26886312000) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 17070621) (lf 8740314044999710) (lf 17070621) (lf 17070621)) (node (lf 108187) (lf 16246153730062) (lf 108187) (lf 108187)) (node (lf 212253) (lf 16377289169956) (lf 212253) (lf 212253))) (node (node (lf 30783392389) (lf 20417892376) (lf 30783392389) (lf 30783392389)) (node (lf 7473132551373956) (lf 17479207775276) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30722629) (lf 28369779768) (lf 30722629) (lf 30722629)) (node (lf 212301) (lf 8316590553594916) (lf 212301) (lf 212301)))) (node (node (node (lf 43851399) (lf 15419375140888) (lf 43851399) (lf 43851399)) (node (lf 8527149196461202) (lf 33317474332) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 32132402831) (lf 12806267106358) (lf 32132402831) (lf 32132402831)) (node (lf 31779413) (lf 8177086256685064) (lf 31779413) (lf 31779413))) (node (node (lf 75283) (lf 26894700588) (lf 75283) (lf 75283)) (node (lf 16255315497) (lf 17488066179100) (lf 16255315497) (lf 16255315497)) (node (lf 126675) (lf 8740320219015244) (lf 126675) (lf 126675)) (node (lf 34290392767) (lf 6626913094231054) (lf 34290392767) (lf 34290392767))) (node (node (lf 8141339) (lf 15420057501768) (lf 8141339) (lf 8141339)) (node (lf 8740695583) (lf 24175994920) (lf 8740695583) (lf 8740695583)) (node (lf 59095765) (lf 28369305660) (lf 59095765) (lf 59095765)) (node (lf 197927) (lf 16240655521834) (lf 197927) (lf 197927))) (node (node (lf 15829951136902) (lf 15413589072920) (lf 15829951136902) (lf 15829951136902)) (node (lf 14112034313) (lf 17482160576556) (lf 14112034313) (lf 14112034313)) (node (lf 29150759) (lf 16797532219452) (lf 29150759) (lf 29150759)) (node (lf 221525) (lf 8175715893671974) (lf 221525) (lf 221525)))) (node (node (node (lf 13764332424324) (lf 26886311964) (lf 13764332424324) (lf 13764332424324)) (node (lf 15719494197) (lf 34124356636) (lf 15719494197) (lf 15719494197)) (node (lf 54894281) (lf 7473130105772086) (lf 54894281) (lf 54894281)) (node (lf 17075373451444) (lf 12940773193740) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 11422415381) (lf 27431573550) (lf 11422415381) (lf 11422415381)) (node (lf 8202774059) (lf 21223201822) (lf 8202774059) (lf 8202774059)) (node (lf 31765065) (lf 29972566024) (lf 31765065) (lf 31765065)) (node (lf 197891) (lf 14315164835860) (lf 197891) (lf 197891))) (node (node (lf 9998691925764108) (lf 17483252431956) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 34275686071) (lf 34124365864) (lf 34275686071) (lf 34275686071)) (node (lf 7931769028452512) (lf 16246159497252) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 207155) (lf 16380510395452) (lf 207155) (lf 207155))) (node (node (lf 5370334616419582986) (lf 8949357889481752) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8177095005538440) (lf 14592978742318) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12674634408300584) (lf 6905775927597064) (lf 12674634408300584) (lf 12674634408300584)) (node (lf 217441) (lf 8176266186360874) (lf 217441) (lf 217441)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17b9caa0d785f60e280120ee8bd67318c2e0ec858271c808a70081061578f360dfa13a72ca13e705820a118853e3bd9c92383842e3b5840517bc3fe3cd837e17e85ed17de13e7058baa73283fe84e8b961ffa15a71f9cbe3508b622ca901271a8f360df9cb201c87360d783b60ee80a202f9c0e0428f1e17d9caa1609c720718ca60038cca1c88dfd3c7c55e84f9c162ea9cca0ffa13a2e587fe8569c7e72f8d422d88f360df85ee72a85823c750130d7868e0e28b2a2cba1493cdc37e0d783560d69c6a71c868e0e28b2a2cb83b612784111a3c01200583ba2cf841517ec37e0d785f217d9c6a104840e2cb901117dc5fa18085f50dfe13a72c835e0e1837e0e045f771c852272445ef84f9c1684e9cb217b9cca2548b7e71f835e17d808a0e28b962e89cbe7308d421a38da272485223c7dc723298462202ccca3bc8723413902d1a3cba273085ee7329c7e1589c721488da272445f784f83fe84e9c7e0d785f6157856271c852272494ce2e8838a00483b117ddc0284fa13a72c85ee73297b6082dc1673289522df80721cd9c7e71c81c632984623bc8e023958f5640b820a081875a332813a17a85e65a645ef84f9c1671f835e2ea838a0e18016022853214f9c0271c9c920b981c617d85621c8848e3bc8e023cd868e111842e7309c6a12dcc3610543ff0d784b67328baa0ff8809118c1c612343ff71685ee0ff9c6a84f9c163c79c020b9846212d9cca2ea976b0d7901300583893bece123be44630d79caa118841630d9cc211194c5118c466118a1353c7c4b67328e472ea844f0d78e450ffdc7e17b9caa1c89c5a12d9cca2ea835284f9c160d7844e17e83fe7008e4702283890ffc2e6041842e1a383fe3b48f3517bc4b67329c5a0d4a13e7059c7e17b9cc23c79c924049c6a10ca122013808a0269c0272c888a0b981062dd884e5da8e460509c7238f81c615985fe3808ef2123612312d9cca2ea95e70d78389404c4b673285ee3c79c922ea9c5a0d7838a730835e005808a02684167009cb22228c4221384465799cc53c7dcc22ea835e14f8392005808a0269c0272c888a213976a10d9c6a186840d17bc4b67328baa0d785ee202dc9214f838517bc80a1929c5a84f9c1671f835e3258c8a72fa12273183d635185ee71a8c3610581220459c0e70082e611a94e917bc4b67328baa716835284f9c1671f835e10b9c02022839214c9c72071856617f848e17b8ef24138f1d202c64a716a1223229cc62029c6a1159745202cc8a731835e30d84160489c0e11a974512ddc5a202a15271c855e71f856a72a90120d7852212d615f1ce809a2eb8781856c94e2549cb2855c73a0268bae1e1480b2029c595edc522404cd9a7244e5f2848975202dc7e84e9cb22dfa15672f8d422ee83d64049c7e0f5835220280ae5ed9c0d386ce1a397615784f9c1684ea15271c835e2e5838a0e1808a1489c0272482e685554cf7009c160b994ce72c4ed34138ed1855dc927009cb232594cf730888a213844653361530d4a13e7059c7e0718ca615984963bc8e0240ba13a72c8b7e254a14f34f8cc984fc35e024a13e7308ba20e4853a1519c923669cc9404cebe38090122fc614b0ee8026105613f851a13e14e9c91851c092225c35e0e0488b2258a622226143208888d84fc54684f4e4701a873614b85327059cca0b98952050875a3918f5f40d8f5d84fcda2732469f32b84c10dfc092705808a700804e00587360d78b2e2d88ba22ea837e7309cca21389521d68f563d78e023838ed2391841671a8356309810610d840605085f20b9869e724613b0d7809a2eb8389579d74e470845611a9c6a70395e6048840d579cc42312974e5ed95e5686c0be0ee57b70639c29579dcc66869c0e232846e5ed9caa31a815a5ef870257961377039cc60488c4210544b718584b612e801a2cc839184ccabe2828afd84bd06a3a4612b2688e9a4118fc9849c5e216d85e64de606b16f85ea4fa603381aa04a1c9a03181ac72a1cba069848dc921cb9c7d847c0aa2ee83a12bdcade2bd8dc22a088c13ddd02a3dd611b00c80122e98785845cade24f8a0a27761132b78a1e2c0441f18984c62d2841d843cc461054d871918d833618d822d7610b8338336841c2ce012480b2ee83a51ffc80a26b87fd840c73a2598ba61e24c3f30f8c3a2a360ff28a82b12ffd05e3eb4bfb2ff8b0e2fe60fb2ab895a0bba0f73ec90463a060f339f905e3fd4f972b989de36d8a8d389ce263e560ef35f8dc983acade2448ac22be4cb335f8cb213060e7310841d838cada281824217983120a3a0df3a4906a39860db28b82b141ccea24019071835cd2e2d742b70b0865a18342a30ad89b60a860d31f1875223b863b3d690523e7463718e8a8a18d60cf09782ca0cd60c7831a0cb555864e53460c719486765e160c32b682be28c60bf0b4832928cc6be046497f24e897e28c895d82ee0be82e98ea169988d82fd42e4fe859e4f760bb17285b261a411b0928309044c1120468a8d) (ReplayFast.packedGroup 6 0x88762f305280498bbc93a25662eb2b796918b9ce7e3d04f4b3d28731860caae86062e328b8d598b7c35e15362db3588bca27762d707fa1818b4cd1235662cf07f82f10e2c54e0e285518b2ce9a3c5857d385c00e3fb8e158a4c6fe8a462c709082858b0c1de0bc411b2b686f204662bf2b99cc50e2c0920e262bb2b686ea0464fbb27582a53e1d0063ee44b741a8f850a4c36612d427f0a4898a09f62b71bba28588fcade0cfa23d8accd5285e93718abcf0e3cf4a3b2948a3a0bc62ab39a8f45261c98a261857d25ac93e25a5ccb24f9cc98a9c6ba1cc62a337a97e11d8c762222629f26d89da356629b3458c0235462972778d5230587a98a4c49e859622f27ca22d8a3dfc22129d398a2c2522ba833a0c982b20aa8166083a2498a1c39a15f4eeb40a8ee98a0c1ee0bc627f2ae81ea884a27b5aa8285897c93a07ba25d89dc222085804989ccaea09a82d20cd626f0b0865a07a82f1162c81a2a3458716189da162626b2ab81ee090a189899c25a28582a9898ca6629a863d897ccbe25761af2baa1ad896caba2818cbe87e62572b7a23d873ca6a296a1cd894c0fa83f624f2ff903d892c0f203a8049891c60e3c48f274178f25890c93a1d289553c3d06a3c3623f2888b013f0d06a3f089a188ecd1e3498b5d88dcade24a8a1a2be62331379e653d3cf523d3506f41b8f9340a8f9188bc1ee0a1622b09185c2889caae5a9c1ee32fa1895a6c9362c1517345c96a637c96990adc47e0ad60bf2ba870282f62231278551887c90e233621b3468d59885cac22478af9884c1ea1a182f1883cb960e1446724f84653a9cf523a9620b7b59f021419e69864cac22488afd45cd69a45ca1913c5d0463c562073fe8e6b4118e69880cd163438b5d45cd1725a661f32068c8223061d32b382c62bc8ff241a82421b7a1d1875e1d63a4618f35e8d762d7403700d814d85ec94635d8cb5397c93e397497324f8ac625c617724f897125ac75e25a4f4b3d28ea20c354a724f8969400d006400517345c8d125298d5985bc2c219482f1529ca1e52960df0bc96ab39f8e655a8c2be090a15a0c2569f83782855a5c24286855c335f870237154a737d96a14dccc0a85d517345c937287ca16e0d196a145dcbe6358517386396aa45c917685b96a2529969e3338cda287a179529d5c207b94a5570e18e5aaa16e5a88a1e3448ae65708dc2299969324d8af9570caaa32e89f224e895e3ee90063c2a18e5aa969a344917245d8c7a31ca1fe5a48672172a18a147823e090824611e95c25a5870616361ff3348cde2d761fb07ba18324ea18187dcb8e33e61f386396aa85b96a287bcae62878b0a3448b022998c9237061eb11fa015879c49e18f61e331ca1df31e8b5d876ca2e0aa61d741a8ff1874ce920c261cf09a832985cca2e85c61cb0b381660c961c7172a1c5862c9f224ea189871c93a27c824207d82863988e6641a905e3a48fae0c28a3e25761c3346a1bf289a1bb3058d6186dcd1a09aa1b3127858d86bc6fa09aa0bd731c6fe73161ab0b18d722b6824a11f86d61838f264178e960c2617b344a179869c796201505b4179059868cada1ac82c60c2619f11f851d866cfae865d05e3db4fb34118fb1864cdde5aa618f3779699862c95e0a1a1873eb905e3996183257a17f3ec90463a082f185ecd6285dcd122b98c022d78d7a31c8dc185cc25a0aa4c3f24f8cda30f8b5d85bcdf65a64ea34018ea139fd05e39f616b3a4906a3cf61670968d2a16361630afa0c2856c2f2854ce9241a8e79852c25282f61332b7a13184fcd1284dcce2848ca12356610327e8af10ddc0760dd5ccb2b1875e25b4ebf0388ebe4138e2d2f6cbde2f689dd731cd7e730cd2a3715cbf2da8d3a2fc43bf0d88bde0ef5c7f021814d39cd00639c5c732e9896633f5c6b2898d590e7c56a2ef839d716cd462fc5c170498a8d703c1161035c0328b82ad5edcc3610450330da903130bcba633b440330b845e0428401533cbce6864af726b89b22bd503307485361a744672af89710e7c34e0f184660e7502f04884153d9c736213875921fcfee3d9486b21a887e2a3500f1e688053d5c79e0124f371cd89521d54f1f025896608d43bf03283bd3bcc0968404d5735589b235942d70b682d60124e434148e4137fcdfe0034e770b5863d38ac3521598491381ce060034e231ce887a1e24e131cd8b7e25487590e4c35e024853a0e448733508bf9218c8722188a8d383d04e3bc4e030a38d2f38a8e752d8c73a1e248bf03289dd202cf621c8d02240c45f70718ca60d68f563d88e023848ef2396903217d849517ec5c233245f733285c208143830d7808a0e045ef4138ebd0ffc35e0268bae0e343af2c98e2240340c31cf80c222f8bd21ea437f2d7804a0eb8b5e0128d2e09b8595082c20a132837d082e13e7059c7e0d783fe84e9cb20df8f364049c6a17b9caa17d838a00483ba0ec8bce157858272f9c722db81c608285fe724853e73289523508ca62028495082c3fe4049c6a)) (q (ReplayFast.packedGroup 6 0x3bc8ce25d986a207a868679060fb2af8af9834c85222984b63de4c3f3338c3d81acad28d756a728596a55edc73683456a328b9cc541ae2f68be505f2aba2d5414cada5a8504f2aba1f917dc4da17d50472baa109410c93a83e5037342a2b540ac9fa87450272b6a1c5408caba884441f0da841d407c5168cd500b2b8a21d0ddcb860dd50070d897b53fbc3665ed4f672dd8f653fac5e281a44630d684613d4c3da847468f0d9868d0c3cada0c344970d68495124c35a124449b0d68499123c35a12343a30d483a10eac3520ea44070d58405102c35610247531cd87511d5c7361d5475b1cd8759258c93a25848ab2b488a9257c93a257495724e89550c5cada0c543072b683050c4cada0c44db32b58db122dcad222d48b32b488b1229cad222948af2b488ad0dec34e0de4f333d48f313f5d0063f54e8b4018e89382d0363824e074148e053d6d0523d64eaf4148ead3e0d02a3e04ee340a8ee13b3d02a3b34fc74118fc53f9d0464104f074118f053f3d05e3f34f7f4178f7d3f4d06a3f44f2341a8f213cecf3a4094fe33ce901d3e9cf3a3e94f6b3ce8f69393cfee3934e373fb8e35396d0223964dff4138dfd2c9d00a2c94a573fa8a553f7cfe22954fdb3f78a553f5cfe62954fd33f58a553f3cfda29549a33f389a13f2cfd22684fc73f289a1387cfc6268400f387800d382ce0a00343a70d483a58ddc24a0c2cada0c2637327e8af32b38af125aca0e2b189698dbc2520ca4a332b68a31864cade864636b28ba2fd384c07238444030d5840140bc36640b5a1b0d89a191a7c36a1a7610f0d9a10d83bcae683b4cb30da8cb1839c366839438f0d7838d1dec73a1de47871ce878532dc94632d41db25281d90e1c35e0e143c30d883c1103c3661034b072b78b052c0cade2c04aff2b78afd2becade2be43bb0d883b90edc3620ed43b30d883b125ec93e25e496f24f896d25dc93e25d482f1d0882d1dfc73a1df47831ce8781231cae22314b0b2b78b091eac73e1ea44130d98411106c36610644170d98415232cae223248c32b888c1233cae223348d32b888d1374cae63744dc32b98dc1372cae63725c4b0829c49130c36a13044c70da84c512fc36a12f44bb0da84b9836c25a83643332ba83310c9caea0c9432b2ba83290cbcaea0cb4dc72b98dc5373cae63734913286891189cc6fa89c617b347a179533c36253360eb286a0e9833caea833636735e8d7631e937287f8d550cdcaea0cd63633148ca18d7c30629388a98d6c7962408805840c24627e8ace0a3a20684061f323588e6238979287c97958d5cc1635461cf1c1a1cd8d4c24615f634f2f18c198d1cabe88d634337697a58cdc50a1469f49893ca1246c91b637697a63448d5a358a1cb33393715e8c9f634497a15e6cf263a556a70aa82b2084a249578caea8724f6f1be8d6709a858d256c5ba091a1891e2d6922568f6e28991b6305a21624a8d6635889d21fd88062e980821e249132b78ac22448afd570cd123584f6f5a4979a256979e28989e646c91b637697a62b98d1273196a65d9a3420af82c257895c25e0495b5e6969245c978e25689a626c8a2e287939e3db979d3ebcaba0b0866a0bc4f6f03581ee27a8aba46c91b637697a65e897820b0866a8caa1fa17485ba32e8d565d997763008c0a4dca18e1298cb5256d79a5e3969245ca24e8cd939e07b8aba256874a8859791256c0d627a893a2568fae4178f6e399827e0a085ba26697761f68d1a45d633f331a3418cdd79a89383468cc62172b7a2158cccade8cf61978658f7d893d79e5e3a24e5a4632f09682ad893caba46c91b637697a634496a673197661a189ea5e8a2d60b09781731cd123568d6233493715e8cae62b38d7e7318dc237197765d18c821c0979657888e205682be0928af287583055a9ccba356569345c97a28d1939e5a496a65e68a0a8cc56a75a9978e286a3315a9c5ea0358bea89356938cda3464e7a32e2b997a25a99cc65e082c219a969288d8abe89697995a4e32e2b9a33645c97a28d1939e17a978e0358bea5a4a24f28181ee897a24e3eb899e4178e660a256a78cd91725e8a3464e785ea2ae9776091a34e88d8abe5a997998d3d7a25dd8d068d1a3368cb91724e785ea2b9978e2faa24e5a4d79a2af9691893ca0632fa25e8938d498d2c16605b8049897ca062aea25d8d1d7a28d18a228cc63478cda32e2b983468cf63432ae86868b5633f24d8b098cec25282f63375e8a33337b979d8cbd7a237597a58cae0de09f63270cfa1ad852cade0cfa149899c21e89963232b682420c2631f2ab81ee85b620f0d7a20d8c6ce6a0a34f734118f718c5c93a07ba16e83d89598c2c0d6177a3098c4e2e61cc60e3056a0e13d2cad23d24e8f3d48e8d8c3c0d68c2caae07b827e5aaa16d3a4ce9241a8f3e1cc62a38a897d93d2c15a3d2630716ba2a53bdd0363bd630317497658bfcd1a358569b2b783425a662fb2b98c823708dca34a8709730caea1c19cc18bdcaea320817637089d2) (ReplayFast.packedGroup 6 0x92f9d467fe842e7605d4710c844675164bf81b9fe210d9d690b7c2de2a363932e8a39257964bb2e895e58dec9e68de423b279823992dc65a41764b32ea838592bdcf21089ce992ac4427cb643f90f8e95929ce6639f82e9928e0f20bd649f3108411926c42a781649762d994611f991189ec24627ea279924cba20e16393007802288e42fb2ad813a0be42ff2f5a3910bac2ea28f82fd28dc8ae28d8af1291ca463f1648f024809a25b648b2ce801e2d6822633ba175921c15a0c46483281828591fd4a685d8096089482b20a8049732ca0e732647328388058d2c086023896d41bcc6a1e4881241b8db1841e4728d2a4720cc832e099a10591ee23a373635b8d6a22d91dc9b6275880105cc7a605c88c586ac65e86a64730b2825e0ca646f1e2875191acbf6919c0e2918ce36406627b07a8aa289ea26d917c81222b503b07d9039913c1f64d0579f099979d3c2c1ee27c82be3c264270918242520569f2b0a44d1f7cad21e487dd412c2be8c8503f07da42522cc15a22c8315217caa61d2885d40ecaaa8624f0b092969e8dd451f2578f0a147497f07282711efc0921eccbaa0e3428b24e87b23ea8fbe2ff8fc234b903e0a287be3524963090969e8c847b324e897e258903a0a28e6234b8fc241287b140ec7b61f28fc240e8d492f1cbca2f189dd916c9e627c89ea50e471f2ba8ae61c764570918285914c74a8bb60ab315874a82a64272aaa4253e1c9062c14f0b3e18f09913c91e2c1619f197a19d912c2c22ae866a0bd644790087f5910c5a689f641707aa41590fce7e0bd4e8b3a28f2d08ee1d68fd422f08e801a08b643b2898c161fd64270918cc690963673448dc68d98dcd90dd37235544b312c849e33e6433287a219003cf6a003642f310841590acc9a2be48b38ad88b1909c5a686264232988af9907ccae33d641b39a8281905c5a60a164130458415903cf0e398640b23d88c9901cc9635564030208b618ffc7422a363fb05683051ecc7b235263f72a58af18fccc8223063ef26b88c18fac74a81d63e72f0a18d8f8cdc6373a2d23588d7a35d8bc22e38b5d842e18e37054cb0b186de0c3478b3da8eb902ec0ba8428a228f78b022af878a53263df02e834684263db2e787818f5ca2288563d30af81198f3c1520c963cb0af83095e9c7aa277485f25597a621763c735c8fd18f0cb4233b63bf2e9877932accaa33b63bb35f8dd18edc9d220163b31e588c15a9d5e25a963af0af82f18eac8123f44cb73438cb58e9c08e1df63a32a1888d8e7cba61e1639b1e497458e5c7862e7888d8e4c0be0f0638f8758af18e2cd12370638726b89d60ab63832eb8b613ffcf923ff637f09482b18dec95e2ff8ff62bc63731b582c68dd4ef32828ef18d7ca1a24a8b098d6e2065a4634309185c288b63371c183298c6caaa07d8cc6257606b8c6a0698c0ca0e336876a529485b2168f823a162fb1c0a2d58bdc02a08962d735f8dc58adcf923a74d2307da189268e18609f44a734884a632d47df2688f761f762972d788272098c76230624f0b483351f8c7e2866e19a2555797098979581ace9a3e3a069208c822221621f09185c20a362131e488a987ec0821df61f32078a8d874ca1e2be61c726b8af9865c2420af830541bd06e229610321497a73e08fb55e8c7d286588515e7c25e012579712881d95e4cba61e0578f1d29e5133fc81a2304cf333f8b3233c57832878b091f5e19a1f551b32ad81ee88b874a46c4b273858b255ddcb921e057672af8a0a2be574720488a55a4caa28dc4223529a176088878146dd1b6529539f2748d6146dc0961e051b3861a2ed45dcac22be4ffb2e487791e7c7961fd40bb5328aba1e2969228491724e7879e5e380d628080ba235890e24d97965e787928dca0fa3fe97763dc8d1a45d87dd3bccabe2c040bb5d191724e7879e5e380d65328aba1e29692284a1325e780ba23888e65e597922b1881a46c88863bc94a625b81323998ce20778e7e5d986860bf51b35d194ca1e2a1325e7879e5e380ba238979623997922b88aba5a491b246d877637697a65e8a1f241a87a286340bb5d194ca1e2a1325e791724e7879e5e380d62ae893e5a48a126b49c2a83e977634680ba03f807a020a1c677f57474e7879e5e38a0245c80d65328aba1e296925e088d6064890e24989365e597925e7834a20487928dc8ff23fe84b63dc8e6a22987d61d18ef229aa0fa5dd826a0cd97461c18c6a5e960fb16ea1015e0c79e5e394ca1e29692284978283e979e0d288e223997965e4817620688ca320a3415e0d39e1e7978e45c94ca1e2969206a97813bcca125298ef225b61c707a897633897655e0c0d62ae8a1283e979e37697a65e897821a6866a724426f01e808225b40bb09b80ba277611f1dd94a51e7c9321e794ca1e2a132842d79e532878a89396913bcc1de338a30209f479f24c94ca1e29692284939e83e834a2ba81aa3058a1283e979e24f91b620187fe8d689d6274879a1e7875e5e5a2965e488de))) (q (q (ReplayFast.packedGroup 6 0x68a89ce692845e5c29b39273da2a680846e32299fe939845269884326c589ce6bd5a633229b222739b01692db566eb842e10884326989b068a89be568ad3a295a5a034e880b9401cbce2e595e600483b9273cae22b98bd60ee8c860049b91271cc4240b446f2739006271a4aa06093a26b29ae269a846e94a49c740193a202e89ce29c8a6e680863e12b9a4a30d841600f8c8a32589c668a5a836689a5f31a9985271cc360d989c627290122e88be22d75a4f4048be1692d3a202e9a0e14c9bbd680d3a202e960e1049a4e6e68c361119bc1401c1a24e880ba2739a4a6809012683900630da1e610580260ec5a4b2b88ae62ba818e5bb95ce5bf96b205686f669e5a034e880ba2738a7229b81a206a9a0268c863e14ba4ed68cc40e10480166e45a036838c9668049cf2b98aea1c5a54e94d89ce4e8a3de935901293d81a206a9a0e68c8c966b45a332b88ae62ba96ee57396fe5ac815a31a9a81273da3227390124e88c3610581166b15a334e880ba273901268749cf95289ce30d84160059b8a92e9a2a45c5a0f6ac9a4a68c843e69749cf06089ca26a89ce358844e04582926839aa9273ca5a04584162d38b4a2cb8366703862627189ce26a838a33aa34a579854a06780ce89d5ac768a80b94e8d3a2942a5396adc1160a45aab45c9a1f6b19ade10f9aa967fd9fe6cc842a6ea59ff108843e6d353a34e881a24e8a5a26ad853e6aaa51a0f7819e67f5a173138b5d3d4c3523d45a076859af60f29b15680da066b99afa0f69a01681db0e68183ce6875b0f0f283e66c65aef127871969dcb3e1055a0f69d819e6c39aee0f29a0d942c1a24e85b8b325a4ba6e2a50a6be83c66c6650b0f583e26b95b8b6c39b8a0f39aed8a8c08a92e5b932cb95e56b5c116103444f2e5844d69dc19e94283de0f19a0569cc0b606e53a369ca59e4e89b9269c9a6a6b289ca2b989ce2baa5221c6849e16494ce6b55a7396293a20639a721cb9a756e4d3a2966818e1ca9a7168ada2a6aa843a6b15b7b2f383b55c7cca6126571b37a972d4e8d3a26de8ae22b78aea5c78dea574971a05696b56dec9ca26aa58a06aa4ee6de85468a85b7b6b4a5a66de8c966e465a71cb9a160f79af5962c1aa2728ade2738aea26aa58a9698d5996cc2c68c865af2e5a55d93bcade2738aea26aa4ed957c07e5795ab36ac844210e9ba96b4e55e6b49aed96aceb638d80d9969c54293b5ad368383e66e25ab36bd84466c053a368a9ab61cb872a6b19aca6ac9ad66ad872e6b189ce26aa5a215082aa2b88c9e32391726b49ae2177889e4e865a327289aa8a8cd5a9625ad76b589ca2b98ade26a9ab63588d468a8659f68aa53a6ac9aca966c72a6ad5ab327289aa948861a6aca58a1099aaa14f8d59965cdda666659316e8f09963cdda4a8658b2b98ade961cdf237d8dde67b65832b98aea49792b21b9914195fd65e1d296511b5c6d659a65131b998bd942da020f49ae5583cae62ba960e942a51294a57972f583b5083c20e5e5657b02f83b1942e57a583e50a583657b2b98aea94a963e95dc6f664d652b2b98aea60ca52a879a57257f86c257d65731b386f25fe560f2b98aea58398161b395f9583cae62ba86b21ad960d95bcdf6377985195acae62b7a561879ca7229ba1e5959d832375982d958d82a3769831957e55e0fa83de6be655f68783e2680655b02d83b9955c0b60ec655302d9bef2f383b96efdbee6ef8d966ea5b933679b916fbcd9e3669bed5c7cae22b98aea576971e05696b9572c0a6036507341c95da1ba96d141cc6f61bb95c936cd07236c654f2b98aea1898715952dade3679ac5951cdee668654327d995994fc6ce1b086b658a653b6b1872e6ad653729c8a6e2728ae62738aea18f85921c665331b996fd94bc6f21b6963d94acae62ba980a57f86e660c65232b98aea1c5651b946a521949cdde53065232b98ade3779731946cdf6946651f89282ad946cae62b7a5175bf8dda5bd46d71b59935944c6de1b89669943cbd60ee650b2b98aea1b286c61ab964d941c0aa0e965032ed8bf50e8c0ae11a83a15c2cae62ba970a1c664ff1b2963d93ec6de60c56e31b396e1939db4e3679b310e8cbbe0e8570b93987155c1d70a5c188de5c064f72b88ae63108bd632164f3048a0e593bc2ae0d264e729c8a6e93964eb3588d5a300a1fd8fdc9e68fd64e71278645938c8425c064df2fd8fe23b264db2f59a19935cae22ba812202f8179267ca2e358457b13e85027dd457715e899e15d64d330d902d875c0e23da8e39788e1d6788850e7cf61d713884de784499b1e488e222a47f31fc8b920208785217c9ea217411f073811e0124983260899a2bca1d60c242a728580f208682a538acca638a64cf0208b921fc8781932c08a05364c706681ae22164ab310a4117cec07a03f5d5315681d21315d437549f3a750842a7495f3b10da4a9754dd7a7db84267fc5d3774d842e10e9f3974ddd521089d35930c43682264bf004802a08a5ffb00f80220535d47) (ReplayFast.packedGroup 6 0x9a7cdf6376999599dcdda37d9965928cdf699d611f3368a1284758d3634a4a1935c3429354a972798a95914c9ea914428b2808289922c042922505b2ae905941bc8da41b6443091a4411f8c9ea1f851b327c91b15edc05e5ed669b2078c4d9a5c5329a4ccae33e539f26b939d9a3ccc6650668b1af86c6601668735fa3899a0cc0a357647791d98ee1ba98311e6cc061e687f599fc15a22b637b07da37999ec94a25184bd1d8c91a1d863ff056a3fd99dcdda668503716e903599cd6b205696ed977ca1225c60fb035a0f994fcc0a355640b090831116ae5de4f285aa4fa63ff1b183118fcc9428ff4f5b3208f59405c36a94f4e5b3968f612a5ca962554f5b206a409162cae21624a3f27480cd28dcf5a40544730c384723ba8e9d22bcdc23718c661a98a360c38a3e2938af23ff88ad28dce9e84b8f923fc8a3523dc81a23da3f120acc8220a666f243a3f11e8c7a2402666b1ba82be8dd617b85ea1e1999c66202e666307b895d997c01e0108225996c11205366571989b9120fc83e9394d1f3478dc5994cb9e2d8664f5bd8de25bf664b10a9ea9991d37e0dc93c921bc86e1e0460b025860925ec6be25e66431d2953598fcf3a3b256e31ac96e1086c24a1af8311027ca2a086809d98ec36a0d88599634c6ce634663784ba1a198cc1de3eb662f370a3de878628709286ea8a1662b2e78b9a52962cb09286ea8ae839a8b266270218229988c9b626c858e12797e9987ca66986c70a37166171bd9819984c91a1d78885983e2e60bd65c701683798e5e396221634b248a1316e4cab604e82f55fdc08a0459b921054ce7249888925ec6c65fd4777339877625e476f213933109bc74a971a399027c76e09ba34a923809d982caf632089062988a66230a6072748dc18e6c8da8e666031d78a0e3d580ee1fe65ff1d787fd32accf22a08a6632a87762e6888130bc96e30ba17597dc5b617385e64f165131bca511971e5c697d65fb1d2a5f727b8aa625565f32e7877997bc9065d9482f312882d97ae0762139d71979c9be37044672828465978ca1a1e588fa1fe4f571cf8f55977c5da170985d911c1de67f4f8723e8796286a4468694af732089063e18af62be65db34a8dc1975c90a84c65d3204a4e5973c6ce1af9915972c55a2e6a1e56bbc6ce1b19851190c6466bb8641971cf923ed4fdf3e48fdd5d1c81212d8fd22639745970cc8296265bf035828d8f0cb2a8f065bb810850e7d65e237889f4a80284ea78b4d332d18b5634ca52996dc5be6196383026a38196ccfc63f65d53754854d969c1d213065a30ec83b60318bd95ddc7ea5dd5c3370c9ee1781cb2e2d28ce970cde0609e9c31967c5861658262130659b34a8dcd8f1cada8f1658b24388c995cc6de96c656b33c9e35953c79a2f843070c18152234654b2ea8ced94fc35e152653b0fd8611634c6be1ac98d1928e53e928964d869ca1a23ea1a594de2b622a652f3308cbe621652b1cf894227765232cb8b3e30641db09381d9946c9a627082a9942c36a0d8859193dc9be25184c21644fbb26b8fb9928c6b292864ef20187fa2e48b61939c93a2a98fcd866e19a1f463c70b1a3c5935c90a2bf89ae26d88c62a18325914caa691464a31aa86b658e503b3319039905c2469054d4b2818d491b0c6c294b64771bda57138ac4da38a637b2a5a37915ec50a15e621f281a21d8ebcaa28eb5be72b99be5182cba6182643b045a4c98fac07e22563e3287a2d18cdc26a8cd631b27ca3190ddc34e0dd4f6701a8f6567fca0a67f47bf15187bd8f7c4ae85e4d27845976624a80c120ac8ce23287a620a4d1f3498d1e863a1e237248a72388792229624b84b8ada35ca1a20b189923f460d3204a0d1879c55a1528cae33a4d4b34185c235260630b483257e3c33a09482b2578a249266c8122665c0f37d8dee4aa5be7250873e28b8d122775bc337d92996efc6ae1aa91e56ebe03a755884e80b5b8b6e29bae13f85127d55baf80ea09a1419f6d6e6e03a136a0996e2e0627e384f68265b5724988856d3ca0a2af94a56cecd122675b332469b056c8c9ea27f92f96c6c9326c15b1791da0fd6c3c36e750843e74d462b18a8a8d6b1cae6250873e4b2cd2a6b152bb4b288de23992b94b2d2ca23892b56c1c73a1cf80fa28a87f96bdc90e6bd5b036c08dfa37a93116c0d2aa37892b16bec8da8fa5af71d0873e8fc5ae71ce873e90e5ae32a5a4a28fd5adf0b0904d6b4ca1225b5acb28b89421cf8d1a6b1c25a2775ab319682c20bc5aab5a4a0f289b511707d81ea445423b08e830969ec66e07f8aae8585a6b28ba2d1698d28a1d29299692d2de4b1874a4bf5a2b10a84427f59d56680c116106505b39f905a28e8da51e7c8fe1e759ff2af896d182c9661e146071828a52181497f25f81ca0048225413c9f24134c3b2f08c3a2d7570b2878d128f8560f5bf95ce1bc96c5388c08e2e78e21273d6fa32f96f111bca7229b846e27386a6190960d273c9ce11b970a69e818e6b249cf680846e)) (q (ReplayFast.packedGroup 6 0x93a0fd9e6c42a1109cf22dea7a6132a7999e9c05a9e7e79e0de67a30f79ea59e7ceb638d80da0298182765679b0dba79609e85020f781de03482a24dd678b9e29e6d9e5de6610a9ea59e4cf6a38e80e59dde77673f9cf210c9d0d9e3de5e79e843279a5f1b7b0842a7c6678b7c1842a7ac649b9269ded992e78a10fa6499e2debe1089ef9332c94e3324f6777b9ea27a9895201a85f63d967879e19e5e10e9ea99e1c42e1099e699e0c27a2138952511677f96e95c19dedeba10b9ef59dde7767af842e7be677711184367aa4d3b34e9ee63519f1534ecd3e34e9edd9dccba23184a3728d8bf99dbc53e1ec653b0d0a1ad5c6c64e94e478b5c697351d5cb861d5878a0dd6613984a4519dae3362a29cc13c2c6be16c8f099d9caae07b86b219490519c7ca7a8e262b3344a2b19b3cdda37d98919a4c6761cc4e4b07ba2ed057ce06392815d984cfaa12da399980cd128b565c72aba66194bcce297742ef2ab81ee0bb6277344a2f986de12e8f2616b0b482520ce83297e3c2520cea06178dca2e7e357630d19f455d7c3f67aa575b1cca16a5a557575e68fc5052cb92354409f0528a8629a891a732a61202781ce9b38146980a2751d9c9d21fe414b2a18a6a246876605288855d4ca26201411f094811d161c36a0d88585125cb6e78d4007002800615984962c683a55d3c2863284a473a78f923a68ada1e4815a29188b55d2cd1a28ba36a3568b8e9a457436f992b1268c5de07b80d6268573f1a9a2d625e573b1af86b263355f73308cc659f4b4b2d284c525ec97a5ce962a1ab95f55cec6aa1ae95f9577cf6a38e80dd4b2cae64b2497b1ac89794e5e52e6648cc66234a332e0a5c524bd75a24b8a324e554c7320a38928cc3465d4492f5d694c602ea7625d78a1e5d4834257782be5d397425ce892e5cf8d1a356867e32e8ce286d492f02e97520d095de9d8975e287974e5d0973a0af85b21af8a323c28e9a5d58e6a5d98abe338892e85d974a0778a02915574307a866e85897425cf574f2a48ab62be89225d3574319b81ea9b4a71e1ac97628af974186dd04e5d546fb1bea1b584dcd1a84d676337c80b95d4d69e9d88ef25d5974e8d7974a375976232fa5fa3ea84b69d98a6624d8b0a26c8dc23198c828e697519d9c9362c167638a2975d9d7e2be9b5a49e370675b8e689f62a68a499d5c1a2060832596ecc8e0a142cf0b38325784c3de0f49f1d407de12407a5b99d4e04213c9e2d7cfc5127cf674f1399f5913bc4ee13685067d044ef7d284ee802674b19b82be8cfa2ce98dc98a98d8e798b3caae8b3633b0cea3399d1ca2e34482522ba833e8958a5e2998a6a277a38a0308325188c62213061b31a29b9122cc79222c4fff1b7a5725e686630b0866294e4fc735c866694e460f35c866a0b0860d292cffe2bc499726588b50cccada3e38f9a3f18ea6292411f0cf8a2204783313cccd1a86c4edf03283b911cc7065c244031ae873285aa7190a1d37235da389047c11e0ca41c309185c20a14157056847104dc6b22048ab60af8ada3f48a563f38e7a3a98f323e282f685ba6ae86886128e6806204d81c205584023858edd9d0c59e3a4a3759cfc9c226982ad2e2cb8a355673b35f8691999c65299967373448dcd685c9422518a7629e9a159cce73277e9f021429ed59cce73277d84fe782673313e85167b9672f2e487857ddc8421f187517d1ca222c2480b2548f362028cc978ac89e23a5d43309840574ddc0e146d2a237c930513ac4ea6138df260a44eb37d8dee60b44df74d84ea14685121379e2974ddd367509f7613c9f41750c4e21459f4574dde0e78584e6786451b13a9e2613b9e4d13ac51a14384ea8095d1f7509d361118432747672b3298495393c1623938edd9c9cb720de67230f183799c7c6ce414645716ca4559c6c15a09283119c5c34689565370258885935c15297042cb0b28325268c9a29144f57242a4d5260c15a1b1830e260a535208c2560ce816e0c9409f03e8a2a2b1875e732891a02787fa0848f560518821396c2063968759080c1c6080412304884199c4c7020b4a2d683b89da2718335047c2b20aa80b201e811d9c3c07e9c2cb960e36707048840d9c0c94a24f82359bfccae12e66fb029805203866f73ef8e8e0ba60130d0a35d311cc461065f5b7d69f4680984f68045f5b7d69f76134a0417d6c4ce1379f599bce03a159a01d9bbcaaa19fa6b19bac5ca40e66e70e684759b8c0260ee66df33e9ad233b66db02d80fd5e9cbda5e965f797da0b99b5cc4610466d307a90519b3c1ce08966cb24f894633e45bf34185be8a164d705da4d60d08a6229a88c69b1c9d60c94a4b29283150ccc2520cf83319b0cd7e37066bf0148b662139e371f28751784de2e78d851278464b70b0a4b58a2c9365e05f8f8a282ca7e366bb37780b9312cc4a10566b707b896130ecb8e30e66b307b90519abc2c61ac830d0c1c23e27583059aad2369a9c25a346a5099a8c59e1cc4c13305a369301cc12301a18d) (ReplayFast.packedGroup 6 0x37c97c51d6cdde1d6480b2aba6b11d6cdf25f8472337c95ed17dc1ea78e45631aaa1e9149c2be090a27d148c9365d9449b3d08731102cdf637c97d90fecdf637797dd0e4ccda333a1e10d5caf63208a668e2424f881a455081ca9a2bc41cf0af88b106fc7ae97c9af9042d7d29d994d5037c0a61f280e29188bf9003d6b237d96b5000cc5207381be9e386a2073824e10d81be73a800e79b808e9e58c529e381a679c819e0609c1a7648002015c5f21a640030298c260379e820e4810a79f820613280020159de6149971e798410b042845e2278e4e10242070d5820632380e279d8e3a3508fe22fe43930428c263c08efa3f88eda102845e79f83560818c8e21c9e75081c7ce08143570fa82073239e75037c10a02984ca0d5852a1509e6277981c609e80560e48ed6102845e1149e7e79683fa3bf8e3638680da03782060fa87ae253a72e79d43fb123855e5e543933bd8e0a2c8849906fc00e093843606fa13a740808a9db8d967c241bf003824e10ca13a7bb41632ef889e0588c6e3ce8e51003c5620fe81ce0e4a79679d800e779827a1489e5a5339d9206f80a60178b761f195de7dd4523779827a0178b7602a83d23279e721f1a7927dd41bf3279e71003c1ce0e4a79609385622c686a214985427a084ca10d9cea0609d92029800e7988ca6021805e2dd81a679c87c67dd8f623da872238e80de038827617a8cca08a400f0178b761cd835606f81820699d9279c810a029800e7dd439315883fa2c6824e10d8392742852214e8381148c08a9db9f167b7805e034874678082a209e850a25485f67b3852234e875917dc9522dd85f50e4c5620178b1a2dd824e10d8b960e4844e73e9ce2883827a132853e1489d1673d895217dc1c63158e59158c3fa093843615885f66fc844e70b45f796b819e7424563073824e10d8eb273a43fb2c6824e10d81ce0fe87ca1f085f6158853a20245f70fe87ca093843617d9c120679ce117dc3fa1f087ca093843607385f6158c56273a45f70fe87c21f2824e10d85f6202e3ea1589bf11d6d3de39793d517dc3fa1f28b1a093843614f85f670d819e74545f70fe87ca093843617d9c220679cf917dc9522c6852201c83fa1f087ca2dd824e10d856273d85f63158759158c19e0699c290fecb1a0938f3610d83fa158880a225a3ea0e180126fc8b2a0ee9cee0f68b65202c4ca14e853e7389d163d49cf9158cbe62dd87461cd83560e08e46132853a148819e06081a60a8901a1ff85620429c227b69df67b1805e02988090fec7463148bee339808a0e08e4657984ca14e85222ca83fa2f98b761d187360d5819e06081a61ff82a240684524dd83ba02885627089eda77d9ec6017880b7dd81c600345631589e0a70d827a0fa9381158cd42202856270453777a29dea3d49e9d406dda67639d9a3d4cd422024bef10d901a3d49cee2ee8452734818a6fc805e2fb4f533d49cd21179d122f58c9269c83b93d4cbe61d1818a0659bf21ff9d063d49cf9406c08a5798b2a0e0853a2f98746067818206982a21ff814e00983ba40688425c0943665485de70883da7a2501b7a584527674f372f9874609384360739cea3cd819e069a7967069e721ff8f530faa4e13cdc83209381ce10d9cea0609d920679c1a01780a61258f6a38e80e20fa9e652fbc3da2fb4eb30679c192fbc0aa9198b762fd4b672ee87ca2dda4de3d44b1b31481ce9e3a7763ac824d202c0722dd8b66202887e2c6901a2fb4eb310c8e4617ecd967c045633508b7601783ea28d8c561d4424f7a985fa7ac8b7609387ae0739e5e3148f367b08eb215888960e1809201f8b9677b9c1e6c59eba14283ea09e93753accc520739e5e09387ae17e9eb22dd8eb23cde4b22ea8562579808a9dd4eb37aa8da27b04b6701c8f35158c56214e807277b45fb073a13a797456314e853e77b9ec21588f35093c24e70781ce7978c5284e9eb22dd805e17e9eba2e5a20e11395e69dd9cf2024853e2139dee7b0856238445fb0739e5e2d980921ef88967b0853a17e4b670939c1e0739e5e84e9eb21f2805e2dd8c5277b8b669dd9cf29af856292c8eb27b04f6702a8bba0f683a53acddee7079ea60a8827a14293cd158c53e7b089521584b6784e9eb22dd808a39188967b089523cd856217ecda27aa45631489ea217d9ea5093c1ce797a5ae7ae8b66314a3ea9578baa2eb9ec27ac819e9dd9cf2148853a3d941cf10a844273c81ce0679c1d073c42a1109cf22de8c520db805a073a78a9e583de0699eb61f181820699d967ad80a68759f75073cc5210aa7a283f81ce926827a7a941cf314a64a10a844273ca7a283f808e01680d22de836e7c6837a3aa8eb21c8a7960739ec2150824d073ce0e09d85fa1499ea2329a14e253822a06f81ce072a72a126a756157856217c870a7ab614f329a14d17ec27608b822625381be0749ea232985fa9ca60ff10a844273c805a0348b7a314a79a77ba79e7c6c4ca0939f1a1419ea5093c08e259860a08d822e)))) (q (q (q (ReplayFast.packedGroup 6 0x4c393d6131924e4658ce2089869648781ea11f9e25465cd122848aba35c82c22b4873a52989763548a662b181de305a38a4b58fae4af8c66236974639e5133263875a27c91324f58a26460a31e07b8aae1258e8239fa3161778e6a3fd828246691961f1a3f544cc98e1d69132460cdf6447513312585b21779181295c92a6b9498f09d8dde37d898e45b916634494da08f913217790d23ac8496457498f37d90b2295898e2359ae64af88da4ba498f37d90b229596963a78f923a582c635c898e4bad2d64e692ea4bd539b09d896f1ce80220118a122b1896e529498f2b488122ac8fce26388aa0569201295cdde28782763ac8a564bf92ef344a2ea29993ae8e24a575a58ea60b18d722b4893a9d98aaa29592e620491054bae766447420723782054b9ca1e88552e324c9ae54a4ccba8f84eb31ce802201199fe3ac9b4d49ac2be491e0de8b1515734694d9443ca12338897542cd10e4a495ea42c8df63778df219f92e64bb92ea2b792e23448a1e536823e5aa8e7a39fa12e3d0970249aa1a2455939a4919bbe5c7c5b21cc57038afa2fa09c56ab2ae929219f8fae0bc926a0afa2fa45555eb5aa92ea57a8e1a4b956ab37c929157acdf64a4492f338892d577caea0b4a3f124bca1624b54db2b78a1e94a54d7992a78d50dcff639f8fad4f5cd1a4e653af3238d614e6caea09aa5294e0c9ea331905d4ddc8d66c192b94b8c73a07781ee67f92e129bca7a29b89dd4d2d8521ab9949477c0d68ca51db2a89aa9474d1d292899ed475ca061768525474cdf237b999d473e48e9c24c2337c9855058cc22058453b024853a22551c31418a3146fcbaa9a54caf32ba6fe1a7a59e011a0d546ac09257948f323c8b05469cf22183438b8b783890d4c3522ef83ad1e7c7921d280d61e7506f2a1888124bc21e25d4873087a52d00dc08600d82291f5c9365d8479f2ab8a021f58e491d6c3428a243fb35b8d0a1bb906d042c3fa0424723287a23624a8c1686f8abe35589d246a43fb9ae879d042c10a1d680b9042c3fa2bb8daa1e780ba24b89365d89766470a76253597d204287221b1a6ed042c3fa36a879e02ea76253589365d891c25d997d207b810a319a60a21c969a8048ac25eba612469410b0fe91be4738afa26ca6c236a879e02e969a0428721473c9360fe51c71c1a599470c0ba36a879e37c93a946fc3fa2998dc237289b224d83fa1a98abe2c280ba36a879e0fe97620d0872237c94d65f4a6ee4ea51a702e8daa1e78df25ee51733f08faa97e50df09091b140dcab240d50db2429761406dfa677384527f64f632aba2812c6c6a6202479f1e78b1a0fe8a1e43790da9df4b1b536879f1e783fa287a2165ef91c2471a77d1e7c3fa28788322ad901a1e797ca3d88cba45c8d622748d0234691a65f58b1a5ec892a46ac7f65d48ba69004b1b24e977e2b48ab61e489ea1d289563ea8fc2386a28a0d082462c651a714883f945ccab6406879e5f28f6232e83fa2f98c165ec903614897d53d8c8120fe8d562f98c163d897b25f588da1e489ea1d2903636597a11e7d01a0fe89065d997d620c879e5ec80ba45c89a238693ad3e1c9d2343a2951e7c9065d98a1e3058d561e78ba63e1501b0fe83560fe8a1e3448d628f8901a46f91a684f8cd247591d24dc51a70fe8a1e3448d6245ca3e22e3883202e86a246aa77e00e801e2d491a6053979247351ab20c8b4e1ce91aa7fe91cf318867e1719bad472c8be5e951bf0fe91bb2878d1286e501b40683fa8f88a1e3448d622f98cba2ad903630583fa2878d1235891be46ea5b940dc9ea1d288da1e4a199406c3fa2878d1235891ca473a5b93dac2be4134f635d984666d3809624797750c2c2be8eba1520c24f53343a2e13ceca663134f373458c02358453f14fa4b13cad6aa0a0440b09190350fec40a0fe80b93bfc5a689e4ef77b1a2327b54eef0359c753b9caa20afa38e8ae4ed716c8b6709184978c796aa88b44770178495102c40a2d9847525bc96e3accce2089427300c804609ca52911dc4763ac8d55301ca1235846933448a263018d6111dd1de4768d1211d8b2a2d0869233e8a124dc8d611a4c4763b593a63448ce25f380ba86f8c7a5eaa6c25e19172177a30e534447747791da3b9a4b202e91723b593a65db85d224b91de4768d1219ca1be5ea80d611d9f4a96ea0360f39f9a9569c7511dcd129ce86928e28dc68af87023198c821a984753b9ccde334a18e878a3893b6de127144ed71028d122678b663acd1de476a5b9396c6ea9c64e53203a4d5393cd129cda3e63714e2734482862674b6737d80b9102c40a02e49972b997969c7a5a111dd77a57a97c20e6824a2d984763bb8ee63a88e263c5831615f8a4e2654e1b0d1a28934ec3423bc4ccb0af89f29ad4c2727ea4152fecaba1a1a6d12fbe24615d4b67054815a5f08c82970900a2a0a6052c8cf2a3c5857523fc8fe8ec4b1b4e6824a4d24af72e38cea2d08c1922cce920c3410b24d97665d88df24ea810a5e24873) (ReplayFast.packedGroup 6 0x11a84167a1424f21a824d264ca5a89d92b1244cdaa244498f09c9266263a2764b7498f37a9289260c27209f897626089929a18911260d2e24ae827242c8c664108982454a75a45249834b889824ad89f64ae90b22d38b462638daa321498f4b78d1235f898d260d2e24ae90b2319a75a2a688124b890824a082be26091f9420cdf643e5043499926227da39a12d95e925dc97609f4a3b3648a39296c272264cdf6497497725d8272264908a42c802201190f225b822a49b81ee43c925e4b8892649891ae1a688e219d9e41264c9762bb827242c9b3249889f623890f2420925e2bc8ff23fda12e39f899248ca0c244e9132244499328b93d66b2899244e93a2077920e19ba3ad264daca296825a28b873a1d0a17293182ad25dc91226489762bb8d1235fa38a0d28a2e4eb499300f897600c817a42c92e224989924109d9e0568df647d504337d9141264d0b22388df64a0497789d891337d8dda4ac486b07a897648a427f244916a09f83424bf427f09c927a244916a09f899221a969e4c1486b00f8b4e10591e200c8b4686b83c248182d22ba800221a9ebe7a684520609da121ac9425aa8869264c27e1d0873a24988862b092fd244d1224b69252430824209f873a008874201182be2649306248a1922b0a34a24489e222192fa08a92c204c81ee41082ee77f8e821f1a419264d25243090b24c4925209f90c20af92aa2a891e219d94360bd92fa04c89914b6d252430830209f90b2448834a0af873a1d089222b088864aa813247886764b6931339ea12e46792054b6c73a0bb92fa91182e9494c27e09c927a42ca3d66cc93064b089f623892aa4488aa22bc8ff284b9b02830a2be494427f09f92da09c927a42c93124c18ade2889b1a4b088da4dd916a094a3268ce8d314ddc34642c827249e92065d0803e00c830205e89367675313448827249e827e4c4916a0af90b209c927a4b6827e481931245a8a9a4dd881226092a94c4e33a4c45743054815a7e39169467c2420afa3f909fd0b24bf91224aa92da2ad90c21ce873e24d85224be89f207b974223692c228687fa46780d2177867e09f8e6639f8bfe0ba8846392574343085224be81ee008804608a89362ad873a1cf974277f92c20d08a1a1fe916a46780d20af85de19fa3295d0d0c21ce802201192fa08a81ee5e356ab35f93111bbcc6a1bb9de14c4cdda4c452eb23588124ba54372a8a281264c73a1d08ac66d5427309c8df22644aab379930d146c33a094a25109cc2724bf82721468aaa6c690c12aac27242c899214694364be91222aa8d7224e8ad20b0a31e39e8fd2204a0ea4b65437703a3464c1451b264827214694365aa8df244856ab24d97665d896aa5d0974637c92f95d1c2c2194a76689692da47f91695d0cdf243056ab5d9976237c8ab66c890c24be96931d2a315216c8122368ab66e4813a2165437264827237c92c1146c272264851a4bfdc0e4c1451b37e8519464cdd64ac499346482724aa89924a892fe1f5909a17a914242682424aa852243ea2264a652ff0d091924aa873a0088b462cd80321f5a0125a78ef2426928230680fe6988bea0359cb547fcac25a6510f67f87be6d3499309c9c0d263e67e47f49771ce81de07b910e4bf42732648272426898e4a890b243e908225d92e24a049771ce88e250d96926aa8a123fd921639f8ce225d55eb3fc820550dd29a07b94365a4497798c89754afc8e23b951830429b0e74749cb2728d5942adf5a42a9f3e13b50ab7d684fe13b50a38e3a3c9264c98e42c827226450832a78aba44749934a889924a29b324a089f623890fa42a91422a790828e38a9e2bca3723fd923a39fa63285c50832a7833a2bc91423fca12e8dc923a09690a1264d2a22a785f220490fa46090820ce82064508ff284ba3c68dc899248ea3ca9609ac9460d2a227d9b1a4a05083420914242ac252428cdda5d050832048a9e0818ff284ba3c68dc99f26b29239263ce1a09c898e1d69141263c27242c898e2b482c6204909a4208e9695c91f5420cd72939907b3ac9299263c2724b9928909cd2be2878ade460907a26390b257a908209c8d1237790c9420c2c61ac915608f92e629590aa42890822048792236815a22aa2b60c555eb38692bd4b5cabe9c552bf460907a37d898e17c90b21ce89421cf90be28b92d62048dde4c38d124b2924e1958ab26c692be98688da29992ea4bd9ad244781de85852eb2ac893a1d289ea8f18f7b3de8faa2148d9625552d737d92d6460907a37d911e26392ea42f539b16b87314baca2e250873e6c689264e6924e4b292e94e6caba19485f20088742157a372858a1aa3a581de4878e7e94ba44a37781324c3a396344a61d460cdf6263918244c875a4bacdde4c351973779129460c75a42f507b37d91662638e1a41e51330949be5263c98e1d6913208f824637d924e3468dde4c39cc21c18a8a9668336936859544cc98e1d6918244c8b5642c898e1d6827617c8022011865237d92f63778a12)) (q (ReplayFast.packedGroup 6 0x3ad8e360dd9a09130cd9e6d243770f1875236c80d9001c3c60e7806e3aa85ee3838eb60209b3e01d83760d3800610e872e02e446324f894a01e853608d40076cb9aae1cd887e1fb9a8600184c22fc9b59001c39626f89c21649b261598006071846238585f202b9a6e0c88709130c946252861614a84c12fcce1221181ae6d047ef24f894a01e91e10ddc06e0209b3e01d8eb638d83c668280aa0389aae68287c606d9b41039ca7624f8a5e2fc40833ad8e360399a3a0208eba3f883c624f837647e9a0a1fc87ee6d1a39e2ee9cbe6d651fb01983c624f894a02a87520369a8609d8229020c3c6020809668291f76a1827a41091e769b8ec30639aad0ddc0e668e80660f1837602080966829a8602a87510ddceba3f88eb638d8a7624f8a5e0dd9b462ee8bf61eb8bf38e5877d0ddc93e1fca72e68287ae02a80e1039ceba3f88eb638d83c624f808e2fc9b461fca72e68287ae01680aa039837636cc27636c9a852fcc93e0238bba2fd8bf21eb8d428e79b5901bcec201b439f0e78ec32de8b726d28c966d1439f0e78ec23ab89be270839616591ee01be722013805a01b9a0a6a191e66ab51ef13284d299e9b250e7c39e47b9aad0e7cbba6d19b360e78c8e6d451ef6cd856a0f1a50606a9a09479c93e25291e30a68229474ceba3f89c59470d1c26bf84326ba51c310f84226d24db324f894a98948eb6a4827a68447530f2805a140827a96aa72118ec75218e88e931bc84236c43a32ef83a298f8c6d445d11665e51af2139bc5468cb9a9b2518b2129bc945ccd3637591d145bc9ea890516b37d9685454e586452e596668513b375966936fc9d236f88c1448ca62230511737c99cd43cd99242ccdd666550a375890b2759501f37c997115ed01e428857a785850679350eb33195ad42ad0aa13b9f59430d97637b997142cc84275750ab9d390a9428d01e15e84f613f9e193d7c70a97687150b8c84e0b8462f3468d121c6462b18b8629058c0ae0584db336c87c63d78fa278a416311a8102058508b75f9f72110a095052c77a8ef8149420ccbe97e42e301d82e1410c05257241c328181c11d5c0761d54e4b27c8e493fccd2a9d74db32dd9f752a6c94a2a64d330f791c133ac9f2971482f01fa6d904ac12a20b4c4b04a8c492d5cac68474b4f6bd80312d1da1a2cf902d161cd7e98b437f161837d2aac43e68a4a9b270a4f522fc6ce944471f1c783c203188bd296cd162f3899d266cc0633e49932a890a1260c6de5d548574f881ee549437709e80e50b8cb8691b837509cc0b694341930238e2221ea4728f6403300c8d367038191093c15a1b1830d064c0320938982264885609c8192148909a475921634d80222d580462cd8cea08a929a32f8f6a89a864a17082e1264c0321f58855263c9ee24e8ad21e49171260c19243e427f170a269093c27209f824e2158031093c24e260898e35f9cc1260c03209389822668991295c9da8be499b08f8df2426923a43e85c2889929a2af95de35f9191264c24e263834282f498f00c819246449830938aea00c8d360948272260898e288a32634c498f260827e00c8aaa4a84983093827209f80321c0a14a215cdf24a8427300c827237c925d1bfcd060918fc10b8e22248e427f37b8031093d142064cdf200c403f8e68f8a3df8ab62048ad21d2a61293982e22154033093827200c913a09f8192260916e377914100cc27e0648a1e2b7803200f898e1bf92b1263c032064898e2af929a24e8a9243e82be42c8ad235b8ac24a288123f68fb209f8a564a08e1a69889ea3929099263c27e06486ef287a2e900fc03209c925d00cc1922b7827e09c90b200f91566b2823e00c908a4b98a56499926247b918a1e488da280815a17780d681a41cf27c8aae3a58bfe4a4a66100ccdde09f819200f90b22b79aca1ce802200ca2be43292e629592de4b191a203f88da03589365d99a4a72c403f09f8192093827242c803e48c92e6295924248f88da3779256344973e9b094da31991e608f81ce43a44c70af830d00fc03e1318dde48244c709c898e47b403f00c8b460f0803e093817a1af90b22d5804605686ee131870a7709db61599dc91bbd0b2056827e0648a1e2b789921bf80322d1803e093817a42c8b4e321871a1bb9129264e0c284b8f3e19f8dde8c191a2263c27e06489832878ade1bfcd123869701064c24e064827249d89824c3898e1bf92024a8911e493916619fa0c284b8f3e8c19199263c19209c927609f8982980930d260c19237792a125dc6f23428db28f4424f064827e093875a4a8424f377824d244cac221ac342844424f064827e09c824e21a875a49d486b89d827d093c19209f875a4c3419309f90b21ce802201189762608aea26388de2448a5a26492e289d824e86b93d61bea2726b28a1248a822606490ca6929116794424f2a688de89d92e24b189f62d1803249583c221a833a2bc90ca093912921ae2762a688de4b892c627d920a2d3803e9d68af23fc84b6266845e) (ReplayFast.packedGroup 6 0x87d8d59030cd7e1a58d7612e8a6628480c252983fe42a40c335f869619c8d7612e86a601385622ed80c20cb836642190e699783c307a9e261809e1d0cbca6635f869619c8d7612e8bb601386a615880c20728e110cacdf660041cb01180221ce82266b440c3030832a072913244d432b37d9249072ccda0308a1234486a686381ca0948a6e2f4a735072cdf658c40c335f8a660caa111013cd7e299804e030a112072832b0cf8979072cb0201380c28f88bf21ae8d7e3ac91ea33686a69cd811f35da1e1030c04e2c08db22fc859e2ed8d7e35d84ba19c869629e8a662b98c2e03094a61ce811e922a47e38890aa0728bae2f6a18d047ca66529873a16786a619c8d7e388a0420d88cc20479649030ca6635d8b0236c8c2e0138bf22ed8d7e12e86721a58a8a8f080c20c6cdf259240c31a980c2094833e0ca40c31678e22030802a0f040c308980120f0404f2c08db22fc8bb635f8d7612e86a619c86962a28a6637f80c20cda0ce094a47e0c6804e30b431b2998a8a0cd8252833a47e3368319013c59e802835a0778966013873680b431b9cd8d7635f8df649c927687840c319c8bf236c8b0237f832e1a9831a35f80c237d8e35030cd7e2998ae6344a73694a8a6e2f480c237da30249ca18d0cbcd7e35d84ba1a986962a2832a0cb89da37382fe7b2856e7a34e23802856e7e64dff2ed8d7e3854b0336c8bf22ed8d7e37f96422c08e1737d96452c0cd7e2c0903e0d193592c0ca662c04dff2fc86ba1678d7e35d84ba1a986721a58a8a2998e160ca825208b8dfe8448cf29d4a00937fcd7e38886ba37f4e1735f8e1637d980d38dcdf26514e2337d993d385c59e19c8d7e1a5833e08b8dfe554940a07a9e2d37fcd7e40f93b536ccbf21678d7e35d84ba19c869636c856e8024db326d8a8a1a98db20cd8d7e19c8bf2167869626c86a637382fe7e64db335f89792fccd7e54a86961a98bb658a8bf24f981ea172867236c822e78b4db336c8d7e48b923235d8dfe384ccda878a73537fcd7e37c98cd36ccd7e1a58bf24f985ca48b923219c8db25c298ce330a04136ccd7e2e14bf335f8a8a094832a0cf8b852edc6be35f86b237d98ca1af8d7e1ac922e48c86a637c970a5ce4b8737d98c92e0ca661bbc6ee0d24b7b0ff8baa9b74b13299a2552a6cd622678a1e0d2494336ea03e1ab9ed61cc818e3cf89427714a3328b937257049433c8887f1178611114c4521179fc51fbc59a1d4e4da966453f2e88b9a15e448311f853e808415f8c4a26d013c59e80a9dc68029e2e1ae8482089804e021807a7559c7604080a6057460b1679ed5181c46a1159dbe0489fd114fc6aa11fa0160c89dbe117a6a21818f223cf453b1728e9295c45370f99f1d141c67e1959505130ca2e886446316786560e7c47e802412f04b91ae6f443975ae86f257143770dd9bd50deda9e6fa89526f243776fa8d426e3434f3689bdd0b8c366251894230d8ba22d7412f2119189036ca7a97940771a28109001c07668280066ba8a7e29e89c226980da1ef9a8614f8e4692c9b2e68e85320b986466ca82ae09e931a4ca864e4cb40db01d9b5a04b80066ba80926d69a0a26e89be269a13a5799b3e6ca8b966d18d5e2008d420fa80d904bdb2a01d9a8627089a60ab8076682827a0019aea0d7893e84e9b3e25493860f483ea6c29b462e58bce04b40770019aea01d87be6d6a55e14e8ba26cb8da26d240776a19b2a0019aea01f893e26f89a6957a5ae84e8baa6d19b3e6d68d5e2548d425c983d601d9b09071cb720f38bba2fd412f3258c8e68540b73278af901dc942252836202d804a29f8a76067818a04b406f45c9151019ca5e269a429001db2a0019b520198c8a1309b2d001c06e31980066c28a7a26f89a637080769568bce6d18d620f88d465cd40770199b2e1cb8c6629e89be3709a0a0f796fd01bc0666cb80066c2872e01b80762f3a55a68283de5ac8c6a5bb407726f89a66d18d623519a5e60b406f3198a7626e8ec223440676ab81a201b9a3a019807668283de0719b469c98eb638d91f66d19a0a479893e252a6fa41087ca09d9b3e0258229071c07668283de68e80661a8806e0019b0a24f8bce5339a6e0298102071904209d827a6a1a4be0ee41c70d38e2e38c8eae0de8a322c49b5a37f852a1509b260719a8501dc0066c280b601d83e26fb9b4501dc0066c2827268e836229d893e2979aae1fb9a8601d9b462f387f23259a166cf88926d28b8e21382e25c440770019b0a09c9b52019806e2dc80750b8c9526d640db1f2970d01de7262ed91d101bc4ca14085061349a866d69b2601b9b460f8808268e894a3c784626cf80766824083021a70101dd1a26d2806e6d187ca11082e101bcb8e9b240070e5839e00184ca13d84d247b8a9a6cb86166c940070f1893e01b8eb638d80062e18b7a2e08b726cf9b4a6d69b4638887f268e9a0a01980aa03880da1eb827a1829a85001cec20019a3a01d819a6ab407701b80826cf807669b80ae0019a3a))) (q (q (ReplayFast.packedGroup 6 0x148822d0c3c46679395ae07a94610a7cd7e1a5867236ea09e0cb8db637d8df2030804e35d8a662b9853a2ae87560a7832a1f599e10a7c2be6ee9bb235a8a7a077829e0a582f28108a6e39e85c684b8f223f4830e30a96de228861211783a27f287ef0328bda0ee475737d8d7635f8a661fb832a1d5964a0cf99451fbd9e20cf967d1d5cdf619c8d7635fa5a6810846217187550cbcdf637c80c219c8d7e1a5894e3318cf20cb853a810859e17196de9d28757575860b1c1833e644453b0d195b50cbc94e08b9e4e07fa44d057cfae3a2860d030cdf235f869601380c2057832e35d8a8a8cd84ba5568462550432f35f8d762a2a33612e867235e8d6a2998df637c832e8db8dba895984e6519912925859e0ada0221818b210cbe0ba7b5415f37c8d7e1a5804e030815e0cb867237d96862c4936a3bc822e2c0432f19c8df62ae8d7635a8a6637c82be2fe9eea36e9efe0cba74a14e946a678832a077984e0bc8e7a84b8f2221f94c914ecb123bc94610cbcd7e6518b12504415f0308d7e1d580c22998df637c8bb6527a60a88d969e3bc8b06569958a56592ea56b40c30138d7e1a580c20578672299a1120cb9eea36e8df6526a1aa54f8e1253d853a4cf432f35f88b9057ca668448d7e1a5860a35f804e19c869637f832d030cd7e1a5815e0c080c21fb415f35f869619c804e37d8a668448d767ba8dba2fc80c29d28bfa86a815e38490b642f945e4dc8a125704e132b9a6a66b28e25057deea36e8a66844815d2fccdf6299a1123448d7635f927259192762fe9372267940d1fbca66844860b2a2a33619c8d7e37d860a632453714d9fbd030c04e35f86960308bf20cbcd7e35d8a8a8cd84ba299a11219c9eea7b28dba11f8df6057d24a4fd924e38940c32ae804e19c8d7e1a580c2172815d030ca6684486727ba8dba37d93664589166389404f35f86962a28a6601380c20cba3361fba1123848e161ab8df65814e13299a11235f86b22fc8df65034bf319c8dfd22ecdf655547ef2a2804e0cba3361fb8d7e36c86b21d547ef03087ee0cb8d7e2fc86b237c88ba172852627e8ef26514bf335f8a8a013832e8cd80c219c86962fc8dff1729ed52fccdf24da48bb1ac8df250447ef2a2804e0cba336030867235f8696299822e1fb88ba33ca11277e8df607f81f64cf47ef1fb8b024d886b25024b0307a9df922ec6723319e4e07f81f64ca86b24c545cf2828c2d158e59a09a8a8a0cd8d2a349822d0cbc0c201386a619c8d7e299832e2538cc615888ba17386ed22ecd7e19c804e34a80c20cb894e33185621a98a6632c802a0758b020d28a1e29ba59a2bea23622e8bd32f487a92c0ccb21a9818e833456308b869633c8b010cbc0c22fc8cb21a9804e0cb836a35f8d7696980460758dfe8338d2a1584dff34a86a635d8d7a35f834a1fb846667fa1162e98b5e2f4a5992fcc32e030804e1a98d7e29985ce0d287ee282a2e91fbd5521ac9495173ca8a09a87ee0cd432f0308d7e1a58d760cb83021b186b20d285ce35f8bf207a93b52fcc67235f8a6637c8bf237f94112fcca1e1d4c1b62be432f35d8d7e1d48bf20cb85cf96985cd0cbc0c219c8d7e1a5832e37fc5ca78b45cf030834a0138d2a1a9867235f8d7635e8a6608ba65e28285ce3ac9709173c22e1a5858e098822691f807a32e856e17185ce172938d2fcc6a62a2804e2aac26a25ec18e0cd47ef34a87ed1d4c0c207a832e1a98a8a013826a0cd8d2a35f8d76158c752967432f35f935a1ab934d030c04e34a86a619c8d7e1a58d7629980c20cb856225e8aaa0ca8cf27938bf237f8df259f4dff0cf8df637c99e12fccdf607f8bf236ccdf25274bf30cf8bb737c95b52c0de4e81085c6173972607f94bd2aacd7e35d86a60138d2a0cb825a98e869635e8a7a2b98a2e6b2a59e85982ae2f68b5e2aa8cda5d24aab2aa8d5d25ecd7e35d86a634a832e0968cba25e8a2e35782ae2aae70e15e497b3318cc235f8d761a98d2a0cb8a660ca95f60cf8df6678456335f8d761a9804e34a832e29986b225e832a1588cc29a3497b35f8d7634a832e0968a7a2b98a2e96782ae2f6a559158c6b235f8d761a9804e34a832e19c8696299832a33c9e4e15881fe1d5cdf2556456335f8df2650432f096831b969858d030c04e1a98d7e030832e0c686c637c98110c6c6a6013832e03083190cbcd7635fa172969a1650c6ca8a8cd8d7e0c640c32a2804e8cd867235f869635d8a661ac80c2969a1720ca8cf257d9f010caca1630b40c3013825a34a86a6163404f1a9867235f869635d8a8a12e8bb60138562030832a1d5a36e0cb475797d9ed50cac0c235f869619c8d7612e86a601385620ca8df637c991115bdc768109c7233ba54a2e38b9a80b9f4a80da03a1f283e62aa87550cbcdf258d432b0308d7e1a5867235d84ba1a9804e1588bb637c834258d40c335f869619c8d7612e86a601385621ab80c20cb832a538867229982c25ff8cc64e0904e88d93ed0cbc0c228b8d1235d8d62) (ReplayFast.packedGroup 6 0x344827635d8a822998692558831a3588d562848cba08b956e33ea37a14f8ba623588e622095650c6c02213b90fa43d8319158d0fa43d8a668448a1e1a48afa55894b206b85d23bb439f169839d14ec8e283e44f3008950913bc02254284ee09d802235d8d7e299869655c95765528a06176865e14e85ce077a5a615884f252182c625886de53a45630e7952d14ec27608b811e142c1f655b44f31c18d76299856217344ef0088dee55d44832e48b8e52944672a28a66284a1223588bc230f431f3239b39047ccf20474123176a481047c6964e59e4d030c9d2373402300880c20478df60c397ed030c11e299a71637c8df635f8022030831e04785061a58d6a29e8ae661c951e61998b60b08a2e96896c20e69fb236e870a7f1839a7eca3067a38f3e0c88f2221f9db1047cd7e0088d7604884821198df637c951e4f6921e48698b64dc85b20918d12125811d120c022030812237d9865119cdf661c412337c81210c7c6ae1ae9859048c0c235f8022141869635a812204d986a82e952261d86ba80a82c225042972998869048c12204dca1e299a2e9048c0225fc40c335f802214186962a280c204d870609a833637c97f235f987635e86ae0489fe20fd977104dc0c20088136075cdf254841370a581d60308d7e008850637c962604d8e965a593de37d98b60c3c3462c441372ae8d762998e7e85b81de04d93de9bb98ae30b8a0a0a7cdf662d41372ae8e7e85b81de35a82c23c992224898d76299832a62b893a37d98b65fc8a22885a60a88d971a62798a604d98950a5c0c235f80220a541d735f8022075429737c9875030c0c235f80220a781d70a581d50a7c0c21a98d7e0088d2a09aa63a0a791565c2429f37d98721ab97ed0a5c6c61ab9615075d5f21ac97e5030cd2a35d8ae603081d69cd82969a99aca8da8c3a8b842972a28aaa2e041d70308a6636e870638486ed030cd7e008850634a8d762a28a668cda1120308dba3848df64f6921e4869622547a6ee4dc811f30198a9030cd7e1a59ee9013cbda1c7402335f869601380c20a782963448d7635e8a7a2b980220da84ba32c8046075811e1c1834a2a6831e2878bc62d7411f19ca02a5c285c61728df64e2402335f869601380c20a78296344811e008831e1c18d65008c0220478d7e1a5804e030829e0a58d1235d8d7a29e8a662b9830e08ba65e2848b5e3588bc609a87520d2430f3448d7635e8a660c384de7888cfa17185ca2848d6241f831b35d93710c3c35e2d78b7a355a29e2f38591008cd7e1a5804e030829e0a58d762998b3601180221ce82260c6411f35f869601380c20a7829635d8a660c3811e2cd80221ce831b9b7838e137411f35f869601380c20a782960c38df63448d76119811e0d784de0c68999119c4621198d562ea9e2216785ca4fd44672e58319118cd12287a3e22e38d610c7cd120d28a9a2e3a3e1047cd7e1a5804e030829e0a5830e3448d76299811e0c7834a2a68a1e8f8831a4738cf90c7cd7635e8b5e3448a7a2b9a7360c7a2da2848cfa90d430f3448d7635e8a7a2998ae608ba65e28481ca8488cda2d78d622f18e4e0c7897d0a5cd1219c8d7635f8a8a2a08a7a2998ae628b830e36e8e1212e84660a5a2e22679be63e58bc62e3a18e00b8df630587aa0d5924a1189271119cd7e35d8dba38484ba3448a6669a899e2e3a6de1ce83fe0c6de2216785c645f93710c3c30e78e831a81c850a80a431b35d8d7a35f8a7a2b983190cbcbaa863431b28ba02a14084d67d7a0160d78baa12e8cae6b2825a2f68b5d0c3cd7635fa5a6805a02a13684d281c87be7d7429f013867235f869635d829e0c3a5a6805a02a13684d281ca54a7d7430f35f80c237c8df60c3853a0a7804e19c869635d8a660ca9e3a07f8346678430f0a78df637c804e19c8d7e1a58d76299830e78e831a0cba0721738cf10c6d5b607a94690c3cd7e0a7869619c804e37c8466030830e09a8d2a35d8319119e0ba80a432f35d8d7a2998cba3318d9681b832e1199b4e282a62a997873a0e8e1de91e432f08b90ea17d94610c3c30e33ca07233190ea13c95f50a7cdf637c80c2013867235f832e0a78d960e8848213b830e56b967e13ccbfa51844ef32e8db635f869635d87060c784ba82e84ee802a03a2e884f278b822e02497666d3a1161f9886d120c34a65195b651a870607aa49605743a336e8df637c80c219c8d7e1a58d760e887060cf860a12e9946120984d0e8cd7e0308df237d853a0a78d9632e832e36d804e19c869635d8a7a2998ae60e8930665196864c099e286a8a160ca9912077a5a60a5859205784ee2f69b9a2e8a18d0e8c346030429f0cb8df637c80c219c8d7e1a58d7635e8a660a78cf20e88a160caa5a60a6829615b859e171875636d8a7a2998ae6982a23647285925b3475737d972d0e8cd7633c8d7e1a5830e1c184ba82ea00a0d0a4950c3c5220d2429f0cb8df2030867235f86960a7830e0e887060d2852259f43a382ea0410c3c3020d2830e)) (q (ReplayFast.packedGroup 5 0x509893a07f93828b39a965068e7a83a88fa3f4941e204942108fc11e0c6860a008823e0ada1aa0c882964d743230b081ea16990223a08f060c8a3e10adc60a08f847e35f8d7615784ba1a5831a19a80227b2834a0ad839e50a432332ea19d0adc47e19a9b5e6d982c22ae8a8235a8efe4ee86d20ada0163cb8dba0c88fd6808a5c276f88a2508423f35d811e344831a182866a0b08aba0088d7a29993ca485921209181c2622823e621829b28484f23cd8b5d08fc9fa484921607b94363a08e7e39a8fb23fd82828bba3f61f1869261e41c304d811d048c1fe07a9425047c31a008811e0a681221bb81ea50a8dee50b4123008831a182811e15b81c228389ae0a68a821bb8122666942e65891da238a66e66141c30a680220c6860a047856e19a82c22ae8d762a28a6630b81de0bc8e7a3a0a12e39a86ee048999a50b8c2663a982e95c966613ba335048c31a2ae860a19a82c20bc8e8239a80222a28dee50a812247581c208f9662639a3361c189790a6c0220c6860a047856e35d8d7e299832a285a5a60a6456f4e586ee14fa4b627989ee666453f663830f37b99910a6c022047831a1828d7e1a5829a4a98a6635d86ee35a873a1d4a3c22998d7629e92ca34a8d7e3b7830d0a6caba19a82c22998d760ca81de0bc86ee3a3906639e894e35a8d7e35e873a3308dee369929e1d48cee9528966120856e14f829a806456f0b08d6a6ae9ac27bb8fd220e901e2498ca90a6c32a253829a14f856e1349f691d4dac60968d2a35d8d7e29e8a662b994a60c38bda42a8bae863473b12e873a19a939633ca0261d48dee622847e6394753623847e63a473b19a82c22ae832a07782f239e8f221bb873a0ad86d213a473b639871f37b98e91bbd88e37b98890c3c25a1bb411f35f831a182866a0b08022299830e1c7a2ea2788a0a8cf942608b81ea047471f62393ca896852262146ef0caa5a6164460b0088d7e299860a64c8dee64ba7160088d7e0c6986e182993237b992e2999402475969a58f460b0088d7e4978d764969372344831a61b86861a586922678d62355991e5008a122878cba33e81ea64a822e64b8ba67919e3e1f0a37917dca1213c45db3318f69173c6a65c244f31208cda354431b00884f255d831a4cb8a6637ba71655c456337b957114fc29a351856d13cc0220c6932e43e90f635d8a31119cd1235d8d7e2b984ba5d2846638944ef2a2834a1c18aa90c6c02213b84f235f8696552865e158957243e90f6) (ReplayFast.packedGroup 4 0x36ea0220139f9618191f2389429b0948d7e35d855e12e847e2a2a73680583360bf9f9615aa00908fc60a04d8046047802286a8d76344913e450823d072cae66b281c90a5c5367144137008811e04d804508fd37226741cb1198e2636ea16504dcd76484921628c40470478136008823e011985e4f28d7e1a5831a182866a072822e62181ee0a541cb011802248492160478d1235d8d7a2998299011c11e0c6860a0b0802235d8d7a01181ca426909250a82b60ca94260c88b5d0cac04600881ca50a811e344831a18282c229982b617d94250adc9e68cf41cb011823e0478d1235f86960c6860a19a82c20088a6607a90220728e823eca31a17d822e638829713b9df9072c31a18282c24088e823eca31a008866a35f869608f804607a829635d8d7a299811e0728b5e0ad83232848f350adc22e6389dfa87891c60d241cb4a881ca27ea33e4a642970da836648da65e7879dfa78986020d2870678e40470478d7e1a5831a182866a0b0802235d8d7a0a581ea4088e823eca31a01182b641e83222d7835e9979e2678b84d278543232878f350adc46204740470da847a32c815e01185cd0a5c11e2998a1e2be8d7e1a5831a182866a0b0802235a85222ae822e))))) (q (ReplayFast.packedGroup 2 0x39e898a86d4137168847e011411f004a2f5013c6de20240471b4839a2fb402307081360478046344831a18282c20088d7635e8a66013a6aa07298e648e82b663885f62d78a2e3cd404f04d811e0118a2e3448d7e1a5831a182866a0088d7635e8a7a2b9855e11f84ba08f9132094829a) (ReplayFast.packedGroup 0 0x1c3)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,22859012653),(1,55399466),(3,58743848),(8,66975412),(12,105667),(13,14595949406861),(15,1127235968512134779421),(17,576683178055931193479706),(19,1533338996396800537),(21,96827),(25,62243539),(27,66711776),(29,31261),(32,28367202957),(39,7508385776354459),(45,31331825880),(46,32812),(48,34288012990),(54,66968787),(55,2165426927223706116),(57,7438223057164420),(66,44),(68,8811378329066123),(70,19670830431770),(71,24199113351),(72,7469540847139349),(74,27702433451),(75,8318039591262733),(77,1126334332071501910554),(82,4494255456309579973),(85,1984367668364852762),(87,4268539525652),(88,3912966606691853),(92,27971654791),(100,4277589541349825160),(111,574033902334644069055369788),(112,19597012516381),(113,24753123380773),(115,5179121528474974745),(117,17066606487580),(118,12252776573075),(128,4973807084423358980),(129,24202298039885),(130,14315832778760),(131,12599998100115),(134,19662508932622),(136,2254617815286635663541),(139,28501422229),(142,1750392832935080982),(147,10068167992557082),(155,2183831177381321289),(156,62738057),(159,2183829455355263513),(161,8989158037357730),(162,293118359199224309131521044),(164,62215818),(165,2143214871364120891942),(167,8741141631500852),(168,21515020424),(169,14658763566213),(178,11016496293518),(179,11016496290955),(181,6838640511356036),(183,1182643179879889628636298),(184,16317441463973),(186,19524392069132),(187,9998206727893516),(190,5118802502559740948),(193,5160506106352254490),(194,1749582213826227220),(195,17070909859904),(196,19662099983374),(197,10066995192540174),(199,34290917017),(201,11016497343630),(203,4602519764505021090),(204,3091958432413905595406),(205,13078081645710),(211,8600958056845373),(212,7335878853892539431),(213,34290909903),(221,8601235780072044),(222,4403831274281687125),(223,1144975072032787807147140),(224,47270541),(225,59861157),(226,16798203341490),(227,30648912516),(228,4602449396973798562),(229,8947696658045992),(232,4602202348973554850),(233,10351222039006726),(234,10351222040579590),(235,7335878509758284834),(236,47795846),(237,60386471),(238,60378758),(239,52260007),(240,455398260050649357795736089),(254,4473854447873583),(255,51734693),(256,1425428597134089759),(257,10492234943190538),(258,10915890115400217),(259,48846474),(260,61437099),(261,61429386),(262,31455794826),(263,6732746083607690),(275,61164173),(276,4294052922707957263),(283,58554549),(284,4602448016536585375),(285,22279223282185),(288,16042431721685),(291,10770410850248210),(292,10774259678341171),(293,1533514919464677910),(294,28596042758200),(297,17212682104501),(300,8635867705732787),(301,211791),(302,16655125670067),(303,16654588274322),(304,33484271257),(305,19662099986958),(311,8597929985124405),(314,65126446),(321,12805998934580),(322,7463492050235925),(326,52772505),(327,548644650502140644844564),(328,115413),(329,3100080156195353),(334,1750639056302920217),(335,17072550619200),(344,30096523292),(349,10911423485731878),(350,16792828323893),(353,2356400012112218122914),(354,8811239547181722),(362,6415945658826809),(367,10915477798539807),(374,2994801917835801),(379,199463),(382,16792827255356),(387,21586252686365),(392,8527630232802962),(394,4006951489216804523),(395,33485061790),(397,13081982624938),(398,1804295155426036228),(400,2347246724525316455578),(408,5660817893910927901),(419,44912261),(423,16861283575442),(432,12803062398519),(437,4582212389222514231),(446,17136296487583),(447,3811435706829984263705),(455,17066883317814),(456,33479301321),(469,17072526492200),(470,65389215),(472,16248586211980),(473,8705411282995336),(475,3680292820183166989),(477,8072368135432852),(478,15696548434117),(479,14595962014340),(480,15695473642116),(481,15696547383940),(482,8953903037055528),(486,8776811894903492),(487,785430559880017885721),(488,32004480654),(490,15833181032070),(492,32930613892),(495,64309909),(501,115353),(503,558200063828146558086152),(504,1071787896534284404744),(507,7825802248670870),(508,31328406153),(511,15970888681608),(514,2994940296313369),(520,21381067399),(521,31595798214),(522,2355714160806322576516),(523,13766353039497),(527,3848347209169083053069),(533,4582000870678620181),(534,997550031683802380826),(535,2093475991198667276),(536,4511953607518947994),(540,17139791915673),(546,16245767637132),(549,47270532),(553,11759152459977801),(554,11757088458443790),(555,1206513731101948720725518),(556,1173121464878773262),(557,11759150042745870),(559,12806283623967),(560,16383207118022),(561,14321487285390),(562,16383207117966),(563,16383207115918),(564,16383071587470),(570,3807662936205324825),(572,15491464534688),(573,34279889606),(575,31998186697),(580,33479301791),(587,17139789556377),(597,11970670340647492),(598,2092913037880341012),(599,11970670340647444),(602,32805067465),(603,17139791922840),(604,16796599294612),(605,4476813809827357),(606,13078351393942),(608,10101975558667802),(609,10913279717174822),(611,1118157802722487996950),(612,1750498386051349014),(613,17556943498407),(614,4494257453208291508),(615,33484820633),(616,1533938095213525529),(625,62740111),(626,33484291800),(627,17070915092520),(653,22349963628584),(654,19532870859284),(655,8701967509033095),(657,1356409523169436475604502),(658,23034067988560),(661,34274623127),(662,33480855193),(667,17281662946454),(677,23380216818244),(700,24202299093072),(701,17075374762184),(702,30256771280),(703,15491466895520),(705,30256767136),(706,30255718560),(710,6726064285694489),(713,276136600307031751799606276),(721,44912271),(722,16174089332370),(723,130755),(725,33480354509),(728,15696548432516),(729,1533514919471495705),(737,7894105615266870),(738,33484298981),(756,16451656322694),(766,4267729238553),(767,213845),(772,33472999065),(776,17488066150958),(785,33737496202),(786,104107),(795,2003438906652758532),(813,17213353486002),(818,2994939759442457),(825,31729223820),(826,23380213643801),(828,33350330548),(831,16383207119558),(839,8989225404431522),(840,2092913038017704470),(841,8671809743694991),(843,221977),(844,20081805642249),(846,59091615),(850,13237654558633497),(853,65399016),(864,8847113526539938),(865,1088250721305268557792410),(876,17063653686300),(879,8989016565060799),(880,34291182830),(881,34291182782),(882,34291178686),(883,34290130110),(884,17557085609150),(896,15240887951174664),(897,7081983121665035268),(898,7154040715702963204),(899,199475),(900,17556949266073),(901,7894102394041374),(902,65389209),(903,7498148007314492438),(905,8989158027117721),(906,10774465837557287),(912,201485),(913,64309901),(914,11969020128410137),(915,4602448570858699938),(916,34279822863),(918,19664387989023),(919,17143954770068),(922,215833),(924,219929),(925,8809175004832915),(927,213789),(930,161565),(931,221981),(932,19731230259256),(936,219935),(937,221983),(939,201509),(943,10384342939601924),(947,217897),(948,199467),(949,2995146326817305),(950,1736990112672211292710),(952,217901),(953,1750498385116020253),(954,217903),(956,59091616),(957,6626916073238581),(958,204595),(959,3416945937627673),(962,2995145783654937),(963,211767),(965,215863),(968,211771),(969,213819),(970,10033596720490504),(972,8773990497479318),(973,65392344),(974,8390129952855210),(978,729819512376410258970),(979,222017),(980,33484301977),(981,59088543),(982,34279889550),(983,17211863168158),(984,9998210889430041),(985,20217633197577),(986,4087236379032089),(987,16930138055839),(988,215881),(989,217929),(990,3801689705923696956484),(991,213837),(992,217933),(993,2301077301710274004130),(996,217935),(1001,208721),(1004,215893),(1006,13696690890888),(1008,7444104811786046486),(1009,11052161374640666),(1010,7786378383466204182),(1011,7516303143849202714),(1012,7444245549811274778),(1014,7570346339377648666),(1015,6039122466071680026),(1016,208745),(1017,215929),(1018,12527377609257),(1019,62223531),(1020,66940587),(1022,16040145817797),(1023,2199835731973388825),(1024,220001),(1025,61165221),(1026,31998184590),(1027,8178677569393288),(1028,44912293),(1029,25280464532),(1030,4185333223974268975),(1033,2092665373828857369),(1034,1750639123141246489),(1035,61429391),(1036,32932193941),(1037,4088545417140809),(1038,5848685621782),(1039,11422951961),(1041,1792762621681473227908),(1042,19662099986969),(1043,4087236378506265),(1044,1659510221278818836),(1046,14679869131602452),(1047,2092772301066222106),(1050,34291162810),(1051,8318658068973723),(1052,8949358678269480),(1056,23380884757065),(1058,2199420568770440624173),(1064,4258729885460361228),(1066,16792832002101),(1068,17483233011776),(1072,17072548517952),(1078,59088537),(1079,1533938094002944537),(1084,17488088705088),(1091,30254925989),(1093,17488086629452),(1096,16384952213190),(1100,17556937981593),(1102,17475985244190),(1106,17488091869248),(1114,8741138678710814),(1115,11970670339856969),(1117,30255718605),(1120,16243074091148),(1124,34142483008),(1125,34142454300),(1127,10068165572442649),(1128,32945579700),(1129,28389480883229),(1130,59853461),(1132,1533938094002418198),(1133,2254617815286635663509),(1134,34290909897),(1135,32939009701),(1136,8318034482592301),(1137,34288004767),(1138,2272956331818542517910),(1143,435132105419754561876500),(1151,59087519),(1169,435270455999620188746260),(1178,850137609374258180628),(1188,34290909813),(1199,896255139233058799133),(1205,59091609),(1209,65389261),(1211,34290909912),(1234,4583551319515628095),(1244,8989158574228642),(1248,2995696216324634),(1253,17070931634752),(1254,11263474171670057),(1255,65392839),(1256,58550849),(1269,17140191948447),(1329,34291184335),(1331,61165199),(1333,8316453934678061),(1392,34290913496),(1400,21516594315),(1401,59853444),(1411,8949358678539816),(1444,435270907101345798175257),(1446,59095199),(1447,59087520),(1448,8989152118129817),(1449,3843903804776723094),(1464,8949621073924127),(1473,4042487292412334120),(1474,8989156282301602),(1479,11263474171670041),(1490,8775501788309145),(1491,4602448915533497506),(1492,8776879538801800),(1494,1173121465287982617),(1495,3392699266222546477),(1496,59089049),(1497,59091664),(1498,59853451),(1504,33479303328),(1510,161567),(1511,6836922120737924),(1517,3525045170244105),(1533,44911245),(1588,8949636802314815),(1663,30254925972),(1664,31455794829),(1665,4023836959047710761),(1667,8318861532272685),(1670,60378767),(1671,8318861532282925),(1676,48846501),(1683,4439931887864600229),(1693,60642954),(1694,2995145789423133),(1696,4584397118033920047),(1708,9998691797842452),(1709,62215821),(1714,17140997254809),(1717,48846477),(1719,4087236386372121),(1720,1750392832666121228),(1723,8952236575325727),(1747,32808217284),(1758,61172903),(1762,8601229862164533),(1764,9997661137811994),(1776,28505326164),(1787,61165190),(1792,17131724417160),(1797,4511425704497862283),(1804,8314526829172761),(1810,14311925762056),(1818,33484826825),(1823,27419548298),(1840,34291150495),(1841,8989155074337442),(1842,28642218644),(1869,65126595),(1872,10492441101620746),(1873,4258096021049998381),(1876,4404040798633028260),(1921,33350342356),(1924,3392558803611570697),(1928,6626916070092853),(1933,8774264564563609),(1998,13764335571590),(2001,30253596825),(2019,25140474510),(2052,59085471),(2060,14319201853505),(2072,12872058743950),(2090,2180253313687791893549),(2094,8738255421894713),(2095,17548607307414),(2096,19662508932637),(2097,15418152485437),(2098,7894094072543772),(2100,1016519721563463126084),(2102,17135753573000),(2103,9893138809500692),(2104,1117453445192786653704),(2105,32126883466),(2106,59087561),(2107,34288008379),(2108,181021),(2109,174877),(2110,1750639125022396953),(2112,6146716136868451396),(2113,6838846671109764),(2114,4602343361617167522),(2115,65885834),(2118,16864778488455),(2120,33484826837),(2121,12527377613369),(2122,5174290599591316502),(2123,211743),(2124,30254932128),(2125,33476144821),(2126,101029),(2127,34290903733),(2128,8318658068945035),(2129,47270549),(2133,28506688165),(2134,10104245042033684),(2135,27432946341),(2138,25550470809),(2139,9998692604721684),(2140,17135753573012),(2141,16797136956052),(2142,4602273061315110050),(2143,12004201134830612),(2144,2092772301059929108),(2145,174873),(2146,2092913038010362900),(2147,8989294401258658),(2149,19657938711054),(2153,15973171958408),(2155,25146769567),(2156,19526677969434),(2159,65400009),(2160,65376951),(2161,30256767175),(2162,4602449396168492194),(2163,17553176739999),(2164,33479309520),(2166,17132664728724),(2168,8988677133927586),(2169,4475607460997318804),(2171,34290909856),(2172,4511883240118262426),(2174,14595962014345),(2175,4494221511301360290),(2176,8777913827689634),(2178,8597928104982581),(2179,61171877),(2180,11757088458445326),(2181,59093197),(2183,19257708261896),(2185,4263157702078998),(2186,8326479624729),(2187,9857472864203286),(2189,59095241),(2190,8989020060222626),(2191,30256742041),(2194,14537477813728799),(2195,13081841052814),(2196,27019784854),(2198,4263158238950425),(2199,23380884732441),(2200,15212555105970),(2201,14661857919129),(2204,25146769038),(2205,34290890399),(2209,5588619149530911263),(2210,65389216),(2211,2180108357854895044646),(2212,17548613347993),(2214,33484295896),(2215,65398935),(2216,62212749),(2217,11263473902186031),(2218,164633),(2219,164663),(2220,4602449325162325154),(2223,66942647),(2224,10002613239036442),(2225,9857679023157780),(2226,2127673134846066202),(2227,9998210895723034),(2228,34290919640),(2229,34290105531),(2232,33484826777),(2233,164637),(2234,59095256),(2236,3699788614817092742),(2238,34290103967),(2239,33481142455),(2241,11263473901919785),(2242,1533796807164049945),(2243,785303965270009985561),(2244,19593791305784),(2247,9998211568384537),(2248,19662099985433),(2250,849633063622406318088),(2251,14868009003144),(2252,59093152),(2253,17548070436506),(2254,34274623129),(2255,6058736368154),(2256,9859950664497689),(2257,59091657),(2259,17075643205832),(2260,5588619561984085017),(2261,17144231342281),(2262,1750392832129249814),(2263,59085472),(2264,32004743277),(2265,8989152120498850),(2266,33481125529),(2268,38401764895),(2269,19662106279450),(2270,4088064381053465),(2271,14864923570824),(2272,28507736741),(2273,26749511816),(2274,34291184366),(2276,17556680594597),(2277,2032968233056112547972),(2278,22967089928777),(2280,8318658068952716),(2281,14595962014349),(2282,3811453721503374023194),(2285,8706511870202504),(2286,17556546616507),(2287,16864779538629),(2289,14537478889829919),(2290,19662099986966),(2291,11016497343503),(2292,19670830431773),(2293,59087513),(2295,17556279490229),(2296,34290919649),(2298,47270537),(2299,16384415342282),(2303,10068167992557078),(2305,65399021),(2306,19662099984910),(2307,159513),(2308,61429389),(2311,8742591207139507),(2312,30255718603),(2313,12528158519831),(2315,62740106),(2316,33484292791),(2317,8989158845023394),(2318,27425327757),(2319,10104245042033676),(2320,3100011436192793),(2322,38133316108),(2324,23376050819604),(2325,9857680237408788),(2326,15420046226005),(2327,11759150178277902),(2328,185097),(2330,970295055908100901892),(2333,17479191526943),(2337,10068167589903894),(2340,62220453),(2343,62747819),(2345,19318233638924),(2346,62740109),(2347,3068228997557279244),(2348,64317605),(2350,62212740),(2351,28494080647),(2352,2180469415755275064845),(2354,27423742602),(2355,31326309001),(2356,62215823),(2358,62738063),(2362,4494256693794400930),(2363,1996074744839839223940),(2364,32126883471),(2366,8945497771111967),(2367,3356245989398175262),(2368,12674015933009960),(2370,33065617046),(2371,62738054),(2373,34150055976),(2374,28361962132),(2375,1995748863674000942218),(2376,33347719880),(2377,34108362780),(2379,17139791915668),(2380,8941237028278303),(2381,3970500136124356741),(2382,30248103583),(2383,65399013),(2384,7472843820673088),(2385,17488066167360),(2387,8671741968487078),(2388,61165193),(2389,47795849),(2390,60378761),(2391,59853449),(2392,34150055982),(2393,34156347438),(2394,4475042306634838036),(2395,34150056494),(2396,19661701529113),(2397,4582205921134403103),(2398,47795855),(2399,3826100226458157086),(2401,34156429377),(2402,31998186638),(2403,30115954240),(2404,1533409089457764889),(2406,34288008375),(2408,15284770008231),(2409,16655125145237),(2411,61164169),(2412,295536007888346133676176406),(2413,2069320298299128047657),(2414,17556947960994),(2415,5047132831447527958),(2416,34279888014),(2418,4475924120346118292),(2419,4583551040603061791),(2420,7516303142908893722),(2421,30254931616),(2422,34291178679),(2423,17143954774676),(2424,15489718126728),(2426,1921998830070982023740),(2427,59091663),(2428,16315023724741),(2429,8738255421866553),(2431,8177439544283784),(2432,34290891963),(2433,34291178695),(2434,66962127),(2435,11300513693053964),(2436,3876132708717076),(2437,7045611471797791),(2438,8989227818249374),(2440,3915822382375266350),(2441,14588969297037),(2445,19597013317151),(2446,16930540701334),(2448,3681346702626024476),(2449,6343640938203672),(2450,8316453933570597),(2451,17484843614248),(2452,16315023723140),(2453,9997661003594266),(2454,4511425704498371204),(2455,24201998485),(2457,16021021),(2458,19661164658205),(2459,34279888070),(2460,14164812643855),(2461,34143781448),(2464,17144231348952),(2465,34290916539),(2466,8738247345995295),(2468,11263474170616349),(2470,8812479994763946),(2471,34146927188),(2472,11263474171670069),(2473,33468270233),(2474,17133067337782),(2475,19662509981198),(2480,34290130107),(2481,13696692466830),(2482,32943220404),(2483,34138538548),(2485,65893547),(2488,60378763),(2489,5444222898795205134),(2490,5849893581334),(2491,2995146723179033),(2492,4258024956768579111),(2493,23441402243084),(2497,48846479),(2499,31320001161),(2500,34274629279),(2501,59095193),(2504,5263726725977360900),(2507,16040144767620),(2508,16792827275317),(2511,28360124552),(2512,1173121464750325274),(2513,8989156283858585),(2514,2995146326294045),(2517,21381065869),(2521,2995146320525849),(2522,34273575071),(2523,32932973188),(2524,31871047845),(2525,8316453933619245),(2526,4185966819965688333),(2528,513549314343182251091827209),(2529,6626366317419021)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28017,get4 s28017 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28017 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36dc0227304d7b16b859e5b04cab0b086aa32a466f19b89ed0c9ca6a0c94d6785ba2e68c14d470af8aae0bca6368604d1f06c888933bc5ae0e69b7e9689f9d330cf468a94cb32878d1209a87064f5a63a5c24cab8b3a2e69a84bf31f3887d22ac24e14fc7523a5450b19b85090c3c53e0c38bf2518984659f8bee1b1a12e3cf88aa32aa2be6438c2e5f44cab2fc994214f94620c3967e6118bee3a58f261b182be3f197d122acbf232a853d0c3c53e22a8bf20c38dde32b99e922ac53e2fc994222a830f0c399e122acdde67a82c22ae8d7298299d62b489360d0a3325a6a0125a789b629a99ae11c83261e48812236815222a9ace3f74bf337c853f664982614f965e2fc90b250982be8af98e234185c28b296f12fcd82664a9426597a5723a58f261b782be3f180b914fc53e43c8bf232bc3422954bf364a82c243c8aba64a8d72982997e2b499925098a0624d83425a6a0125a7a1ce6568472638879220488da0918d062fc4cab37799e9309cdde679445b3099909112c45a1124bf31709b8696c4b670b0a655072c1ca3474af39b5a3891b4caea9a99aca78d413704d86d22bca69d04dcb661b4866a30982c237da69e0c39bc24a598265bc96a235c81362fc4c7f2998a822214c3b84e855a2e9a1e52bcc30e2b9a6a66b2a36a3238e251b4c6d22d9830e2bc8aee9a78c3a6f0866a30fc5f21a68c3e1dc834a1c1a36530fc5f21a6810a3fc975d30ecb8217c8aee08b80222fc9cc219681ea0d28c2b1a59df91b4cb6611c830e309a69e2e08efe2fc8af26f086d20424af337d98251b4e66624989fa2a886d230a8f2e3c98f224008ea23d090562bca37230b92965978d7230e853665688e265f81763d64c3b32e8cde3348da64dca1e28d84c2f16ca69130ac6d20b08fc5309cdf66384b672d98df655b4c07008a3892d9cb662f14bcf2e58baa3574b672d9830e2f3a69e37d92964a696a12f3cbce8afa69d2f3c6a228ba69e2658bce2fccdf66214bcf1a18df663898265bc85a20e69f992edc8d200c4b672d98bb6554956e37aa2be56c4bb72f18bb62d9a2be2fc8dea2f34bf36648de26654bb72eda2769a74bb72fc8bb62d98bf227e8c068af99965a098b21728525301cdaa9a74bf32d9940a8af8dda5194bef09086c68f24bdb051a2f12d9caee2d9834a9a78bc689d830d2d9cb669a78a562f14bcf6658dfa67a4b672d98b822f18bb72ed830f37d830d2f1cdf664a4bb76f0a69e9a1a6023208c7a31c86a637d956e4a5965e65fa1fe13988e214d99592d9cb8227e8df655b98e25978b666214b8337d94252d9c2be910447311c996d2cde366180447311c8b65295ca5682f44732cd967211c833e8d7996e3778df2670a74666f4473511996e2cd96724b492ce3778df267099be11c8dde6708b3659c8df266fa27664e983e1ab8a1e56486524b492ce63f85b21cc8bb62e04b372cd996d2edc47e1aa91a63cf4b7b0ce890d2cdcdde6708b7a5118b365644b8373198992decdf238699bd2d9cdf666e4b372cd86c660f4b372fe989a4b492ce37c99be2ccca1e7314b230cfa1ce88f4b132c48b227da844674c4b2310f844275d4b137629f8a10ea08d2c0c12a18a4aab2aa90ee19f92592aac65619a90f527bc50627b4a9b37d93d91e8cc7e1e84a331729e21282c36a0d784dd142c67e4c84123048850a4cb49ef61b866a542499337795b901ec08601e81b9262e5163778df65cc494316b85c6250497f50c8dda50a49679a7998d258c5ae250c5de4f148bb21290a11e2c8ba1e2490f05d890e232900a2a1a6c523ee64e5be48bb37e8de65cc48a31f2887d220c012009814d21fc0aa2eea469037c05e03747b31d087b121bc73e1d088c200c44ab12a8e7521ac73e1d08032243883b23089c631288c5201d49e53ea48656947e72a9916d1ecc73e1bb80311dcc01e010822a40547532b4a5d11cec8e626446ef24388c51a7c1769624693103a706049c1260c9460b346a29e16542076e4a0f208146077c49f061f09f0d144ded670983ea7bd44e709089fa26444e31dc87fd0e3c4e20e3851240c850d0e3c38e138c4e21399eca18184f613f9e621ef9ed1139c4d213684ce1359f0279a87be77e44e37b59ec63bd84e21399df61ef9ee5181dec67b284fa77c450f1439ed679a850277e450f1819e661439df5181c4f613e9de5144e20a181851213f9e65181dee613d9e810e3c38e9cc869e00684650e3c0929698b320e346033448022371439741c83965ab45fb2ff8ce917dd4ba37d94b1173cd7e347456f98387310b6c41631284120b68a8d15ad4aa1789541044c11271f45372898d128d544f319b81fe8b384ef83da451119c5321ec4463118937e849938d118c4625b185c25be446316ca1265b343a33238c92201439f0e786ca1b396010e7d83a1b1966d0cac42610b9af10c8d9526698dea66a431b28487850bfd82a5ad980e60098424ef94f616b8b650adca12277429b17e9ef908fdca23659c99072cd7635e83a1) (ReplayFast.packedGroup 6 0x9185b246c46771278d1a096829f1649c02043ca5a956403f1d3803e0438676205916a0a7a2be9d28b25205c03e36d420f04283f6205403f00f897a0968d2a0838a222b98346894a71643682b22978a6603a89de2f48dc1055d84e67683f6055420f00f897a8a4810e19f899e2829d362c9916a25e82c200f825a34aa50a8a4810e2ab893a37d8d726718a4e41a8a6e2a08a8a39ea66e970820e0bc89ae05a81de9474a0b267810e25e84ea00fa2922c98a9a0af8aae24e8df62828e7a84b8a6e2e1c24e6764a0b25e810e2a682be00fa29219f8aae0bc8a0a0778b8623d8f5a061a3852e1cdf613a8b261ac99da0938e962decf2622b4b2737d99452a6c10e45a4a6f84ba3c6394a6ad293d84e22a99d9282caae25382f60bc813207782a203c869a30e8ce631795e6972499f00f897a0cea76925ec03e1f586751d3c7d600f46770428df619d810e1d399125a18963830a12e3cf88d261348171a49ea91d3c10e205874e37d84ea64499465f682c219f8fc63c98f42234e3065cb474f1d398ce1ae9811205e33a00fc10e00f8a0a4da899e50488164f086ae0b0a60a515824e3a58f263f193a900fc03e043a2be282867e2348e7a84b8f2225e964a582896235c866257b4a0b20588a600f499f8af803d25ee7662fb9811258d60a1ab9649234c1ee2aba31e0bc82be59248a70d0a769125c94e331a56900fc10e12593fa00f936a19fa0c284b8f3e4f0a3064e3403f043881632b941235ca60a51583425a6a0128cc969e299943e26c944a37088da319803d125c10e12588d22299635234c1ee27c810e3c285b2915960a39a86ba3d1867e1cc48a79a2a6ed125c10e229867e12598ce60182c28c7874e39e8f2222bcfc6042449707b89f209185b2915849639a8cc260448a732b881704388ae229810e205a2be37d88d1205c10e37d8815229c10e25088a622b494334a870609a8dc62a2897a8cd48a7184810e37d88a5234d9469d99685205c81664448af37d9469229d9463b59911205cf0a5a147ab2aba22e8618e491dcd76a105474f1ab86aa6014613295818e0c745571c0a0ed0c7e2fa1c089da893410f043831e344899e323a38a299850b327a1d10c7c31e0434127839a4f2049435737d95d10c7c356008831e8e24357344899e0d583021428c8e37f450b3448e22267448b2b9a6a66b296a10d5c1fa2d38e125a841fb28b8f36344a1be44c96a200b81fa1ea8c822de41fb0948d122678a2e29b8c8e8e2410f04381fa008a38a2878c8e57041fb2878d1207ea2ea2998dc61a98356073904907ec1fa0d5c35600c92e628787228f895c27318cba2f990ae429903642741fb1228cb207e448b122835600c8a1e8f89cc632e8aaa33a904e3ef82c23d3918647aa30648b448b344a2fa07ec35600c92e62878722731914644b89a2453410f04381fa122a2be253822e18086a60c0834a9bb850a008a38a3208d1286fa45a15581fe30a45574f693b24f493ce129c15a23888ad122c94e08b86021a983020d2a6ee008a38a3208d1286fa45a12281fe69e9df62509379122d3da4ec93c64f492be4f341fb043860207ea2be1c1834a19b874e253822e07b8c2907ec10e122a27619b81fa19b86961298df64f6859e4fd44a7253822e78b81fe2a641fb07ba276344a1be91680228e28c823198aae07e8cba257a1823ea8fbe29382c212d8d2e91598c663288a663041fb344a1be355a276008a38a3208032253822e1a58e4e07e8a0a2589179122c94e08b834a12293564d481fe1679df5122c1ee77d85ca16c9611043c10e19f894e1228b4e1298cba3da8df62d3894e8af93be30f940d122c48a32e861219f8f6a2d383021c285568d9461332e894e9a18c7231e8b4e87f87721928f6a155cdf642d448b0c08d1225385569868b4e35d8489155c94e8f78b4e122c55690d410f2538e26043848a2d384a632e867e18444a71558d563008c0a4dca18e1294613184874f37d9365184d04e0b08e15122ce261c28e12121cb4e8d9410f0bf867e04342ff344826a1c1a63a4718b36320803107ec53607e8df64ef93f6503938a1ae82c28c18f3e3c88fc64e941fb37da45a25382fe07e96ca632a30e63d41fb07b824638d84965b6410f3898b4e3aa8cba3378cd2253810e1a68771043ce26344a1be9168b868d9a1e273193721a9a38a26b8e7635a8a828638bb22f883b295e80a22348df60d6a45a2ab894e24e82fe4e293f6503943a42e9452359a30612284860b08ad207e8f3e3d08f223f48bfe184810e20589561d38b252e1c1ee4138cea0b08fbe34ba4562e14eab344a1be389894e3558556393cc0a9168286393a17a1a9847a39dcdf625382fe3ac8e763aa85ae4e24eb34fd98ca07b815d3aace76503938a0b08d720114e7707b815e38d96d9155c36a00780420d7822a1554e37915a2aa8c14e279a18c8200c8d128be8c7a31c8e223558e1287f4e23323a685384cdf645841c30afa2ce070905d37fcd123738e121c24dbb863a389)) (q (ReplayFast.packedGroup 6 0x3cf971e51741db37781d9057cc9e35541270888482355409f3388872087892e700a4ce3554047377875a011809e00f81da37d81262ae930e4c299ca05781ff09481fb0ce96a5057d94a2a6815e62e85ca07a934a30a415f6528d7284d8b261aa81fe614412737d82d2284893e2ba930e4c2867e1428126094833a85a882232aa5a2057412704998ba2a681ea172867e2c998521ae973232a8bd28c1a2ae261412728486fa2c98ce20498a9a37d81f9083c8e683e41fb0918a6e1be973219f985232a86ba8c18f3e3d18f0e39a898615f828e34080d63548c1666c41db9a799e5057d5e20a99e8e012861608481d9011c09e011a13e37d8d128be82fe18086a619b86962d3815e0ce8a0a7b5415f284a2d2336815d011c03e0bf8d128be8aba11c845a07e8df619f98aa64f984211f859e35c82c2011972107ec03e0bf8d128be845a19f81fa0838b822f182c21aa85b215b84b304e8109083cd128be82fe00f845a64f984235c86aa07fc4b20424127094833a087a1d9027c03e20c891204981fe37d809e24486761a5867e65298ba1478a9a094833a0839851147d94a2ae82c219f892617281ea8ca80d2147866119dc67e94b8ce221ca136077896a2a68b2616c8df6198d94a5cc99b20b08aba477409f37d8912284866224f8aea19f850a027833a9688caa330450b86b818e89c409f62e8a9a07a930a4c38b562848b2619d8cce1428f36027467725a8509198c6fa94b8ce221c8b26077896a2a68df6142d9b22808bd1049c50a37d891289d82fe84f86021a980228e2866e1a58b562d3815e094833a0e1812679a810a322a649057c0228e28a128b48cce878921a42d9272492847e07a815d142c9120bfa27620c81364bc993e610845a19f810a0b086aa3f18f263d0a6a230b939a62a8a5a142451f305a5fd027cd822b18b5625b8a1224f9cca1d7851e9978b5e027a1f1147c91a1e6450b04d945d07fc136679403f07f87d600f44b31988e8a2d9419b2ab897900fcdde142819a00f968e12c9471142c1fe80483425a7850a24d87d62c289e2377819a00f8aae6539472445969266d450b07f83425a7a01294e87d6377819a00f947244599b61d39919095cad28ea41ff00f819a96141c303e89325d4419b377825607f803e0668e1a070419b0958e1a00f81fe095851e37d93a2142867e1c89aca096a6a63468a2e2ab894e65284c28daa1be93a8cba2f999b235181de85c82ae034819a1fc8596672916e1d28faa3ef87e28928e8e20da449165cc5a339451f00f81fe147450b28b894e1de8d1a096850a1658ade8da84c25d28c0a164a6ca1fb459714281c31658df619f98ba33198ba6bb81c1142c77a0968d1a28b93a2127859219da36a1fb8a5e14246771de825a346849e16493a21658a2e1fb8a7626e8aae37d867e0968f321a982be61486ee1318e9639fa2c219d46ef054815a1bb99dd1dece1a1de4857880a4e91dec59619f872337da5ce645973283085ae3a44597386851f37d9689095cdde09544f38efa53e1de425713c825607f803e12c90c643294169d293e24e8851e3468a9a28792e61c8a2ea93a944e3588d5a5108a5e2998be632e903651689062098c762758f5e1fb8595147c4b25058d721ac82be2b68aae24e87124ff851e83092e624d8e965138e7e3f3a44a20d8a6e81244f300f81fe09584f23778d1a593936e0b086524138cba71a966e8c295d913cc25607f803e377964e4db8ed658e425700f81fe377825637d8c1112cc1ee21542570958d1a2538ade28792e61c8a2ea3588d5a297867e2f98c0a32e84b226882be3da90c6432944e13c944240da4ea516890630fc8262758a4d268d36e5769676268966d304caae5cc968a51b85de0af867e07b89f2491425737d825630492e61c88c3e1af8a6e830867e3a442575a2963a4b987220954c3f4ff96d264089a263e4c13973968a9bb946d282cd7a5b285c661946d31109cfd07fc75a07f803e30f86d237d866e37798ba65282c24e08a0a30499b11b4cdde33486d207f4cd337d81fe30f8a2e2ba803e645994a1aa870e6148cee5cc4cc31a89e8d32ccdde37d99c930fc1fe30f9f8d32ad9165cc839a6144c3f0ce8a2e062a37d07fc75a07f44ef13b82e930ed2e61c84c2b194a3126ac499f04c8ce507fc03e07f8dde1478a9a37d867e645994a34682c24138cba71a899d147cdde2a68ed637d994907fc03e30a8c3a37781fe2ab867e2a689f22c98df634698ba33185ca147847a3db4c3b30a803e3778a9a09185b237d903a62e4c2b1be803e2c9803e3778a9a07b89f22f4c67e37d985238d97312c9cdde37d99152a6cdf651b4a6f16c85ae4e44a0b65298ba2829915296d19a78d4a4f1fb8591282c65232a48579bb872621544f34f8944e13c9441215c2be2ab82f23a08e6a27c90521caa2c5095d36e59d874e59b40eb09580ea0ac47db1e387d91fbc7ee27741ff07f8855267d94a51b99b28c2973125ee17e91448173428ad68f4824a84a474f) (ReplayFast.packedGroup 6 0xf6a08e2139d751d9c9b21d9432f344a38a355939e2f8832d0a5cbd20a54b572d583ce824846a7754cab7769cda1109da931bdd6e1109f61313c44275a4c470ec83b60099a752b8cae22d58442825846a7764c2f370a6c29b54c2b83ba6d63724af39a18af12c0cb027f04c277da842a7fb4bd32f483ce0f69c3d304e67637799b1301dc62727845e7024bef95ba5612f4df6a72583ca7ef42b724f82b52f1e07a72383da7ed45c71719e8d2edc0da2b9a59a37389b29684b877ef9f1e0f89f99261c9861d281d92e0c06e13a8ff211a9b7a7f04b67211a07d2d5df7211a9da92c0dd3a1109f1d2b8dd7e11a9cd929be08a296df661109d71115e5ea212884275b44531149fc67e4845e76c445329684521159ddd296dff611a9db9291dfea10a9f65282cdf2281cdde56f49ff009801603f43932139d3904acbaa0e48d52269a4aa3398aca04a441b333a12104ac12a2c08419277d4ea37d94f5268c6d209b496353a8df253e45631588df2258499b639988a40f998d264c2429ba4987234874a259497b1aa810925bc026105496b2f08b9630648b332c88b1258cdf656d492f37c95651d5c7565bd875637b96f9246c84e50749132f8a1090c9c33e0c948d399d995d20ac82a37d899122cd97a3769971158c56255d48af8e087ea5d948736fe9c9a2139c8d217d576375957920dcd568e28d1235d899920ad57237695791d5cdf21d548236ed9b9e2549a911f8c3663608c451e6cc421dc41430418436050477b918a5011d7cba2957474f594a6166594743639982a0e696f51cfcbfe1f94733973999e1bc98e51abc7321ab86ca557473353986b653f432709483251c8d59a56388da56a46ff523948a1d294951bbd59a1d2958d106dc1610646d355d8cbe55b46bf95f96551aed92a32f99311aac0027be44277559f4a1099fd51a7defa1b49e6919fdd567d2844280e467704e9d7919bdf6e134a01d198d87e1d29879194df7275f84267fd4617315885d183e15a86545c77bf84567aa457f27f8a4515dc03205d87b115bd3ee1d293f1138c0f613845572ff874611e451f07b81990d4c3523b243270c9a23d055c22e95a40470118e9d051c146055450719c8505126c05e31b447b2ab8e490cdcc7a31c8c8200c8b5d0abcc82155869e2a0906906fc83206f424f3458f85087c86e5d341fb28186fd03cdcca1508969011cf920e3403f37c803e01181fa0c387d603c41ff09a8d2a1c19cc24718a8a349833507ec52203ccdf603c4157249a14103cc0f2011849a147803e678994607f81fa5a1984e1ab82c201b8d2a0088dc641a8f5e31981565f640f3011849a147803e678994607f81fa096984e1ab82c2285893e4c093064e8821e8998dde0ab99ee03c818606b8d2a293847a128860e3cb8ea220a824d07ec25a4c0930607e41ff1478046651984e194991207f9686830a12e3cf88d107fc49a00f804667893024c181fd147c046147a2be01b451f3778df6126851e01199ee62d99128ce867e5a182be142438f204838d147c04615b8df6126804614799ee5a1a29219f8962644451f011851e15bcdaa01b451f37d849a011a33a67b449b1268046961449b37d8046126968651a867e6138bee84b8f3e1b18732177972d126c942011946a64485b21849946194984e1ae87323cf8f220b088ad120c73e1d08bb5093d6862e1984d084e03e7f5845e771404700f80460848e1a3778522093867e0bf9466612972a1b18bee1778e910bfca1e4bb42a716c8401093ca1e8ba8a66148915e45693625a0867e344a38a3718c7231e86a68b4a1fe08b961e17281ea0938cba4b9847239f905a0ba884a24d9e31093d61e1728499088c346975421301182120a9824e1208dde0bf8df6088867e0968d1a0af8a1224f98ba6bb98522ae973217188b21cc815a3d099de39f8ae20bc89de077a17206aa385120c24e01182120a9822237782be19f8df6120450b1afa741120e5ce645a74262e445b313a69a29891b685d43932848cda9a0424f011824e08442ff088824e37d8dde6bb82fd093cdf6088824d0e3c8da88442ff62e8bfa51b42a7084a136084809e0a941c303e8c168e181c1027cce202742a737d80460d282124e88222284893e093a5ce1c6a5a27a48dde32a424f3779689088cb4e84f8222093a6a6130a1ca8da424f8af86023018c8237d869619b834a1a9824e0af838e4f696c25fb98a21778f49093d366588964607a85ca2ae8c29088e13e0888df60af8c0618086a6320867e282824e0a998023d299050a9c2be18086a69d0424f28298665fb8402628422384f86021a98c062d3867e37d8a1258c95d24589606282a3060e68f3e3c3857611e83928ac409f8a7809d084c04600f821237d867e59e98aa0af8dde6798c061808c821a99842674824e84b8f3e5c885c61cc4213011803e37d821259e92f664f92f2088945e5a88c25088cd726108ffe0424213084a2be076421337d845a19f967a4bd92f237786be83099e684b96a2))) (q (q (ReplayFast.packedGroup 6 0x3258c8a00384ea0f88cb230183e61d5400f0328c8a0378212069819e3259ab68a88d360fa8bb69a1a38a2a28c32031a2fe26b82720648c6220c8cc20038cb211d8c05031c3b21c280c69d543eb0328c8a084819e3259ab68a88bee26283ea0f8421303780ca17d8c96326810a194886e0ef84ea1d582120d584810efcbb60368ae68e28d122998a8230c83be160827286f883684f8c628e5a53615243bf0ef83b695583b29688b2a5d48012284a396318486f17d865204280ca32580de01b8bee262821231182928da8cc287089fd194c0ca32680de2d9a13a21ba5da31f865121bc0ca03790120428c962fb821226246532e88b663188c3297644572cf8c610faccb20f98c050f8c86e7dc421332c82120fa83e23018456194886f76a845e7cb447711da082774845e7f9432b0ca88e623799550cbc32e446478b50a85c26394783666803e56d47678219c921f2a075037c0de17dcc8a032432f00f929d0b2c25e0b240df0cb80ca03784822e885f5120e4d21208c360d9a23a9b08fed17dc0ca037832e3258af235145c71d991163798dea671432f03780ca0cb836f2e88c361dc432f032832e037a4d22628bee0a58b5606a9e8d0cbcc9603240df25980de032836e3258c9a21b832d0dbc0de032875e0db8c9684e8c9a1ff88d22628bc633b9c4a1f2a085114c56200f929e37b92a50cad95e23699810c8e23a24442b7001832a69142732e68b8904ae78673f40df04a803e03785f504ac12a0328c96062829617196b104ac45200380df0328c9623e40cb04a827219d812a09c90120329f6e2d1868e31183567768ff20ada08e32881b224c892672687820f980de81f42b704a82723118ff23128b46032a0966e99baa9548c9e6fb9c9a05c802603188a210381ba89c834a0ad8c163468a2e47242b704a82720328b462e09dd9032c12a09c90122d1810a1a38c463fc835619d80ca32881a624c89260ad8caa2c487820c88c6d19dcbd69b8a42d0d5cb2a2cb896e0ee43231f283222139d260f980df1e28d3603742b740481a606c8355032c27204a8b463118ff204290129548c9e6fb802603280c6103a27219d88a26838caa4228a5a06e849a0d28c6e01b8c1634682b684684c1228c1a201b898a20a8c16836803e23480d625f467704a8272954810a40489de0d544579578b2a956427319d812a25e9182401a08e84e8a3e09c8c92726a08a1f3845519dc12a25e918228f8272042a13a40188a219d8bd21f28457324845622287fe3454a3f04a897a460810a4018ca206d86a928dccc226249df0689c2521cc9da28f473b27d873921acdc29a6a23911dc7ca28d84751c7dfea9309d7119ddbfa10d9c610d5dc3e1109bf9087ca6a41b420b0f4a039053c1224f2412b053820a087835684e8ce63fc812a19d875504ada3235f886a84e8ae60d98d122bca5ba9808c421e68c8204a4677158867600f9fc274e9fb621390c10d5c21e082814e1c7875617d803e0428af292789c6320a27632aa6720d5471f087820a0d9814e21a8ff20428b0219da5ba23e467713a839a158803e1c78741087c14e262821e84e8871087c98a082814e21c89de3128bee042821e2238ac619d810a2c089de3288ae21fc818e304421f2c0882a22c821e04e8c8e3344bf329aa3a1277cc9e06c829519dcc8e0a581aa1a7421f32884569338bf28a3821e0f29f6e2129d25087dc9a2129bf9082c14e460835e84e8ce6082898a003875617d821e00f8c9211596e9082c14e460a13a339810a2f4835e21c8b4e30aa5ba2288b6e19d821e3248d0a082421f08781961144677277803e6078c5619d4c2b339810a13a856200f8c2a32484564304c2b114818e9dd4873339810a20a88b204e845674e8c9e06c88711d9d97a65c8de265d414f25ea4aa0d9818206981a206787b2328a412113814e0a18c12262414f3129ad6045875601b87666818c2a036808e18a887605347679488d661d98c2d359cc121e24d4723e8755349d82a00f94f5259c96613a4cdb7189c9a10d9bf923ac8ea6dd4bf32fc9c91304de8e70983ca79a44bb75484b92e1cb863b69f992e1cb860f29e127d24b8770f83c671d48d330488d10cbc35e0cb48fb2e188fa80d83c67da4bf37d983ca7ee48a38239fee10d9d750e4ccee81e87ce723420b082a07681e9d6e7ed9c8e2f18bf1082c7fe0e4898a3208cda821820a7ee9d722db80522284cdb33b97050e4c7fe0e48cda345d95237d99a5342c1aa9dd4cdb33b8cda8214cef1f087c67254cdb08283da7ee4cd374983ce75d4bf30148bf1309cc26823497b06889790d5c3565734ccf70f9c9a10a9c61135c5027d084d67854503134850278948fb23e8b85291ca468224cc33309f6a70f83ea7d24cc333083de0f89c95330e0360f99c7532ce0927fb845e77548fb0f583ce7d2478b1e288f92d9c3b60ec8b2a00495e50e4cbc621c83927f0496711485c706385c5115c4568228b6675e41db07689652f4e07e75b84367f948732f18872) (ReplayFast.packedGroup 6 0x55695ae53e95a635c82c622a453f53a956a4cb954a55ba57235c853d0c1c26e0c080b6192a2be0c185cb55d89664d0430737c94ea55a932e55b86d254b8e5a09089f217086ea3a58e9a8628bfe3f98e6a3c581f22558d4a88785be1158b6e21f426f0c180b687b83063bc819a02d8332982a35e1729496527949252286fe2a98cbe20488da420903609b8fb62f98c663e08852314893632845cb02d8a561a6451f341898d0c1c34243390d202d8b320d08db2521419b02d833244091060668b32565419b0cc892d05ec2be14741270af860d043cd720b08fd102dc5d200f817a0cc864a02d997a0438c3a1f5803e1d6966a0668522665410f174803e02d817a1928126665810e1f5803e59a8a1e50c85123da8cba3568d1a63b85ba5bf4127338830604940b702d86a1066c14e00f82be066941a176987902dc17a38680b6174817a04385c9049cce204945cb00f8a1e0cc864a8ba8522298893630e85ca4d793ea507941a5098d6e0afa3d227a893a25d8e962058c661d4878e2309421172c03e172876665698e2090a3d22808e9a5bc8e6a16ea5bd172c03e07b85ca1b8824613b870a46c85ba57346e300f962e27798d5172c03e636965613bc6f2202412728783322af81250c1d7666d387ea355410f1d6817902dc17a2878d1a356852a15080b6096a32e043859102dc17a17480b60cc8d1a2878d5a14a8cba3588be684d803e2b7a2ea8708a5e29884ee424909a4d79426507941a93a82be1f990363ea942284b8c760c18a4d13be1362878d1a0cca1c2052a2ea297864a356854224d852a32e803e2b784ee11c929a1d99296656a4ea1728c3e65f45cb0af803e192885a02e44ef2ae803e33a8f6a07b904e3ec96561c286be294906213b9e522128da502dc17a3468a1e356852a346826a2878d622b78a4e29780b5167c5ca4c8859e4c945d305e8a1e0cc85d25668ab255e864a386875a148934652895b209089f253085de1b8954630e958e035828e39a8f468c194fd1b8c9f2346a1c2356958e1bb8cba03586e225545d305e8dde0cc9566386875a24d85224cb948655b824227c85d254b8c3a55894b253a85ba035840a903828d174ca1e52c87da54285d240e47db34689f243d90fa870a4ea3568d625588cba2f9874a1f980d640d8fb655a8f761f688251b8ce023ef453f0b1853d172c5b21729501185c13a185417b248896200f817a148999105ec96200f89220cc99761f5942e192893605e86e2658417b07b803e2618f56661817a984498706682be59946e327c893a248896200f99a22b5833265d864a8048a1a59982be202824220d8f6236b80d239e8fc204286e226149df0af8199053c94e00f81ee053485b3158859248c96200f8332192892224d87d65d983be375943232fa25e3da8faa59a84b63d5a0120d0969a66299662c28a6a0e389b68f3498707b847a83d82f925ec7928344963282885d248cdd6445458b07ba6f689743338f5a2162878332162934200f942d162c33288589b2269969e0d08ac283a892200f935e50682be258869a8af8d7e8b5a6c24fa93ba1a9861e319824a341a37615f858a508496300f8dd650c492337c932d0cce216287969e0d089225d9864a258833225b897a00f93963da966525ed52255d899252749638858a1e24897660cc896e1a684ca258496f0c395ad258e21628789b2269969e0d08ac219289628af8d7e8b586a6187858a25995762029665259c03e527954253e82a656949638858a1e5a7834219285e655d99a2599880a1a986f61bca62263a45e78858a1e22f4333259a60a1a689668858a1e27889b2269969e0d089225d98ac283a8ade192a2be35fa2d69b086a61878c662a3880e0cc83be0c38766567953a17994f10ccc93a37c8332202a25e896870a596962e3ea8a421e481f90cce426258956a521952e558815a1e48d060cc88b5259e216287969e0d089225d9864a25983be0c38a09259ccbe2598f6a37c885d259cdf244e45e71798401244d432375942d23ecdde37c9471120d8d212048370af824220d48df2f98ca122fc03e28248a3248888921bd8da16e96e90a0c9f207b828120dc9f23d881ee3ca483316299851edd28600f91011d9d65e00f94951c2d65200f94891b9cbda22246e31d1878e1ed87fa65846d716aa0b91b0c2763fa85ba63a46531b986e257f45f7573a5325b544974d786f24fa448312086d663b448322f8481055d39605541f7548934207d8495144d43259a84eb09082be2ab81ee837a22d120c6c258b447707ba4a688b4457341a3510facfea11843e31b394790efc30e55b427323388ca26b8a622bf417b6a0982d037d58a0359341032e0b67e0842a7ff400f003818a037800e533817a0328cc21d540cb037800e03281823268c8a05e94ce0ef8a3505ec0de00394ce02f80ca2e895e62d9a4da68680162cf8bde06381963188cfe05e91c61448989031c0c622c42130e48765064cb2a11540c726188d1003c0ca084a2a20679ab6)) (q (ReplayFast.packedGroup 6 0x7b895a5bd420700b80c2015803e50a8132262802e00f98e616e8aea0918d261d0840a3c68e7288b998e24f8a12968829d04cc02e01580c284d81da00f802e50a820604c9661081c6fa1a6413300b864a20286f6349405737d80c200b806e0308dda02e823a0a980562a780f2030809e66589e655e82be4ac92ae192813265e813a0819ae266288d623982aa6598542070413324998ee092809e66589e628b8f360af92b24ab983291da66a3b9830a3a581de39f8bfe07082f66598132238998a0aa8cba87f8a961d185950aae2e23558c0a09340f309680f1015cdf6030802e01b80c2376943255e823a0a9864a0158cba3388f6a66540570308056376864a08e82a655e943202e82aa63b89fa2a796fe16e851249a9996077a5de65e8c560c198310aae1366658f6a2028cba1a9a29e3cc42a7528803e59a423b37d823a37680c24ac92ae78da54508ecdf6030802e01b80c2376943208e9996030805637686fa63b8ce25bf85ba284a29a60c83b60e6829f3559fae3658c967ea423b0308dda01594321be98ee091957a02e92b24ab864a5bf85ba1eaa22e11da35a1d18e6639b813204e8e7e2ff8ece65e823a1658c5e880a1be65987c21f198320e683ed015cdf63768056030993508ec1ee11e82ea1d1899d083c6b619441f700b966200f949904dc1f608340f31308d1a150852a0a740c303c8136030805600f802e192911a44795565a8a2769a1a2be4cf949a53d8c8254f82a6568420f00b94d104dcdf603040f308e80c304d833600b80c2666929e4a896a1030c136030848a03c40c304d80f2344a2e2027a1be15082aa2d396a248d913e47c90f61ba824a49f820e3b9873a23588e24a180c24a342ab28b82520ce82a9083c9e6950413704d8d2a0cd864a01584028afa1be84d894255294025b5963e64a820e64744038af9931083c0d620d413703c8136083802e59898e650a96f616e864a55c84ea84f998d083c02e04d80f2015a27664b413703c8d1204d93ea4cba13e86f942650689e6100935e1a6a6864ee8c823b988e2508413703c8d122a7a13e86f813654b94b2558a0fa08388d6238956655a80c31a6881a03041371008a9e344864a015844a147a6868b58c821a98136638880a58b413704d85ba091a5928d6870a2389659147d63e62f992a16e84e9112d6d657396f22c6a2d5100cd128be869904dc13608399590ccc2c60cc433734d823a34d80f303c80b908ec03e08e42fb92786922768c2d03cc0f208ec02e15840fb3158ab236940f300f869a03c840203ea33a59940fb00f869a03ca29210098ea092802e66682be4aa92a635f8aba2b9864a60b86ea99a830a3a58ea60778e7e6e482f665d8132112874603e999224f8a160be89721738cd6187861a0cd886221a40fb2ffa29263a982e1ba824a24e89e608e80fa2a5444b4aa92a63398596317a23a322a6c103ec9262b38cba3628fce203844a0309986238889a6588fca03e8d02063a6c23ee8a2a0e840c332080c236fa6c1112cace4aa92a63d69986238889a6588fca340a6c21618c8a1d844031a684028ce80f1100cdee00f802e59880f200f802e1a6982a8a498e699a8e9a3c585be1d540f31a6803e10080f2184966503cc03e100869a8af98ea2ae82be00b803e666942e27e92aa4a98d7e192982e99a8ee61ba8e96202905239f896e0779b9224f99762b180f20be996217388e21878831100cdee1a6803e00b84021849661100c03e00b82be8af98e61e2982a341a2ca5bd43331b78fc50c5c2c6260a5710c1c13a0af9b9239e8e8684b8ee2412844a86542fb2b18775030cc8203088f502dd2923da402f02d802e07dc03e02e4157896941d02dc6a21a6830602d87d600b803e424815650b40b70c1802e00f827614880b625b929605540b702d830607da60a00b803e19281ee32b83160af8f6a0be8cba39ea3e284b9986467982d0c5c02e00f913e05596650c1c69a0c181f602da2be00b813a982803e19283321f582be2ad803e4ee94224fa815a1ba824a90f83150ccccae1f5935d0c1c27634d81f600b803e19285220ef813a16241f700b803e02d83321ed869a05599761f5941e07d852211c41f700fa2be88a98d9055c0b698280322cc402f00b80b619286968af8cae98289361f597660558a1e180a1d28b486a62a48cba07d851e14f824a0c185a6348956e53c840256743074cb93360c1931d14fc76640f9315147d50a51f95165378307167840107dd52e52095024c9902654e415708ba2be055a0ba07d95ad055e2be37c8d3654285aa048815509bc6b25d6419b1d28aa625e402f00b819a1f5826d066e1ee02d414b15a85ae16d94bd00bc19a02d833298280320d1893614885d209b8a1e3449cc6052802e00790fe444910a435907603f874a23680d672c426f09b852202da60a066853e09b830206680b6192a2be2ac83061728df255a932e55b86d254b824214745d302d91ba09ba2362a487ae14880b6982819a0c1853f14f8df2) (ReplayFast.packedGroup 6 0x3e28d961cf431f64b803e5554267087800d097c99a50a4167059a0ca55c421f1a28605059c03e19a992d00cc10a249a13a00c81669d5a2a20874167059825a84e8926339875e32581ba1ff83420ce825e00f80ba5bd942a657868a0358391097c25a00386060c7860d00ce13a249835e26d89d6099825e09a837e0ec8ba23168c96322a49200c9176015860d0e1c25a183416f2f884d5059c16605b8c5a0428ba22b08a660e18056322861916acc423214167059801a92e816f249a13a0608889059c16605b89260d7804a16a85da0268602207810a222a4920158c8a5a6861b183a392370460f0308829181c67a1999549176c35e01285aa17646032a08a6602285db0268885175cb6e1f281310b3c2ce012411f0479f390c8cc42135403300c8321174c03221a45cf00c87e1172c03236e45b700c885516ac0322f645a700c8b35168c03288041cb00c81c9093c032093459b00c979d165c03296e428700c82850b5c0320b5458700ca10515dc0325a8457300ca1fd152c03288e452700c8d81142c03241144df00c8d85135c0322d7404b00c8049134c8121f9874a315a1010e4c39272443df8fb8b090f4c4467d59f260f49c4d0f1c43e0f79c860f19c5d0f7c3de0f29fa9128cbce46a444b112843e70183de759444b6fd9d1a0f49d210acc9a627082b10f0c3c27e2842280143c310f84327cd404329b804210f844674b439f06c819e0e7888e2b187f10e7c19e347437f00c86e50dac43e1119d210d8e42e46042c7315965600f948d083c20e93e96690aec9aa2724227608803e53b41eb0e7874d010df8610e9d8500ec4a21a7401f00e82ba0b1909227e92122bb835e010801e0da90f608980ba07a913e0d29de677c84d214942c70ae82c64a9803a0d8858611243630ae803a0cf82ba4a382c64a98a2e9aa921200e913e463824a168836257084490d8c35e0d8836a2f98c9e305927e27d88e27d4a00e6e19fa20f285721f7433f02e90f50b1cdee00e42bb37d803b00e832d027cd2a0d8836a1c1826a166403b007804200e822600b835e0da854a0df803e28c907500ec37e00f803a152802200b84d60cf90ce02790e60ae867214242bb0d9836a0ae82c619190ed0dfd29e15d929e00b92120d9836a0f084de0df86a618d92590f0c346135437f48490f61968366010801e0da909208983c2137403b0df832e00e857744f92120d084d500ec37e484832e00b835e0da90aa15d837e00e84de4b5832d137d0f64848bfa424437f377837d135cef200b835e010801e0da823615d84dd00ec03a0dfd2ae00f912500ec0320d9836a0cb802e1a986362d68b52010801e00e8b3a135925a1b6837e48d44d70d9836a00b86a618d803e1ad90ed07cc1f213545772d68b3a33e4207537803e5fa403315d820600ca60a16545770818032982857646492a915dcb4e1ec8576054820638692e614885964a2909a4ac914243e929a2b582be8658d6e167c2ee3a54207081a58e0818b4e4ac42071678dea081459f00f8b4e44a459700f9195162c7c272b458700894c515ad92a647874a648455b15695fa60586ce602455b15686c695d455b93f964d154cac223c409f34a809d153d93200f9559152d21200f90e1150d5ce00f947514fc13a5ba452b53a957a1bd9485133c4ce735844676b44cf10f843a73744a3128843e10e9d0d128dcea1119e790e0c00218141af06b880104ae78692b81290bbcbfe39f82ee20f8479098c94a09884a229341f3788838213e84ce78341e307c81e2382451314498b61689911147c2ea07482a90c9c1520c94513175a5b5140d4fe0e6954513dcd9e73344bf286a4ed00ac3b60ec8b4200a84bd13bc4be42a44ab01584a9122c36a0d782a902ec0ba184848906bc1ae1fd40bb02ea6ce2bb868612cc25a003448b02e8aee08e800e1a189ed11dc03e19a993111bc03e19a991d116c03e19a9921115cdda63b444b37692ad02ec03e02e80562bb80c101dc076003410f2ae810d0bee7120be441b0159d510e2c0560e2419b2368199102c5c2115440317786c10fbe5f61b5438313d85010cdc03e1ab430b22ba15d0c1cd0e10642f701586210bcc05615442eb01585590aac056153429f0158549096c0561a8423b015869507dc05646840830158081077c0568fa41c3015838106fc05611b414b2cb845904dc05619041330f6887d046c94e06f40f300f8149030c68a003409f096a509015c02e01580f202780c200f95b903cc05600b80c2667809f02780c200b806d027cdde015802e04c809e663893a08e81f6030882a0af8aba04d80f20768d6e192811a25d8e963198e7e86c82f265c81de24981c223489ea205878e1e48cfe660423b04c805600b832e0819e3503cc0f204c4207447803e4a841db639803e54f413304c80c200b882904cc02e00f805650a81326398aba030864a07696620af87328c884ee4148e9666381de39fa52e0bd84b265c41db00b803e015942a04c98e62ae80c20818cba33881da)))) (q (q (q (ReplayFast.packedGroup 6 0x1844e022893e06ca1561b0a73e1b39bca6e39a9e6db837a6f59a229db87ca09e869617f94051b3c10a07084321a546c339182f28fa46b3022835e4048116680a7062cba55e049469724f81b28558e46208469329f8a7a9048645145ca5e24f81b28558a76224851506ce13a06c467f1a59ba610d9a45151c11601243d769984466fa41b306c81090ddc9be2698d5e6e79bb66dd9ba26919b122138d420f5971506cc1b21a4852e15189ba26986ca200875e26981b21a4854614b86ca26f8d5e015867e1b0837611184366e79bb66dd9ba2001884e35090125c583d66c4437706c8692151852e1b286b20159ba60dd869640480051b2cb960e2437706c86926e3852e6db9b1e15989be270859215189a635783766f586025b346c306c869215180561ac9a666918da2696469710c842e69646931a589a626e86911a5c6961adcbaa957420317f800b55294ae17785ae080800a39546971a586b326e89a6113819e200469726989ba1a4875e1a546af6969ba60b99a9d1a8dba63669be91a7dbce3689b9d1a6da463689a651a5c1b2015867e145c10a145869a208837a1a58446699469b24f847255b8c5619e9ba5145c93e13f869614584711a5c8220de84466898952694451704e868a69144ff6a89a660b99bb513ec4fe6a884fa6e544ff13f85166a341b326e89a606c86932008c9e1fe41b326e89a69c381b21fd467f24589ba26987fa96b87f50f1d42600f933909bc26e10b83c5147c42268b41d315e851e07490aa008457b0ba857a00843ef0fb9ef5198dada6a9843e6af426f09b9d55194cdd28eea6d5192df7e760843a81b46430009c3118edeb67bc842279c46036e383d66c745e77b89ed61119cf9049c9c226e894a04945d77999ee210f9ed5167ca46167843210f9f31167e0021089f8513cdc3a10c9c4d133dd8610ba001112cba246a43ef9de9eba74284228a89e750f4c3d2753844680143d310c842e76242830a0867d0f1df2a74f843a7f543c3312862a081437f0f08c250dacc369dc42830da9d6610e9f5509bdd3e1089d21081cc4a9b59c1610341d70538b85073c4ce32a414f11283c60f440b77078422706402300880b6586950a02e988a24d80de34e8f561d687d6804987e621988233c939608b814e61e88da79540b7008950a02d8077096807502dc02202d989218e802202d98921f593ca24d976662189f2542814e24e82420af822e037987e2b68d6e0bb81ae3998dae30e84f20a08e1e61e86621ee9e5102dc02224d976662187d64f2950a07381d627b80b5075c022073986e98298821f593ca24d9766621950a623820646786de3a5826e33241cf008a60a62087d64f2950a24d9766621a2be081985e46786ea33281ce0fb41af0af859e412402300f802237d951d008c03e1758022075947e1f5a60a0379322148951654482425468aa620489f237c95228e2a28a28794de319815a8ff837e3a58e9e5438bfe3e48c1614d88b632e878e255874606b45d700f8dde54941d700f8df6547875a075454b15285833228dc115fc72e00343530d483a914ac3e214a448b01785d50c8c3660c84333122801d09dc68a2164047011a40909bcbfe34f8ce9037c0de3758ac209b92e609d969a59942774b9826e55d810a1a280de0cc8276247857e55d880a1bd982d037c26e03792e6668810a0cc826e03792e6247957a1a2858255e827634f976647f83be3da82a5160c0de09b957a1a2833209d92e6247976647f83be13a82a515fd7660ef44c7655803e560446319a9925100c3ce71543eb11880f20fa840250b43338f580de4b988fa2444317658803e562426f03785e5049c0ce01240df8858a2226c8ac288d969a04280de049826e4cb956252182420cc954a0c594e90cce60a55aa6c28af94ea319952e3968d0615f426f049891e5d992e68858a2203783be2b0a236042969a26ca60a1a2826e508941a4d785824ee815a0cc86de5e684c5160e60a5089402160a6c28b58d0609293ba31986a615fa3c909bccbe8978f6a6b78fbe1568d2e8d0412724797664b9a21628880de0ef8ac2042969a9829576661942e5998aba1a281ee049815a60b40df8858a2237ca21627889b22b0a236982803e4b9934252f80de177969a042949e19e824209b828e5568e628b5a12e1a9880513dc02e15e99fe33c442b47080066e9842a6bc434f29e8a76180834e6e8423f08f8d9a13d463b375988d18dc9ae2c246236588dd665944931248906312883a26b818e2c245e317885de4d0461f00f8db10f8c03e18783e253f449312489ae274a60a1888c8e35888bd188c906123449324188c6298a1d2124461f1b186ca0a9449398288bd123c8ce23289ae908440702e94b1002ced2383848e124800a2c78405186d57602e9999181d9f667e8a8d180dbda6f58a8d0c8cbc20c845db63980ba54b45834faa2be500455b58ba2be58f402b1608029115c7c201a8b6e21186390ecc456639420f08385590e4cdc201b437f8e6819a) (ReplayFast.packedGroup 6 0x57c25a460825a2e581e688382f212b835e30085960578c8e13581de874860d079c25a2e5835e5798016165840e0e1a4321d681e50ecc25a9dd43737d39f9e0f3a04d0d2c59a81842a725f8dde2a642372c983b108bc34a143412326ca3b500bca1e00b81a6020402f08b843e00880de0bf802e1d6852238686820a9812208d9e16739852a0dc853d0a9c03e37795b24d189920a94237008802e0489e160dca6461508bfa08d422f1488e1a08b443f883a4b235544332b08b05109cc9a5d944231c784ce1118432752423b980823a0bfa6020038aaa169440733781c9100c3f272aa0a21f2a0ad0fcc3f272987ce82943f31f185890b7cc5621b42172b1821618a82dd0f5d0a221188ba81643cb71984366ff416f26e894605b43af02a8ebe3d943ab37d95490e4d32e02e9429049c1261d080ba0e4439b56b803e664439354b839a53a437b78e9c8a81ca06e819a78275a437765d803e56542eb09682e90d6d6f600f94b90bac2820689ee10acdc0296b82e9080c2b2080429f17d96e2150407301c829e008435333384f210f842271b413b0fa81390d3c726003432307484ee00842f752c96f25b996ea27386150b9cdd65be42e326c89d21fea34d079c712079427b28982790acc2b27f383ca72b42b30f9840109ecd52953857109bc03e0bfa525099c68a52c423708d94b1080c2027de423700fa525080df220f69c4107dc68200841f3037800d079c48275141df2988f39070c64a070844610f9d29070cc4e7d74143377872104fca2e16d413b09b842504bc2aa008412710196f5041cc5223740af02b810610d84460969fd5041dd3e10c825a75540af7f79d6610b825a80e40830688b0901cc1f2788406b068a35d019c65e1a19549018c59657040572ac8f79002c062390813e00f81e6425908e3814003019819e01981a2019810a022805624f894a0ac800a02082321ef852e1a486a21ac8001002c2b2019810a015800a24f97f619083c5019c056002893e06ca15624f8a76297889211c806629e89be2698c923278dc2358893e43c8dde37c99e9019c12e6949a5a2109a55015cc9626989be3588c8a29e8065002ca7a26f89a6002806a00b805607da20e3578c8a0e44067019839101ac06a042807229789a62be826501ccc9a002406b0028c8a00289ba26f8072022806a0b88c96693406b01a800a0428ba224f81b28558a7e29e894626f89a6001864602b853233da20e35840af208842e6948106689407392e800901ac44a002c93e252800a01a80ae002893e06ca15629d8a5e04e814214c8822049889201c8da269984fe09e9bcd01cc93e06ca15614c88221278da26999b9613f9bce2138071049c13a24f81b2855800a050853220880ae0d7808a04284320019012045812695786d5049c116404808a0d78b2e40b819e049414324f81b2855813a05091be002414320884fa008413b02b800a24f81b28558946252805604281c20bd800610d9a52689a4b2041c95269940af002893e06ca15602b91be0de40af24f894a01ac09214b8235002c25a0029b6e6e3893e06ca1566f28a76297869622489be2709ba601a800640485926c7856602b86ae990953102bd0126c7813a6e38566042835a24f81b28559bca1cd87be0f58b7e329810617c8e2a3c08efa3b183ae02b8c1e40b9a7d04ec9462ef8bba6f89bd62e5832102bdb1e02b81b226f89a60ea83a611a86026f884a225a9bd5041cca6159a49e9c19be269f8bbe11a80ae0d48c1e104406b6e99b6e6e3893e06ca1566f28a76297889229f8a7a0fc85fe191872e15a400b29d8a5e24f81b28558696224813a4048006096867e00287be1a6869e1ef8a7a29f9012191800601a884e04186cd002d012001825a19f8a7a29f864629d8a5e24f81b285588920508202077800a694420306c882e06aa519077c93e06ca1569cf81de0809b9e23a876d080c27a6a69b6a6e08062080427b2139566195954d077c93e06ca15600f81de0b99a9a6a285fe15a41df9cf9b9e23a8919050c25a09e851504ec93e252813a02481420158235050c10a050813a26f89c21648a76297893e06ca1561a5889229f86c21b686de1ef85661a684466e79bb6684884e13698f261887ca1b2834d050c13a29d8a5e24f81b2855869622481de1ef810a96b837636883d5041c106116814238f8ed275085fe3689b7104ec69604e81de1ad851501cd4b655985ae54d400b24f9a426919a2668f807217f856a00f800904ec69629d8a5e24f81b2855889204e810915bd33200f941d09ecbaa132a6c904ec25a9cf89be270859229f8a7a29d8a5e1b086da1b7856604e88ea1119a2609e860504ec93e06ca1564c993f215b813a69446df69084466dd46db6d8844668f46c36c4844668d46970d78a7e29e808a1a586921b081c2191901204586d706081251a4c08a0d78a7e29e894a26e89c202086461a490120458b2e012a55e06080cd1a5c10a1ac80061a580821ef86a210c86cf3659bb51a5c6b2)) (q (ReplayFast.packedGroup 6 0xaf8f6a3ec8d8e3f6400f52ca52652c82fe00340670ad884e078406360a80ba53a401f007806201982fe01e8021019ca2628b8a122788d120bf8022019a2be89d8d7e53184b209780ea656809650640eb35f80ea65f9826129965d03ac6864cb8cc640fa37a23898dd036c1f612c40670bf8065031c53631e8c7215c407b19c84b101ccd2a194404b068833500dc1a2021803612c81f606f821e06981a201c822e067811692a8416312a10e71f8ca20128626031807a2bc80da0859e0501ec4b207d81be01b871a1068d4e18ba0da098a625012c1161058b2e069a4aa328a10e0d984b207d821e068818201e81ca12a806e012825a1068d4e03aa62508bc1a2033407306781a20a8803606880ce08b83ae12c80220fb8071033c4b20e18a56087407301c803606781a2367866670c82ea50082a612780860faa4aa2bc403706881a65a797625d980365e080ce781a412021442300f9585107e056817884e428406701984b1106cce2006425b3558c960064213096821108bc25a08b44130968cd90a5c25a0a54073096807104ec25a04e440f09684210fbc25a15f43c709686610d4c25a0d441cf09681cd070c25a07043b709685e50ebc25a17541d709681d50e9c25a0fb437f096837d0e5c25a16743630968361010c25a010438b0968b850dec25a1aa436b0968b110a6c25a0a6411b09681190d3c25a68343370969a1d0ccc25a898432b09684dd0c8c25a75d430b0969fb10c1c25a75b42df096a02d0aec25a81942b70969c8d0acc25a7f942ab0969fb50a1c25a72742830969d7d09bc25a7dc424f0969f6108fc25a46042330969c3d082c25a80241f3096863d078c25a6fe41d30969c91071c25a7e6415f0969c5104fc25a70941330969fe104ac25a7fb41030969c09038c25a71d40bf2e98d5502ac03e02e9981029c1a202140a30968639001c25a00182b610b851d026c25a04a405f0cd820d016c03e17840530969d3a10d9f91003cdf252f400b096813e017809a726805281f800a077a08a1f19bee1ff800e0609d7a211995200f957d003c25a017800a943a0960ee8b3e014809a0779bee1ffa08e726a07e82287c677687a2227845660d9d7a117a4127fc400b09681d2096809a726805281fa08a1f1805e02f9dda028873604f800e09387d62bba4be2209e4a75e8846040847223b97b63e88f9e2c581e20024053096809a726805e04f805202aa08e84e81820699f6e776a08a01683e62dc80a61f380e238e8fe22fd8bb222083b902ac1de04f80520238b9202a4053096805e04f81de014a08e2e49bee00480ab0938b61014c25a0178052776a13a2d19181014c25a0269c9a82287ce75e805201780a684e9f6e46083e62dc8676038877a825409b096815d017c25a7f0805e0579c99017c25a082825a017809a1eb80aa81f813282387ce07c413304f81de0938ff902ac25a1f181f1017c25a017805a81fa13a7db409b09680aa0388e3a3f88232823848a07181320eba07e7db8b6a026a09a119a6f108cc25a02a80e238e8fa604f81de822800e2bb88ee08c830a81f88461139d7908cc25a00387d6077824e02a80e238c8eae38b85ee7dba03a34ca09a2e3823209b8c3a5b94233096a03a7db82329c883ea2c3823d093c25a5d9800d08fc55e0e9423309684ca80e9b8a907866d07cc1d282241df09681d324d800d057c1aa7be414b0378369050cc5a15240c309680c104fc25a07c406727b8506019412f067844e84e87fd00ec25a00e41131898b4a10440cf0968579031c25a42a812d025d03e635401b0068d55021c25a535401b096801a113857a02181d20cc8c163008c0a8a78096284a1220c189d234685a20c8841a1498c8e060819e0ed814a0338545025c25a006844e15e808607483323008c0a323809604480c6045804a9898a2e06880e9044c25a074857a0c88f5208c40c7096842a0ae857a0cc82aa031a2e204f8d0e07784ba149a69a04440c709681d29898579025c25a15e81d2130a625006c25a3058c0a0318c9e0068d1a90c81424609a0e15ea12235689a60f080962228ac9025c0969cb401b09683320318c8e0a18c02302870e149801a4608626057401b3028019057c38a32d8321031c15e03141e7096823d057c25a3028d1a050918215e81d28a7860a130a122163868e6fb823212780261034143579a20e02482f212781e5031c0c60968c0a0cc81ca30581c2327828246080423238c46312872a05081d606281aa23297820ca839e22c4143262875a58340c73028332072801b57980920578c0230295e600585ce84e8e5e88381be006a5ae3058366000879a3278ce61038c4a0bca29e127841e18c82b22a380c61d68ac9031c25a3398e5e0318a1e356824e0b7803e050a0310b7c2de0e583ce07a42df09682360de82660b783c6506a0aa50742df16e82de63b98de5fe8c6a82c42370969d5a80a844681440c70d3898a0a9823603185ba811434f096839607a834e0f3c25a08f80d61259431) (ReplayFast.packedGroup 6 0x8708c45001c04a037800608f886212c81be07d40ab03784b20878d7e0e1409f1688d622898319012c87621e804a051a13a068a10e021404b012809e24f81b2855409f21e81a20f1404b21e886621d8a8e06f83fe012407b0cf832d011c0ea01e80aa011803e9828a0501ec04600f856224d804600f8a0601e80f2319804600f94fa02786c605680de0dda45e3e68ea690297624d0407b5d9839a03c8c66011803e53e809e1b1815a037837620488da01387d6286934209089f29028e9a3a78e6a3e4807a22d878e0e840f3011803e53e809e05680de0dd9766204839a2a980f20138792236838e1d289ea3e28f8e3df8f7221481061f440f3011803e53e809e056a2362998dc29768d02550821a3a68f1600380f28a1409f02780eb011803e158409f011803e527a0120158a05011c046027966624d8619027c10e02a982e0568046235957624d8932249878201383762a889f6292838d011d576011809e5d88119027c04603a95761e08dda02799a103ac00e03e942e04380aa60b9576055834259982be4678e9603a8bfe39f81ee1d48a3a33a415704380aa55da1320e6a35e01388da1e7404763a817a05f8046599834210c8376055817a05f80468049665011d8ea05f942e04380aa60b957605686ea06b837609680460e6a34601341af037817f01d957505ed57605e834601d417b55d807663aa3d60dda35e055c10e02a982e01380960fe99a1043c17a242810e55d815659982be2b6976250b817e0dd81ae3a58e7e0bb8d8e3d841af55d982e99a904a95c98ea1bd854e8af99a105fc90a2b0881a154917626b88c6054817e86588861558e9505ec10e05e8156599982e55d87822798ee663a811b12c806e8af8475043c156599810e0138902046410f0e6817a055966660b9576043942e088878227d8ee663a81ae027e2be02741af043942e0889149043c17a055966660b957604399a21bd84e697b8781043ca0205e8156599982e55da5ee1e08aa240a810d05ec8d6055811a59941573d58619046c11a1e0976660b811a1e0a60a66886f635b80de0dd8ada55d839a06b90da50b411b55d8aee01d410f3b9854e8af98e903ec0de0dd40eb148839902ad5a600f9985027c47612c4097148a60a03780960bf805601387d60c3893a0279666595965a1af935e2b4879202a847a0b08faa07e8559027c7d603782fe0af809e02a99765078cbe896827e116a2be63640ab09d8109027e60a03782fe661996a508817a43785c2637a2be118409701380de559852255b8aa6982956a23682fe1b484d20424057085809e0b080960378aba982810e0bf804e35c80aa66199760158d3a0e64057236881224e89ea1d2825601540ab0258d3a02a809e085866a35c82c202580de043804e03a98da11c8b2205540eb2aea60a0bf87d60c3893a4208faa09588a663740ab027821619a8d72025810e0bf804e02a80ea1f5830e32f90823ec906203e810903ae60a037847265a8cbe2b4825e1f5941d02acd3a025409f025a60a037810e0bf804e559956a027952e34e957634186d255b87e62638faa09184b64cb83260e3409f0438096982956a03795660bf95760138b2247181fe31989a20ef4097025803e03a8d36158409704680ba158811a02e90f62a7809e176800e01380960e482ae14e80a9046c21617c8119059e12608b409f08584b202781ea17c8166098c0ba158422f17685c20e440ab02a9569085c612085804e0c7822e3d599262b4954a0bf854e0d08d3a1f5a76a0ef86ba50098be097c1ee0918d06170828908bc2fe37c854d085c0ba0ea80ba2bba276158410f37c80eb03a810e0bf8df6046c16612c410f89d80eb00f85620d080ea295854d03ac03e22995421f5803e4d0865616c804e3d595a60d0969e3bc959656b80ea043800a24d8119043cc520a640eb013874a8ef82dd013c04e04380ea0138df20c541eb0078706121410f043804e00f958d05cc64e12c40eb0bf80e9043cdde013c17201387d6506404f05c804e59483420438ef2656410f05c804e5948342043a28a188410f558893a08b995205c804e5948f5613188122b482fe0c5a25e3ea810e32b991d013c22e654981a5588302097995a096804e07a8215097c52205c421707b8ada2ae904a414821606b404f6069562647846e013425b07b89f22b68aba99a86ea3a5905206b8bfe364895d08bc0de05c42173a58d9217e41eb635a2be07a417301d9561045c1720b540eb37d8422657407b034828e177800f01e800e37d8359025c576007407b00384b20998109003c0de003803e01e96ea24d80ea003803e04596f224d807a35b8daa2b583420d18096573937e0af89f206ba33e1a9960e0a796be1278331045c9362af809503acdd65e096f9025c07a003803e87482e501ec00e00f96fe01e96e603796ea98296ee23682fe24d97660bd810901ec0de003803e5bf803e5ba8ab60bfa60a8d196ee273881200fa3465bc893a98296ee2b487d6804937e5738cea))) (q (q (ReplayFast.packedGroup 6 0x118bea0e940130048c9a1d781b9004c01e04280122cba55e06e82a232783b268ca27281889b62768d620fa83b5004c10a0048baa1dc83b1004c01e0d7810a0bc80165798b960048025005c10a00584160ec40270b2858600a80a626d89da09a8d5e04483ea02b4013042a13a0d78012009401f042a13a0d7a146112852e02487be57986ca2cb8052007802700984160d2821e001800a07780ee02e80aa10387c2013401f0b2809284e835e00a80a626d89da09a822a128801e443806d014c196062902e1ff808a01340430338109001c052010800611381a60184053010806600d4043014805a00180660028042327836a12c892a01387ca0c18442093404301480660d3823e002805a001888a018804232380b212c800e5d880be0138c168d78c0e88d8a1a0b8818e29787fa30b81ce275808612687ee11a82a9019c00601940530018052019cc9a023405300180520778061014c4b20149a3232780063398b961e6800a016910e00387d602f804e305a0120b880460b1a6c201985ea030911611c8dde13a9565030cc560024067019800902fc0d6019cc5615b4053016800600280aa014800a2dd8c9e103884212c8aee5ed40530028066014805a02e83da00340ab0c184360ac4067404806602a81b60de40bb04a84360c840ab001900601840670019006019405b0168412001813e06d808f3258061016c05a325805a00180673268061016c1e2002844208c9012057800601984b20238b961e688a20a180e224d800e1f581d201681628a2818e040408f12c800624d8061001c4b224d976602a8006023800e84e823e0e2868e0d58b61023c93602381a28d7a1321df40b30a0844209b40ab326800632580aa02ca5f2994801212c8a1a40383b902cc42612c40ab00380620a584b203797668e040a7094802901ecbea01140631ff8212013402b0b282cd007c05680480a61c080b2007954a02e992d007c0b280480aa55c82c20298062176807a1a98126007851a02f942a011840a2de8f11007c00e008801e144865a11f81c600a820902ac0b2030801e02a40c3804807a09880bf30585363448a2626580c6337827a2cf85c902cc0a6042870200f80b20eaa01205c40b380480bd029c0a600fa01202c832e03040bf83184b1029c0b2804832e07280b280495720cb80a601181da24c8c0e02f84e266385860ce942a059824688940bf283876a1ff87f603b80f62758586061850902cc0be02c40c3029856102fcdfa08e804502ccaee01e80a602acdee01140a7007840614d407301c81aa24d97828d79f460298ca227fa52210540a724d9f468d789fe0a44083011800200f8dde18783e256a934683894fd01cc1aa01c407f0f5841d016c04601685ea50740738d78071000c90602f800201f8082312883a06a8635020c19e08f407f029808297b807e00080be24180de92a8c8e042804e0d8836a01080161f387c21df82b6711843a6ff40a7020879628683a1020c9060208a62232818e0208a6224183dd020c90601f8c4a23088ca26b818e2bf407f241976600080be08f8906037807e8e9808e1e584bd01fc07e978804e00080be08f890604283960d480821f38a1e2bd837d01fe5e201380be079810a00080be08f89060e5818206887ce1f1827232380c9000c00200387d6298807e030804e02980de2afa38202f890604280aa06388ca323821202284921e68baa079868a035932d02ac10a01f80c201380a603780022afa38202f890602a81ba32389c6022407f0008a6224180b223187a601f40b302c807f01f80c21f580fd030c0de0008abe8e08a62241879628688fe32387f5029c1820008a6224188c626b8081000c10a00080de05aa4ca00080c202f8906062818e84ea1a62bf804e26b808a209902d022c21210383d21f087ce0f29cb9000c10a022890698280a603680de88da15e0138002030a1d202f8ade3d580e6005807e08480460038bea0f4a42e31288c9039c35e57988962cb82da04d8a86045408b24180da00080de2b7808a99640db2a080d9029c0c2241a60a037a236013a15e0398f5606780a5039c0de88da15e0138002030890602fa60a2b7810a081840e2c18f5606a871601783f1030c906874a2360308b96306896a2f288cd036e1c623140c3241818e2c140bf2418c8a123818e02acb0a2c189ae44840a70848716100872608340879598dde30840731f589fe90b400700180de0e1400701c835e0d98006029823d001c0720018a8a0378c8a8e2845101cc0062a280722e7814101cc0062a28a7229f8a6a01c8bf23248dca0f0823e2eb85d101cc1a284e808602380062a28a7229f8a6a92a82060f08072060819e0b58dc63118871027c21e12c404b12c8386184821d001c92603780060308561001c0aa84e804a001836631280da2238ac60398ca290b8c4200580be02740e70038c4a84e8c0a0e78c161e1868e07540db037a13a02a80da06f80060d9804a2e78c5a3258c8a0a488621688016039816e) (ReplayFast.packedGroup 4 0x2fa800a067818a01ca556021813a96b9019002c71a011800e0138bea0fa800600980d67209c7a3258af60f34003042801e00280220008522037867a1a2957a55b956655a94ea3158c6a217819a870804d009c68a4cb4023002801e24d87d60048522037810a00180d206a80728d7a28a2c1a1fa0208a6629a80860098136008a3ea04784f5009c00687e805e1c581320ae83f615a400b0078936003810a8af8d2a3fc821e00181aa0678b060098a66976858232380ba002401f04280168af809d005c07620a401300483420128109004c10a00480163228c96326890e007802a0678182001800e02d80a200c83e60e940337649e7e797889e117822500ac01e004809a04240278d7a28a01e804d007c016326a4d26ad81ba01c8041005c10a004803a00d8109004c10a84e803200481a68a8844e90e812e0e0804d004c10a004a3ea07d8005004c10a004875a0334013005801e0be8011007c3b204240130098012062801e0a88016065803284ea70640ba1ae94883ea8d7807e1714027004818a0058176065810a84e80521ff8b3e013805602285aa328401704280120628006065803284e835e325a4d22e887fe0138016901821e06485320b48329005c00e)) (q (ReplayFast.packedGroup 3 0x56956a320a606402401b1a29485005c006005400b001810a19e84b1001c002004810a00280060bf8df20114007377803e003871a0f8867a14080069558309002c9362b780020038012042800a5e0a1d200b8a1e0bf81aa0688a5e2998a6a1c68006968821e007813607c8022052853200640230708c96080400b24d87d62b78002003801204283ea002a35e01a8a1a88d81aa2978a6629a8006968802200980ae053a13a1ff87fa32389d230b40273258122160402307d821e003871a04d801e08d8c960db8371007c68a14a400b1f580020fa80460048522003810a0138096) (ReplayFast.packedGroup 1 0x180020038012042800a00584b20878d7e006868a53a952e09286ea00783121ba8e9a3a78f163ba85be9b98046319a685007c152)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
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
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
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
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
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
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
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
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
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
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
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
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3159:=zu 61 0 [60,63,57] (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3539:=zb 22 2 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3542:=zb 22 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3561:=zb 24 5 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3690:=zb 39 1 (by decide)
  have Z3691:=zb 39 2 (by decide)
  have Z3696:=zb 39 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3718:=zb 42 1 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3737:=zb 44 2 (by decide)
  have Z3738:=zb 44 3 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3741:=zb 44 5 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  intro h16 h62 h64 h72 h78 h88 h92 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u87 := (R u120 (R u88 (R u72 (zu 23 1 [22,7,55] (by decide)) 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 (zu 23 1 [21,7,55] (by decide)) 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 (zu 23 1 [19,7,55] (by decide)) 72) 88) 120)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28017 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 47 4 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z1065,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z1065,Z1065⟩,⟨Z1887,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1887,Z1887⟩,⟨(R u120 Z2659 120),(zp false [3,5,39] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1321,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1321,Z1321⟩,⟨(R u72 Z2082 72),(zp true [26,37,62] [] 0 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2999,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨Z480,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z480,Z480⟩,⟨Z1477,(R (zp true [14,22,35] [] 0 0 (by decide)) u87 87),Z1477,Z1477⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3318,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z3318,Z3318⟩⟩,⟨⟨Z724,(zp true [47,59] [16] 1 0 (by decide)),Z724,Z724⟩,⟨Z1614,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1614,Z1614⟩,⟨(R Z2484 u128 128),(zp false [17,53] [46] 0 1 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3561,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),Z3561,Z3561⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 59 2 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.2⟩,⟨Z1114,(zp true [11,35,62] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1955,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z1955,Z1955⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,17,30] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z272,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z272,Z272⟩,⟨Z1352,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1352,Z1352⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [28,41,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3067,(zp false [5,20,29] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [26,37] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1516,(zp true [14,28,41] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk45.2.1.1.1.2.1,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨Z3373,(zp false [9,29,39] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨(R u72 Z812 72),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [21,22,28] [] 0 0 (by decide)) u86 86) u87 87),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3615,(zp false [17,24,29] [] 0 0 (by decide)),Z3615,Z3615⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(zp false [29,33,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1257,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1257,Z1257⟩,⟨Z1990,(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),Z1990,Z1990⟩,⟨(R u120 Z2821 120),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1397,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [5,30,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u62 Z1537 62),(zp true [14,41,62] [] 0 0 (by decide)),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨bk109.1.2.1.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3454,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z3454,Z3454⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1780,(R (R (zp true [21,28,31] [] 0 0 (by decide)) u86 86) u96 96),Z1780,Z1780⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3675,(zp false [17,33,51] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [11,59] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1305,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z1305,Z1305⟩,⟨Z2043,(zp true [26,28,35] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u62 Z2959 62),(zp false [3,39,53] [] 0 0 (by decide)),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(R (zp true [21,37] [16] 1 0 (by decide)) u86 86),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1423,(R (R (zp true [14,19,21] [] 0 0 (by decide)) u84 84) u86 86),Z1423,Z1423⟩,⟨bk107.1.2.2.1.1,(zp true [37,41,62] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3258 u128 128),(zp false [6,24,30] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [35,59] [32] 0 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1579,(R (zp true [19,25,47] [] 0 0 (by decide)) u84 84),Z1579,Z1579⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [15,29] [46] 0 0 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3500,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3500,Z3500⟩⟩,⟨⟨(R Z988 u87 87),(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1849,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),Z1849,Z1849⟩,⟨bk113.2.1.2.1.2.2,(zp false [30,53] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3716,(zp false [18,29,53] [] 0 0 (by decide)),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 51 0 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.1⟩,⟨(R (R Z1090 u86 86) u87 87),(zp true [11,28,59] [] 0 0 (by decide)),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨bk45.1.1.2.2.1,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2668,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z2668,Z2668⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1325,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨Z2086,(zp true [26,47,59] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z489,(R (zp true [25,31] [16] 1 0 (by decide)) u96 96),Z489,Z489⟩,⟨Z1490,(zp true [14,25,26] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,29] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3324,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z749 u16 16),(zp true [59,62] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1621 u96 96),(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk49.1.1.1.1.2.1,(zp false [18,29] [40] 1 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨Z3574,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 1 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.2⟩,⟨Z1160,(zp true [11,38,47] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1964,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),Z1964,Z1964⟩,⟨Z2734,(zp false [3,18,29] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z300,(zp true [14,37] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R Z1356 u92 92),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2175,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z2175,Z2175⟩,⟨(R Z3099 u128 128),(zp false [5,20,53] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [26,59] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1522,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1522,Z1522⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,33] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3390,(zp false [9,33,39] [] 0 0 (by decide)),Z3390,Z3390⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,14,25] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1754,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u86 86) u87 87),Z1754,Z1754⟩,⟨bk113.1.1.2.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3620,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(zp false [29,51,54] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1276,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1276,Z1276⟩,⟨Z1994,(R (zp true [25,31,62] [] 0 0 (by decide)) u96 96),Z1994,Z1994⟩,⟨(R u120 (R u88 Z2876 88) 120),(zp false [3,29,39] [] 0 0 (by decide)),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u72 Z388 72),(R (R (zp true [19,31] [32] 0 1 (by decide)) u84 84) u96 96),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R Z1410 u92 92),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.1.2.2.1.1,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u62 Z3165 62),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u62 Z3165 62),(R u62 Z3165 62)⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1567 u86 86) u96 96) u126 126),(R (R (zp true [19,21,25] [] 0 0 (by decide)) u84 84) u86 86),(R (R (R Z1567 u86 86) u96 96) u126 126),(R (R (R Z1567 u86 86) u96 96) u126 126)⟩,⟨Z2329,(zp false [9,29] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨Z3460,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z3460,Z3460⟩⟩,⟨⟨(R Z934 u86 86),(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u86 86) u96 96),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3684,(zp false [18,20,29] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z141,Z141⟩,⟨Z1309,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u86 86),Z1309,Z1309⟩,⟨Z2048,(zp true [26,28,62] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2976,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z2976,Z2976⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1427,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1427,Z1427⟩,⟨bk107.1.2.1.2.2.2,(zp true [38,41,47] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3263,(zp false [6,29,33] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [37,41] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1583,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Z1583,Z1583⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3517,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z3517,Z3517⟩⟩,⟨⟨Z997,(zp true [11,25,38] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1858,(R (zp true [21,41,59] [] 0 0 (by decide)) u86 86),Z1858,Z1858⟩,⟨bk113.2.1.1.2.1,(zp false [39,53] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3724,(zp false [20,24,29] [] 0 0 (by decide)),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 3 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1100,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1100,Z1100⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1338,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1338,Z1338⟩,⟨(R u72 Z2090 72),(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z505,(zp true [25,59] [16] 0 0 (by decide)),Z505,Z505⟩,⟨Z1497,(zp true [14,25,47] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,53] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3328,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z758,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z758,Z758⟩,⟨Z1626,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),Z1626,Z1626⟩,⟨bk49.1.2.1.1.2.1,(zp false [18,53] [46] 0 1 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3589,(zp false [17,18,30] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 61 2 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.2.1⟩,⟨Z1165,(zp true [11,41,59] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1975,(zp true [25,26,37] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R (R Z2785 u86 86) u126 126),(zp false [3,20,29] [] 0 0 (by decide)),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z323 u8 8),(zp true [14,47] [16] 1 0 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1361,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),Z1361,Z1361⟩,⟨Z2179,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z2179,Z2179⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [28,35] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1527,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1527,Z1527⟩,⟨bk109.1.2.2.2.1,(zp false [5,54] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3432,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z3432,Z3432⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,14,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1769,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u86 86) u87 87),Z1769,Z1769⟩,⟨Z2522,(zp false [24,29] [40] 1 0 (by decide)),Z2522,Z2522⟩,⟨Z3637,(zp false [17,29,33] [] 0 0 (by decide)),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,(zp true [11,35] [32] 0 1 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z88⟩,⟨Z1283,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1283,Z1283⟩,⟨Z2012,(zp true [25,38,47] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [3,29,57] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1415,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z1415,Z1415⟩,⟨(R u43 Z2225 43),(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 Z3176 62),(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R Z612 u92 92),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126),(R (R (zp true [19,21,47] [] 0 0 (by decide)) u84 84) u86 86),(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126)⟩,⟨bk45.2.1.2.2.2.2,(zp false [9,57] [40] 1 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3465,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z3465,Z3465⟩⟩,⟨⟨Z959,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z959,Z959⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u86 86) u96 96),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.2,(zp false [29,51] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3691,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1313,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1313,Z1313⟩,⟨Z2054,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z2054,Z2054⟩,⟨Z2988,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z2988,Z2988⟩⟩,⟨⟨Z463,(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),Z463,Z463⟩,⟨Z1431,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z1431,Z1431⟩,⟨Z2242,(zp true [41,47,59] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u64 Z3270 64),(zp false [6,30,54] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z676,(zp true [38,41] [32] 0 1 (by decide)),Z676,Z676⟩,⟨Z1587,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),Z1587,Z1587⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3531,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z3531,Z3531⟩⟩,⟨⟨Z1004,(zp true [11,25,62] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1863,(R (zp true [21,59,62] [] 0 0 (by decide)) u86 86),Z1863,Z1863⟩,⟨Z2626,(zp false [53,54] [40] 1 0 (by decide)),Z2626,Z2626⟩,⟨Z3738,(zp false [20,29,30] [] 0 0 (by decide)),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 57 3 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.1⟩,⟨Z1104,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z1104,Z1104⟩,⟨Z1943,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u96 96),Z1943,Z1943⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z247,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),Z247,Z247⟩,⟨Z1342,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨(R u120 (R u72 Z2094 72) 120),(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,⟨Z3047,(zp false [5,17,51] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z509,(zp true [26,28] [32] 0 1 (by decide)),Z509,Z509⟩,⟨Z1509,(zp true [14,26,47] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk45.1.2.2.2.2.2,(zp false [5,17] [46] 0 1 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3352,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z775,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z775,Z775⟩,⟨(R (R Z1646 u16 16) u24 24),(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,29] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3596,(zp false [17,20,39] [] 0 0 (by decide)),Z3596,Z3596⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 62 4 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R Z1172 u24 24),(zp true [11,59,62] [] 0 0 (by decide)),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1986,(zp true [25,28,47] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R u120 Z2815 120),(zp false [3,24,39] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u72 Z333 72),(R (R (zp true [19,21] [16] 1 0 (by decide)) u84 84) u86 86),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1375,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),Z1375,Z1375⟩,⟨Z2204,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Z2204,Z2204⟩,⟨(R u62 bk45.2.2.2.1.1 62),(zp false [5,29,39] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨Z559,(zp true [28,47] [16] 1 0 (by decide)),Z559,Z559⟩,⟨(R u62 Z1532 62),(zp true [14,37,41] [] 0 0 (by decide)),(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨bk109.2.1.1.1.2,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3437,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z3437,Z3437⟩⟩,⟨⟨Z894,(R (R (zp true [11,19,21] [] 0 0 (by decide)) u84 84) u86 86),Z894,Z894⟩,⟨Z1773,(R (zp true [21,25,59] [] 0 0 (by decide)) u86 86),Z1773,Z1773⟩,⟨bk49.1.2.1.2.1,(zp false [24,57] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3654,(zp false [17,29,54] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [11,38] [32] 0 1 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1293,(R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84) u96 96),Z1293,Z1293⟩,⟨Z2021,(zp true [25,41,62] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨bk113.2.2.2.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R (zp true [21,31] [16] 1 0 (by decide)) u86 86) u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1419,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1419,Z1419⟩,⟨bk107.2.1.1.1.1,(zp true [35,47,62] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3237,(zp false [6,18,29] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R Z616 u92 92),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1575,(R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u87 87) u96 96),Z1575,Z1575⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨Z3493,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z3493,Z3493⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (zp true [11,22,25] [] 0 0 (by decide)) u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1840,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),Z1840,Z1840⟩,⟨Z2575,(zp false [29,57] [40] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3710,(zp false [18,29,30] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1317,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z1317,Z1317⟩,⟨Z2077,(zp true [26,35,37] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R Z2995 u126 126),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z474,(R (R (zp true [22,31] [16] 1 0 (by decide)) u87 87) u96 96),Z474,Z474⟩,⟨Z1466,(R (zp true [14,22,25] [] 0 0 (by decide)) u87 87),Z1466,Z1466⟩,⟨bk43.2.1.2.1.1,(R (zp false [15] [40,46] 0 1 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z694 u16 16),(zp true [41,47] [16] 1 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1591,(R (R (zp true [19,31,41] [] 0 0 (by decide)) u84 84) u96 96),Z1591,Z1591⟩,⟨(R Z2457 u16 16),(zp false [17,29] [40] 1 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3553,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z3553,Z3553⟩⟩,⟨⟨Z1042,(zp true [11,26,37] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1879,(R (zp true [22,25,59] [] 0 0 (by decide)) u87 87),Z1879,Z1879⟩,⟨(R Z2650 u56 56),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3758,(zp false [20,29,53] [] 0 0 (by decide)),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 10 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1067,(zp true [11,28,35] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1888,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1888,Z1888⟩,⟨Z2662,(zp false [3,5,53] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1322,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1322,Z1322⟩,⟨(R u120 Z2083 120),(zp true [26,38,47] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z483,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),Z483,Z483⟩,⟨Z1487,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1487,Z1487⟩,⟨bk43.2.2.1.1.1,(zp false [3,18] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3319,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3319,Z3319⟩⟩,⟨⟨(R Z746 u16 16),(zp true [47,59] [32] 0 1 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1617,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1617,Z1617⟩,⟨(R Z2485 u128 128),(zp false [17,54] [46] 0 1 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3566,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z3566,Z3566⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 8 (by decide)),(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.1⟩,⟨Z1115,(zp true [11,37,41] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1956,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1956,Z1956⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,17,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u72 Z277 72),(zp true [14,35] [16] 1 0 (by decide)),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1353,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [28,47,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 Z3070 64),(zp false [5,20,30] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [26,38] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1517,(zp true [14,28,47] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk45.1.2.2.1.1,(zp false [5,29] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3375,(zp false [9,29,51] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R u72 Z821 72),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1731,(R (R (R (zp true [21,22,31] [] 0 0 (by decide)) u86 86) u87 87) u96 96),Z1731,Z1731⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3616,(zp false [17,24,57] [] 0 0 (by decide)),Z3616,Z3616⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [11,26] [16] 1 0 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z1266,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1266,Z1266⟩,⟨Z1991,(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),Z1991,Z1991⟩,⟨(R Z2839 u87 87),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u72 Z384 72),(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1407 u92 92),(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.1.1.1,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [5,39,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 Z1538 62),(zp true [14,47,59] [] 0 0 (by decide)),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨bk109.1.2.1.1.2,(zp false [9,20] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3455,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z3455,Z3455⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1781,(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),Z1781,Z1781⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [27,39] [40] 0 0 (by decide)) u92 92),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3680,(zp false [17,39,53] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,62] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1306,(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u86 86) u87 87),Z1306,Z1306⟩,⟨Z2044,(zp true [26,28,38] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u62 Z2965 62),(zp false [3,39,54] [] 0 0 (by decide)),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [21,37] [32] 0 1 (by decide)) u86 86),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1424,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z1424,Z1424⟩,⟨bk107.2.1.1.1.2.2,(zp true [37,47,59] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3260 u128 128),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [35,62] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1580,(R (R (zp true [19,26,31] [] 0 0 (by decide)) u84 84) u96 96),Z1580,Z1580⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3503,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z3503,Z3503⟩⟩,⟨⟨Z991,(zp true [11,25,26] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1850,(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),Z1850,Z1850⟩,⟨bk113.2.1.2.2.1,(zp false [33,39] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3718,(zp false [18,29,54] [] 0 0 (by decide)),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 51 1 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R (R Z1091 u86 86) u87 87),(zp true [11,28,62] [] 0 0 (by decide)),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u120 Z2671 120),(zp false [3,9,39] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1326,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1326,Z1326⟩,⟨(R u120 Z2087 120),(zp true [26,47,62] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z495,(R (zp true [25,31] [32] 0 1 (by decide)) u96 96),Z495,Z495⟩,⟨Z1493,(zp true [14,25,28] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk107.2.1.2.1.1,(zp false [3,29] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3325,(zp false [9,17,29] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z750,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨(R (R Z1622 u87 87) u96 96),(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨bk49.1.1.1.1.1,(zp false [18,29] [46] 0 1 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨Z3575,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 61 0 (by decide)),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.1⟩,⟨Z1161,(zp true [11,38,59] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1965,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),Z1965,Z1965⟩,⟨(R u62 Z2754 62),(zp false [3,18,30] [] 0 0 (by decide)),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z318,(zp true [14,38] [32] 0 1 (by decide)),Z318,Z318⟩,⟨(R Z1357 u92 92),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2176,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z2176,Z2176⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [26,62] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u62 Z1523 62),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 Z2312 45),(zp false [5,39] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3412,(zp false [9,39,57] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,14,26] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1755,(R (R (zp true [21,22,41] [] 0 0 (by decide)) u86 86) u87 87),Z1755,Z1755⟩,⟨bk113.1.2.1.1.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3632,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [11,31] [32] 0 0 (by decide)) u96 96),(zp false [29,53,54] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1278,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨Z1995,(zp true [25,35,59] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨(R u120 (R u88 Z2879 88) 120),(zp false [3,29,51] [] 0 0 (by decide)),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R Z1411 u92 92),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z592,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),Z592,Z592⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (zp true [19,21,26] [] 0 0 (by decide)) u84 84) u86 86),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,29] [46] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3462,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z3462,Z3462⟩⟩,⟨⟨Z936,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u86 86) u87 87),Z936,Z936⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [21,31,38] [] 0 0 (by decide)) u86 86) u96 96),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3686,(zp false [18,24,29] [] 0 0 (by decide)),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z161,(R (R (zp true [13,19] [16] 1 0 (by decide)) u78 78) u84 84),Z161,Z161⟩,⟨Z1310,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u86 86),Z1310,Z1310⟩,⟨Z2049,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z2049,Z2049⟩,⟨Z2982,(zp false [5,6,17] [] 0 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1428,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Z1428,Z1428⟩,⟨bk107.1.2.1.2.2.1,(zp true [38,41,59] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 (R u62 Z3265 62) 64),(zp false [6,29,51] [] 0 0 (by decide)),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [37,47] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1584,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u96 96),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3521,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),Z3521,Z3521⟩⟩,⟨⟨Z998,(zp true [11,25,41] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1859,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),Z1859,Z1859⟩,⟨bk113.2.1.1.1.2.2,(zp false [51,53] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3733,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 54 5 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1101,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1101,Z1101⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u96 96),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1339,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1339,Z1339⟩,⟨(R u120 (R u72 Z2091 72) 120),(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),(R u120 (R u72 Z2091 72) 120),(R u120 (R u72 Z2091 72) 120)⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z506 u78 78),(zp true [25,59] [32] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1503,(zp true [14,25,59] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,9] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3337,(zp false [9,24,29] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨Z772,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨(R u64 Z1629 64),(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2505 49),(zp false [20,24] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3591,(zp false [17,18,53] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 61 5 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1166,(zp true [11,41,62] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1976,(zp true [25,26,47] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨Z2787,(zp false [3,20,33] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z328 72),(zp true [14,47] [32] 0 1 (by decide)),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1362,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),Z1362,Z1362⟩,⟨Z2201,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z2201,Z2201⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [28,37] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u62 Z1528 62),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨bk109.2.1.1.1.1,(zp false [5,57] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3433,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z3433,Z3433⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,14,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1770,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u86 86) u96 96),Z1770,Z1770⟩,⟨bk49.1.2.1.2.2.2,(zp false [24,29] [46] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3639,(zp false [17,29,39] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [11,37] [16] 1 0 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1284,(R (R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u84 84) u86 86),Z1284,Z1284⟩,⟨Z2017,(zp true [25,38,59] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨bk49.2.2.2.1.1,(zp false [3,30,33] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (zp true [21,25] [16] 1 0 (by decide)) u86 86),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1416,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1416,Z1416⟩,⟨bk107.1.2.2.2.2.1,(zp true [35,37,47] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u62 Z3183 62),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z613,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),Z613,Z613⟩,⟨Z1572,(R (R (zp true [19,21,59] [] 0 0 (by decide)) u84 84) u86 86),Z1572,Z1572⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3467,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z960,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z960,Z960⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u86 86) u96 96),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.1,(zp false [29,53] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3696,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z165,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z165,Z165⟩,⟨Z1314,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z1314,Z1314⟩,⟨Z2060,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z2060,Z2060⟩,⟨Z2992,(zp false [5,9,29] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨Z466,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),Z466,Z466⟩,⟨Z1432,(R (zp true [14,21,37] [] 0 0 (by decide)) u86 86),Z1432,Z1432⟩,⟨bk43.2.1.2.1.2.2,(zp true [41,47,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 Z3271 64),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z688,(zp true [38,47] [32] 0 1 (by decide)),Z688,Z688⟩,⟨Z1588,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u84 84) u96 96),Z1588,Z1588⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,18] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3539,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z3539,Z3539⟩⟩,⟨⟨Z1005,(zp true [11,26,28] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1864,(R (zp true [22,25,28] [] 0 0 (by decide)) u87 87),Z1864,Z1864⟩,⟨Z2628,(zp false [53,54] [46] 0 1 (by decide)),Z2628,Z2628⟩,⟨Z3739,(zp false [20,29,33] [] 0 0 (by decide)),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 2 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.1⟩,⟨Z1105,(zp true [11,35,37] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1947,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),Z1947,Z1947⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z256,(zp true [14,26] [32] 0 1 (by decide)),Z256,Z256⟩,⟨Z1343,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1343,Z1343⟩,⟨(R u120 (R u72 Z2095 72) 120),(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,⟨Z3052,(zp false [5,17,53] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1513,(zp true [14,26,59] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk45.1.2.2.2.1,(zp false [5,18] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3357,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z776,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3598,(zp false [17,20,51] [] 0 0 (by decide)),Z3598,Z3598⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(zp false [29,33,39] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R Z1173 u24 24),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1987,(zp true [25,28,59] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨(R u120 Z2816 120),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u72 Z335 72),(R (R (zp true [19,21] [32] 0 1 (by decide)) u84 84) u86 86),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1381,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1381,Z1381⟩,⟨Z2205,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z2205,Z2205⟩,⟨bk109.2.2.2.2.2.2,(zp false [5,29,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z565,(zp true [28,47] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1533,(zp true [14,37,62] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,29] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3439,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3439,Z3439⟩⟩,⟨⟨Z906,(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),Z906,Z906⟩,⟨Z1774,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u86 86) u96 96),Z1774,Z1774⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3656,(zp false [17,29,57] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [11,47] [16] 1 0 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1301,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),Z1301,Z1301⟩,⟨Z2022,(zp true [25,47,59] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2942,(zp false [3,33,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),(R (R (zp true [21,31] [32] 0 1 (by decide)) u86 86) u96 96),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1420,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1420,Z1420⟩,⟨bk107.1.2.2.2.1.1,(zp true [35,59,62] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3250,(zp false [6,18,30] [] 0 0 (by decide)),Z3250,Z3250⟩⟩,⟨⟨(R Z617 u92 92),(zp true [35,37] [32] 0 1 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1576,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87),Z1576,Z1576⟩,⟨bk45.2.1.2.1.1,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3495,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Z3495,Z3495⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1841,(R (zp true [21,37,38] [] 0 0 (by decide)) u86 86),Z1841,Z1841⟩,⟨bk49.2.1.2.1.2.1,(zp false [29,57] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3712,(zp false [18,29,33] [] 0 0 (by decide)),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1318,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z1318,Z1318⟩,⟨(R u120 Z2078 120),(zp true [26,35,47] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2996,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),Z2996,Z2996⟩⟩,⟨⟨Z475,(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),Z475,Z475⟩,⟨Z1467,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1467,Z1467⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,5] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z695 u16 16),(zp true [41,47] [32] 0 1 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1592,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u96 96),Z1592,Z1592⟩,⟨Z2479,(zp false [17,29] [46] 0 1 (by decide)),Z2479,Z2479⟩,⟨Z3557,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z3557,Z3557⟩⟩,⟨⟨Z1044,(zp true [11,26,47] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1884,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1884,Z1884⟩,⟨(R Z2651 u56 56),(zp false [3,5,17] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3759,(zp false [20,29,54] [] 0 0 (by decide)),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 48 4 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk1.1.1.2.2.2.1⟩,⟨Z1068,(zp true [11,28,41] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1889,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u96 96),Z1889,Z1889⟩,⟨(R u120 Z2665 120),(zp false [3,6,29] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1323,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),Z1323,Z1323⟩,⟨(R u72 Z2084 72),(zp true [26,41,47] [] 0 0 (by decide)),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z484,(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),Z484,Z484⟩,⟨Z1488,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1488,Z1488⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,20] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3321,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z3321,Z3321⟩⟩,⟨⟨(R Z747 u16 16),(zp true [47,62] [16] 1 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R Z2486 u128 128),(zp false [18,20] [40] 1 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3569,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 59 5 (by decide)),(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),(R u65 Z34 65)⟩,⟨(R Z1119 u24 24),(zp true [11,37,59] [] 0 0 (by decide)),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1959,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),Z1959,Z1959⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u72 Z286 72),(zp true [14,35] [32] 0 1 (by decide)),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1354 u92 92),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [28,47,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3076,(zp false [5,20,39] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [26,47] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1519,(zp true [14,28,59] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk45.1.2.1.2.2.2,(zp false [5,29] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3384,(zp false [9,29,53] [] 0 0 (by decide)),Z3384,Z3384⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1742,(R (R (zp true [21,22,35] [] 0 0 (by decide)) u86 86) u87 87),Z1742,Z1742⟩,⟨bk113.1.2.1.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3618,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [11,28] [32] 0 1 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z1267,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1267,Z1267⟩,⟨Z1992,(R (zp true [25,31,47] [] 0 0 (by decide)) u96 96),Z1992,Z1992⟩,⟨(R u120 (R u88 Z2870 88) 120),(zp false [3,29,30] [] 0 0 (by decide)),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (zp true [19,28] [32] 0 1 (by decide)) u84 84),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1408 u92 92),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u64 (R u62 Z3159 62) 64),(zp false [5,51,53] [] 0 0 (by decide)),(R u64 (R u62 Z3159 62) 64),(R u64 (R u62 Z3159 62) 64)⟩⟩,⟨⟨Z589,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),Z589,Z589⟩,⟨(R u62 Z1539 62),(zp true [14,47,62] [] 0 0 (by decide)),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨bk109.2.1.2.1.1,(zp false [9,24] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3456,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1782,(R (zp true [21,28,59] [] 0 0 (by decide)) u86 86),Z1782,Z1782⟩,⟨bk113.1.2.2.1.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3682,(zp false [17,51,53] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,62] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1307,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u86 86) u96 96),Z1307,Z1307⟩,⟨Z2046,(zp true [26,28,47] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2970,(zp false [3,39,57] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [21,38] [16] 1 0 (by decide)) u86 86),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1425,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1425,Z1425⟩,⟨bk107.2.1.1.2.1.1,(zp true [37,47,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z3261 u128 128),(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [37,38] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1581,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Z1581,Z1581⟩,⟨(R (R Z2381 u78 78) u126 126),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3506,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z3506,Z3506⟩⟩,⟨⟨Z992,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z992,Z992⟩,⟨Z1853,(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),Z1853,Z1853⟩,⟨bk113.2.1.2.1.2.1,(zp false [33,53] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3719,(zp false [18,29,57] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 51 4 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R Z1093 u86 86),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u87 87) u96 96),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2678 u84 84),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1327,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨(R u72 Z2088 72),(zp true [26,59,62] [] 0 0 (by decide)),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨bk107.2.2.2.1.2.1,(zp false [5,17,18] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z500,(zp true [25,47] [16] 1 0 (by decide)),Z500,Z500⟩,⟨Z1494,(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),Z1494,Z1494⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3326,(zp false [9,17,57] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z755,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),Z755,Z755⟩,⟨(R (R Z1623 u87 87) u96 96),(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨bk49.1.1.2.1.2.2,(zp false [18,51] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3578,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z3578,Z3578⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 61 1 (by decide)),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.2⟩,⟨Z1162,(zp true [11,38,62] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z1967,(zp true [25,26,28] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R u120 Z2763 120),(zp false [3,18,39] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z320,(zp true [14,41] [16] 1 0 (by decide)),Z320,Z320⟩,⟨(R Z1359 u92 92),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2177,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z2177,Z2177⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1525,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1525,Z1525⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,53] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3417,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z3417,Z3417⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,14,28] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1756,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u86 86) u87 87),Z1756,Z1756⟩,⟨bk113.1.2.1.1.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3633,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(zp false [29,53,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1279,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1279,Z1279⟩,⟨Z1997,(zp true [25,37,41] [] 0 0 (by decide)),Z1997,Z1997⟩,⟨(R u120 (R u88 Z2882 88) 120),(zp false [3,29,53] [] 0 0 (by decide)),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u72 Z390 72),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1412,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u64 (R u62 Z3171 62) 64),(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨Z602,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z602,Z602⟩,⟨(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126),(R (R (R (zp true [19,21,31] [] 0 0 (by decide)) u84 84) u86 86) u96 96),(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126)⟩,⟨bk45.2.2.1.1.1,(zp false [9,33] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3463,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z3463,Z3463⟩⟩,⟨⟨Z941,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z941,Z941⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u86 86) u96 96),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.2.1,(zp false [29,30] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3688,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (zp true [13,21] [16] 1 0 (by decide)) u78 78) u86 86),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1311,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u86 86),Z1311,Z1311⟩,⟨Z2050,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z2050,Z2050⟩,⟨Z2986,(zp false [5,6,29] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨Z455,(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),Z455,Z455⟩,⟨Z1429,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1429,Z1429⟩,⟨bk107.2.1.1.2.1.2,(zp true [38,47,59] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 (R u62 Z3267 62) 64),(zp false [6,29,53] [] 0 0 (by decide)),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [37,59] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1585,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3522,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),Z3522,Z3522⟩⟩,⟨⟨Z999,(zp true [11,25,47] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1861,(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),Z1861,Z1861⟩,⟨bk113.2.1.1.2.2.2,(zp false [51,53] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3735,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 9 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.2⟩,⟨Z1102,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),Z1102,Z1102⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u96 96),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1340,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1340,Z1340⟩,⟨(R u120 Z2092 120),(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨bk107.2.2.2.2.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z507 u78 78),(zp true [25,62] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1506,(zp true [14,26,28] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3339,(zp false [9,24,57] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z773,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z773,Z773⟩,⟨(R u64 Z1632 64),(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.1.1.2.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3593,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 6 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1167,(zp true [11,47,59] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1979,(zp true [25,26,59] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨Z2807,(zp false [3,20,39] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u72 Z330 72),(zp true [14,59] [32] 0 1 (by decide)),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1365,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1365,Z1365⟩,⟨Z2202,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z2202,Z2202⟩,⟨Z3105,(zp false [5,29,30] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [28,38] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u62 Z1529 62),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨bk109.1.2.2.1.2,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3434,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z3434,Z3434⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,14,59] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1771,(R (zp true [21,25,37] [] 0 0 (by decide)) u86 86),Z1771,Z1771⟩,⟨bk49.1.2.2.1.1,(zp false [24,33] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3641,(zp false [17,29,51] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [11,37] [32] 0 1 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1286,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),Z1286,Z1286⟩,⟨Z2018,(zp true [25,41,47] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨bk113.2.2.2.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R (zp true [21,25] [32] 0 1 (by decide)) u86 86),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1417,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1417,Z1417⟩,⟨bk107.1.2.2.2.2.2,(zp true [35,37,62] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3211,(zp false [6,17,29] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R Z614 u92 92),(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1573,(R (R (zp true [19,21,62] [] 0 0 (by decide)) u84 84) u86 86),Z1573,Z1573⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨Z3488,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z3488,Z3488⟩⟩,⟨⟨Z962,(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),Z962,Z962⟩,⟨Z1833,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z1833,Z1833⟩,⟨bk113.1.2.2.2.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3707,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1315,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87) u96 96),Z1315,Z1315⟩,⟨(R (R Z2072 u8 8) u56 56),(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R Z2993 u126 126),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z471,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),Z471,Z471⟩,⟨Z1433,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),Z1433,Z1433⟩,⟨bk43.2.1.2.1.2.1,(zp true [41,59,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 Z3274 64),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z692 u16 16),(zp true [38,59] [32] 0 1 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1589,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u84 84) u96 96),Z1589,Z1589⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,20] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3540,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),Z3540,Z3540⟩⟩,⟨⟨Z1009,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1009,Z1009⟩,⟨Z1875,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u96 96),Z1875,Z1875⟩,⟨Z2648,(zp false [53,57] [40] 1 0 (by decide)),Z2648,Z2648⟩,⟨Z3741,(zp false [20,29,39] [] 0 0 (by decide)),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 59 0 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.1⟩,⟨Z1112,(zp true [11,35,47] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1949,(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),Z1949,Z1949⟩,⟨bk113.2.2.2.1.1,(zp false [3,17,20] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z267,(zp true [14,28] [32] 0 1 (by decide)),Z267,Z267⟩,⟨Z1350,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1350,Z1350⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [28,37,41] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u64 Z3063 64),(zp false [5,18,29] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1514,(zp true [14,26,62] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk45.2.1.1.1.1,(zp false [5,20] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3359,(zp false [9,29,30] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R u72 Z808 72),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [21,22,25] [] 0 0 (by decide)) u86 86) u87 87),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.1.2.1,(zp false [20,30] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3613,(zp false [17,20,53] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [11,14] [32] 0 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1254,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z1254,Z1254⟩,⟨Z1988,(R (zp true [25,31,35] [] 0 0 (by decide)) u96 96),Z1988,Z1988⟩,⟨(R u120 Z2818 120),(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [19,25] [16] 1 0 (by decide)) u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1382,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1382,Z1382⟩,⟨Z2206,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z2206,Z2206⟩,⟨bk109.2.2.2.2.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z579,(zp true [28,59] [32] 0 1 (by decide)),Z579,Z579⟩,⟨(R u62 Z1534 62),(zp true [14,41,47] [] 0 0 (by decide)),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨bk109.1.2.2.1.1,(zp false [6,30] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3451,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3451,Z3451⟩⟩,⟨⟨Z907,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z907,Z907⟩,⟨Z1778,(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),Z1778,Z1778⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3671,(zp false [17,30,51] [] 0 0 (by decide)),Z3671,Z3671⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [11,47] [32] 0 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1302,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),Z1302,Z1302⟩,⟨Z2028,(zp true [25,47,62] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2946,(zp false [3,33,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z401 72),(R (zp true [21,35] [16] 1 0 (by decide)) u86 86),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1421,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1421,Z1421⟩,⟨bk107.1.2.2.1.2.1,(zp true [37,41,47] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3252,(zp false [6,20,29] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z618,(zp true [35,38] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1577,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),Z1577,Z1577⟩,⟨(R u62 bk45.2.2.1.2.1 62),(R (zp false [15,29] [40] 0 0 (by decide)) u16 16),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,⟨Z3496,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3496,Z3496⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1844,(R (zp true [21,37,59] [] 0 0 (by decide)) u86 86),Z1844,Z1844⟩,⟨bk49.2.1.1.2.2.2,(zp false [29,57] [46] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3713,(zp false [18,29,39] [] 0 0 (by decide)),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1319,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z1319,Z1319⟩,⟨Z2080,(zp true [26,35,62] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R Z2997 u126 126),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z477,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z477,Z477⟩,⟨Z1468,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1468,Z1468⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,5] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u64 Z3283 64),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z696,(zp true [41,59] [32] 0 1 (by decide)),Z696,Z696⟩,⟨Z1610,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u96 96),Z1610,Z1610⟩,⟨(R Z2482 u128 128),(zp false [17,51] [46] 0 1 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3559,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z3559,Z3559⟩⟩,⟨⟨Z1045,(zp true [11,26,59] [] 0 0 (by decide)),Z1045,Z1045⟩,⟨Z1885,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),Z1885,Z1885⟩,⟨(R Z2653 u56 56),(zp false [3,5,29] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3760,(zp false [20,30,53] [] 0 0 (by decide)),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 48 5 (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R u1 Z18 1)⟩,⟨(R (R Z1089 u86 86) u87 87),(zp true [11,28,47] [] 0 0 (by decide)),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1890,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1890,Z1890⟩,⟨(R u120 Z2666 120),(zp false [3,6,39] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1324,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨(R u120 (R u72 Z2085 72) 120),(zp true [26,41,59] [] 0 0 (by decide)),(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z488,(zp true [25,28] [32] 0 1 (by decide)),Z488,Z488⟩,⟨Z1489,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1489,Z1489⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3322,(zp false [9,17,24] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R Z748 u16 16),(zp true [47,62] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1620 u87 87) u96 96),(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3572,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,(m.conC 0 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z35⟩,⟨Z1159,(zp true [11,37,62] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1962,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z1962,Z1962⟩,⟨Z2731,(zp false [3,17,53] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(zp true [14,37] [16] 1 0 (by decide)),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1355 u92 92),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2155,(zp true [28,59,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z3092,(zp false [5,20,51] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [26,47] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1521,(zp true [14,28,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk45.1.2.1.2.1,(zp false [5,30] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3388,(zp false [9,29,57] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1745,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u86 86) u87 87),Z1745,Z1745⟩,⟨bk113.1.1.2.2.2.2,(zp false [20,53] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3619,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [11,31] [16] 0 0 (by decide)) u96 96),(zp false [29,51,53] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z1275,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨Z1993,(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),Z1993,Z1993⟩,⟨(R u120 (R u88 Z2873 88) 120),(zp false [3,29,33] [] 0 0 (by decide)),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R (R (zp true [19,31] [16] 1 0 (by decide)) u84 84) u96 96),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R Z1409 u92 92),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u64 (R u62 Z3162 62) 64),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R u64 (R u62 Z3162 62) 64),(R u64 (R u62 Z3162 62) 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1540,(zp true [14,59,62] [] 0 0 (by decide)),Z1540,Z1540⟩,⟨(R u109 Z2328 109),(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z3458,Z3458⟩⟩,⟨⟨(R Z933 u84 84),(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1784,(R (R (zp true [21,31,35] [] 0 0 (by decide)) u86 86) u96 96),Z1784,Z1784⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3683,(zp false [17,53,57] [] 0 0 (by decide)),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z139,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z139,Z139⟩,⟨Z1308,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u86 86),Z1308,Z1308⟩,⟨Z2047,(zp true [26,28,59] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2975,(zp false [3,53,57] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [21,38] [32] 0 1 (by decide)) u86 86),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1426,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z1426,Z1426⟩,⟨bk107.2.1.1.1.2.1,(zp true [37,59,62] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3262 u128 128),(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [37,41] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1582,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3512,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z3512,Z3512⟩⟩,⟨⟨Z993,(zp true [11,25,35] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1856,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z1856,Z1856⟩,⟨bk113.2.1.2.1.1,(zp false [33,57] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3721,(zp false [18,30,51] [] 0 0 (by decide)),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 51 5 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R Z1094 u87 87),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u96 96),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2681,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1330,(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),Z1330,Z1330⟩,⟨(R u120 Z2089 120),(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨bk107.2.2.2.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z501,(zp true [25,47] [32] 0 1 (by decide)),Z501,Z501⟩,⟨Z1495,(zp true [14,25,41] [] 0 0 (by decide)),Z1495,Z1495⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,51] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3327,(zp false [9,20,29] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨Z756,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z756,Z756⟩,⟨(R Z1624 u87 87),(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨bk49.1.1.2.2.2.2,(zp false [18,53] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3581,(zp false [17,18,29] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 7 (by decide)),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.1⟩,⟨Z1164,(zp true [11,41,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1969,(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),Z1969,Z1969⟩,⟨(R u120 Z2772 120),(zp false [3,18,53] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z321 u8 8),(zp true [14,41] [32] 0 1 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1360,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨Z2178,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Z2178,Z2178⟩,⟨(R Z3102 u92 92),(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u62 Z1526 62),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,53] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3418,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3418,Z3418⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1768,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u86 86) u87 87),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(zp false [24,29] [40] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3635,(zp false [17,29,30] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z87,(zp true [11,35] [16] 1 0 (by decide)),(zp false [29,54,57] [] 0 0 (by decide)),Z87⟩,⟨Z1281,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1281,Z1281⟩,⟨Z2006,(zp true [25,37,59] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u120 (R u88 Z2885 88) 120),(zp false [3,29,54] [] 0 0 (by decide)),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (zp true [19,59] [32] 0 1 (by decide)) u84 84),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1414,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1414,Z1414⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u64 (R u62 Z3173 62) 64),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨Z604,(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),Z604,Z604⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (zp true [19,21,41] [] 0 0 (by decide)) u84 84) u86 86),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp false [9,53] [40] 1 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,⟨Z3464,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Z3464,Z3464⟩⟩,⟨⟨Z958,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z958,Z958⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u86 86) u96 96),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.2.1,(zp false [29,33] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3690,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (zp true [13,21] [32] 0 1 (by decide)) u78 78) u86 86),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1312,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),Z1312,Z1312⟩,⟨Z2051,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z2051,Z2051⟩,⟨Z2987,(zp false [5,6,53] [] 0 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨Z459,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),Z459,Z459⟩,⟨Z1430,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u86 86) u87 87),Z1430,Z1430⟩,⟨(R u107 Z2241 107),(zp true [38,47,62] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 (R u62 Z3268 62) 64),(zp false [6,29,54] [] 0 0 (by decide)),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [37,62] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1586,(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),Z1586,Z1586⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3524,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z3524,Z3524⟩⟩,⟨⟨Z1003,(zp true [11,25,59] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1862,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),Z1862,Z1862⟩,⟨bk113.2.1.1.1.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3737,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 57 0 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.2⟩,⟨Z1103,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1103,Z1103⟩,⟨Z1939,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u87 87) u96 96),Z1939,Z1939⟩,⟨bk49.2.2.1.2.1,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z244,(R (zp true [14,19] [16] 1 0 (by decide)) u84 84),Z244,Z244⟩,⟨Z1341,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z1341,Z1341⟩,⟨(R u72 Z2093 72),(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨bk107.2.2.1.2.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z508 u78 78),(zp true [26,28] [16] 1 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1507,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1507,Z1507⟩,⟨bk107.2.2.1.1.1,(zp false [5,17] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3351,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z774,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z774,Z774⟩,⟨(R u64 Z1638 64),(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,29] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3595,(zp false [17,20,29] [] 0 0 (by decide)),Z3595,Z3595⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 62 3 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1168,(zp true [11,47,62] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1981,(R (zp true [25,28,31] [] 0 0 (by decide)) u96 96),Z1981,Z1981⟩,⟨(R Z2810 u56 56),(zp false [3,20,53] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u72 Z331 72),(zp true [14,62] [32] 0 1 (by decide)),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1371,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1371,Z1371⟩,⟨Z2203,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z2203,Z2203⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(zp false [5,29,33] [] 0 0 (by decide)),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [28,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1531,(zp true [14,35,62] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,20] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3436,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z3436,Z3436⟩⟩,⟨⟨Z883,(zp true [11,14,62] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1772,(R (zp true [21,25,47] [] 0 0 (by decide)) u86 86),Z1772,Z1772⟩,⟨bk49.1.2.1.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3653,(zp false [17,29,53] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [11,38] [16] 1 0 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1287,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),Z1287,Z1287⟩,⟨Z2020,(zp true [25,41,59] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,30,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u72 Z397 72),(R (zp true [21,28] [32] 0 1 (by decide)) u86 86),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1418,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1418,Z1418⟩,⟨bk107.1.2.2.2.1.2,(zp true [35,41,59] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 Z3218 64),(zp false [6,17,53] [] 0 0 (by decide)),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1574,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),Z1574,Z1574⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3489,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z3489,Z3489⟩⟩,⟨⟨Z982,(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),Z982,Z982⟩,⟨Z1837,(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),Z1837,Z1837⟩,⟨bk113.1.2.1.2.1,(zp false [29,54] [46] 0 1 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3708,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1316,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1316,Z1316⟩,⟨(R (R Z2075 u8 8) u56 56),(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨(R Z2994 u126 126),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z472,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),Z472,Z472⟩,⟨Z1435,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z1435,Z1435⟩,⟨bk43.2.1.2.2.1.1,(zp true [47,59,62] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z693 u16 16),(zp true [38,62] [32] 0 1 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1590,(R (R (zp true [19,31,38] [] 0 0 (by decide)) u84 84) u96 96),Z1590,Z1590⟩,⟨Z2435,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2435,Z2435⟩,⟨Z3542,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z3542,Z3542⟩⟩,⟨⟨(R Z1014 u24 24),(zp true [11,26,35] [] 0 0 (by decide)),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1876,(R (zp true [22,25,47] [] 0 0 (by decide)) u87 87),Z1876,Z1876⟩,⟨(R Z2649 u56 56),(zp false [53,57] [46] 0 1 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3756,(zp false [20,29,51] [] 0 0 (by decide)),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 59 1 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.2⟩,⟨Z1113,(zp true [11,35,59] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1950,(R (zp true [22,37,41] [] 0 0 (by decide)) u87 87),Z1950,Z1950⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z269 u8 8),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1351,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1351,Z1351⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [28,41,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u64 Z3065 64),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z512,(zp true [26,35] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1515,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1515,Z1515⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,24] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3372,(zp false [9,29,33] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨Z810,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z810,Z810⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [21,22,26] [] 0 0 (by decide)) u86 86) u87 87),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3614,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [11,19] [16] 1 0 (by decide)) u84 84),(zp false [29,33,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1255,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨Z1989,(R (zp true [25,31,37] [] 0 0 (by decide)) u96 96),Z1989,Z1989⟩,⟨(R u120 Z2819 120),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u72 Z381 72),(R (zp true [19,26] [16] 1 0 (by decide)) u84 84),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1385,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1385,Z1385⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 Z1535 62),(zp true [14,41,59] [] 0 0 (by decide)),(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,53] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3452,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z3452,Z3452⟩⟩,⟨⟨Z929,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z929,Z929⟩,⟨Z1779,(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),Z1779,Z1779⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3672,(zp false [17,30,53] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,47] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1304,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84),Z1304,Z1304⟩,⟨Z2041,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z2041,Z2041⟩,⟨(R u62 Z2958 62),(zp false [3,39,51] [] 0 0 (by decide)),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z406,(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),Z406,Z406⟩,⟨Z1422,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1422,Z1422⟩,⟨bk107.1.2.2.1.2.2,(zp true [37,41,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3255,(zp false [6,24,29] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [35,47] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1578,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u84 84) u96 96),Z1578,Z1578⟩,⟨bk109.2.2.1.1.1,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3498,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3498,Z3498⟩⟩,⟨⟨(R Z986 u84 84),(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1847,(R (zp true [21,37,62] [] 0 0 (by decide)) u86 86),Z1847,Z1847⟩,⟨bk49.2.1.1.1.2.1,(zp false [29,57] [46] 0 1 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3715,(zp false [18,29,51] [] 0 0 (by decide)),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1320,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z1320,Z1320⟩,⟨(R u120 Z2081 120),(zp true [26,37,41] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z2998 u126 126),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z478,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),Z478,Z478⟩,⟨Z1471,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1471,Z1471⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3317,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z3317,Z3317⟩⟩,⟨⟨(R Z697 u16 16),(zp true [41,62] [32] 0 1 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1611,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u84 84) u96 96),Z1611,Z1611⟩,⟨Z2483,(zp false [17,53] [40] 1 0 (by decide)),Z2483,Z2483⟩,⟨Z3560,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z3560,Z3560⟩⟩,⟨⟨Z1063,(zp true [11,26,62] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1886,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z1886,Z1886⟩,⟨(R Z2654 u56 56),(zp false [3,5,33] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3761,(zp false [20,33,51] [] 0 0 (by decide)),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
