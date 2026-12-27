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
private def s24921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066497314860) (lf 57349) (lf 57349)) (node (lf 133602945179827) (lf 109955994976284) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510330671253) (lf 1004406080526581774) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905574121688) (lf 6936741461720796839950) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 109960357789828) (lf 376860) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339772715033) (lf 6862999530218191224862) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056395) (lf 1062965522482430002) (lf 2056395) (lf 2056395)) (node (lf 3260709) (lf 801732003874881574) (lf 3260709) (lf 3260709))) (node (node (lf 12282159251) (lf 102266795671606) (lf 12282159251) (lf 12282159251)) (node (lf 17114325179) (lf 113254932529196) (lf 17114325179) (lf 17114325179)) (node (lf 16443613413) (lf 1044923083607834632) (lf 16443613413) (lf 16443613413)) (node (lf 3440987) (lf 1062939679261130788) (lf 3440987) (lf 3440987))) (node (node (lf 98967120789636) (lf 819738698689380376) (lf 98967120789636) (lf 98967120789636)) (node (lf 13893214411) (lf 9371954894725486215220) (lf 13893214411) (lf 13893214411)) (node (lf 16040960209) (lf 1062937482385784844) (lf 16040960209) (lf 16040960209)) (node (lf 89620398538776) (lf 1044938474622779448) (lf 89620398538776) (lf 89620398538776)))) (node (node (node (lf 1335443) (lf 136352529055790) (lf 1335443) (lf 1335443)) (node (lf 64324987412517) (lf 900818886352863260) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777815) (lf 122606553661476) (lf 1777815) (lf 1777815)) (node (lf 2089087) (lf 765699907515662356) (lf 2089087) (lf 2089087))) (node (node (lf 42334217805837) (lf 102265185058846) (lf 42334217805837) (lf 42334217805837)) (node (lf 94905178124558541550665754) (lf 9150485867354883948574) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305037) (lf 1044957721713770556) (lf 15101305037) (lf 15101305037)) (node (lf 3326259) (lf 97867272749106) (lf 3326259) (lf 3326259))) (node (node (lf 972861642219094152) (lf 123158724870216) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1663171) (lf 954863182198259756) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 7674611221371986198536) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 8560054953404329705510) (lf 3285391) (lf 3285391))) (node (node (lf 31338833174565) (lf 6715425574329711493144) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323589) (lf 9150593969139103825978) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224480056519836713138) (lf 7010510422517748121612) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 107212987154460) (lf 8707800054874742849596) (lf 107212987154460) (lf 107212987154460)))) (node (node (node (lf 11074084997) (lf 1008913531129298998) (lf 11074084997) (lf 11074084997)) (node (lf 103915996995733) (lf 1144026463994478620) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901705) (lf 1044957720103157796) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 765693304271880212) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 16643981352) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 136347495284776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1013431976714764448) (lf 1099008065611399276) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277119) (lf 936856485370658884) (lf 3277119) (lf 3277119))) (node (node (lf 10478164998020038606860) (lf 139653010145376) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8412670172895966150788) (lf 1117015860944044076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016073) (lf 7674701293364533772296) (lf 16712016073) (lf 16712016073)) (node (lf 3408255) (lf 8707908129171172032550) (lf 3408255) (lf 3408255))) (node (node (lf 102266058326154) (lf 8264979098121896673304) (lf 102266058326154) (lf 102266058326154)) (node (lf 100948774286038799349235726) (lf 122604673761288) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1117027414004367540) (lf 846753699786588172) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 89620801191966))) (node (node (node (lf 11208351879) (lf 10200875032) (lf 11208351879) (lf 11208351879)) (node (lf 31339772796967) (lf 86864505962526) (lf 31339772796967) (lf 31339772796967)) (node (lf 761883) (lf 122606955462698) (lf 761883) (lf 761883)) (node (lf 3522841) (lf 9002866873271107174420) (lf 3522841) (lf 3522841))) (node (node (lf 117110136283269) (lf 13422362670) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685107381) (lf 1116994970222805032) (lf 12685107381) (lf 12685107381)) (node (lf 1925283) (lf 6272532570977943535624) (lf 1925283) (lf 1925283)) (node (lf 3408207) (lf 6567806592340562624548) (lf 3408207) (lf 3408207))) (node (node (lf 15100813465) (lf 7379409281792660979736) (lf 15100813465) (lf 15100813465)) (node (lf 99135754527527676485861384) (lf 1008918473160097838) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315497005) (lf 8781289767206029213708) (lf 7315497005) (lf 7315497005)) (node (lf 13087752250) (lf 8707718980185845383210) (lf 13087752250) (lf 13087752250))) (node (node (lf 34637770743847) (lf 900806791724777500) (lf 34637770743847) (lf 34637770743847)) (node (lf 123709085556937) (lf 116007872430092) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372063017957968363702) (lf 7674701295563557027852) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1008895937332641822)))) (node (node (node (node (lf 1106053) (lf 112161125400620) (lf 1106053) (lf 1106053)) (node (lf 8929043885775664726162) (lf 123151745122332) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117540287063797563540) (lf 1062972117136277518) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523833403) (lf 7010609502809062080526) (lf 8523833403) (lf 8523833403))) (node (node (lf 2885787659) (lf 13422362652) (lf 2885787659) (lf 2885787659)) (node (lf 66524279119913) (lf 6863008537417445982238) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810525) (lf 104459175182392) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 1044926383753330726) (lf 3211559) (lf 3211559))) (node (node (lf 6715326495144419672198) (lf 123157516910646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911309471) (lf 837768490630152236) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443547813) (lf 6272631650169745866760) (lf 16443547813) (lf 16443547813)) (node (lf 3375457) (lf 7674692301558441803812) (lf 3375457) (lf 3375457))) (node (node (lf 1026919682161262724) (lf 927825091356885016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634004080183119200394) (lf 9371783759039157452854) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1958097) (lf 6272631652368769122316) (lf 1958097) (lf 1958097)) (node (lf 107212584632344) (lf 882809985133166648) (lf 107212584632344) (lf 107212584632344)))) (node (node (node (lf 872488965) (lf 900827139937992756) (lf 872488965) (lf 872488965)) (node (lf 64325524332597) (lf 837769590141796380) (lf 64325524332597) (lf 64325524332597)) (node (lf 2023647) (lf 14966587448) (lf 2023647) (lf 2023647)) (node (lf 140204578824383) (lf 882793497827508244) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 112159649513604) (lf 123155906297886) (lf 112159649513604) (lf 112159649513604)) (node (lf 105016045559979) (lf 9150539910550412492830) (lf 105016045559979) (lf 105016045559979)) (node (lf 778319) (lf 1098994320172548156) (lf 778319) (lf 778319)) (node (lf 3408183) (lf 1098976176351641650) (lf 3408183) (lf 3408183))) (node (node (lf 3959660571) (lf 116561923440716) (lf 3959660571) (lf 3959660571)) (node (lf 97926681079912863791333380) (lf 900822184887795756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 846751500763332616) (lf 1908841) (lf 1908841)) (node (lf 3309941) (lf 846767993437749286) (lf 3309941) (lf 3309941))) (node (node (lf 57728185999399) (lf 8264952076524132401176) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886822541) (lf 9150503904843137646664) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528305913909) (lf 765688906225369100) (lf 66528305913909) (lf 66528305913909)) (node (lf 98966985670684) (lf 8781713131959281877052) (lf 98966985670684) (lf 98966985670684)))) (node (node (node (lf 13221601413) (lf 954870335869190202) (lf 13221601413) (lf 13221601413)) (node (lf 134702322573461) (lf 1117015860944044060) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564368585) (lf 950352991003951142) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 6936777493816350752788) (lf 3547567) (lf 3547567))) (node (node (lf 1220629) (lf 12214255660) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 1008905279020367912) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 6051162634893771505672) (lf 942183) (lf 942183)) (node (lf 3195205) (lf 1098986071956291652) (lf 3195205) (lf 3195205))) (node (node (lf 10551960965571011592206) (lf 83565836730392) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 954862082686615598) (lf 15503794375) (lf 15503794375)) (node (lf 7449960491) (lf 8781587002582412951560) (lf 7449960491) (lf 7449960491)) (node (lf 3244417) (lf 9002812842170206535722) (lf 3244417) (lf 3244417))) (node (node (lf 1053944578863022218) (lf 8265042148516679974936) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8191291231262545068174) (lf 1004417075240370184) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 1044912086343680012) (lf 2023543) (lf 2023543)) (lf 89620801241118))) (node (node (node (lf 7305658333200028598407) (lf 100065759117336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407855654) (lf 900806791724892190) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608356753915930) (lf 1004407181917274154) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3473693) (lf 765702107344224292) (lf 3473693) (lf 3473693))) (node (node (lf 7822230218758660702340) (lf 15033172014) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576148511) (lf 1117004865827602472) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 8559928836122088685576) (lf 1876069) (lf 1876069)) (node (lf 3293521) (lf 8560054952304818077732) (lf 3293521) (lf 3293521))) (node (node (lf 352291) (lf 9150296712871999160344) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 1144037459110920238) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307833233612) (lf 6936642381429482881036) (lf 130307833233612) (lf 130307833233612)) (node (lf 13826023502) (lf 9003074050948594499626) (lf 13826023502) (lf 13826023502))) (node (node (lf 61027123585067) (lf 1116979577059786780) (lf 61027123585067) (lf 61027123585067)) (node (lf 1008921229322191048) (lf 1004407179904008204) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121131113) (lf 8560172032700990390284) (lf 8121131113) (lf 8121131113)) (lf 98966985670696)))) (node (node (node (node (lf 1597573) (lf 136350381572140) (lf 1597573) (lf 1597573)) (node (lf 33538930286643) (lf 109955994992668) (lf 33538930286643) (lf 33538930286643)) (node (lf 974937) (lf 950362885400789012) (lf 974937) (lf 974937)) (node (lf 16846315707) (lf 8560145012202737745934) (lf 16846315707) (lf 16846315707))) (node (node (lf 11476770955) (lf 15033171996) (lf 11476770955) (lf 11476770955)) (node (lf 11511308765289750364184) (lf 9150404802561591132190) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 6510321693) (lf 129756532932664) (lf 6510321693) (lf 6510321693)) (node (lf 3244331) (lf 846770199171924010) (lf 3244331) (lf 3244331))) (node (node (lf 10330573028832560988180) (lf 112162668904506) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564861) (lf 954862082686615596) (lf 1564861) (lf 1564861)) (node (lf 7449944167) (lf 8560027915313891016712) (lf 7449944167) (lf 7449944167)) (node (lf 3342691) (lf 9002857874867945439268) (lf 3342691) (lf 3342691))) (node (node (lf 88859811120682653817520134) (lf 1143997876691894296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162573) (lf 9150539923744552026166) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908945) (lf 7010501415318493364236) (lf 1908945) (lf 1908945)) (node (lf 837759151089598488) (lf 1071986461069115448) (lf 837759151089598488) (lf 837759151089598488)))) (node (node (node (lf 1409392645) (lf 1116991674574110772) (lf 1409392645) (lf 1409392645)) (node (lf 33538661720085) (lf 1116992771199516700) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023575) (lf 129757338665068) (lf 2023575) (lf 2023575)) (node (lf 1148553160883421374) (lf 6567779561946705330196) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1171471) (lf 376872) (lf 1171471) (lf 1171471)) (node (lf 103916399583387) (lf 3087368232) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 1071979319612260414) (lf 1827023) (lf 1827023)) (node (lf 3227961) (lf 127554087092280) (lf 3227961) (lf 3227961))) (node (node (lf 12550660251) (lf 116562057658446) (lf 12550660251) (lf 12550660251)) (node (lf 125907840344261) (lf 1144016568389681196) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751456828358694338600) (lf 1062924286098341896) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3219847) (lf 1062940778772758566) (lf 3219847) (lf 3219847))) (node (node (lf 57727112224777) (lf 7527091320773662916632) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 1004379691844468744) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905641320629) (lf 7674611223571009454092) (lf 136905641320629) (lf 136905641320629)) (node (lf 102265520603164) (lf 9003074061943710777406) (lf 102265520603164) (lf 102265520603164)))) (node (node (node (lf 1105927) (lf 918844288233209928) (lf 1105927) (lf 1105927)) (node (lf 134702322458773) (lf 810734797835272222) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950553) (lf 1004406082137194534) (lf 16711950553) (lf 16711950553)) (node (lf 3244301) (lf 846758097833099284) (lf 3244301) (lf 3244301))) (node (node (lf 46732801187861) (lf 13825065004) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064438813) (lf 918834384642424872) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990885) (lf 630578718380752904) (lf 1990885) (lf 1990885)) (node (lf 3342661) (lf 1071986464424575084) (lf 3342661) (lf 3342661))) (node (node (lf 8191075032088930599054) (lf 837753097467166744) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486430125394151096454) (lf 954863182198259758) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 720654015100207116) (lf 15906726059) (lf 15906726059)) (node (lf 13087522846) (lf 1062942977796014122) (lf 13087522846) (lf 13087522846))) (node (node (lf 33538124898317) (lf 9150512885654113337368) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535523156041) (lf 1071979315988381704) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114800375) (lf 7010609501709550452748) (lf 17114800375) (lf 17114800375)) (lf 878301993499017246))) (node (node (node (lf 9740205143286557491204) (lf 113259898847256) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 855784546461073558) (lf 1144001175226777630) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056413) (lf 1062965521945559082) (lf 2056413) (lf 2056413)) (node (lf 3408159) (lf 855774099891798052) (lf 3408159) (lf 3408159))) (node (node (lf 2080579607) (lf 102266661453876) (lf 2080579607) (lf 2080579607)) (node (lf 69823216705567) (lf 1144030862041055272) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315693637) (lf 738678308946083848) (lf 7315693637) (lf 7315693637)) (node (lf 3473749) (lf 801730897383931940) (lf 3473749) (lf 3473749))) (node (node (lf 1400995) (lf 819738698689347608) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769540) (lf 8264961099116549947444) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13503516619794991923246) (lf 765699906978791436) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 15033983072) (lf 1062947375842525234) (lf 15033983072) (lf 15033983072))) (node (node (lf 61026049777679) (lf 100059182333980) (lf 61026049777679) (lf 61026049777679)) (node (lf 1990867) (lf 1062972117002059788) (lf 1990867) (lf 1990867)) (node (lf 8121032761) (lf 9003056020057410568204) (lf 8121032761) (lf 8121032761)) (lf 107214866432040)))) (node (node (node (node (lf 1597575) (lf 107214597963822) (lf 1597575) (lf 1597575)) (node (lf 33538661834789) (lf 123151745138716) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777875) (lf 1098994317488193556) (lf 1777875) (lf 1777875)) (node (lf 958525) (lf 9003056021156922195982) (lf 958525) (lf 958525))) (node (node (lf 13624270987) (lf 10603560990) (lf 13624270987) (lf 13624270987)) (node (lf 34638710399027) (lf 8264979101420431556638) (lf 34638710399027) (lf 34638710399027)) (node (lf 761933) (lf 134154579509304) (lf 761933) (lf 761933)) (node (lf 3162419) (lf 1044928582776586282) (lf 3162419) (lf 3162419))) (node (node (lf 88520954912905) (lf 139650460008506) (lf 88520954912905) (lf 88520954912905)) (node (lf 12752224416) (lf 837769590141796396) (lf 12752224416) (lf 12752224416)) (node (lf 16040927463) (lf 7674593206973476683784) (lf 16040927463) (lf 16040927463)) (node (lf 3309929) (lf 9003056033251550101540) (lf 3309929) (lf 3309929))) (node (node (lf 126456052375714) (lf 918817891967942680) (lf 126456052375714) (lf 126456052375714)) (node (lf 100344827939109294114947084) (lf 9150485882748046737466) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846332147) (lf 9002749775282748817420) (lf 16846332147) (lf 16846332147)) (node (lf 954870333587488792) (lf 7674728343549600366652) (lf 954870333587488792) (lf 954870333587488792)))) (node (node (node (lf 4630683653) (lf 918834390481076278) (lf 4630683653) (lf 4630683653)) (node (lf 93091568025198314593337364) (lf 1008908577555300380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385289) (lf 122606552809508) (lf 5973385289) (lf 5973385289)) (node (lf 991329) (lf 9002749779680795328532) (lf 991329) (lf 991329))) (node (node (lf 113259295359110) (lf 13422362664) (lf 113259295359110) (lf 113259295359110)) (node (lf 138001528610987) (lf 100059182383144) (lf 138001528610987) (lf 138001528610987)) (node (lf 12986944728738600517712) (lf 1071984269629177960) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440955) (lf 1044938478381236284) (lf 3440955) (lf 3440955))) (node (node (lf 15944730714125) (lf 123159530176596) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172896167502018) (lf 1144026463994478636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915977) (lf 8560136001704948105224) (lf 136904835915977) (lf 136904835915977)) (node (lf 3441021) (lf 8560136018197622521894) (lf 3441021) (lf 3441021))) (node (node (lf 90068884478223274941366282) (lf 9371765728147973521432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 950352988990685192) (lf 1695823) (lf 1695823)) (node (lf 136905641074869) (lf 801717703244398604) (lf 136905641074869) (lf 136905641074869)) (lf 123156241842204))) (node (node (node (lf 9597689991) (lf 1144030866671910996) (lf 9597689991) (lf 9597689991)) (node (lf 1098977826827436180) (lf 954849988058611742) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711884953) (lf 1062972118746890278) (lf 16711884953) (lf 16711884953)) (node (lf 3375385) (lf 1098959680723943444) (lf 3375385) (lf 3375385))) (node (node (lf 117108257235091) (lf 17046683692) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094074925) (lf 1116992771199516712) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 8559919828922833928200) (lf 1990887) (lf 1990887)) (node (lf 3391821) (lf 6936723459416915230756) (lf 3391821) (lf 3391821))) (node (node (lf 8191210140077751713934) (lf 711652306961285144) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 1116994970222805038) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 6936615359831718608908) (lf 16846250155) (lf 16846250155)) (node (lf 12080930868) (lf 8560136020396645777450) (lf 12080930868) (lf 12080930868))) (node (node (lf 59927477723173) (lf 86864103194652) (lf 59927477723173) (lf 59927477723173)) (node (lf 1513254010252525640) (lf 1004392886252634124) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16577880247) (lf 8707709956493916209164) (lf 16577880247) (lf 16577880247)) (lf 900827138461597726))) (node (node (node (lf 9740205152083657170948) (lf 139648178307096) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1107989974220062870) (lf 900806791724908574) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826971) (lf 1098994318964588586) (lf 1826971) (lf 1826971)) (node (lf 3522847) (lf 1062939682751217700) (lf 3522847) (lf 3522847))) (node (node (lf 10671562903) (lf 116560312827956) (lf 10671562903) (lf 10671562903)) (node (lf 69823216607263) (lf 98959536537644) (lf 69823216607263) (lf 69823216607263)) (node (lf 15906709733) (lf 846764700003172360) (lf 15906709733) (lf 15906709733)) (node (lf 3424599) (lf 846766893926121508) (lf 3424599) (lf 3424599))) (node (node (lf 24741763391493) (lf 1008889885857480728) (lf 24741763391493) (lf 24741763391493)) (node (lf 8560262142083443769480) (lf 9371783757939645825076) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911055) (lf 855771899526365196) (lf 16040911055) (lf 16040911055)) (node (lf 17047249022) (lf 9003074055346641010738) (lf 17047249022) (lf 17047249022))) (node (node (lf 92484965266054652776169490) (lf 139646432772124) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400632900) (lf 1004392886386851854) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905708437736) (lf 6936714440123032567822) (lf 136905708437736) (lf 136905708437736)) (lf 139648916504616))))) (node (node (node (node (node (lf 155653) (lf 107214597963820) (lf 155653) (lf 155653)) (node (lf 133603213631667) (lf 112155286667292) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206549) (lf 1004407180038225934) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 846754799298215950) (lf 2056315) (lf 2056315))) (node (node (lf 900803497552822404) (lf 12080021532) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 66524279136297) (lf 7822230222052832739358) (lf 66524279136297) (lf 66524279136297)) (node (lf 1663131) (lf 103359663538232) (lf 1663131) (lf 1663131)) (node (lf 3309861) (lf 91270202982438) (lf 3309861) (lf 3309861))) (node (node (lf 10671546503) (lf 109963377180726) (lf 10671546503) (lf 10671546503)) (node (lf 12819292319) (lf 136347495284780) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 1062937482117349384) (lf 15906676933) (lf 15906676933)) (node (lf 3490139) (lf 1098968476816965668) (lf 3490139) (lf 3490139))) (node (node (lf 125356406513826) (lf 837753097467297816) (lf 125356406513826) (lf 125356406513826)) (node (lf 15772262603) (lf 9372062981116543303732) (lf 15772262603) (lf 15772262603)) (node (lf 1958125) (lf 1071944681640542220) (lf 1958125) (lf 1958125)) (node (lf 89620398571544) (lf 1062952873400696888) (lf 89620398571544) (lf 89620398571544)))) (node (node (node (lf 1597587) (lf 139651063988270) (lf 1597587) (lf 1597587)) (node (lf 64324987412501) (lf 1008905279020367900) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728711) (lf 116009886548010) (lf 1728711) (lf 1728711)) (node (lf 8523833407) (lf 801728704534691860) (lf 8523833407) (lf 8523833407))) (node (node (lf 81000834017453136196747268) (lf 109961766567966) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 94905178124558541550600218) (lf 9371864810638310735902) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832804045) (lf 1062965523153518652) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 855781796473192498) (lf 3375413) (lf 3375413))) (node (node (lf 972865490711134344) (lf 136352864600136) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1613893) (lf 1008906378532012076) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 8560054936911655288840) (lf 16577781927) (lf 16577781927)) (node (lf 3482023) (lf 801731996895559718) (lf 3482023) (lf 3482023))) (node (node (lf 22542605918217) (lf 7379508360984463310872) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 9371954898024021098554) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007157) (lf 7674593209172499939340) (lf 2007157) (lf 2007157)) (node (lf 10939072540) (lf 8707908141265799938108) (lf 10939072540) (lf 10939072540)))) (node (node (node (lf 13221568645) (lf 1116992774085738550) (lf 13221568645) (lf 13221568645)) (node (lf 134702859460787) (lf 1008919572671741980) (lf 134702859460787) (lf 134702859460787)) (node (lf 5973286937) (lf 1062965521542905892) (lf 5973286937) (lf 5973286937)) (node (lf 3285391) (lf 6936741465019331723284) (lf 3285391) (lf 3285391))) (node (node (lf 3422724115) (lf 17046683688) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029082) (lf 139646432821288) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1013431976714698912) (lf 1099008066416705644) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3350935) (lf 1044942876427747396) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663780156267462668) (lf 139654620758136) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 1144037459110920236) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 7674728314962298044424) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3441023) (lf 9003074048749571244070) (lf 3441023) (lf 3441023))) (node (node (lf 128655344099490) (lf 9150422813661565763608) (lf 128655344099490) (lf 128655344099490)) (node (lf 100949364644900102929432590) (lf 950362884595482632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150688575524852891828) (lf 855760899175546892) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 107212987236382))) (node (node (node (lf 13355835527) (lf 10200907800) (lf 13355835527) (lf 13355835527)) (node (lf 34638441930791) (lf 810734797835304990) (lf 34638441930791) (lf 34638441930791)) (node (lf 680011) (lf 950362886877184042) (lf 680011) (lf 680011)) (node (lf 3375389) (lf 9002893894868871446548) (lf 3375389) (lf 3375389))) (node (node (lf 810731505810817156) (lf 13690830894) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685099188) (lf 1144016568389681192) (lf 12685099188) (lf 12685099188)) (node (lf 1990851) (lf 639585917635510280) (lf 1990851) (lf 1990851)) (node (lf 3440975) (lf 765702100364902436) (lf 3440975) (lf 3440975))) (node (node (lf 123156108132504) (lf 7600770210677578252312) (lf 123156108132504) (lf 123156108132504)) (node (lf 128106595147913) (lf 1144026463994478638) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429720636300764741676) (lf 720657313635139596) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 13423370312) (lf 8781505956480817807402) (lf 13423370312) (lf 13423370312))) (node (node (lf 25841409253391) (lf 927828389891653660) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432137) (lf 122604942196748) (lf 14027432137) (lf 14027432137)) (node (lf 2039929) (lf 8707718963693170966540) (lf 2039929) (lf 2039929)) (lf 1008913529518686238)))) (node (node (node (node (lf 1138821) (lf 112163272884268) (lf 1138821) (lf 1138821)) (node (lf 8929061900174174208146) (lf 139646432804892) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002018649834406036) (lf 950350790772703252) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114816755) (lf 8560136005003482988558) (lf 17114816755) (lf 17114816755))) (node (node (lf 2885804043) (lf 13690830876) (lf 2885804043) (lf 2885804043)) (node (lf 66524279119897) (lf 7379517371482252951582) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321749) (lf 116011630624824) (lf 6510321749) (lf 6510321749)) (node (lf 3260711) (lf 1062940782262845478) (lf 3260711) (lf 3260711))) (node (node (lf 1253401) (lf 136351656640566) (lf 1253401) (lf 1253401)) (node (lf 140200551866551) (lf 900818886352863276) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369543845) (lf 738665109437841416) (lf 15369543845) (lf 15369543845)) (node (lf 3408225) (lf 8560136017098110894116) (lf 3408225) (lf 3408225))) (node (node (lf 1368103) (lf 954846689523761176) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 7527172402059630149686) (lf 1679437) (lf 1679437)) (node (lf 15906709713) (lf 6567779557548658819084) (lf 15906709713) (lf 15906709713)) (node (lf 810737553325326360) (lf 936853181466918968) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 1409359877) (lf 918841538447507508) (lf 1409359877) (lf 1409359877)) (node (lf 31339638464533) (lf 900819985864507420) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826967) (lf 116011094507580) (lf 1826967) (lf 1826967)) (node (lf 1148555360443678942) (lf 1044923084413141012) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 13691363466) (lf 136350046027806) (lf 13691363466) (lf 13691363466)) (node (lf 103916399648939) (lf 9150593953745941037086) (lf 103916399648939) (lf 103916399648939)) (node (lf 1040479) (lf 1099000917242314812) (lf 1040479) (lf 1040479)) (node (lf 3424567) (lf 103364830920760) (lf 3424567) (lf 3424567))) (node (node (lf 3959676955) (lf 123158993305676) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115941660810297348) (lf 927843783054671916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757368004680) (lf 855758700152291336) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3252619) (lf 855775192826708006) (lf 3252619) (lf 3252619))) (node (node (lf 57727112241161) (lf 9150395792063801491480) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629901) (lf 9371864833728054919240) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852433461) (lf 6936741460621285212172) (lf 7852433461) (lf 7852433461)) (node (lf 107214463729692) (lf 9003074060844199149628) (lf 107214463729692) (lf 107214463729692)))) (node (node (node (lf 11074183301) (lf 1008908582051905594) (lf 11074183301) (lf 11074183301)) (node (lf 103915996881045) (lf 1144037459110920220) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885013) (lf 1004396186532397094) (lf 16711885013) (lf 16711885013)) (node (lf 3293449) (lf 7674647256766074994708) (lf 3293449) (lf 3293449))) (node (node (lf 29139004497941) (lf 12482723884) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548349) (lf 1144013269854748712) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 6124949611188743929864) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227973) (lf 1062963872007028816) (lf 3227973) (lf 3227973))) (node (node (lf 10551960982613777399830) (lf 83565970948120) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 1008905279020367918) (lf 13490512007) (lf 13490512007)) (node (lf 16040960235) (lf 9002947931467330224136) (lf 16040960235) (lf 16040960235)) (node (lf 10939990040) (lf 846770192461004842) (lf 10939990040) (lf 10939990040))) (node (node (lf 33538124898341) (lf 9150485864056349065240) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125297806) (lf 1044957718224109576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147447) (lf 1062926485121597452) (lf 8121147447) (lf 8121147447)) (lf 107212987285534))) (node (node (node (lf 1122313) (lf 102264782405656) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 918821190502809630) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 950367284923760682) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 801730904363253796) (lf 3490077) (lf 3490077))) (node (node (lf 954862087049461892) (lf 16643981358) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216705591) (lf 1144026463994478632) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315726437) (lf 720657313366704136) (lf 7315726437) (lf 7315726437)) (node (lf 3375445) (lf 8707628904894762926116) (lf 3375445) (lf 3375445))) (node (node (lf 417827) (lf 9371657641756916432920) (lf 417827) (lf 417827)) (node (lf 119311039013001) (lf 1144050653250650158) (lf 119311039013001) (lf 119311039013001)) (node (lf 1957999) (lf 9002677717688710758412) (lf 1957999) (lf 1957999)) (node (lf 14228414548) (lf 846774590507515954) (lf 14228414548) (lf 14228414548))) (node (node (lf 61026049810447) (lf 1144001175226662940) (lf 61026049810447) (lf 61026049810447)) (node (lf 696403) (lf 950367282910494732) (lf 696403) (lf 696403)) (node (lf 8121131065) (lf 8707745985290935238668) (lf 8121131065) (lf 8121131065)) (lf 100066497314856)))) (node (node (node (node (lf 1138823) (lf 136352529055788) (lf 1138823) (lf 1138823)) (node (lf 31339638579237) (lf 112155286683676) (lf 31339638579237) (lf 31339638579237)) (node (lf 729111) (lf 950367283447365652) (lf 729111) (lf 729111)) (node (lf 16846250171) (lf 8781505941087655018510) (lf 16846250171) (lf 16846250171))) (node (node (lf 13624254603) (lf 16643981340) (lf 13624254603) (lf 13624254603)) (node (lf 94300641405253634983526424) (lf 9371765731446508404766) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6241820749) (lf 129757338239032) (lf 6241820749) (lf 6241820749)) (node (lf 3260715) (lf 855777398426681386) (lf 3260715) (lf 3260715))) (node (node (lf 10330573028832560988168) (lf 116560715481146) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819341473) (lf 1008905279020367916) (lf 12819341473) (lf 12819341473)) (node (lf 7047274535) (lf 8707601867903835865096) (lf 7047274535) (lf 7047274535)) (node (lf 3178857) (lf 8707718976887310499876) (lf 3178857) (lf 3178857))) (node (node (lf 88859811120685952352403462) (lf 810731499300438040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551661581) (lf 9150593966940080570422) (lf 59928551661581) (lf 59928551661581)) (node (lf 130857723298000) (lf 8560027917512914272268) (lf 130857723298000) (lf 130857723298000)) (node (lf 878304192119652376) (lf 1099008059235991608) (lf 878304192119652376) (lf 878304192119652376)))) (node (node (node (lf 2483134469) (lf 1144013272338382900) (lf 2483134469) (lf 2483134469)) (node (lf 64325524299813) (lf 1144014369366392860) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798002143725928598) (lf 1004393987374891044) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1040505) (lf 738671706507608084) (lf 1040505) (lf 1040505))) (node (node (lf 43433863667727) (lf 12080021544) (lf 43433863667727) (lf 43433863667727)) (node (lf 138001394393259) (lf 98959536521256) (lf 138001394393259) (lf 138001394393259)) (node (lf 2089183) (lf 1062965523690389572) (lf 2089183) (lf 2089183)) (node (lf 3277113) (lf 129753110380600) (lf 3277113) (lf 3277113))) (node (node (lf 12550627475) (lf 123159127523406) (lf 12550627475) (lf 12550627475)) (node (lf 125908377247941) (lf 1144024264971190316) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196222757367775272) (lf 7010609499510527197192) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3375485) (lf 7010609516003201613862) (lf 3375485) (lf 3375485))) (node (node (lf 57728185999369) (lf 7822239225953552613400) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132620) (lf 1004380791356112904) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 134706483601589) (lf 8560054939110678544396) (lf 134706483601589) (lf 134706483601589)) (node (lf 107214866432028) (lf 8781713136357328388164) (lf 107214866432028) (lf 107214866432028)))) (node (node (node (lf 1006706695) (lf 1144024269602144328) (lf 1006706695) (lf 1006706695)) (node (lf 846776247694688404) (lf 819741997224230942) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101272217) (lf 1004407181648838694) (lf 15101272217) (lf 15101272217)) (node (lf 3293455) (lf 855765297222058004) (lf 3293455) (lf 3293455))) (node (node (lf 83418980840614172431630340) (lf 14227767340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094124077) (lf 927841584031383592) (lf 4094124077) (lf 4094124077)) (node (lf 1876163) (lf 6936606350433440595976) (lf 1876163) (lf 1876163)) (node (lf 3408201) (lf 1099008062188847212) (lf 3408201) (lf 3408201))) (node (node (lf 8191210140627843104918) (lf 1008889885857382424) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 1116992771199516718) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 6051171644292049518604) (lf 16846282987) (lf 16846282987)) (node (lf 1335340) (lf 1098971775351849002) (lf 1335340) (lf 1335340))) (node (node (lf 59927477723179) (lf 9150539907251877609496) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412365) (lf 1004380791624548364) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130791) (lf 7231970430594467725324) (lf 16712130791) (lf 16712130791)) (lf 837759151492251678))) (node (node (node (lf 9740205152082650513412) (lf 116558433779736) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1107989974220161190) (lf 810734797835321374) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810587) (lf 1062972119015325738) (lf 1810587) (lf 1810587)) (node (lf 3440927) (lf 882795697656070180) (lf 3440927) (lf 3440927))) (node (node (lf 3691192343) (lf 109963242962996) (lf 3691192343) (lf 3691192343)) (node (lf 34638307647519) (lf 1117015860944044072) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693605) (lf 765699906710355976) (lf 7315693605) (lf 7315693605)) (node (lf 3490133) (lf 6936777502612443775012) (lf 3490133) (lf 3490133))) (node (node (lf 1466531) (lf 837753097467265048) (lf 1466531) (lf 1466531)) (node (lf 7969930299079227113608) (lf 9150404814656219037748) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114718443) (lf 801728703997820940) (lf 17114718443) (lf 17114718443)) (node (lf 16644333688) (lf 1098976173398360114) (lf 16644333688) (lf 16644333688))) (node (node (lf 61027123585039) (lf 102258474024988) (lf 61027123585039) (lf 61027123585039)) (node (lf 1728659) (lf 1071979316256817164) (lf 1728659) (lf 1728659)) (node (lf 136905775554793) (lf 9003074034455920082956) (lf 136905775554793) (lf 136905775554793)) (lf 123156241842216)))) (node (node (node (node (lf 1204363) (lf 102265520603182) (lf 1204363) (lf 1204363)) (node (lf 33538661834773) (lf 136347495284764) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827033) (lf 90170691575844) (lf 1827033) (lf 1827033)) (node (lf 892989) (lf 9003074035555431710734) (lf 892989) (lf 892989))) (node (node (lf 11476885643) (lf 10603577374) (lf 11476885643) (lf 11476885643)) (node (lf 34638710399019) (lf 9150422816960100646942) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241755165) (lf 1004407183125233724) (lf 6241755165) (lf 6241755165)) (node (lf 3227955) (lf 1062942981286101034) (lf 3227955) (lf 3227955))) (node (node (lf 720660063086346376) (lf 112163608428616) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 565315) (lf 900819985864507436) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 8560036922513145774088) (lf 16577798375) (lf 16577798375)) (node (lf 3342697) (lf 8781713118765142343716) (lf 3342697) (lf 3342697))) (node (node (lf 126455045701766) (lf 954846689523777560) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939107644646129676) (lf 9150503897146556252218) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443662515) (lf 6272640659568023879692) (lf 16443662515) (lf 16443662515)) (node (lf 1008913529116033048) (lf 8560172059089269456956) (lf 1008913529116033048) (lf 1008913529116033048)))) (node (node (node (lf 4630814725) (lf 927841589735833654) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025196665124454420) (lf 1116994970222805020) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8120901717) (lf 950362886474530852) (lf 8120901717) (lf 8120901717)) (node (lf 211114689232992) (lf 6567788569145960087572) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 113260302033034) (lf 13690830888) (lf 113260302033034) (lf 113260302033034)) (node (lf 102816351084699) (lf 102258474074152) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890896033) (lf 1099005866588143720) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506491) (lf 1062952876890751036) (lf 3506491) (lf 3506491))) (node (node (lf 33537050976269) (lf 136353669906516) (lf 33537050976269) (lf 33537050976269)) (node (lf 7822338331541218279556) (lf 1117005965339246636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712016101) (lf 8707709954294892953608) (lf 16712016101) (lf 16712016101)) (node (lf 3506557) (lf 8707709970787567370278) (lf 3506557) (lf 3506557))) (node (node (lf 90068884532266470469812234) (lf 7379535382582227583000) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028331806735) (lf 1004396184519131144) (lf 61028331806735) (lf 61028331806735)) (node (lf 134705544077493) (lf 6936777489418304241676) (lf 134705544077493) (lf 134705544077493)) (lf 123158389325852))) (node (node (node (lf 10134560903) (lf 1144037463741677664) (lf 10134560903) (lf 10134560903)) (node (lf 1098981675319459988) (lf 1008893184392364062) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9150593986187708924056) (lf 1071979318001647654) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3408153) (lf 7674692292762348781588) (lf 3408153) (lf 3408153))) (node (node (lf 99516071190661) (lf 12080021550) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094074909) (lf 1144014369366392872) (lf 4094074909) (lf 4094074909)) (node (lf 1892547) (lf 8707493781512778776584) (lf 1892547) (lf 1892547)) (node (lf 3457357) (lf 7010510435711887654948) (lf 3457357) (lf 3457357))) (node (node (lf 10805829785) (lf 6641539518842936737816) (lf 10805829785) (lf 10805829785)) (node (lf 57729796874249) (lf 1144016568389681198) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 7010402336126691033100) (lf 15772246187) (lf 15772246187)) (node (lf 13087703092) (lf 8707709972986590625834) (lf 13087703092) (lf 13087703092))) (node (node (lf 59926403915789) (lf 86864505847836) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448525) (lf 950350790235832332) (lf 14027448525) (lf 14027448525)) (node (lf 17114783975) (lf 8781496932788888633356) (lf 17114783975) (lf 17114783975)) (lf 918841536971112478))) (node (node (node (lf 110511187370119) (lf 10603446300) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339772813353) (lf 1008893184392413214) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 950362887414054962) (lf 1728715) (lf 1728715)) (node (lf 3178789) (lf 1071946882005975076) (lf 3178789) (lf 3178789))) (node (node (lf 10268893319) (lf 123157382692916) (lf 10268893319) (lf 10268893319)) (node (lf 11732696719070832541742) (lf 100059182383148) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 16443580645) (lf 855771899257929736) (lf 16443580645) (lf 16443580645)) (node (lf 3539287) (lf 855774093315080228) (lf 3539287) (lf 3539287))) (node (node (lf 88255274414891845003001860) (lf 1116976278524985368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560262142083443753096) (lf 7600977391653600460852) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17114718415) (lf 882793497290637324) (lf 17114718415) (lf 17114718415)) (node (lf 107212584484888) (lf 855787287454646328) (lf 107212584484888) (lf 107212584484888))) (node (node (lf 92487031319406406334308386) (lf 3087368220) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102762089264516544363790356) (lf 1004393985898496014) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905708437720) (lf 8707601871202370748430) (lf 136905708437720) (lf 136905708437720)) (lf 13086605356))))) (node (node (node (node (node (lf 155655) (lf 107214866432044) (lf 155655) (lf 155655)) (node (lf 6863008549520194945170) (lf 113254932512796) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134704470204565) (lf 1044957718626762766) (lf 134704470204565) (lf 134704470204565)) (node (lf 1040507) (lf 882783596854050830) (lf 1040507) (lf 1040507))) (node (node (lf 109961364447366) (lf 12214255644) (lf 109961364447366) (lf 109961364447366)) (node (lf 66524279136281) (lf 8264952079822667284510) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056347) (lf 116011093688376) (lf 2056347) (lf 2056347)) (node (lf 3326245) (lf 846768000148668454) (lf 3326245) (lf 3326245))) (node (node (lf 12282224791) (lf 112162400469046) (lf 12282224791) (lf 12282224791)) (node (lf 17114325175) (lf 139646432821292) (lf 17114325175) (lf 17114325175)) (node (lf 15906676901) (lf 1098966279136378888) (lf 15906676901) (lf 15906676901)) (node (lf 3539291) (lf 7010609514903689986084) (lf 3539291) (lf 3539291))) (node (node (lf 125355399856260) (lf 900803493190008856) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758980235) (lf 7527109351664846848054) (lf 13758980235) (lf 13758980235)) (node (lf 16040927441) (lf 1098966279404814348) (lf 16040927441) (lf 16040927441)) (node (lf 107212584615960) (lf 1071960072789655608) (lf 107212584615960) (lf 107212584615960)))) (node (node (node (lf 7158066364012550996100) (lf 819754099167117364) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538930286629) (lf 1116991671687872540) (lf 33538930286629) (lf 33538930286629)) (node (lf 2023635) (lf 122606956314666) (lf 2023635) (lf 2023635)) (node (lf 8523735103) (lf 87970862792724) (lf 8523735103) (lf 8523735103))) (node (node (lf 9463480452) (lf 112160789856286) (lf 9463480452) (lf 9463480452)) (node (lf 94905178115550791936065562) (lf 9150512888952648220702) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123160135106764) (lf 1062972120223285308) (lf 123160135106764) (lf 123160135106764)) (node (lf 3506485) (lf 1044932980823097394) (lf 3506485) (lf 3506485))) (node (node (lf 972865490711117960) (lf 139651399532616) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 46734412161093) (lf 1116992771199516716) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 6936777487219280986120) (lf 15503777959) (lf 15503777959)) (node (lf 3178869) (lf 6936777503711955402790) (lf 3178869) (lf 3178869))) (node (node (lf 57727112241189) (lf 7527082313574408159256) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510062301325) (lf 9372062984415078187066) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121131093) (lf 8560036924712169029644) (lf 8121131093) (lf 8121131093)) (node (lf 13086556188) (lf 8781695117560772362300) (lf 13086556188) (lf 13086556188)))) (node (node (node (lf 10000375941) (lf 900822190994817082) (lf 10000375941) (lf 10000375941)) (node (lf 99517816152213) (lf 1008922871206674460) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901657) (lf 1062972118612672548) (lf 8120901657) (lf 8120901657)) (node (lf 3318163) (lf 9002776801278559600660) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 376876) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 819754091852234792) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1013431976446263456) (lf 5239505895649074839560) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3547567) (lf 1062957274937262148) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020038557708) (lf 711652306021744664) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 5302198343) (lf 1144050653250650156) (lf 5302198343) (lf 5302198343)) (node (lf 1925227) (lf 8560226073697495678984) (lf 1925227) (lf 1925227)) (node (lf 3473791) (lf 801734195918815274) (lf 3473791) (lf 3473791))) (node (node (lf 128654337392778) (lf 9371783742546483036184) (lf 128654337392778) (lf 128654337392778)) (node (lf 100949364644899552838074382) (lf 1004406080123928584) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1103514964915290292) (lf 882782497342423052) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 89620801224734))) (node (node (node (lf 11208417415) (lf 10200924184) (lf 11208417415) (lf 11208417415)) (node (lf 34638307680295) (lf 819741997224263710) (lf 34638307680295) (lf 34638307680295)) (node (lf 614427) (lf 1004406082405629994) (lf 614427) (lf 614427)) (node (lf 3391773) (lf 9003074038853966594068) (lf 3391773) (lf 3391773))) (node (node (lf 954846693886673028) (lf 13825065006) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 1117002666804314152) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 6936615357632695353352) (lf 1990819) (lf 1990819)) (node (lf 3457359) (lf 6936741473815424745508) (lf 3457359) (lf 3457359))) (node (node (lf 303139) (lf 7822131139562495524888) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 1008922871206674478) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726093) (lf 6567707499954620760076) (lf 15906726093) (lf 15906726093)) (node (lf 13691543628) (lf 8707746001783609655338) (lf 13691543628) (lf 13691543628))) (node (node (lf 61026049810471) (lf 954849988058529820) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101206733) (lf 950362884863918092) (lf 15101206733) (lf 15101206733)) (node (lf 66528440393785) (lf 8781505939988143390732) (lf 66528440393785) (lf 66528440393785)) (lf 1144021518340046878)))) (node (node (node (node (lf 1204357) (lf 113262784528428) (lf 1204357) (lf 1204357)) (node (lf 8929061901273685835922) (lf 100059182383132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9002984002601856041108) (lf 950352989795991572) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114816747) (lf 8707709957593427836942) (lf 17114816747) (lf 17114816747))) (node (node (lf 9597722763) (lf 13825064988) (lf 9597722763) (lf 9597722763)) (node (lf 66524279021593) (lf 7822239229252087496734) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321741) (lf 127557509644344) (lf 6510321741) (lf 6510321741)) (node (lf 3326247) (lf 801734202898137130) (lf 3326247) (lf 3326247))) (node (node (lf 31337759285257) (lf 139650191573046) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200551866527) (lf 918833285130780716) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074085041038983332) (lf 6936714436824497684488) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3514795) (lf 8707709969688055742500) (lf 3514795) (lf 3514795))) (node (node (lf 30239724216359) (lf 1008889885857513496) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162629) (lf 8265060179407863906358) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941737) (lf 738667308461096972) (lf 1941737) (lf 1941737)) (node (lf 819744752580083736) (lf 1062953972912341048) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 2483101701) (lf 1008905283517022260) (lf 2483101701) (lf 2483101701)) (node (lf 64325255864357) (lf 918834384642424860) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023623) (lf 122608164274236) (lf 2023623) (lf 2023623)) (node (lf 1148555360443547838) (lf 1062937482922655764) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 112159649513604) (lf 139648580960286) (lf 112159649513604) (lf 112159649513604)) (node (lf 103916399648923) (lf 9371954882630858309662) (lf 103916399648923) (lf 103916399648923)) (node (lf 778271) (lf 1004417078864248894) (lf 778271) (lf 778271)) (node (lf 3506487) (lf 104464342564920) (lf 3506487) (lf 3506487))) (node (node (lf 10671579283) (lf 136353133035596) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115943859833552900) (lf 1008908577555300396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757368004648) (lf 936823494652919816) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3449251) (lf 936839987327336486) (lf 3449251) (lf 3449251))) (node (node (lf 31338833158153) (lf 9371756720948718764056) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132676) (lf 9150512912042392404040) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 112434528969722038816768052) (lf 7010528436916257636364) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 100066497314844) (lf 9002893917958615629886) (lf 100066497314844) (lf 100066497314844)))) (node (node (node (lf 13221666949) (lf 1008913531397734458) (lf 13221666949) (lf 13221666949)) (node (lf 134702859460773) (lf 1144050653250650140) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368537) (lf 122606687027238) (lf 14564368537) (lf 14564368537)) (node (lf 3326217) (lf 8707664924895688933396) (lf 3326217) (lf 3326217))) (node (node (lf 46731190542357) (lf 13422362668) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064504349) (lf 837769590141796392) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 6272523563778688778248) (lf 1892581) (lf 1892581)) (node (lf 3260741) (lf 1062977066146562152) (lf 3260741) (lf 3260741))) (node (node (lf 86441664369572064459407374) (lf 810731499300290584) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503843527) (lf 1116991671687872558) (lf 15503843527) (lf 15503843527)) (node (lf 16846266603) (lf 8707908112678497615880) (lf 16846266603) (lf 16846266603)) (node (lf 13087473688) (lf 882798990016839722) (lf 13087473688) (lf 13087473688))) (node (node (lf 24741897609229) (lf 7600977376260437671960) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 1062965519663857672) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523800631) (lf 1071933684510556172) (lf 8523800631) (lf 8523800631)) (lf 810737553727979550))) (node (node (node (lf 40134926082057) (lf 109961363914776) (lf 40134926082057) (lf 40134926082057)) (node (lf 93696104730989123407757334) (lf 927828389891768350) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810643) (lf 1044951123436044330) (lf 1810643) (lf 1810643)) (node (lf 3522845) (lf 90170691354660) (lf 3522845) (lf 3522845))) (node (node (lf 954862087250813060) (lf 17046683694) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638576082975) (lf 1008922871206674472) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047258181) (lf 666607515399782408) (lf 7047258181) (lf 7047258181)) (node (lf 3391829) (lf 8781415881189735350308) (lf 3391829) (lf 3391829))) (node (node (lf 1351843) (lf 83565971046424) (lf 1351843) (lf 1351843)) (node (lf 128107132035209) (lf 6863008549512073887796) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438094895) (lf 738678309214519308) (lf 69826438094895) (lf 69826438094895)) (node (lf 14228676692) (lf 855781789896474674) (lf 14228676692) (lf 14228676692))) (node (node (lf 34637770711055) (lf 3087335452) (lf 34637770711055) (lf 34637770711055)) (node (lf 1745107) (lf 1044957718492545036) (lf 1745107) (lf 1745107)) (node (lf 66528306077753) (lf 9002893890470824935436) (lf 66528306077753) (lf 66528306077753)) (lf 107214597963816)))) (node (node (node (node (lf 1204359) (lf 98966985670702) (lf 1204359) (lf 1204359)) (node (lf 31339638579221) (lf 113254932529180) (lf 31339638579221) (lf 31339638579221)) (node (lf 974871) (lf 1044951121959649300) (lf 974871) (lf 974871)) (node (lf 1144052310303654074) (lf 9002866869972572291086) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10403045515) (lf 17046683676) (lf 10403045515) (lf 10403045515)) (node (lf 11511308765289750265880) (lf 7379535385880762466334) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 761941) (lf 130856849883192) (lf 761941) (lf 761941)) (node (lf 3309867) (lf 882798996190953514) (lf 3309867) (lf 3309867))) (node (node (lf 88520954929301) (lf 123157785346106) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564833) (lf 1116991671687872556) (lf 1564833) (lf 1564833)) (node (lf 7449927719) (lf 6936723444023752441864) (lf 7449927719) (lf 7449927719)) (node (lf 3211625) (lf 8707745998485074772004) (lf 3211625) (lf 3211625))) (node (node (lf 127005875298439) (lf 819738698689396760) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344827939109294114947140) (lf 9371954895824997842998) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1990771) (lf 8707601870102859120652) (lf 1990771) (lf 1990771)) (node (lf 900809545872900120) (lf 8707718990081450033212) (lf 900809545872900120) (lf 900809545872900120)))) (node (node (node (lf 4630618117) (lf 837769597188259894) (lf 4630618117) (lf 4630618117)) (node (lf 64325524299797) (lf 900822184887795740) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777753) (lf 950352990869733412) (lf 1777753) (lf 1777753)) (node (lf 1040481) (lf 6936714443421567451156) (lf 1040481) (lf 1040481))) (node (node (lf 9961593105863866925062) (lf 12214255656) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105015911276715) (lf 102258474057768) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826975) (lf 1062977069569114216) (lf 1826975) (lf 1826975)) (node (lf 3359035) (lf 134151156957240) (lf 3359035) (lf 3359035))) (node (node (lf 12550627467) (lf 136353267253326) (lf 12550627467) (lf 12550627467)) (node (lf 117111747289221) (lf 927853678659469356) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196222757233557544) (lf 7231970428395444469768) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391869) (lf 7231970444888118886438) (lf 3391869) (lf 3391869))) (node (node (lf 32438747504683) (lf 8264961083723387158552) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854107422429315212) (lf 950340894362599432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905641205973) (lf 8707628891700623392780) (lf 136905641205973) (lf 136905641205973)) (node (lf 112163272884252) (lf 9003074085033454960744) (lf 112163272884252) (lf 112163272884252)))) (node (node (node (lf 2617319431) (lf 954875284275494988) (lf 2617319431) (lf 2617319431)) (node (lf 1098981675319574692) (lf 837756396002148382) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711885001) (lf 1044957720237375526) (lf 16711885001) (lf 16711885001)) (node (lf 3277077) (lf 936830091722686484) (lf 3277077) (lf 3277077))) (node (node (lf 83418980840616371454885892) (lf 15033172012) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094124061) (lf 954863182198259752) (lf 4094124061) (lf 4094124061)) (node (lf 1876131) (lf 7010393326728413020168) (lf 1876131) (lf 1876131)) (node (lf 3457353) (lf 6272640672762163413028) (lf 3457353) (lf 3457353))) (node (node (lf 8191210140627843104910) (lf 1116976278524887064) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874309) (lf 1144014369366392878) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 6272532573176966791180) (lf 16040943819) (lf 16040943819)) (node (lf 1597484) (lf 7010609518202224869418) (lf 1597484) (lf 1597484))) (node (node (lf 59926403964941) (lf 9371900836136794882072) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412361) (lf 950340894631034892) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130743) (lf 7674692288364302270476) (lf 16712130743) (lf 16712130743)) (lf 878304192522305566))) (node (node (node (lf 79791760605869319544422404) (lf 123155503644696) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1107989974220161174) (lf 819741997224280094) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827019) (lf 1071972721200316458) (lf 1827019) (lf 1827019)) (node (lf 3473695) (lf 936838893184614436) (lf 3473695) (lf 3473695))) (node (node (lf 3691241495) (lf 112162266251316) (lf 3691241495) (lf 3691241495)) (node (lf 69823216672815) (lf 1144037459110920232) (lf 69823216672815) (lf 69823216672815)) (node (lf 7852564549) (lf 801728703729385480) (lf 7852564549) (lf 7852564549)) (node (lf 3539285) (lf 7674647265562168016932) (lf 3539285) (lf 3539285))) (node (node (lf 1351717) (lf 918817891967893528) (lf 1351717) (lf 1351717)) (node (lf 8560226109437932765320) (lf 8264979113515059462196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943823) (lf 87970325921804) (lf 16040943823) (lf 16040943823)) (node (lf 16644595832) (lf 7010609522600271380530) (lf 16644595832) (lf 16644595832))) (node (node (lf 1466419) (lf 123151745089564) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1098994316951322636) (lf 1744981) (lf 1744981)) (node (lf 136905641238745) (lf 738678309348737038) (lf 136905641238745) (lf 136905641238745)) (lf 123158389325864)))) (node (node (node (node (lf 1335435) (lf 123156241842222) (lf 1335435) (lf 1335435)) (node (lf 64325524299827) (lf 139646432821276) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777863) (lf 116009483894820) (lf 1777863) (lf 1777863)) (node (lf 7852630077) (lf 738678309751390228) (lf 7852630077) (lf 7852630077))) (node (node (lf 13624500363) (lf 98966650126366) (lf 13624500363) (lf 13624500363)) (node (lf 33539064487979) (lf 9371783745845017919518) (lf 33539064487979) (lf 33539064487979)) (node (lf 761885) (lf 950367286131720252) (lf 761885) (lf 761885)) (node (lf 3277107) (lf 1071950180540858410) (lf 3277107) (lf 3277107))) (node (node (lf 7969714099905612644488) (lf 113263120072776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1614019) (lf 918834384642424876) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 8707610875103090622472) (lf 15638257863) (lf 15638257863)) (node (lf 3178861) (lf 9003074047650059616292) (lf 3178861) (lf 3178861))) (node (node (lf 1035927981061849222) (lf 1008889885857529880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114897932) (lf 8265096210403906191418) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846348531) (lf 747674507715854348) (lf 16846348531) (lf 16846348531)) (node (lf 1144021517937393688) (lf 8707746011679214305340) (lf 1144021517937393688) (lf 1144021517937393688)))) (node (node (node (lf 9463472261) (lf 954863187500105782) (lf 9463472261) (lf 9463472261)) (node (lf 93091568025198314593222676) (lf 1144016568389681180) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385241) (lf 1004406082002976804) (lf 5973385241) (lf 5973385241)) (node (lf 3162371) (lf 6936723450620822208532) (lf 3162371) (lf 3162371))) (node (node (lf 113260302033030) (lf 14227767336) (lf 113260302033030) (lf 113260302033030)) (node (lf 138001260109995) (lf 116553870065704) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709622460577) (lf 1071986467847127148) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522875) (lf 1071960076145508412) (lf 3522875) (lf 3522875))) (node (node (lf 10478020865789331144716) (lf 139652204838996) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8412634141899923931268) (lf 1008922871206674476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 8781496930589865377800) (lf 15638241481) (lf 15638241481)) (node (lf 3539325) (lf 8781496947082539794470) (lf 3539325) (lf 3539325))) (node (node (lf 90068884532267569981440010) (lf 7527109335172172431384) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 61028197556239) (lf 950357387037261832) (lf 61028197556239) (lf 61028197556239)) (node (lf 1117027414004498644) (lf 7674647252368028483596) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 139648916504604))) (node (node (node (lf 11208302727) (lf 10200776728) (lf 11208302727) (lf 11208302727)) (node (lf 1499191) (lf 1116979577059868702) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 950357389318963242) (lf 761931) (lf 761931)) (node (lf 3424537) (lf 8707709960891962720276) (lf 3424537) (lf 3424537))) (node (node (lf 117108257235077) (lf 12214255662) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094009373) (lf 954865381221548072) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 720654014831771656) (lf 1990891) (lf 1990891)) (node (lf 3490125) (lf 8560036937906308562980) (lf 3490125) (lf 3490125))) (node (node (lf 123705863954585) (lf 6715326495137909162008) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135754527527676485877828) (lf 1117002666804314158) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9224444023324234301610) (lf 8559928838321111941132) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 12215148598) (lf 8781496949281563050026) (lf 12215148598) (lf 12215148598))) (node (node (lf 59927477723149) (lf 819741997224149020) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027448521) (lf 950352989259120652) (lf 14027448521) (lf 14027448521)) (node (lf 17114783927) (lf 9002857861673805905932) (lf 17114783927) (lf 17114783927)) (lf 927831144039825438))) (node (node (node (lf 83572078723204) (lf 327708) (lf 83572078723204) (lf 83572078723204)) (node (lf 31339772813337) (lf 1144001175226794014) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 950367285460631602) (lf 2056403) (lf 2056403)) (node (lf 3195173) (lf 1098968479770247204) (lf 3195173) (lf 3195173))) (node (node (lf 12282175639) (lf 136351522422836) (lf 12282175639) (lf 12282175639)) (node (lf 12819325111) (lf 102258474074156) (lf 12819325111) (lf 12819325111)) (node (lf 15638241477) (lf 882793497022201864) (lf 15638241477) (lf 15638241477)) (node (lf 3359067) (lf 936838887815708708) (lf 3359067) (lf 3359067))) (node (node (lf 88255274414894044026257412) (lf 1143997876691861528) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663051) (lf 9150539922645040398388) (lf 1663051) (lf 1663051)) (node (lf 1144045712696983758) (lf 936836692819181580) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 734173610880778264) (lf 882808885621522488) (lf 734173610880778264) (lf 734173610880778264))) (node (node (lf 92487031301390908245950482) (lf 98959536521244) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632852) (lf 1004396184921784334) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1121531563521933528) (lf 6936723447322287325198) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 98966985670700))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109964249595948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8929061901273753084066) (lf 116553870049308) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9003002018649834406084) (lf 1062965520066510862) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007675) (lf 1044913185855307790) (lf 1007675) (lf 1007675))) (node (node (lf 109961364447364) (lf 12482723868) (lf 109961364447364) (lf 109961364447364)) (node (lf 31339638497305) (lf 9150395795362336374814) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956932425629850) (lf 122608163455032) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162407) (lf 855775199403425830) (lf 3162407) (lf 3162407))) (node (node (lf 12282159239) (lf 116560447045686) (lf 12282159239) (lf 12282159239)) (node (lf 17114325151) (lf 819754091852234796) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 6125057697579801018376) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 7231970443788607258660) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682161262724) (lf 918817891967926296) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772278987) (lf 8264979114614571089974) (lf 15772278987) (lf 15772278987)) (node (lf 1958121) (lf 6125057699778824273932) (lf 1958121) (lf 1958121)) (node (lf 89620398587928) (lf 1098981670956531768) (lf 89620398587928) (lf 89620398587928)))) (node (node (node (lf 1089541) (lf 837768497676632116) (lf 1089541) (lf 1089541)) (node (lf 33538930286613) (lf 1144013269854748700) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728663) (lf 122607493185586) (lf 1728663) (lf 1728663)) (node (lf 115457101795695841518534718) (lf 846764700808478740) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 112159649513604) (lf 116558836432926) (lf 112159649513604) (lf 112159649513604)) (node (lf 105016045559987) (lf 8265096195010743402526) (lf 105016045559987) (lf 105016045559987)) (node (lf 794719) (lf 1071979319478042684) (lf 794719) (lf 794719)) (node (lf 3522869) (lf 1062947379332612146) (lf 3522869) (lf 3522869))) (node (node (lf 2080612379) (lf 113263388508236) (lf 2080612379) (lf 2080612379)) (node (lf 97926681115943860034904130) (lf 1144014369366392876) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9076870068535266164902) (lf 7674647250169005228040) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277173) (lf 7010564480006927826982) (lf 3277173) (lf 3277173))) (node (node (lf 31338833174537) (lf 7822230218754297856024) (lf 31338833174537) (lf 31338833174537)) (node (lf 121509793800333) (lf 8265060189303468556360) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121131061) (lf 6567806579146423091212) (lf 8121131061) (lf 8121131061)) (node (lf 10939121692) (lf 9003056046445689634876) (lf 10939121692) (lf 10939121692)))) (node (node (node (lf 11074117765) (lf 954865386523361338) (lf 11074117765) (lf 11074117765)) (node (lf 134702322573477) (lf 1117009263874179100) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272277) (lf 1071979317867429924) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 801722101290909716) (lf 3350935) (lf 3350935))) (node (node (lf 12013707411) (lf 12080021548) (lf 12013707411) (lf 12013707411)) (node (lf 9224218816401005428890) (lf 837768490630152232) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 843877) (lf 720652915320127496) (lf 843877) (lf 843877)) (node (lf 3178821) (lf 1071964474192019524) (lf 3178821) (lf 3178821))) (node (node (lf 1302559) (lf 83565568294936) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 819754091852234798) (lf 13893181639) (lf 13893181639)) (node (lf 7315742763) (lf 8707800026287440527368) (lf 7315742763) (lf 7315742763)) (node (lf 3178881) (lf 6936777505910978658346) (lf 3178881) (lf 3178881))) (node (node (lf 1053944578863022218) (lf 7527172385566955733016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092566125297862) (lf 950373879711924232) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117027413064843444) (lf 936825693676175372) (lf 1117027413064843444) (lf 1117027413064843444)) (lf 107212987269150))) (node (node (node (lf 13356032135) (lf 98966247473176) (lf 13356032135) (lf 13356032135)) (node (lf 93694038668630720082395158) (lf 837756396002181150) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1007643) (lf 950363986388828202) (lf 1007643) (lf 1007643)) (node (lf 3440925) (lf 747687708834709540) (lf 3440925) (lf 3440925))) (node (node (lf 954862087250813074) (lf 14227767342) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638576148527) (lf 1008918473160097832) (lf 34638576148527) (lf 34638576148527)) (node (lf 8929278100447367282850) (lf 7674485120582419595272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244369) (lf 7010528450110397169700) (lf 3244369) (lf 3244369))) (node (node (lf 319523) (lf 8264852997332330070040) (lf 319523) (lf 319523)) (node (lf 119310502109321) (lf 1117015860944044078) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676941) (lf 666609714423037964) (lf 15906676941) (lf 15906676941)) (node (lf 13691805772) (lf 8707908131370195288106) (lf 13691805772) (lf 13691805772))) (node (node (lf 34637770743823) (lf 1008893184392282140) (lf 34637770743823) (lf 34637770743823)) (node (lf 15101206729) (lf 1004406080392364044) (lf 15101206729) (lf 15101206729)) (node (lf 8121147497) (lf 9002866868873060663308) (lf 8121147497) (lf 8121147497)) (lf 10939121704)))) (node (node (node (node (lf 1335429) (lf 116561319460908) (lf 1335429) (lf 1335429)) (node (lf 1482805) (lf 102258474074140) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 116008409301012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816699) (lf 8781496933888400261134) (lf 17114816699) (lf 17114816699))) (node (node (lf 10403029131) (lf 14227767324) (lf 10403029131) (lf 10403029131)) (node (lf 11511308765289750364200) (lf 8264961087021922041886) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 794717) (lf 127558314950712) (lf 794717) (lf 794717)) (node (lf 3162411) (lf 93469226237994) (lf 3162411) (lf 3162411))) (node (node (lf 10330573011789929414664) (lf 109963645616186) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1144019321196298398) (lf 927840484519739436) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892455) (lf 7674584199774221926408) (lf 1892455) (lf 1892455)) (node (lf 3309923) (lf 8781496945983028166692) (lf 3309923) (lf 3309923))) (node (node (lf 88859811084653856798556166) (lf 1116976278525018136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 9371864823832450269238) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941713) (lf 6936714439023520940044) (lf 1941713) (lf 1941713)) (node (lf 878301993096364056) (lf 1062957271447273528) (lf 878301993096364056) (lf 878301993096364056)))) (node (node (node (lf 4630585349) (lf 1008913530995081268) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864341) (lf 1008906378532012060) (lf 64325255864341) (lf 64325255864341)) (node (lf 1630359) (lf 129756533358700) (lf 1630359) (lf 1630359)) (node (lf 1148555359906676926) (lf 1098966279941685268) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 13691363460) (lf 360488) (lf 13691363460) (lf 13691363460)) (node (lf 138001394393267) (lf 9372062969021915398174) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 1062972120357503038) (lf 1843423) (lf 1843423)) (node (lf 3178809) (lf 107762877497400) (lf 3178809) (lf 3178809))) (node (node (lf 10671579275) (lf 139651667968076) (lf 10671579275) (lf 10671579275)) (node (lf 117111747322053) (lf 1116994970222805036) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282128667113555558440) (lf 1044909887320424456) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3187075) (lf 1044926379994841126) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999397) (lf 7379517368183718068248) (lf 57728185999397) (lf 57728185999397)) (node (lf 8117504253868195217548) (lf 950336496316022792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905641320661) (lf 7231889365801174908940) (lf 136905641320661) (lf 136905641320661)) (node (lf 107214597963804) (lf 9003056047545201262654) (lf 107214597963804) (lf 107214597963804)))) (node (node (node (lf 13221798021) (lf 1144021520219095098) (lf 13221798021) (lf 13221798021)) (node (lf 134702859460757) (lf 86864505929758) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272265) (lf 950362886608748582) (lf 15101272265) (lf 15101272265)) (node (lf 3178765) (lf 9002812830075578630164) (lf 3178765) (lf 3178765))) (node (node (lf 46732801155093) (lf 13690830892) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124085) (lf 900819985864507432) (lf 4094124085) (lf 4094124085)) (node (lf 1925349) (lf 6567671468958578475016) (lf 1925349) (lf 1925349)) (node (lf 3293509) (lf 1099005863165591656) (lf 3293509) (lf 3293509))) (node (node (lf 88521357615247) (lf 819738698689249304) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893165191) (lf 837769590141796398) (lf 13893165191) (lf 13893165191)) (node (lf 15906726091) (lf 9003074032256896827400) (lf 15906726091) (lf 15906726091)) (node (lf 1597468) (lf 1044928579018096682) (lf 1597468) (lf 1597468))) (node (node (lf 59926403964965) (lf 7822338305145354944536) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 1062972116733624328) (lf 1712209) (lf 1712209)) (node (lf 16712130803) (lf 1098955282677432332) (lf 16712130803) (lf 16712130803)) (lf 819744752982736926))) (node (node (node (lf 9740061028098481635332) (lf 112160387203096) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 105015642841255) (lf 1116979577059901470) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810635) (lf 1044957720505810986) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 846766900637040676) (lf 3359007) (lf 3359007))) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (node (lf 69823216705583) (lf 1117009263874179112) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047258149) (lf 7674512142180183867400) (lf 7047258149) (lf 7047258149)) (node (lf 3424597) (lf 9002776810074652622884) (lf 3424597) (lf 3424597))) (node (node (lf 1368227) (lf 810731499300388888) (lf 1368227) (lf 1368227)) (node (lf 128107668906121) (lf 7527091336166825705524) (lf 128107668906121) (lf 128107668906121)) (node (lf 13503584176538450182190) (lf 747685508469276684) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 15033720928) (lf 936846584397103154) (lf 15033720928) (lf 15033720928))) (node (node (lf 61027123585063) (lf 98959536488476) (lf 61027123585063) (lf 61027123585063)) (node (lf 1728707) (lf 1062965519932293132) (lf 1728707) (lf 1728707)) (node (lf 66528305946681) (lf 8707908114877520871436) (lf 66528305946681) (lf 66528305946681)) (lf 102265520603176)))) (node (node (node (node (lf 1335431) (lf 100066497314862) (lf 1335431) (lf 1335431)) (node (lf 64325255864371) (lf 116553870065692) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038938879508502) (lf 1062965520469164052) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 958573) (lf 8707745986390446866446) (lf 958573) (lf 958573))) (node (node (lf 11476787339) (lf 10603528222) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 7527109338470707314718) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 134148203896888) (lf 6241820701) (lf 6241820701)) (node (lf 3457325) (lf 936842191719497770) (lf 3457325) (lf 3457325))) (node (node (lf 84122774184073) (lf 136351925076026) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548449) (lf 1144013269854748716) (lf 1548449) (lf 1548449)) (node (lf 6912794663) (lf 7010510420318724866056) (lf 6912794663) (lf 6912794663)) (node (lf 3260777) (lf 8707908128071660404772) (lf 3260777) (lf 3260777))) (node (node (lf 100066766635142) (lf 837753097467314200) (lf 100066766635142) (lf 100066766635142)) (node (lf 100344237589254090412032012) (lf 9372062982216054931510) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852679219) (lf 8781388846397831544844) (lf 7852679219) (lf 7852679219)) (node (lf 927831143637172248) (lf 8781505966376422457404) (lf 927831143637172248) (lf 927831143637172248)))) (node (node (node (lf 2483200005) (lf 900819991971561526) (lf 2483200005) (lf 2483200005)) (node (lf 64324987297813) (lf 954865381221548060) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288981) (lf 1004396186398179364) (lf 6510288981) (lf 6510288981)) (node (lf 8523817057) (lf 7674584206371291693076) (lf 8523817057) (lf 8523817057))) (node (node (lf 86871016292486) (lf 12482723880) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015911211163) (lf 98959536537640) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 1062977070374420584) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 882808891795603516) (lf 3391803) (lf 3391803))) (node (node (lf 837756402512576650) (lf 139651802185806) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907840311429) (lf 1117004865827602476) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712016103) (lf 7674692286165279014920) (lf 16712016103) (lf 16712016103)) (node (lf 3416479) (lf 7674692302657953431590) (lf 3416479) (lf 3416479))) (node (node (lf 90067113590792198824411146) (lf 9150404799263056248856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898083468) (lf 1004392885984198664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905641205941) (lf 8781415867995595816972) (lf 136905641205941) (lf 136905641205941)) (lf 116561319460892))) (node (node (node (lf 2617368583) (lf 1008922877850550356) (lf 2617368583) (lf 2617368583)) (node (lf 1098981675319574676) (lf 900806791724859422) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14564270233) (lf 1062965521677123622) (lf 14564270233) (lf 14564270233)) (node (lf 3293461) (lf 1062930883168108564) (lf 3293461) (lf 3293461))) (node (node (lf 83418980840616371656237060) (lf 16643981356) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538661785629) (lf 1008906378532012072) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925351) (lf 7674476113383164837896) (lf 1925351) (lf 1925351)) (node (lf 3375437) (lf 747687701855387684) (lf 3375437) (lf 3375437))) (node (node (lf 8191210140627843072142) (lf 711652306692849688) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120437257) (lf 1008908577555300398) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 639588116658765836) (lf 16040943787) (lf 16040943787)) (node (lf 1597486) (lf 7231970447087142141994) (lf 1597486) (lf 1597486))) (node (node (lf 33538124849165) (lf 9150593950447406153752) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750395977) (lf 122606285062156) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783987) (lf 8560136003903971360780) (lf 17114783987) (lf 17114783987)) (lf 900809546275553310))) (node (node (node (lf 9740205152083657170950) (lf 136349643374616) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1107986125593821334) (lf 837756396002197534) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056415) (lf 1071979318270083114) (lf 2056415) (lf 2056415)) (node (lf 3490079) (lf 1044925284241702948) (lf 3490079) (lf 3490079))) (node (node (lf 10268893331) (lf 113261777895476) (lf 10268893331) (lf 10268893331)) (node (lf 69823216672799) (lf 1144050653250650152) (lf 69823216672799) (lf 69823216672799)) (node (lf 6778560549) (lf 87970057486344) (lf 6778560549) (lf 6778560549)) (node (lf 3359063) (lf 9002812838871671652388) (lf 3359063) (lf 3359063))) (node (node (lf 29140078370853) (lf 954846689523728408) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262138234951729288) (lf 9150422829054728552500) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17114718439) (lf 846764700271607820) (lf 17114718439) (lf 17114718439)) (node (lf 17046986878) (lf 9002857882564526833714) (lf 17046986878) (lf 17046986878))) (node (node (lf 32439284441139) (lf 136347495235612) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 122606285078542) (lf 64327135043605) (lf 64327135043605)) (node (lf 1121531563521933528) (lf 765699907113009166) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 136350381572136)))) (node (node (node (node (lf 1597579) (lf 123158389325870) (lf 1597579) (lf 1597579)) (node (lf 29140480991253) (lf 837768490630152220) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023641) (lf 90170691674148) (lf 2023641) (lf 2023641)) (node (lf 14020074998952721350716) (lf 747685509006147604) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1155085) (lf 100066161770526) (lf 1155085) (lf 1155085)) (node (lf 34638576115755) (lf 7600959365160463040542) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 1044951124644003900) (lf 15101305045) (lf 15101305045)) (node (lf 3309875) (lf 1098971778305130538) (lf 3309875) (lf 3309875))) (node (node (lf 972865490711134356) (lf 116561655005256) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1630403) (lf 927841584031383596) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 6936741458422261956616) (lf 15638257831) (lf 15638257831)) (node (lf 3162479) (lf 6936741474914936373286) (lf 3162479) (lf 3162479))) (node (node (lf 1035927981061849222) (lf 1116976278525034520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871693) (lf 9150539925943575281722) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315699) (lf 6936723446222775697420) (lf 16846315699) (lf 16846315699)) (node (lf 89620801110044) (lf 8560226102284798001212) (lf 89620801110044) (lf 89620801110044)))) (node (node (node (lf 10000343173) (lf 1008906383028650038) (lf 10000343173) (lf 10000343173)) (node (lf 103915996995749) (lf 1008918473160097820) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288921) (lf 1004407181514620964) (lf 6510288921) (lf 6510288921)) (node (lf 3187075) (lf 6567806583544469602324) (lf 3187075) (lf 3187075))) (node (node (lf 927828394254614662) (lf 15033172008) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7010609527555859234970) (lf 123151745138728) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1013431976714764496) (lf 1071986468652433516) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178813) (lf 1098981673909780540) (lf 3178813) (lf 3178813))) (node (node (lf 10478164998020038606868) (lf 136354475212896) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8412670170696942895236) (lf 1144030862041055276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899593) (lf 9002857859474782650376) (lf 136904835899593) (lf 136904835899593)) (node (lf 3383707) (lf 9002857875967457067046) (lf 3383707) (lf 3383707))) (node (node (lf 129205167022219) (lf 7822257240352062128152) (lf 129205167022219) (lf 129205167022219)) (node (lf 100949364644900102929465414) (lf 116007603994632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1117027414004498612) (lf 9002812825677532119052) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 139651063988252))) (node (node (node (lf 13355786375) (lf 86871619387416) (lf 13355786375) (lf 13355786375)) (node (lf 34638441930803) (lf 1144001175226744862) (lf 34638441930803) (lf 34638441930803)) (node (lf 1007709) (lf 116009885696042) (lf 1007709) (lf 1007709)) (node (lf 3473689) (lf 9002857866071852417044) (lf 3473689) (lf 3473689))) (node (node (lf 117110136316053) (lf 12482723886) (lf 117110136316053) (lf 117110136316053)) (node (lf 11658617006051033448476) (lf 1008908577555300392) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1925315) (lf 6124958618387998687240) (lf 1925315) (lf 1925315)) (node (lf 3359055) (lf 8707610890496253411364) (lf 3359055) (lf 3359055))) (node (node (lf 15100813471) (lf 6862900447727854010392) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485877768) (lf 1144024264971190318) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941613) (lf 8707502790911056789516) (lf 1941613) (lf 1941613)) (node (lf 13087719478) (lf 9002857878166480322602) (lf 13087719478) (lf 13087719478))) (node (node (lf 11068532865973856010252) (lf 837756396002066460) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15101206735) (lf 950357387305697292) (lf 15101206735) (lf 15101206735)) (node (lf 16577781943) (lf 7231979437793722482700) (lf 16577781943) (lf 16577781943)) (lf 954870333990141982))) (node (node (node (lf 900803497552822404) (lf 360476) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 66524279136309) (lf 6715425577628246376478) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728667) (lf 1044951123972915250) (lf 1728667) (lf 1728667)) (node (lf 3227941) (lf 765703206855852070) (lf 3227941) (lf 3227941))) (node (node (lf 10671546515) (lf 139650057355316) (lf 10671546515) (lf 10671546515)) (node (lf 12819325087) (lf 112155286683692) (lf 12819325087) (lf 12819325087)) (node (lf 15638241445) (lf 936836692550746120) (lf 15638241445) (lf 15638241445)) (node (lf 3391835) (lf 1044925280483213348) (lf 3391835) (lf 3391835))) (node (node (lf 125906229436549) (lf 810731499300421656) (lf 125906229436549) (lf 125906229436549)) (node (lf 5302231115) (lf 9150593965840568942644) (lf 5302231115) (lf 5302231115)) (node (lf 16040960233) (lf 1044923083876270092) (lf 16040960233) (lf 16040960233)) (node (lf 878288798956634136) (lf 936852081955274808) (lf 878288798956634136) (lf 878288798956634136))) (node (node (lf 102816619602099) (lf 100059182366748) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762974726246480931749908) (lf 122605076414478) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905708339416) (lf 7010510423617259749390) (lf 136905708339416) (lf 136905708339416)) (lf 107214463729708))))))
set_option maxRecDepth 524288 in
private def p24921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18fc32186990caa1c9c2b181fc8d370a142d645638b5a0a14069418182da011c0c040898a8e05a404483930ac51a1e28f8d448ac7158c0dc464782da3fc2320c72f0d0d0b7e0b6804f0a16061a137c4cb0c8e1c420ddcff51a4106562a6854f090d05fe2738025032a139c01285df020e09e2031c063041e05fa031cb3519de34b40b6806314d6350c0bf901b1ffe348416f8d410e4a0614004819b032e147c12e826f1a8a349c27680c303760a7469b824d1a960fdc2f685971fe607f20ddc0631ffe348416f8d4102da1c940c28009033614846a48549032e09bc693804719ae022412e901b02fe2cd46778b0d0e3a093434d8d370c82074434881ba85bf018c80d82df02fd1c9659a8cef0a12352c0318a6b09fe0dd48098d2d1a8a17b427484cd1ffe348480d817f1a8600e418d816d0332066c028806119ce022c804900f1a8209bc69380c30b2e001c2d687250c79402612e8b3519de14246a5806314d613fc1ba90131a5a35142f684e9203605fc16f8d4104de40227ffc16d202e061426684cf1ffd406e0bf816d02d205ac6908d27202e061426684cf033207fc0e150178012002c0cd84d70389403e14d829f201d05fe5358d4302da060c0bf8180a01f349c11f8d36a013349c2cb871d1fe716b434c87258e5e1c9216fcb3505be352c8078b0d84ae1afe18b8cfe85bf2cd46778d2d02da14240c281830016011c123824d19ae349c69b813b01860a6412f81f90d3218fc35f82df03ba07446a38d2113f715440e2406382da3fcc6a5850900c634dc12681828e3b030c0fc40a383c21c7469040639a32018c0518d21166a33bc5868cd7027627ec7f98d4b0a12401e0b690068d3b190c34e49fb82da350438e81c50aa2351c0ee89fa8e3b07bc0f6871c961b3fcc6a586518a1206de0b681b68c9f07142ab8d488147018c6a08d191fe6352c2848167166a33bc0b681e10536028c66b81b7808e0612051c13b0112074416f81b70d1e1afa031cff31a9634640b38b3519de34b48048d47202e34dc0318d2103a6406c0138047009e335c6a183b1027602242788393161a19440518d270c9e030c130829d0c7e1a640fc501b9fe6352c284901982da0612031cff31a96402480b8d370a1234640b681851a8e05b40058047009e071466b8d430762155c1c981dd00c6352280bcd470a1205b412681890016011c0278cd71a860ec41c98b0d03aa348415481c0a01340241888d36a013405c7f98d4b0a123464696816d0b1a35140d485f12032402469050199fe6352c2848d1902ce2cd46778d2d02da074466b80470312091c69380c304c20a740fc828f0d5f1a6439786aea02f3fcc6a585091a3234b42c685831a8a35240d4900d1a420794558500d82da40262a881c5200f002c0c24ff39a3240248038d2704ba34b41318d41201a05b411f8ff2a02b0c74027850b0679404e1fa83f71a86404618e804f0a160cfa804d0091a31403e11f900d8c3234da805c44b081940266968a6b1a8613d48048d450bda34b40d485130a5a1c5c32186b3051d195e06986458c8a195a804cb3519de29ac8038d2702da13fc0c28183008e08fc66b8d3702764022347c72f0d1d402669b8cd71a8616346a383b107260774501500782ce2cd46778d2d0186165c13081fd0d3218fc3928a6b1a8613d41fb90058bd616b259ac16d00962cd46a385050312092c1288d370c32352a1bdc16b035209841bd50039fde4006343863f0e2614b21bdc37b000a07f27ffc19b0026071259acffd166a092c69b4ffd80963fe60b68180876f108413c43b1876e11bc1d84b3584a22cd2328c035063609141238cef1a9604ec1fb80a3065a1944365c72b0d952cd630e8d4a95ff166c105417f809633bc0238cd7004e002c18d816d099e13a4282850902fe351c6a5839307ee0cb436386cb0c7e19043478651038a34840b48547011207540dd80a3052e04ec1718d3694d705b4027850b0309202618a8cfe80c72bfc40481e503e234846738063012e0702031c5571a92156c5e481bf15fe29ac7fe8d1903de350415a8d271ffe2c741858ff91672018c2b683c716693ffe1308d2c9ffb155c2ad8aff14d6135c4048ffb80c2066a7fcc309016d29ae6a48bc919ce0f2c0f98b351a8215b40598b39061a29aa0bec4f3006e05f27fbc55b013a071a7fac2ab1a6d1c766738d49012e155c0e245638ac61a3c397871c9fe70a9c7f8c205040e003426881889fdf05a402b81e3031d02f639f866e817702ec00980bc8b87166c12385c29fdb23f42d5893a9fd70154289818e9fd302742434fe78b3613ec2de4fe5895e12f43158481078d1b5639186d49fc712bc22884c09fc3024405241c9856a083426e81c89fbf15640e2459d8866121c2ce84e70c1a1782308c6130c22139a7eecfc302b23f6e097802486f7144c0c8437586f610741ba4fd9863a101428383408aab15542a984869faf115c09145358e6e1bb2299c535098e14ca7eac6ef0e5a199a7e9c6650e6e1c2a7e8c37f072d3f3e307862e87c312bc1f084a1097d3f361c083ac9f97183c2cf820a9f9319bc39f86589f8f116409142c182520b3415041258ab6121a08dc1250842046a15fc2c1090a0afa7e2c5110a9215c27e1c0ff025a05627e0c13102a53efe0fb826a9f7b03d40a54fbb811e024c2434fb9818e08227dbc045014d) (q (ReplayFast.packedGroup 6 0x54e25a815282ab12d40aa462d896618b2318c4b30c610c261849070a07f175c81f500f82de403a7fbc1711fed0f8622783e09f8712d47e150b38c1a182c2bb8bc7206a17e20acc4b502b10d261a48432a163052423283c0a15f00f403e4bc98bb62f22856c49f20b142ae11782371df142a62d78bc6a14f1adc33850a586c610ca851c10504e9428614080f31a5934de25784551a6d427e2e885fea12f127409482d5027d1cee2d590968dbb1cec38686dca13b168c2fc504f895e413a369c6d30db1426e07e8120a13317442fd85ff0b622f1a834c445093a41a284bc49d05b6422284ac4ad01e2052a825c16d209519b6362866ca12701b446650918baa17fa847c60905d60b021fdc3eb07f50d7e1a2835e99df125c677508d88b217ea845c16d04a942260688ceea10f17442fd46ab81a204fa0c2c255030a095a136c6730d5609b2842c0f102213ef625682f71f790c2e259830a830b012c0c25083895a0bcc7de46f38e1a1bca36fc73f0dbd420601e80a493f705c44fd507f87d610ec06885a9092e0ff2203c3ed080d1a1e1f68686a0fb108421885faa0f712cc2e8862ca0af10f482b5079831a09b283bc0cd027d41d624e80cb209a41ce7e48110a0d30fac0669068a0e312d4082813102b141be09482cd019604fa327c0d1092e16a4677427385fa12bc327427184e210c4139506d81fa113408f506b88e211cc16150698b4a0ff26a2c4b51a89419e24e84450b4a40ca82ec4af20b9419622b811ea0c709ac830c2a10d531aa435bc7370d6d417e1f5832507f1417622984c08def1cfc37b8416a0b7175c2ed84e6a0b312bc1f3844f097d1d163a286e58e461b9282bc0cd02213efe2e5827f1f7d41561428497019a414e2d28d2c858307dc16050518baa17ea827c4a107ca12fa826c0cb05b604fa825c4ff03053f0625a8fc0a09310a42188fc185fe3f027fac3ed1fe919e63628678a08f3aac75f822d1cdd1aae39686aa8cbb1cb432e50458b5634b2821c5d30b9e139a811c4b3060e054c242862ca043129c09584b90e121cfc07882ed204119be811866ea083183430584e6a07f0fc430585a0a0170fb4805440b87da128c205503d87da102a203c32f080d40ee1f68406a073031c1025037827e3f26332865a9567049c0788ab30295021e7e48110810b02140048086978f14ec5e350358b6216dc2735033819a33be1f58ceea06317fc27d85c4a05f12cc22884c50ba2130423885890c5540b60ff82bea05707fc16150298ae6409e2bb84e6a04b116408f50238e7e1c22810c66f0295407e25a8303020a054a59ac459166934b621e83eb1a59406e2ea8d4b88aa15042ff4d4783fe09d26a2c309020a3f02185c30b0c9d350e0958607095a03d40fb82e905421adc39b867102951cd639b87349a8307dc11c4d3787ce13121b0c3610ddb1bb4369c7370da5335e22c8cd68ddf1cb43774d2d87fa0444690c6ed0e6e196a68cc60f0ba2343e25983010c5933be1fe8ce78dde1cb4333813e99af056c07c811e979314643154bc78ba212cc29b84e70c1a15cc3154b3581fa047a586c3ed0b6a155427346778e1a19da332c7370cc92ad607e85dd04e92ace09f8ab18cde1cfc33148098ba21afe2dc8691889617ea343c4a3065e102233fc5250a4610ca327c60f0bba18b20cec16f0a4a06721cfc4e109ae01740cd42ad8cc219ea0ddc5010ad1028e40480a2815f026c24340a38146193c0dd8cd700c6343c5e38bc9015e34dc15582af055a34840e78d47073e02aa057c64f00c6343c0e58d210146193c0dd8cd702e6018c68782ab012234dc0ec89fb1a8d02ae055800b015d193e69680631a1e193c11286908c9f028c33f81ff1566028c33f81ff1a8234b40b980631a1e06840d78d191a8a403c6738d2d00c6343c0d08d1902e61a1c57c801303ce07cc3278d208cff22bc696817300c6343c0d081af1a32406c6a241b988b204820bec5510385028e6a08d2d02e6018c68780a3034206bc33f8d191a8a34848078ce703ce05f469b81b905362bf20becd2d00c6343c0d78d4502fa2c32051cd4102e6028c690869103720a6c55a40a382e635040518b350d231afc69b40a382e62ac40e081c30146004c26b819b1a3119fe696817300c6343c0d081af1a32351428f90208373018c6a18d0e82fb018c6878d4b1a5a05cc0b281a11a32147c8078ce7203e408469085470116079c0dc86910e5619fc0be8cef04820b8a810c1c10026066a80fc0631a1e073c0ed8d2119ae407604881c09a9734b40318d0f045608b467790091a95406e28f8198a01305cc80450138a0e16fa807c51f1ff51a1e696817300c6343c0d7868703353f9620e841f1fc94026063824915fd3fd624f840a9fe7025c0e24ff186360e4c19646cf8e0e1b3a0ddc0631a1e07340eb81ba8757190433d439f873e0eac2434fd9818e352602280e28adf18942b74b3580c6343c0eb81d9166a335a6a1c1d70396076466b8d21166b351c0488551038d0d2e1a5802486570c6c1fb832a961b16346a3419d80ce0672300c04d1fb117e62fc841f0c0118f609a81330049001e31e80068e4f059c13081fa86830c741d483408d330c6c27a83f7065906260b6804b04960622330c72f0d31192632486608e4b12041d94711863a0d02321c6cd0c7f1c8439345638186165c0b586c70d9a) (ReplayFast.packedGroup 6 0x204e33690969023033431c912d1022204c253849707d6177418583050c5a18c423886030902182c2bd8b2f167640a409490970cc6199c33286fd0dde1c2c1bf83fb09722cdc19183cf0ace0eb2850c8d90baa0c143168631090a15dc0b1810502b23fec13c480190fe20040668497213a2c8c5a0905381e60a148294b1996322c0a84ec63911ad2c660668497024e0bcc8ab480190fe262c0b180cd214220044018b271a3217441838b190c5a04a416a860b19de2f1c84e50a1819a03cc8a490a1228a4502850c0cd092e174418386310b0e22bc2fc85a3214145665e385f8a293346446c504580ba147c0cf4b17a292411458b5157a106436e39086710c32436a8aac00b00fd40c62ee83050c5a182c2289030a2a71144828514f91ae236468c914ea2a32364833827305aa232a8a7c127087a033424b84510baa17ec2ff85a309f60ff437586f5017a19b484a914105ca18b431887530eaa44728a6c5a3210d437621e80cd092e34642e8914d21ba17ea89fc8c911b2346489f88caa29b1bd433690971195452e02380a4a2932c5c13e8b26965b19b484b8b2ca28f0c0c1708131061207fc15f82c3012e3f7a8a2c6670cba415c14088aea287155c0e25141a12e2cc289fc2d505d21c8289ed0cd077d44ee13e8d2ca27309f408851378122071289ac3db079542be02e90aea26716342fc513180861c42897c5090b7944b631c8635168944ae0598148a25318e44c751278ba2352a892c48b0971448e2bd83c6a063177488f9031210d448631a90e7132234644c1511f8baa421c18285ff0c5a18c42db911d8a32410288dc62d0c62421c2ff860d0c16146427d84e6a233410431551178842107c17e8d46a22b011c0c344cb89961b3c19450df860a41043164b3d8256437a4c5d115131610fc59e5115887a10dc4c651138a060cf2888c453209d3ef60938fbca183049c0a5439d87f243041ce510f89263f4486083f8a21b181c37e510b8b8216ac06882db1cbd442626c85bea20f141c19c510581f60202881c08d0149440607e8122a1ff0d1c1e350fd824e04fa87dc37f0df916862e785a0a1f310c408f5033868a40ca87bc33f0a060eca87ac5ed1d653f361ed8fcca1e7174431550f18a161c42877c2531fce096a876c431024543ae07c8122a1d30ff429a870b0971439e174812b21692c362238b0ca1cb113c1f384c4a1c712847f150e181e60a1482b4361864a124c1b083faa1bf0bc484a50dd8b460ff286dc53507f9436621881529a4334841fe50d7892a033c2d583fca1ab0e6436d8668a1a70c3486750d180fe005407150cf8c1e18b2866c6e50ce9432e02280a48aeb176410085a088cb139c1c3c3870aea0f1a1cdc4650735432600d80e28e5b13642de46ed8dda0fe2371c6730dc61cb2863c5070e214316021833aa1870e0c243474588a212fa0bdc74502f5430636d86f08da70d743698394a17f14a42fe50bd8a0e0cf22e3c381078d17062e384d10b8142ee22884c4a1731bdc37550b1881e405412d50ab8bba18b2844c4fd06793486690810ea09b127c22384bea0670dfc0bd50218922424280bc1ff04e1038681d903d01c20cf27f8c42d0bfd3fae026833c9fbb13f419c4b0d893e1302559c03f0086102239fc10700bf017c2194737866640ea398c04b08191cbe2d78b0c8e5b12a4858472b88b24262391c49721111c862568ab28e3f125c8194563842e158a38ec4b51fb91c6e21f90208e1f1274826456f8a2215ba044c1d5011107260b981c88e1b08d4855417d82e205f2383c4f11fe11c160b5871c8d8b06ac7f5462782e2405a0e1c16f038507f60b581fc83f705ac0fd41f982d607e20c7c167031d064e0b38192837b05a40de432986360ca2193c31b064d0cb618d832c878312a41e043fd87d60ff21fcc3eb07f10ffe1f583fe829b12b40a64149895a05221e2c4ab0c4d0f0e25483c4877f12a41e1417b89520efa0b2c16502f51af636286bc8d4f1b1435346ff8e1a1bfa335c70d0cd51ac639586b08d931cc4364467d8e6219f236dc7230db51a5e39186968df31cb437c46fb8e6e1bea36cc7370db11bf639f86fc8d6b1cfc35a46c38d861c6a368c6c30da11ba638386e88ca71c1c329464b8e0e192a360c7210d811ace39086b28cab1c8432a40078e5e001a381c72f0e3d132e38784ca88d31c1423447018e0211a237fc70308d11bf637e84688df71bfc23444178df6105a37cc6f9082d42de289819182ce064285ac0f5029712b40a55091887e12e625384b8880f11242518406979312cc5e4507188b2424281cc17320711a6601c86989fe705c47f94ffb82de3fea2e1c5090b852bfe0b98afe9fbf05c47ef4fcf89663f3a7e5c1731f95061e0b6818686730c7419c433f863a0cfa2d0c3f10b41060e0b68182833f05bc0cf41c182e20702261c4af0985130625784c0897f12bc25f419b82de066a0ccc16f0331065e0b78196881f0fb4207440987da1022206c3ed08190e26190838886770c7419d433d863a0cf21e4c4b10791131625784c486a30c7c1a84d2782e2070a0e3c171038d07160b881c4879712c41e543c789620f1a1e6c4b1079918ae259862a8c5f12cc31740a38146349a105c173041508360b9820c841305cc104420582e60812103c173040d3ee60b98fb89f8f03f47e34157896a055a0a8c4b502a1))) (q (ReplayFast.packedGroup 6 0x470e61e861b188947060cc81970a3e01745e551bf80ba065a5e7c61b179d46f602e8cc38a3e066a655ccc31956185c6524c938c36324a661c61b0c32330a8ddcc510c3631628dcc63713e946de8db8a5f05e62b6a8dbc2f905ea294a8d3c4b3234e46dc17c82ed15c546de25984b514be0bbc52a51b595e618d457b51a193f218d44fa43ab875646828d9cc310c3630b28d8c19b0032139a8d7c05d235b14840cd51ab896212d405d51a180ae07c48d04caf8c3632ba8d4c2e916b5469e25984b5234b2aec56182f1149d468e639861b18c9468628a818ea31712cc4764a89896612d45444f47896212cc2ab85210af93cbe25884b30aae14642be4efd8bfe17ec29b90349deb230c31a88be9dd714bc770c6c30d193b762908ffa9cc311642ff4e55844e08ac788441585de0be4533426981a23982133c269082a099a725c06700c20f22723c5511fe5086e10d8e4704623bc210dc21b043238ca135c27d04d538de30382e9093a049c85a86710cca1adc39a81410546075430f4d2f88a6058408f45798b3608221cec39d1caa3bf410f8f6e873b0e74725822b1de90e7610982151c6d0d362bc834d078d010e1b484fd00860cfa062c43907390256062809500491c9e2cb8726867b010c27e83690679346e144827f051625c2688cd1b1dfe3b740d38d109a3734bc0d081ad1a3534be69781a31e5d36ee007801d0149369e2ab91369b17362c6dd8f4703ae369a6ddc1cb039a36ea6c5cee11de607446c54db584b6031c1064d8f9b6a3bac6d581cf1b1d3bae0ea918a9b6b376478681cd1eb536566ca81d103ae3baa6cacdb5039636528cfc00b003603928cec009002a03920a7c14f012a02da056c01f002202b28cdd19b233a3d840e88de2a33b074c0ee8daca3373e547aa81d51ba146662829018a1d310dc87451978be237028cac15b02a519be21b866ea32714240c15191910e02844884b758b522dd28c7cd71039635b28c6c0a11209462e0ed8ee4965f2c540fb8b2e94e70ba41738a729e9b0fdc7a651899f76432a8c3c43b0e452dd683f80d10dea1a9c11e4b4b969606d45ba51858aae349a8c1c1cf1c593a1e173818d1d0d460613d818d1d0545fe0da82ed1d253ab675682131ce14526543914915212dfe5bf8ba103ee2e4a8bec0f320e710fc839517b803603aa8bccfbb1fb602928bbd17722f23bdc1178e30a2f308b41158e4ea2ef3dcc72382371de1193e21d864ea2eb14140c14461808a03aa0a2c49b0142050a09ec13d08c2051222ec45d097145ce31786310bb64102231c4630df145c6025840ea2df012c0278408a2db14042df5169888e127c81d9169207945ae0988162a2d30134071516788e211cc162468788921a1a8b2c44906f105ee17a817a9fb70114024840882f715b41a2837f02f60f12081c0ff02ae05540818fdaa2c7416c318516185e638528afc08d0171343e3078d0ea2bb1b0c342515b89020eb28abc2ff02620b0a8a8c421085e0dda8a7c9c505d226e26a1c2cf1a8503fe09680ff02a545260fb8a9a949718cc525514585fe055211cd07f01a20b340fb8238a28314bc890c0730c961c62839c0cb092241cc8374d2d9a5a448487346f3819e1bca89fc3df0af60f1c240862e826704cc104513d81e603c453f513b8b562dca89cc0f5068a0bcc887512d81e603c44ee50d9a1b21304894c41f0842408a86cc47308e20c1c86c9125860e18b2581c4a1160534b607a8d2c8d7b1af420b4783819e1e0a890c6770d59443e059913d029939862d58e60873b124c192839c9f7f18e45474d2d85d23efa379c4951a5908e63798238a1bb11c431650db8de61aa2859c6330c722e8a850c04b20ab14240c34a8994ee29d653a82f905de2a2253aca7505e22d3a53bca9d05d60bdc53b4a9d85e60b9c17a8a9c810f03c404390948e230134388451b8a3a146c219505389160ff24e4c437087a10e44e45031864a0fea6a0c2c31fbe0afa59bc00b03892cb621e90d70ac21bbc39c861e8f0712543c14b19864a443a58bc3df09851bce37986a496070f9426146a9859e3502135c0f303ee0bac2e6908f0d5209aa4c6c129093a0b540a0427384e6234a4c5c5411a9617e421685b706f244c41b844a7819644e2139c863094e057c43f827313162634581863314dd2c0e066849701e22c0c69688d7051a22ba581c5a511ad26368a985d50b46352c4578899087a033424b80f1212634824c5c899024e10f406684971306436c84a498385ee0be457d4273819a125c4c182731316453c53887c50f8e40c2139c983131a0334538906904e61bd44098a66931b260c093915093172d145378273165e0b5439082ed1605260e4c5898308a2263458b8a710f8a1f1c84c4b17819a125c89f498d819a125c4c68a650f06298a4c6c0cd092e03c486e8b169317033424b898b20a629924c5c8c901e241524c1cb2514de10f458c49598cd61aea337c66f224903b61458e5881cf03b400680e6894f1e14253480188aa15041b847858c6a23523c1c0f30b5644ea253c98b10fe20044c6899122521e143c1849707d634642e889830252181c39d897f2132352c20e898510220c1c4ac84a7060a44844c044a7894e19c405e86fb0e120df425c83cf07aa448c4c448118ba218b485986309003262c43f8801214203344088b41168641a41858b2d0de9) (q (ReplayFast.packedGroup 6 0xf32388c5030e2131be02e808098d314242df4c618966183c7f482c498b740f422490b098b305b41294c55836a0a8a08ecab30239314e004800b016d314686683c0988f3da47d581cb1e39311618f83ef086530fe26784d70a8530f620f90f88df705cc0b782768ddb016401e808086bb0fac24986fa80f31bb41ae407780ee000403c4c398256443261bc25b04a6166c1064c33892640c2616c16f236130268c888ca8de716ac37944a781e6129a1b0c43906c11c9e10b87268917122c8744a77845e395253aca750c4229da601c49121f92f9e2598be688f3141c23c4c0181f246525fec0411ff12fee228908697f310f486b4707806a1c1a5f6c0f917d912c622384b097ef057c86c4bf384a242825f8c16116192fb60ad8fc08bb7176c2eb9041205218ba5f4c25b04a6166c2de4be787de0c7c22c85d10865206617482ed10312f8e223849f20752f5e25084c097a717447304bd1863a138c269844d081240ec06f85be8c2b18542434bcba2ee39641098e38978b00442699018977745447eb4bb782ea363c0ec8d9497670adc2434b458be23ba259dc66d028529c625983ef063e17745384b319bda17a46f44b2786420c7c8914801863a0c7c4004b01825211da54ec44b08112a2622c83ef063e1754538c0fd086529868108fd320dd19be337814a91bf1164843471f8122071a2a9c611058512c624f840888f3101419f4477887a1c7a23ac5190aa6139a235c4510ba2446a20ac8d1016623121a0c0490a060d0214dc91905d22432100c47508f211dc23582e5058a12c48e691ab02de10a42158275040210548d38a6117660a6c6308c37035a31540d78bbb18de0e7c27c91b0853711e423b82e5058a469c0f38a7100ba066c28f8a890536237a544cc87194206bc61e4a71976e29c40e58bc5035a321a538cc3d03a616346224a6188ea11e423b846b05ca0b148d384b1239a10a42158275082a2c141238a61203214146554a61808e01045308a71151206cc64381d117c52a265d881d1178929c65f681d1194129865dd8c6f03663182258c4b3096a2a248d48be7153a0bb45c4447588ea298418a84b1096a02ec5fb4a61896212d405d8c0288eb29c4235847514c22c040f58bfd18d1298623a8a7108d6160c62a91a303c62c9c0e98c5114c230f2593c58318b229846224b0198ee329c0e881cb03a62fcc62391dd197d11d6538846b160211dc23a8429095e106c8e485fb0bfe14dc27d85b10b1a31542ae918b238618d40b6881f09cd2c06214841b0b0e17fc8e44a7188d6231405884b1085212cc20d8a71160207ac5fd8c61164e17fc63785f1167615b45a24b278a3e2c140cd88af186e01740d68bba960331dc0f18c5b16022c146238bd1115d2c1628f84ff203200240cd4b01992a12c421484b5083632e42ff85f1167602cc5374a718b06161c4578b0114e2078c63081a918dd2c0661991af176d29c68dd8a61896212cc290819b0afa00248ed446b88d6298472385510b06349c0e28bcb0026002c048919914e230fc64d8c0319622fa40eb8b0103e2065c6294b018b0632c42588b010776163c6564a7194c2154423581c5001646640488e47082a29c45828bf903ae2f4a582ca610b0615440e2809108d6002c8cc841514e22c140f98b26960b2fcc0eb8c4694e3160c7238c01194e2c145934a618852106c53091ab14e2300458291c90bfe3cbc6538b278c4a462a582c1f303da329c7a38c5094e346ac530846b0c36302453881f303da32fc7a38c5894e3105421484b308360b748e485ff1e5e32fc3128a1c94c311ac6578c9a9307155c7f94415896612d420a8a61160a260c1788bcb15f9105625984b5164e29c45eb8bcb08292c9e25982f905da0bcc5988bcb164d2f9e25984b523522a745448a9297b309141614bd7896612d45388a6105ea29925e7c1c11a4e002c8ed446b862a2f3c235817d0aa2071400982fd032d2f3e2358fff23862f5c4578c93238206b417e8bcf073e349a5ebc46b1ffe30b2235d1b308d615440e2800b187246645eb88ae97832f045f38bd903b22fc2235c171203a0ad4214841b08d617fc8eb8c7288d711ac04881c509ba133c0b8901d056a106c0c285bd1fb640640b8901d056a31ce12980451fc1319604889fa985b30b461881d91841315662a8c65039e329262ac1cb03b231ca626c55d09cd14b6288852c8d8b059c3624c4189ae071261cc58d233230ce61c8c331882068462a4c33835206bc6194c39989a323c0d28c38a3bb011c8cc51db899e40628ecc0910381475e27f81b697af2f5c61081d718590ab61568164a3ab093c2fd51d3825642528e7c4ff22bb010480c4bc1a39e076c0eb8ca4976f2edc5e08c388a5b14b48ae8164a3a31c0c3894bc1978206c464751cf987a07746224c4b8c6e2242044c4f10111301602e819e97ff14840cc4bfd862a30925e8cc95035e06b465c91bd17a12ece5ff8bf9035e06b460291bd17652fee5fd81f103ca2ff25fdcbfb03d6312a8e6c429085609e28e5c061032d46a625984b5151229f48d48b549f8b0eec7e251c9896612bc815d02b16d22dae31c8b6aa05718d43198b66979711e423b902a976f2edc0d981ad18812ede5e581af176d471e01f8080a363147c8d84bcf979e2f128e2c05d033547068e191c11927324c64351c1835e06840d691c12375) (ReplayFast.packedGroup 6 0xd34032845a869b18d449e812d0eda1dac4478491069a426422d434d883e0d346a5845b8c7224ea1a6c41d10e618d449e84b7025a244c3b6876b123e116c40888e7060e229c38d83d523ed09ae0408120825b04b413585d51226423c45381050606223c13c8aff10e623e480d891f093a385449c8a61079e0f5c1ea892912620e04725834d0335423e473826b025a175447c891305da0b3c839887301fa11648468e610a6e14ec2e2859b04ee066c004801500ba03ac0905073911e12748f64aff8baa03f48468e6104f209d429b819b002a2bfa70ac5d522a611442ff853b0b8a166c6f4426b825a23e4489893b04d6229c2e085a70c6624f41828ca10af6239c49880bb05da3852096d073114e04b449d826b8c7224e45fb8633127904b61359073114e03e40ad806508b24094091893d007e03ac0968151241a18d449c83df242d41ce483891305d203d4095826b11f2223c696814b127619c403286b7211e24f2135c90711f2244c1358d43114d09ae483887311f2244c44780f304fa41cc135893917ee24f262ac12905a23152915c60705a63152914c60705aa04a415050c3a186139a6a3c5d51a8d019e033819aa44f162425f522588a2427a911cbc70c1643ca8fbc3d71262448c494406588b21db43b58bd311be13ec0328907223e437c26c85c480cb09745e988df09f6346448984590eda1dac2e884b30e562f1c29b88f923d622f4032859b23ee239a088c0f3050a0442910c9290cca43a290fc427083204826f6c56709cd2ace24f8ab31bd9487627c85f889970c6c265521b8ba218c2626c3ef07e211ec23e8c4c867f13f419f5219871a0d5c194521788a61312321c3f70656190c2d652159bea39c40f38e68a4270eec1ec4065833a067c0328432a4232b0431c8abe87570eac0b24d958026002c0404d8f8c7218cc4a046958026002c03e46539b1e36540ee81d31b1107f62cb81fc816b02d43298694a41f13bc0b2434b8342059203dc4570696009403d8372a26b1bac61950538a6a0324829505d82c24172882c11f220a046a069c0d3226a0cb2124c2491f71483600a801b01712cee59d86f4949b18d4526520b8c7229ea904c30d0262433c7e7843113060562903c15b01f21744811520589fe061a5c0c6330c722e02901c097038148061f983ed01d547fe64685eb1975047622680dd023947f609580f505d205327e0c2511f8147ee029802900e547e627686c506521b243444f77a0fe0344788c6f50cda04f25ecc24b17b13bde2ac81c68433086477b8f77044a3dca10cc2191e22084c7c342198422086478151f784f606340fb8f22a2370c142ee844b223547d61e383cb069e02da8f9c013033516fe2e28a9d0b7d38ce71982231e0547c673e8e1d07ee39ca8f7c5591a4d47b60658720a3d70fb41f885c4a0f3172c1419078a3d300a42758393237b0d6419450099ca239641198e32966b116407e8fc7166a17548389051201246f413b455b8ab60712897d12f04ad479e7e5862c9bd309c426c85d91bd147960838274a3c70334390453f81fa175437d45398a7e14e482047378b6a1cda40bc17302de09c440b473788961cda829c43720a530ce21c8c32a2f30fb48bc498b88aa262a71bc2dd1c6d05ee2e6817aa1bf177486f4d21887a34821c1c3830ab9478612391df8b3617127f8c41d1fe1473630790f2a39316ac47b51c3819e122a153c2a704f1470628085c4a3770fcc1f88208a367112c20551b18032007c18f80b7079146ae29d85f8a25f44bc129473f8e7e020262cc17318b144d632a86cc8e130e0489a4335866a102222ec6c90e290f0633a80bd0dca1c2422e83c0a35317741828630a2470e041ed912295a30a341428ad0a16b0bcc09390b4a1db107c87651a7819a0ff28d1c00f0042038a8cac2d121d1462e81e840f089240522edc5db0c5945460e78e90a21b00b4279816488f3013423c4a2d864a28b2884c17302e20afa83cc0f505e641e2136c0f505e6420c0c6826ca1fb011407250f986fe30e287bd0a7054543c687b83aea1d3126c05081408caf1c1406186568dff16ec199840e8d3f1bfc35d46578cae1a7a86cc061016d435e58b857b07be11bc23883c7085a18aa819c3d1206543366968a2e9c2b02cc70a50c7819233ba85ec0f10de5404e2049013207942c6192843b09260fe21c4c389090d0d262ef8348a157140c19c43898c1e3184162855b07113e667cc83931ba93fd6212862a9fcb111c7fa434b863e0d2a58bc57b07be2c5c7f284be97d3096c2808be8a143135427285bea11301b40895031899a4422118cf8704623c0a10dc21b1df23dac10f8e50a03b134c27185be8c2b19fc0cf45e189b6138c2f08c448687138c26f83210c2902c61a180b09fd3013c8784fdb86fe0d14380c6f90e013f0602581869b6b36d412a4f47818e082a797d01517c539560cb819900ca19fa6f6c4471fea42f42584de98336019413a4cbf83ea0a9265cc365211132c628581889203133c26e85be85370a6c17882f7120132be18290aa995732ac7594cad899e13742de4cab9c5a0434681410184e209e4080820a994f431c1ba4ca18bba18c264dc59b18d130e62568c38992b325417882f916ad32565d182ed16d1324e28085bc991f0c047e74c8785da474a1dbc41f076d31de180831898e70c1418c40b18162)))) (q (q (ReplayFast.packedGroup 6 0x46c714404f889201ac02789cf17923a446558e9f17e6388408d924f1c5304ec086885c9957273c747804f139e163474c85ed24892f267f48e950b1a3a64282806b03122f24710811b1d1e3a7c1fb810d0bda274a4e7c04f0b1a14142248fe900d6074465589cf1d6e3b2476181891c52046c757810d0bda21da655c58d179249149238eb89793141492949cf809e14142248cb1139e38bc71285eb2489273e035923d02363ad42e1c10d030f21bc050885c809f11247f4924d0b86013c125818703aa3b4c762923d1c59061e035811b1d36388474f8e8f1d2a04341c983f7139d013e22485c32096013c2858ffd00d6046c5e4404fa09649340358189030e046c0278bc9979207547108e9f1d323a3c08685ed045e26aa5e4c11b21ea3b4c6558ec51c5a0fdc4e945c3a49a01ac5f985c3049a48ec825804f023649545e481d519563acc7168ea7042a26aa5e4c06b02363a6c7108e8f1d2a3a340868393042a2692224c44917924914928924d049a412c92ad25503aa3a642f88e8ea4ab3b342f88eb2a4a314249289253849a2402928c58d24a2491e2f8924e979314242dc8182920324042b4444988922f249269245089648e48ccc5051963012c80c4bc9889232c492280a102da112c5e4849f0e9e118c49c909e996324b42258bc9093e24ac31a9087125d2f268c58cb120751126224804b1792491c8cc924ca4a33a640e88eb8a49f3a3c0e88eaaa48f062427f850521e92f260ea8bc91d3e062427f92468893462c2388448a1eb3b4c87a8ecca49b2f2474d81d11d752f260ee81d51d2111267f285e31b1e492c27f8bc914d611242a1524ba4923ad42f88ecea49317ac2f48eb0a48f3a3c2f68e98a48b24b40508892a48709348c952418a0a15a291fc4dd0ad148f61fb80648b3f167c105523b849a415291cca6b081944fe0b0913ea46f403c2fc46df8dbe30ca8b8c04f22e114761f6844b086609e42ff851d1ff548d62ee8278a46711f48795231831a1fa2917c0cd07f548b61778c548dbf1bac36f9032a443125c8d351f78b7246ca8f3c45102be1312224c449081946f60af8b0ca1a717448695161817a4302839c5f9211a14a48394b198882169458c514588e218ba89fc2e118ed429e853922a8c130bbc2b6860907890de622a8378a23f447c17682ef14bd447e52a82f915c53f062848fc1057e459c123859b05be16fa88bc17302de09c2887c1ef0c4a2b0a85fc4ed2379423e098860f061a0b12800c4c90321063e800818e8dcb128c19783ac8527085c1494675928618d449f4463912218d444a43c38cea1b9433984ad068a02cc23183c2a0f3175422c90710bf613ec8ef5073987a43b4064806b06c1402600b801d0171351e5548d469fdb03f413c8123023e01748e34fc7950e2aa62d385ab15513856368864d00e1351e2d28a8280bf03ec02f4d219fda2d3e2d280648dab0a7c0f08265169d197e2ea86be86bf0d14254844307d6033424b8d21021e168c32c865f0dee1b542e490bf06bd34de33684168e7f3f1c07e9025007e175422984af1fc634dc236873e927b0c2c49dd1ef230a18aa49cc587244524c6006820c923f3a140d38cf8917b17c445e4907835a069c76c470d9e6e06847844231a0121c3411848f984663bc210ec21d0431239e4738217045a3bca473cef904423daa45ec5eb1f4d229e18285dd23ce2ad2447ce6109f6237a355c4970d551abe2c2922285270a4c35781fc8e2f1acc38b48738556082a356c15f228918de2ea827480cb116c47c891f1276019459e893d0602169c2e08d0f085a0c2c4838639127244fc5fb88e7126202ec45380b322c1116e032845b06022cf449e445b80ca0b8418c863710e6019448f893b08b624e40af888f114e049c59e893d0616343c48385c9050a1ab445e4b3d923e18cc49d445b923e116a31bc065123e24ec5f688a7117a223c0938637127a0c2c68789070b920a0c356c26d11cd18de03282e10d5a18dc18c46ad917a01945f688a7123e24ec17e830111ce241c49e90790d5a19dc59e4637923e24ec0b086371271154e17e8d4701fa405c2ea81ff222e0b8482883190bfe16dc8b5851f0aa52cf67de888e9253133428f85c50bf9247e1a6893900ca346431a893c869b223c1a6815f114e0584439891f11f2019468c893d05b641cc17c88e6869b223c22884c1094224a448f88f905b6019468c893d0c0a0d34469491f80ca346449e82e1111e114482788e71252247c0af8161114e21cc09382f9212a19c433288d315ff0b74874491fa09e24a444784c511a602ac2c780a112270b7436ec5611bb104b61a2910e80cb223c0328939025a24ec319893d17ee229c489860711a61b74229887311ce1dae1768c87214e315236ec0651272413c469892901421584055849d1226019449c812d127618cc49e8bf7114e04ac169860721d2198c33680bd0e7a439c30f89070bd617a41828ca11b9215fc6e5412d91a6019449c812d12261db43b58451111e1b740af88a7123e24f45fd911f0b4638dc483491f80ca24e436e816110e6057c4538913111e04a422888d305a62cf4338904f24411b760328939111e244c22888d305a6181c26084a112520d36055856101423604469888f08a2130425089290142158426283cf093a0f7c2c589310bf20dfc2d183990dba187a032c635127a) (q (ReplayFast.packedGroup 6 0x475c80c84011ae2012c12683931c423a7c037869880e7000c734809500962fcc7fc8e9f049601ca04ac03519e6000c7348a6b1d2a0d6401784f10abe388404a84011ae247a403791931d3e38846798e8f0236043411789a280df093474f83f700dd02565358e9509e2011c3288ff91d3e0fdc195806f00e71874748406f847e3a342b18e8e806b000c73491cf1d3213ac020855f17fa4574284850b1d3e3a541d584011ae208fc12580348007073c0ed8d7100de33cc01e8c250abe063c02881750892025410780c1000600ec01b817901aa38841278241015602940ca8e8d0026006c2cb816500e617b46ca8353080e0d9c29980e50e26042c08b86410cc20a4c1bd825d0c2a39fa0b2c3691b29030604a820f02ea11240e781db1ae201bc679803d184a13cc2af818f03fa3884052801302ca3a646ca869506de030408b851b0d9e1a0c1a5819b1cfd05962af8051012a073c0fe8e21049e06540ed8d7100de33cc01e80a5041e05d422484f3035e17b40b286850d8614cc1a98d9483fb025410781750892073c0378cf303b635c4279855f019214b434286c303fa01cc0d7840506a60ab4297447980260292202c03d0757365405241fd89e6073c0ed8d7100de33cc0ba8449012a083c29686830d9e00f406080810dda01746fb8e7f03420eac2c38e9c8183073c0378cf309e605d42af835306d20db42748e97071a0ca2054c03d010a1a541a98369015213a41c58328812b05d422481cf03b635c40378cf3007a13cc2af818f00a2030404a8037045607f474b840508f213a41c6852d0d061b3c196832907ea0d4c1aa85c11d3217d488280848a5b00f40b2834b035e39fc74c904500ba42bc07e808106de047a23cc22b006e11e40b2834b035e39fc74c9045215e41b40214479845600f4612867b0cc202ac05282e3074e3eec1888297055e3a4c746825f0e0910162af861703290ab62878513238a39fa0fec095006e00f4612818f00a205d40fe8195015602941c583a3074a006c7dd84e907ee1a642b18e8d055e167a0fec03d012a08ac01b8c25031e014405580a507460e947dd859905c616fc1888297055e13ec7498e8d00e6097c0d782ad0e0903060e781db1ae201bc679803d184a13cc2af818f00a205d405580a50716006c07580e307ea128c0858fbb01820e8c274803b065a0b8c366831120ba183c15786b31d263a3412f821317020a42060c1cf03b635c40378cf3007a157c05280ab070a1b946ca406f839e076c6b884f30abe05d4035802d00de13a422481ad018214b4710804503fa3a5c90c86cf0d0602ac052816500360e1411680eb075a100c74f41fd808a02ac052838b074a006c07580e307ea1134196812320761b3c07e86830af205941098e8c818305d422481ad0abe01bc274802d039e076c6b884f3041e443434186cf24323a5c2d690bf0b223a62037c55f039e180403780c1012a043474740c18abe01440e781db1ae218040378049005a01ac279817508f2059433d86810c7e11240608e9f049e1012060c661021603041208e8d03fa0fd40728645803602920fec5972009030608580e701c60fd406080c71d1a165c34d81fc80df073c0ed8d71009200b403584f30abe1914710806f08f3083c2028195045a3a3a202c049080a11e407580e701ee3f5a322c1cf03b635c42798645041e14b2322c049005a01be03781648c0306b4747406f8d06192c300806e8a5b05d4296460180a6440c6fb45ad871602aa296c449021a08ac0d680c900d6046c4b744e981aa39ca224ce6d039e3a3a03ac6d10c9a01d2200d24d1aee35c40e98d80873f39a473c81d31cdd065674f81cf1da5063e61181cf185d035676281cf1d2902568c18e2080e73a640e78ecc80a301440ec915080a33a6c0e58eba8067144c0c74031806201440e685c3005233cc0ed8e9b006601cc74f8e8f0bd608b489988fc80e7140448085690b1a160c2a68e991d3a43cc1888e8f1d260e7c0d7910f1cfd00ce0188051039a076c74d8033041e163474c84ef1d1e160c0d785f10a5a3a72018c0290062493404a8041239e2ff48ae923b14d6083c125823f09d201cc0ea8e9f1d2a00d67108e8d1d1e0fdc01a85630e0d01ce7628ed31c5a3a9c75990f5006a01ca04acd0303aa33ca018c0290a0a457467981d119f233dc0c48ceb006229ac0c18cfd041e093411f8d0519ea13d42f5807387ee165c06185630b5a0cb439480a10c8a0352028c5c31cd2075473c80510b1a39da028c1d51cf2160c73685f1009f39ec1888e7103d21894475921b11d900a6027844903aa073473c858d1cee163c73a8e6d06b6308460e80290be206cc29987150e321b24325807300ee47ec0288055021a37d47338e1d02de1804739831d0a0601343888569012a10040ca460180520e3c85f444980d6180471084491d1d18060278e6903b63a6c03589cf0c023a542c6858f1d320dd474b835917930e3c48d49cf9d3e013c73481db1d363a3c2f5858d0bf249122e1c5c31cd2075c74845c383a20734737404f809e49342828cb1139e0744027806b1c4e493c224c11b0b85013e4e7804f089232ac5e491330a0a09342b48e2989ba17125e4d24303aa38b47f48ec5247a3b4a4e7c9cf179232ae1258ffc9793273c2248fe91d2a3884921923d1d3d273e92685051962493c748806b1c42) (ReplayFast.packedGroup 6 0x32ba046c63311b1022e8c991711ff1021e24b91e280ef03345884075824e03c483a4073824e021a038c41120c5016e2d79028807311c48794035819e032c503402b891a12e2003c8c911a61e0c46340038abe000c01a81d5000e01cc1cf84491ce600ac6b68049184230742a3910300e20b8c02d8e75052e0c443498e71242a1b0405580a5074e3eec1578e6b04be0bec3128e7b0b0e39dc3198038809f022c0f583bb016a06f2015c20f000600d40ea80731ada001c73980490892157c1cf8c21183a013c2f180ab014a0e9c7dd83111ce217c42f58e771cfa13f40b282430b32093c2de8cf11cd638741fa810d0056097c14f8656809f01cc001803503aa35b422480071ce601c473a804f1cee00e627580491842307488180ab014a37d41d38013003600740478fbb007233c403b80751b2a39ec1a9851103d614ac8e88fc480ef144c0d4900280eb46b47334039871613ac18e8c21183a0d6c0d980390a66399c38c864b0dd201dc90983d90216043473d83b91c3a14842aa80e50afa0ccc820404f800600d4039855f073e07546b680071ce601d4024831d1842307427e80ab014a0e9c00e8fbb03fa09642cc8475009d01d6121808c80e7001c01a81d500e629ac6bd80472476185c7644073800e00d40e98a6b1d6d01c61d180aa80df144429787130c82079436240398a2606ac2978ee11fdd001e0038073000600e42248e7700de387408680751cce403c6fa80710127014c01784f106ae385490c40759c3a043401784f100aa069c2c88e7506ae01d490c40718b2239d2037c073000600e473b8035000e07546b68045220637d432280ab014a024c2c88053005e13c4191855f1cea0eb41ab921909461b44072864d021601c202dcdf501160b8c18880d48073001c039806f006a075402d8d7f0072092c0c04039808e48ec7678eb1005e01ac1918e2b0236043411783f700723a9411f924b052500e61fb84f10071016e003802f00de13c401a81d509fe06248eb8d751ac6412c086820f049a08fc6c28d7307ee00e6061856101a5001e039806f006a07540038039198e475c6804039a39e01046bf8eb124762ff4767824b047e38ac04a8ea4800f000c01a81d51ada33c401e9103000601cc73b80350a8e13c403781d51ada10141b68e75071a0d4c01e84491836307c191831b02d237d404580a901de016c03e810b022e03f407b8e1d208a00e4733832900ae078c36386cd0d1e001c32a81bd01860a5c7358205048608341078e7d23e2165406b8643099626342f285ef0a2e34da0cac03d0d2a0292054c073000639dc01a854709e201bc0ea8d6d080a0dbc60e8363184210cc28d8df506da39d401e855f0b0e39ec1dd81eb052a387461e81950072399c05485150d8e1c0c2b842958abe02ac052801b01261b9407581fd849e023630b8e7c80e701bc191803503aa000c046835306b20d5403981fd1ada33c402283aa83fb092c5f9804b17fa331c67f80ab014a0e9400d80eb01c6113481d4073811a0d641a9806f006a075400180731c3a33ac7128d6300822ff432880850102441411f8e2f187a017407d84591c4617b470f82770352098456c4073811a0d641a9803503aa000c0398d6d080a33c2039c08d06b20c8c01a81d500e6464c0fe83f703fa14a45fe8cc719ee17b411782950bf22df214ac40f094602aa149c9ab2016269a0fecbfd1a0901ce046835906a601bc01a81d5049a01cc68281fd1b0901ce046835906a600d40ea807319ee35d40fec041075501ce1fb806f047e00e4046835906a613c401a81d500e635cc2b18561065901ce2f683f7008e025467a8081010a441402e80fb204a11340398e80812b0fdc01c84f10ac616b4196408d80de00d404a808c832b0174857819f010203f4832409583aa06540fe80951ff22ff40c18009198e13340cd8d6f018306ac0604095841e092c1268d631b0a02546ba41fd832a1944294924b0bf223aa0cac52903aa06d40ca81810ca20b8492585f9122d02562f68094832b06541888d78832b07840f481e71ade360c76e8d50831f06ac741408d806a07540018d6d01560e2c04640d5a42a0a5c0de408d8abe01bc2948003006a07546b680d51cce023427885470622112473892150be2063c05280130336143c290852b1cf61c4c381856e831f00240138045007a065c1948e1d19e20974366810d03661acc14a408d811a018405c8edd0b260f6c05540d58006144c0ca818f19e206ac06a418f800600d473681d51ada00f428981a9031e3fbc8818df4832b144c001803503aa35b403784f1004e00e470e80ab014a440c1c5801b1bea11240d48fef0d121a3436486c3064e14c41fa85ed01d6093c73e418f89e23baa0bcc03d2205035602a912109e214ba060c51306b213c477586c480df157c001839f080201bc01a4095807213c404a86430d9e132438c852a80e706a4577406f83a6194430b8ebe806b3a3c0398e9509e200d41a980031cd2157c06a8e9f018201bc7fc81830096010427f8e2119e62eec74c822f036604344b740c18abe000c734803506a601cc74a84f1018203568c9850900de4064023840081833a4430e8e9e812b00e4195406f80de092c01c8e2080e7000c5358e6880df092c1268e211d3e01bc1954035806a33cc0018e690abe29ac74a84f1005e01cc74c84ff2096))) (q (q (ReplayFast.packedGroup 6 0x1bac1ca861707f114c60fb8e488a5b0f9c40043d38a361d9a015c3d30055146e228904e852b0c74008802309620a545f145178b7205ea288c49f17a105ee226817a89d307dc7b9439fa2ee2f2c10a821f1e050146028839e899701b467644c98baa12d40828c44891b10e42d587228913169405444658922298222dc445051601d220ad16f24090ee631c885a8757028449743999b9e0d9e2f88df086bf14248f0407789520dfc37e807686a7168c839432d814222020c2d08b0309080e31a8b6a82cf059c28a826e83131764101827482f7037c20640ef81be47da046cead1d4501de36b839880d70f7c2624007800e01dc04640078312235c077845100d6413c0478007065a42ec26083cf07be11cc302901f118a0d4c4c38985131205ec4c0435381f20544812812300b2471a196c15f01dd001e1a9810b01de1144827808f00d60cb413991e708e60f3c1ef88c5203e001c5018a01140a27fc302817a800f03bc1ef83cf08a2413c04788cd01de11441b388c901e6001c468835f08b50d4e8de80ee8313235c0c48898865b03bc260905d04e506260c480ef08a2413c467418981de0e2c047806b09560624196886302c2417459e887f119a42ec39f848907d6049c21c83df1192181446885cd01ea3f6a196c18901de0e2c047806b095611440858273217613041ef8b3d10fe233424488d10c0a0fac066812706fe1bf489a418981de01ac5f8887f10c60cb40b288c702d316e41d585f8811f114482c83e70a82352c24f85f9085a0ee203cc3df217501de077808f00f215ec03b816108c9023e077808f02c205a4466408f81de4394466407981de2fdc44c8353011e03bc5fb807908a605845f8904f00ca233c0c4832501761054702407991a20d142648441011e03bc5fb807904e621fc431904d00ea03c41e783e5118e233c1bf84cb091a17242e585e71a1e232446583051942231405d84150b0a0bb470844cb81de41341f288cf079e21fc24e8447093e1324220808f099640ec64b83230c2e17a436944cb8ea61d5443f808f0b7616cc08990291192323c46582e905aa32241898c82891b12b437c84150dc501e62568345099211040778b0d1606218c03288cf01e20fac24985a500f242c42f390b880ef15ec03b41898312431408d408f81de22bc2468b0d21ca2c0c26485f10bd60a0c04791a908ca2c8458d8b1d08922c7a047c8af091a132414180ef0b12130c04788c88993188403588d6891b03bc457862100d60584139904d0b1246a42468b250502263a246d1a911920a14431407781de2c5c03b8465962e0f7c23884c5083e18aa224c49900f110462f885eb1c310f668b79054877f125c83b43b986e20de4283913086db10b42e7846480f310e419283d1068a01e2035c06b11b203bc0b090bb17a64174238858521e501ae077845100d642ec260847111b2174487983618b0a17fa054c12708ed01ae077827300d616e40af88d91a321d543a988c71132232c88d8d43119101ae0778bfb08a217e42948a0b20fa22bc1d58b3f0152058482e8d2f2176048c25080c9079e01ac1b68b3906c22cca054cb3f01de11444c88273217613041e784a1167202a40b48b32875741347f28be3009a0f9465c414b824e300c558814a874f173c8464125824a0b221d2ced7043e3c8a124c59b04910e76238855c86f73a240d78e6686df03f48e2812286d3174c29b85fe86cf01b445743639f92043a077c0ef0f0a2362196c2f911890cae13e917c8417082c13a4329807e434211cc5a904fe08e217dc0e71ca50ab601790be81df2354077909c82270c14650857721bd03be0778113055a0bec18383278b0e486a17dc7c50f8e24e2156c5d10bfe112c13991291131044e077811310c60c1490d81470ba2352c2c3857b115e021484985ff082a02ec225827319b9044e077811305ca486c43181470ba2352c2bd8587115e2ffc0429093017610546748ce30352337a089cd1901de218c08991d31195044e07788d510c603c489386730cba10fc457909302260a0446442958b72038a149c0190046042462242678b56033c5fc827d21b5097e1828278849b174422a85390bfd092e5e385fe83fb346417141bd920e3452096c25d031a09ec0fb81fd1e4503be46a863911ae03bc3a9812c81df1744903908d08b2346400c84db14e22f9c3fd87c7100a20640cf880301de352c09588af100e06340de85b9101e19bc1e783d5164e20320dec803100a1ffc17181bc825b174484685a3111e481c22c8bd31a32092c18282e50e5608fc6a58bc70d5e22bc0fe91930ad615ec2d7859b025a29945338a6d14c629a41ea824c825b04b45838afb163e2c6c59080b3068a0f541df839d20a61b82096c12d15fa2cac5848b29031a09ec1ea8f2c825b04b46a18b0f07aa2c2a096c12b01ea093457c8b0f025a2c2a126c1f704f63dba125c5d124364474316423f8ba2488c730423785e605920fec4b317fe48cc72a41bd83ee0b3c79282072072191c2cd8e3d1db208dc79f40d3831a034a0c4c04d067505a6872905900ef127c139403580ee00d44fe4165893a0b6c8f64155a0c2099a081c67721cd035e0ab81550862121489240d58332472c0cb84db0012040a069c2e71e4d030e1ee90fe816b049c39d40a980da03341b0409589f616f426c854280ef032c03b408f88e2) (ReplayFast.packedGroup 6 0x2da10ec2310bde29dc71a822d1cbd086610e88e70431087610e85328bdf08c453b8225045238e22f3c2b91765138e27183570d961b9c90945e19bb63c3c0ed8fa88b5b031c07243b98772207c2d68639104116b60118321063e007c00c85ad104615ec1e6921b060e02da2d6c3b90c6a207a1dcc02307be0ee42d645d980460f7c1dcc15f077116ce2d290b08b5b008c1ef90d7104642ec31988208b2b00bc8fc4111888a044206bc30701ad156e07e92348a5b10f49174511888e2aca278c5dd1279138e278921889b7174444744c9887a48821dcc3210771027604e855a8933128c39b445f964e008a1e9cffb09ae3fca0bfd11702fd0f0609a8c60877346c401143a98ba6147c730439785da429a1a6d24324710d0602483410752459488943359dfe17a4781426582ee342c77f81ab1dad087e2518334840b099477841c7899e38a20aececb07263b0207fcd671ad6085c6b240ed881a1292071cac901a718d456540bf843e1262053c45902b643aa039c0ff040a3a8a038c2cd03ee0ba409580f504fa47b4039845f00e100e60cc80d28047029c01183b90b660c0418584db0072051c3b4801f00320e5c42080bf033e207c05982f31bfe06343fa402389c6134c05385e3004616f428880390e9e1da41e0834d209a0f3c3a6876706fe1d8c3ab8345016631442d64023869a0c745f1874f0b66029c008802301c60584076863310b244fc68780eb187903b605380390b661d3c071831d01da10ec0b081270b4a1cec764832502ba4444415415d82c21d3c2d982e11d7e0b741e0880a81db10ec093873b105244fc319885281c71d8c07183c10ecd038e18e8be3169e0194008831d17c6008c07283251cc603343a6403981c600e40538751072e21345fb8633109d038e0e383970f7605743cd8751014e178c00884e30046134c07188570b7a03942d280cd20d21bd432490e11082451c076882e81c70e5c0ae81c7014e1d442f1831d0022008c17f84c9203a0f4c0718633081e107c86e885a89931d440538397038e0bfc09882e10c66216c3078594838f17643a8415d8ea22fb43a88397014e00e442684b508a605742f181c708e64172204d03b04a210221e9c31d0022008c071901d08190e5e31c80a686bb16946f9434d889e0c74008831f003243941f3837302c201f2053c0390ed21dd42f084c9014e1f5468c87e50f42146c29683d30fb61f6430282950fbe04e42b687ca852b2fc414a4139a0661b8436c849b06fe12a419286df06ba04e41cb40a7814e16cc3ba8d190ef1029e2d9834d014e11cc2388317062a165626f801f038a0b12053c4c9069a004400f84a1014e18843b485950ada1d5a2cac4df09a6179c2b485948bcf137c26d857c8b2b0c747688ec71b060e4c3b343d388a20c74008831f00320f3c85d81610b2a1d9c1e88762869b1dd4264905d052a0d343a784c90eea1da41e9905d0e9a10f40788497024e0fac254837f0bce19c47de90c10ebe454c2d191a70dd6188c37e45e78c0a0d722f2c79d21a61e4a2f0c4c900721d842ecc01f003202e42cf44c989921dc22dfc45506ed13263ba85b31a3213222d9c0390ec116b607881272255167e09886ac80ff15b417a8e12807300e403f877487df124483b43958cd6425a0e3c395015b0c1c600407f80fe18e43b8407f80fe05845f88b0321ca02b40e38064872b407c2cf41c7a0ba11cc0b092170ed20f3c1f7875106fe0e543b140ad97e21ed442888550252110416a85a5218e05842298011220901fe03f83c10022007c053829709be134c18b81c7203215a42b1875480ff0a5c00884df0046007c00c8b0321ca2c3407280ad00fe071c3b6874d005203343a7402999d6358c0148006815b2c0c05643b98c660ee22cfc0f90bc1166e1bf83d1093643a405090d48b33128c5e8459580fa0dca2c5c4b117e62f8a1e0c0110642007c250904f07c20f9422380a521e100e62c580390ef104de00880230b2a202407140398ed204dc01c83c08b2b1744259831d08961024238862d224a0c1414943c18ba20c7400880230e9a1dc43a7843f02520f0489284710b2a1d6c071873b153a01922cac2d5025210fc4048065019a33bc84b85a30cca421c385845520420f543b143c18e9a1dc43a885d1087e352c3ab8763190e02cc1a283d507810e7e1cf9177042e0884719458b826e18d43b84039807204dc3b884c98c6a1de201cc011003e029414b84df038e2f4c2648039178a15c60038563976e194a01cc31d0642137c26985690b1615fc01c83ae8aab2f4c18883268993132418b829700220064171824f187a046c73085478a820202264d07d0bf20c5c2644539885217ea299c2190a6623e44734533843208a447344c988b2004400c85410102048a24cc22b1d4111a631a87be826f04dc82e84a10ece1da409b816120ba11cc1f78469095e2a243a8812b06fe12a4303835d0ce2439c3af446997e20d321f7c01f003203e405c8150826f0a540328769026e0f4c1f7874f0c0e124c1f5837f095204a4066881308d10fbe1bf829508a212a43cc877b0efe04a45fb84c90c0e1e743c7835d0b9a1d043048788826f1da409b829506fe14b43b1806506870f441ca41378ece12840a38451095e0a5c1f78023003e04dc14a874f0e9a01941a182d5229a02a21cac49907d60c9421c8c390dae)) (q (ReplayFast.packedGroup 6 0x1f4c315895e859f00e415082cf00ca032c16d849d0c1e120430184710b562fe43c191c301521bd437783cf0cda1ce409e861f013e157c1c883b3152e1a245c242cf8c0618e416d849d0c1e120423882cf0b56034421b83fd09161cec37a86ef079e049c3368739027a187c04f855f07220ecc54b8b9b240e26f2167c60b0c1e2e7c42488470c5626fa150c60f11e10a4e172846a84cf1e4441a816505e6206a126c6830b6a17da08ac60f122d00e6307803904ce04544a88a390c1e1ecc3d8860b0c7218ac51d411584ce182c30784850526045410382cf015a11d41508459049a1eb43d3812d0f4511d63d78d430f410a8623a82a10c72350c4f44475949243344f342cf80720a4c1338953022a253c31c8955059e486c1838d4312890b3e08a8039129e0a4c4a582e703ee183c3058207059e18a41b0c2e31ee9045601c885d060a04541b043b9860a0d8633e91a88527099c5118685007225343d587a9049904563058293022a1ea43d5862b022a099c3428a22854328c431c8a2e822b0a4c1508d43022a099c11fc8930c72224208ac60b08e2237c5e984fb0b8a045411f84750a7e1eb211fc47111be182c5e984fb0b8a045418286290f5a08fa150c485052602b4133860b13ce1e7c3d086390c5627a2149c03910b9099e01c847120ba2172126c60b0c5500e644180390ba2042c305860f08e212cc12683b9059e0a841038267060e0d847f1845106260a4c2ff84c70f5a2f1a263c27d098d0d86517827d03ee0c447b542678072486c1508039110609341dc85d108e212cc133845106c212fa133c7bb0f7228bc340826714890a861268039052a286418280390ba246a4305860f02021484126829511060ee4150868913cd0a5618291170c16454c2358657052a171232cc30508d50ee63078886849b183c443803911061744305860f0cb20c148d491170202148412682a10d120c1488b91a90ba2182c25987a1178e406c2bd86810bf227844f189e50b461a3a126c5d109660ee4340824d0af6285c5088a150b561a3e1ea91c2854304ac1829117059e1744085860305da321c33886b70a6a0a845fc81f50d1e18dc21090408cb3220c44282cf04fa07dc32c468f826e1eda32cc60f0c16081c274c60f05c63daa01cc8830d1e182c307865917ee292451c85a7051600e4344820709d228ba01cc65917ee0c1c347860b0c1e121481886930072177408281591ff6040201cc9f51472081c51781f700711a4e347865917ee286232cc68f0c1e196452489e7147203c46968a2f0c1e28e409591a9143215ec1768a430166053433886b72456282232cc60f0cb21a4c51d8a3713be0a2c85e46938cb2170408580e70d261a642d489e48d330a2c07886f300c91a4e32c8a4713d22fe437580bd190e286a32cc89310f611c4305864501920a2c22290850cb202f43078887190e2202347c63911251a268d4857b060a17742428105214605649068fca8d0b18e451245a98516033c2d48e5889970a1c26546558caa4142210c4210caa41f223ac60b24362f4c26d84748d0713f427d903a82070ba408182c08d031214238844b0d2217fc28c872e822b0c745f38115153919f62ad88a7156a031c33dd1af023519be21686308cc31e043058bc68caf17442288bfb0cab13ec2ff46538a124102326d02722c5192e84b8959245113de27b8f388c8f25a431c89668c8b111c8094643889a404a320c5a70b562e4231fc1290d5641bc4d9462b88b2188e5e3909e8b2b078c0f58f3c8a5f1414280821c8207040c35d44f783623b62279c45920a1131e0fb8f6a88bb181c094869f05450d2e56182f7149d07ee0fd8cb48533305c66083f7196507ee66085ed192107e630e8cba807711f47fa403788ba14ba013c2dd000d000601b8bb9000230d42138419004e2fcc60692430ca2318c5ee813b18be04840868947034e06cc6248b0518d9009e01b8c79004e000461a804b18f22ee42118425083229ac80c8c6b18be13fc63685fd06ee17b40d9803a804f317c01b8c0d084e10640908037177204340008c3502da0fb45358c6b07ee25dc0d381b3189231b427f851f004d00de0008c35006e2fcc63c915d19561414631861d18e100de6068c5f000230d41f68425083245748e78a6b099a14246368c6b18f217f41fb85ed15de06a48e28c48804f16342c38c4c800b0d642ca400198be000463a80370b06009c6314001800a15ac0008c4908fa109420c862b03f2471428f8c6d0bfe06bc2f88af683f315ac23e84250c562ee40d688c2800b18940028c66831716442ff403b86b22b9201bc317184500b60229200804f186c63840018002001618a8c228003000427984ef18e21634636400180021a2433e8425084e062c13c81f90696009c0168037177230343118c2280031094213818b04f207e4633826303420fb400286610cf6000485b819118da131c1a5803b005a31ac0218bb8800306841f6800100aa0d2c9078bb909ee31b40218c6a83f3083c10991bb18b900166118005062e318a002cc6704c61094213818b04f2068423f847d07e20fcc1658225058a083462e829903f207ec00290008c470fb41f9811901c9185630a8c4303a630d230ac1d9039631c2300cc11021a2f0a271c38d09c517be80a8bf32075006600c801f016d14ce21c905e84630d5c5e44097812e) (ReplayFast.packedGroup 6 0x78440e40738f0e1e3417381f700e60c5c7ba41158c1e0b8c01a83072436162409684710ba2182c2bd80232052092c07381010d122fdc01c808305aa180c08a8141019609f41438e5b1a962b3c56b83d515a5045616a812902aa08dc08a4155933626cc0aa8976820300d4183921b0af6008c2e8812d0c161834307848508e204045e3902904960e942c18d27063210842fc827302b2142408385628283183c3068d27006a0c1c3058689040e00e404182d509d23dec14f8f4a820f440c004915e820300d418386890072020c16a860f104a205417382e302de48c47994035825a00e4041860b090204040838019006a112c136828b227a05043e6862282830b54094849d0c0611c411c90c10e4219c406486650d6e1cd481e81410546168c30f81d5000d0a2e24080190c161e2c311426d820e00d4225848100320404096803901060b54094828b08e2041c2e880350496120400c83a50c1e182c08082070072020c16a82a1098e112c24080190c161f3c3114035874a183c3058101040e04b401c808305aa04a4073803504da032c72481f7052a059438782ed0cce2d443778bf884db0b54136896512ba0344298426d85aa04a424e8d431366265431f873b05da082e331841322c104564da899d02aa25e201ac101025a020c01c803512b608e44c98129072a19c435b922b12fd00d608381010072020c16a8129093a045411c80870e4242545a486710d6e48ac01a411589020064094860b0f9a082c5414107820204b40418039022a039c0834115874a183c3058101040e04b401c808308e209b482c8645209a0f940648137022a02ac84b8ef70cc6199c05e865d059e0e5420a8a7f02222a1a20ad0e711dd0e564ad90e713410b3e167885f1a8621a2167d0970cce197420a889f03ee04446c58a6e84db0e94080812d0072020c305860f04da0b3c0658395082b116c038816505da2d4a1cac395059e081c16a84c684db09b420a8b730c722dc220ac2d50252183c30182e921ce19c435b922905461054597922b1699105631c8b4b16250e9630782e2872b3efc54842cf8c8e350c4db863913690a86065807102ca0b94176921b102e40a2145c28b213d0a5654685ab08ed0a2e3058603178e19843c3878d02ab09ec0fb815484730ba41768b4684172f1c2fc85a308ed041e2e08107041629fc541895b150e0a142d280cd1cb1082e16a886704162dcc5be82e9010d082e16a812920ce0192083c2d50c1e182c10385c1073e05d40838239041634b44d98d1b16e908e616a81290196116c0388b910c8211da105c9b713a607dc06885ab1c9d041e2e08aa9020e25a44b2823912b9041e0658e4f1cb20a2c8a44101a352182c2ee820b0c1e041c2bb830503360402144c6391355082e18285dd0c16183c10585dd060a182c3078101059e46a211ec1b51c0104b61ca8289047a121405680390106182c307820705420a5431c812d11550556173818d02a904b624280ad0c1612045e9845900322f1c3e0812d0f910a561508485015a182c3e787d10c560a52150c485015a120430181030c72006448586030206182c5e9875d178d0a2601c8083090a02b411e8289072a0a8431c8a8685430a2409482a105d2439c31c86710d6e2d349158b14872b0c148d488a70ab60b3e2bb801503350a8631c8b7285131214056860b0902237c5e980190b462f1c29f87cd104a38dc3fe423d88e2417447d8471010600e4305823d01920344144864300c90a26238905d090a02b4305848117a611641508019178e05cc40e812d0fe508f6238905d090a02b404180390c1608f43f187e10c5611c482e8485015a0b54094860b0c1e2aac1448a8f0bba0c1407e82751e8e190c3278aa68513169c238905d090a02b4301827f0d521a8c35a82c105ce482a11ec0831a8611c482e803901060b54094849d0c16183c150823d0bba0c1407e827503ea3d1c321813f0c96199c17686ef16ce41fc5b2423d854211c482e803901060b545c985a7072a0b3c11e828915ad0b3e238905d059e2b5a1cac3950d490b3e238905d02ee2c8a150c47120ba1214056860b09022f4c00c8bc70a7e20fa14ac63915210a4e31c88fc84db2a1c31c8a8484cf11641b4424d89ee345211bc4370e7504de00590c8822b31a479740838c1e11c4041905d10d6045423880831fc6176414a905d17ee0a8401c860f114205941338292810704542e88083054200e4305860f08e2212c4268b57178e39844e08137170e08dc54c8307243640a43c18b9d0497112c12641378c1e1744426860b10962f1c73089c105b6446c3448b9d153216ac0544115810600e4150860f026e045422d89150c1e2fdc45041378c1e04dc43585a705b6183c2428471015a417454c81270496461c5ce424b8c1e1214056847120ba2a64305864301b2229c5c385cb04fe049c5ab826d15bd04de3078471138641745d04083810618e408a4083859e00e415082db0c16183c2e8844b074a042c06581370496042c22591a30bfe003c00b810b0a821fbc04184cb10890e9623885d108960934305860d0c1e120424584750abe2f4c616841500322f1c0b9881b0a7e1fbc41a818d04f603d417983a50295006618f8023003215ec1e6455f8ba2112c305860f0f221e4c125448b8c16183c3108307240e179490d8791205111d6305860f0faa))))) (q (q (q (ReplayFast.packedGroup 6 0x156e2f18d46865f0b7c2c5407b87c601ec37243218b4638da06cc1771ad901ee1c28687065e0f8c06c807a863f0c7c190855a8cff06d45a045179f0a3d2c0f58e0281df16e4077421f81ba087a099c2bf02660b12077d07d01dd038628b80e08cfb48347e145178d0617e2077c5b901de037c28b81b9067a17e224cc3ed0932128c30890c28cf72d845c6818d15cd198616f87308caf2e8c5b481b51685193e62a8959077118ae24b862a8c9b12a487d4647824e04a454d43bd877a0f12322d0431df9190e88391ab06711906050812d819a04b231fc0a1125510ce0ed8d76825b04b409e408f8a36023a033c4330cfe019a315cce71865158e2ea80fd0ac50cde19b83ac8c53401c0e2430d9c4e3adc1fb8ebe85930c3409882c8812734a47c18f7d1efe024c70146238b0e427a00cc321003115d62fc85370a762f1c820857484b305cc007802102da039412c460b82c20c62301c0a1000d17de2408483058517be01a8cae877304a48ca424184820ee20cac3310a7a0ec40ca83748bb706d415141018202176a2f2d1ef21e5097e2388481075d090607e85dd04be0c1455a8ca118e6090433d43d9852e001c0a881b507b1176681f91588b5b0b9c62a45a78aca37b22b1d07904e9157e27f85090bf9156e1e680228a93058c18c453fa086352a0c5c81101c5054e0a98431031514c6228909889ef14c427b45338a6614fc78581dd1b2514fe0ec81db1bad14ce6f78f1703ae3e8a298d015081113de8b785ef20aa462a274c4b10746413226dc1a51e51132e6b48e5d03aa390a264c6351065131e23982c680ab0154289914089170c7c19083c7004511d61e38983013a0f22232c4930a65013e2a4804e88b7003c01080e518b10fee1fd8c9514f60bbc5564071819601c2210c00f004203aa20ac0d1092e2cec83f441380063aca1fdcc9515310f660018e9a82a30704901809b02a10e9606880cb13a90e561ca8e411ea6088c7a24395872a391410a8f48872b08bc10b8e3e86f70f6481d436185e2021a1a5c5d520fa09e2195c01b001a0292015d0e91fa600aa167c00b22f50b0607e8636854704ac87b90e6854341f431b429f899a1cb214ac29506f63a0a14ac2951d62068473b4295834a06a4736428b9d5633e40d98eb8827f09c4290813e84ff037c08d412f80b202ec05c812f18021a52136c6391181092e58680ea8467411c1258233045239b2125ceb5044a39f209fc199033617748f2410f8c6a2b0a081d11f234903ce0798ab915760bac56140f381e60bbc1738ada81e72b3417a8ae281c7174401a862c81a746dc1a58ab880b7016c52d8a5513b2294c31c80d312ae297422c863514be04a43e187c117a6038c8438a51046e42a452c40e38f861f0439540d385aa04a4247832b01e6294431c8a5d01a618d452f40d3887e174435f8a59019a0fbc23b86670cca168c32e86ef0e1617ec08783fb097211541ab8a5680b7016c0698adf0c722b82069c0d3028e016c17480e313ea2bcc125810312f2474c33886b7115e04ac9158abe82070b54174812b01ea0a2c2e586070b4616942f58aed20c6037c0fa844d0529038e06982e90256016c31c90e70ce21adc560922b115d034e02d8ad70c722b6202dc0d313e22b5c3f687eb159a049c31a8adb0ba2038c5628035046e43cc3168ad505ca059402d897081c718d456d82d50fd61fb440488110e562b54172808712e1034e136812701a62b7c3f887ef0c6a2b8c071880915ba20443958abb05ca25cc84180870ce2186429a84c881c7049c31a8ae30ba21fbc3f88ac7006a08dc879862d15ba0b940b2897300b7237c26d805a81a709b407182a1027e09fc303810301a504fe16a82e9024e127414f90e70ce2199435b813f245203240fa85f920fa096429d915d03710a8646f829f8b460a2e71b88ae84ff350c56440e381c609fc45740e385aa0ba430380f50516439c081814b0c6a19c407180c912fa1adc043922915e207d422585b9052b095c1a6825885170b54174849d12f2474c0b280870e4219c45648aed01921adc22585b923ee103491485f903ea150480a825884ff0b541748607024e439c08186710d6e48ac4b68ab7010e202455e426d93e627d409582e9115e09b44a391d30ce21adc91589ec84db09b43d187a50e5618d44fc426d9a8627ba125c5e3116e22d445988c11a5a225a11cc60f059107de07385ad04a904d60e2809d1a4e04d4243415d9f763eda0accf530bd23d3a0a0c2ff05c20c62096cfd5186504560018d811d36073473c411182ba35f2041ca73047229fa039c21d1e8e086201ccd3f0c2e34ea01ac073006a0c1c096803901060b54305860f0d12081c08a8111028226dc4cf81f705ce0d820a0c111022a00d4344807317ee00e4041860f019605040aac32b121505065b38b7f17260b9c3254111822a183c0418039025a00d41838bf70d12182c10386030c7205040658110828326d44ce81f705ce09fc7b641118c72425c33186670d6a197408889b5133a0b9c16041118222242208ac03500e62fdc47e863911f50406305860d0c9901ce01a8bf7060e04b401c808305aa04a4305860f0c06486c344857b040e040408a91a300e61c3c33186670cca1ad4377870b17f2050441e883f107610fc232802b07aa20e434388368283032c0b8816f03ee0cac1608e3b1c7e) (q (ReplayFast.packedGroup 6 0x1c002810f0ebe001c002872d02ea17842c387351de9041e00380050e5a15c40ef86750eae1ca42c3810683bf001c002876282eb443c31281ef03c62d8a087c763000d027e23887248127158434c406f9272194a01ec1a90e9d00de24b8437027a3f541fe4005800a0244052803d22961e942d84033821e2afa002c033000e011c80c84d10ca2440c7fc8a6b23ae05d404f80ab0656452c2db803700de16241f18595191e46a46ca86e5242208343a686a5062a1e8412b80c9027a19a434b800503bd01be01991d714d6011c88186512032001c8a580ab070a16dc01b801309a605b41d684710dd20c540f0862d2422107c218842d0da201bc38e837102c636540858355012622f45ae406f9e6e3dfc0d48f9e806f1e64815403380de161c00380370ea61dfc01981078e6a4842019c0070e2a015c0f384ef006500de055838b02f2440c1268793009200da037c0ab000e0e8c2c883db00de041c2ca43a39b76122c2c983a30a82488c20285b1837a3bd21d1c0070b26122c6dd83a30eaa16c4391803d0202029429e8d948eab02ac88181070092314c7e68307228916c62ca81bd24210e8e3c7800680df02ac2c983e3074616c4202806e8e531ca48c289830ea911562ff845501091ea68d791a9237d1c6e20080068e1b123c38d41e38e6a06f42c8833d03c61c323aac3010eaa1d82394cc8f24061ca23d2cda7191e4762300c60119091e8e01e8c6e8e1b1c347bf47a19a3e345469986d51a49081e6da8206837b1e840de8f288f431e840d189071df11e8668681a11a5100ce2f1873500651e7608c80848eff1dfc0f0479b83ce164c1d185b106b21e1c45c47998e4607823c7d02b0b7e1dfe18a80508ca705b4329403783ce1c542d884ef0a260d6401b47358e6a1dfc7c081a11e151c66266819a800b185c2b08fa7000a3cfa35fc6bf10c90306030915e80df079c38a80c100de0d6469d40c181821c4e3c78d0c8b631c647ce45779f463d640ea8dd6871b0d541c6438f82da1c4c5d385f90c6a14248c98bab0b6215da1c6cf9b06b634d20f1c38d1f3a0e341c741e183c2078a368cf9b1e6a06a47be406386ea1b44389835500c63e7a1aac35506ae34e2031c06303563cda3aac1ed0ebd13be27584ef1e19079e3aa8fa283c3079c6fe81e11c01079e0f681e71e3d1e4e6868d3b0f1f073c68f478b8f123bcc10a8e348f13084c1158e4883c7382479981e31ea91dfe3bf87348f0f1e1c7858d0d03663be23c3c787035a06bc69c47879f0206c469447859f4a3d640f58e0a8f033d5478281cf1f291dfe0d481a51df11dee5b1863516c11db67f98c5323b51da67fd8c53099a4062387c199032e133400490188da31d34368870f1e7511062df831508811cc61c68fa10e6237621c7c38f1bb11d9e7ce8dd303aa3d5a368c74d0da206ac7d183931bad022678f8f3b1b3e022479a474f9e9637047c180891ef9194e2e890f30bf23fc42938652849b1d3c1264763862a10ca3b0ce0d1ab2076c6fc475f9e0a3e543adc1db1ba11cbe0cb819900263102394c7290e5e076c7d481f11c191d5e7e791ef0c5d17968e685e48e5b1cb479d47158e2a3cea3aacf0b039e3d623a7c74f034a06ac686406f9f523e8c7868f5b1a763cec277806e8ea738346fc81cf1c011d4668f8d3d03d633923a7cf0b1a72068c79c474d9f3634d40d58f348883110474245bf8e9a16fc79e81e11eb91d367aa8f9703ca3cca39bc03b09663284318841f1ca91cd679c8ed9035e3ca22dfc1ef03d23c7a1f4c3cd0b7e0fa2398c38f1f391cbe78781f11bf11cb66cf81db1db11ca66ed81f11ab10e4678481db1ba90e367cc8391071a374a391c3150d491c8641f8639108516562ca8f3d1e3e07ac6fe45958e4216540f28e0e8e433d740f88e008e333c1c0e78f568e2b3b640e78f1e89ef111c27b4713974e18e45d4471193ee46e44fc470f8726367a383c5af0d211c1631988948b6f475c7fc90190b6e17e237ec8ed0c6a23a2376c8790c6a21d2374c6a5000d1b9e00981c48a87146427f85428dcb286431c8a1a8dc723ac31c88e88dc3107420f852722311b7e51f863514811b6636c8a4d14911b6631c8a4a8da73fa41b2904c8da3334c69d83931a6919d66c7867480bf0204042845900bd1b3e22885fe8d9b32a464e83f718211b2e0b886111ded0ab62ab8628806f00dc15646c98a0a4572363c889064a01921c4c60f07111b165098a1507a22842361c94b036a2522360cba3172a0b9c5b446bf91c201b445846b3911a02cc440467f974219fc5b346af9ac635ec1fb8d848d5b456c1d883ad08f64622354c0031c591a960018eba8d47370477c81cd1e9510ce75d84331cdd1a7e6e0869b9df2076c7c1469981423762349cbfd1ff2012c08d4661a32619847fc468f89a248fa230c0c708c1087e7878ddb039a3d7203dc21f00f51a362b080c48d13032406691b300c9110675e81e51d210f0e22083c28d0f02ac25191788a23002c2884685935e0c944d8462b819a18aa0b3c1670d1914461c290f086530ca4288455b8ab63f1a271c02f09c519562ea8654869b32ac1a642c98c1e0b22341c247193514b624b852c843f113410f45778aee15cc2bd802309cd14762ea851c89b31364494406f835601ba1b6c5d306d904e61e88138891b0b6c24640d582de0352340c3d11631) (ReplayFast.packedGroup 6 0x340a01dc92300da21da019c053009d001601980610076471429291bf000a1b248d78e47201e1ea402e858f0132001c181817902ea073410f86250d4617c44a140998176436404c83c680c3018401d80051c8e00cc807816f0b06163c2458ffb2396001c26684d70a4a044c2b485c7018202ec10f830302ea18943c388c280c300cc01d80051ff6149426b85052032002c76e80610ad2163c2e380b8807700ec01987a90cea01768e2852300ba330c0cf84548077001401d80330b1a0cb433a810f23521c3c3c3403b8066001419681b1063e0014879854d090211c48e6803b0e6e12cc2c6858f02de2f4c8d48307033a1c3c0cb836b0f0e225c1a088b9116222fc45b8861071a1c320f5c4cd06b506c677a86fd0b1a001c1bc87510f0a0cc40d891dd03d50de618e878686db242c45589170c0e176a1b5c1e30a7d065e0ce8199237e065c72a84cd06f2002422590f10ad10d6e26b856883d707ac78743318f0a145c0d981af0ea20cc410f81eb9bf207ac7724355935a18d44d443499eae390c1fb8f5e806700cc196c583000901f63fc86350fe500ce03e8005006615446478d2680fb0014019807d063b1414806430d8026455203ec033000a0c742b3830d0aa205c42d8867500fa27ea18ec005006615442b481e30ce901f600f807d0d29079e17e8d2680df028445d403383ce00cc0b6831d24360c1c00c806e863b0c34002803303ce14140b6858f203245d42458009001617e47f8831d01720db41c3852720690c762ca86fc861b163400242919ad2374c1fb8ddc83cf0014019858f091614140b690190012002c0f380b705220c1c8b94291888240aa0f3c5950dc5078e280921c839b3c2c6eb81cd1eb105d67828f55039a3742019c175000a163c220848b0b1a078c2fc85010fce00cc370909e83c7110490841c38b8635da021c0e7008505d6002858d0e6901f68218e60800b00140f181e702ea3ea46518ca5000a078c313872f09e20a442c981c31a7601748e28c6f00fa148c1b580fd00cd0a461e98e0d0e5e02742c88cc31f42392c00983bb038224dc17e86251f2905d600281e302ea079e29091f3228505d600281e3000e189c397817503ce070a0f9c4cd099e1b9c0cd41c3800a078c39784f10c4e001c1e98fff1fc21d842f081c30336004c0f981c0838700140f180071ffe189c7f085e107a61d8439784f109ae070c0f9c2fd0cea1d7c838901b03df07cc35f41759ffe3f845e0817500ba4714040807d08ae03f41a48c3b03b62f920f3c1e3000a0f4c3978627000e3ffc2c88cc30026070404e83cb1fc21d842f0839105fa0eec3af81f311c9078e0f18005061a15c45828fa314d607bc8d785891a763e841ad81e683df001418685710e1e078c7ad8b050b263ea40038a6b0ece3e8c6ec8331235234ec1ac81ef1c1a01847fd8769099a0c0c80c919b001607a431280b907ba2d7a0f7c1eb065a23841f188e283c70014186857103c646bc0038a6b160a15dc0f7876706b2079e2c483750e620ec448d41e3861a001c0028571063a0cc40f785770e1e46a40f3819b0012406428485f903c606cc07641e784ba001c2b88a6b0ece0d6427584cd0a1e40640c1804b041e132c0f181e7021a0a4438b852a8663457426691c4863b0c342b88b0500090c361368005235a0c7418680ab000e0014198859307c61e8c3cd8d3a863b001418680ab06620c74290826d03350cc68a581b700261c6218ec59307c61e8c003879b0e25067e83883a9033d0c360028cc304db002423c424d8122452a106c1b9086239820f1c1e31b8107be66981d51a3d079e2f8919703c707547a541759a1a076c669414f80824152076d1b50c7203b2087c26d117d03b63198af480bf17cc2fa90a500bd02268ae91cf00c714242fc4043861a019201ecd9f1b82069c6694005800a001c0218a6b00c616242c880ed021e1d5c90d85770b7e484401e8088821f03b403185910b12010c5358005021e2f3c04e81df0cea0c642fc8ff10a12091c80c915d20d6002400583b51a82053c1f4410f94d6001c2bb85bf011200f401940ed8086001c0028315021e0c540318591008619d42fc850922ba0a2c77a409f8a124572031c04314d605b400283b1013e05d4259845f0202133c28484ff0b2615ec2fc8063179e077c0e2860f1a1e026c5ec841f084a03b41c44063800e010c53580050ece05d422f809f02da040427f85930af61cc41d888e303c204bc03188ba82eb027c002804314d61cc41d880070dbe05d45e781df202e078c6cf83ab0c6a18fa0f1c77b0cf618d4575818d171d077e0c18ff9099e2cda0bac04314d600141d887310ef6027c00387670cea16fc2c385f90aee14248c982470b723f048ae898b04e21e841ac838e813f00140218007062a027c087c301020f2f3c200409f862a00140218a6b0762027c5e7809d0cea30ac08385930bf214241564107856a13fc8258201030a179c2dc84a4813f001418a871a8087001c00285710e5a010c2c485e10ec61d7c3ab810f0c4a23b2021c107000a15c404e80070e5a0ec404f83b3094605d40ef875f021e41ec021803282eb041c00283b1063a15c40b880070e5a077c3af810f242240ac3ab81010b0e450c1988d950499043e0f781ed0bc2260c3b040438e6a010c0de4107800a15c4083810f02ea486c68c918482eb))) (q (q (ReplayFast.packedGroup 6 0x15841ae40e1824e028405c8065082a122443340b98172323a062c07517ee22ac04c80b5014201d45fb8077021e0b2c1718c8f01c203145f881610b82156c90b80ab0b0215846f940c581422fdc4ad8f77018903860a180c4816b043c0a9892d00ea026403b8035195e435c08782cb05c6343c64785c90ad6038409f8bf102c20194872921708760f3c0a680b516f50536093814d082a23d20a6c127231a238c89c891a827f049c01a8caf21ae27344d28999136202cc17980f5029a19c41e18535138e41fc856806481c31224062c06501731624826407780ea435c05c831f00ca067403b8451244a04fc07090870a5215040b0879506821e5a03bc09905e2049c0ce80c5063e01941f582e10172028424d807521ae05e4139845302c213141e78561126a049c24d80770c0e245a139c9c313a209cc4e542f1833a01d45fb82f1027e03840b0877c85e3031404c831f00ca0fac170807517ee02e4050849b21ae2a6c3238179154a2a84139c6070ac20f4403b419d818a026418f806507d60b8405c849b00ea435c16580cd033a049c0548273028a168c3318bfb02f22e6487c8bac833b0c7c032807517ee02e486b819d08a2489407090870a5215043eb83410fb906760628099063e0194170807517ee02e4165864702f20d8c55040c581320c7c03283eb05c202e4050807521ae0b2c0bc8143033a0bc42298161098a0f3c2b085a5018a2474093849b00ee181c48742f1a1ae0284438868110d90676032814307d62fdc050849b21ae06742298161048213141e785610b4a031454f8a95151629e4254837f036a0b9c22e419d92c61a044b04179862e43920a1c0a1036102e608780b9125a1d9407040b981320c7c03283eb05c201d4087843b0286054c4888607095a435c437892702c2090487289051236238c2e580f5068a02e20a9c07517ee043c452414380ea2fdc04c810f0596169483480cd01521bd44098a9681c301d486b80230a61026604c82e300ea343c20f8c8f062e1624262409981320c5c872807521ae0384586806511120cb4446413fa05e01d209cc13f235104b68c2875681c321ec5fb80748133043c4454075813204b418b8b0d00ca42ec1e780e100ea054c1658139115a09cc46c835310f104e60878075125d04b603a83311249038644a807586b6038403a8099062e2c34032812d027242ec1e7845100d618140938007064a0fac24d80a102f20d0c8e4413986b604b40938099062e2c3403282cb01c201d419883eb093623cc06885ab0c0a01e448e864d0cc61bac3998385028504b604c815306620d6c070831711462c3403290bb079e01d444e85ab02f22262070c35b00ea180c1ad80750132038403283eb0272049c1658331025a067419280790c0a09cc85d83cf09360e241a1887084e7049c315419d824e42ec1e7849b000e028403c891d0c0a158403b4139859602640a9835b00ea0384032812d21760cc44518139079e0e2442f4139864a033429686f10dea1b6c336849b02722262096c09901c2019408783310c860b8403a835b02a611441658161062602ac13980a1025a049c8748663017a3ef40ce832506c6377c178886a833b21b40ce8902825b228c096885e80eb0d6c1988153021e246c452812706c223d403a8b0d091a019203ac16110de110c03a828711750d8608780990c0a0d6c24e8153114a049c198891b09560b2c17080e1122201941b082f107d610e443781610e7e01e448289270b9a03d41a284170df21c0433c8743077a47f21c4c099161a01941ad800706a70d4c0bc435b866212ac0a98099021e2224445887b071221745f881610e7e019485d8079110a0fac21c83cf111a173407a9073068a1bdc2d1835a871302640a9887b021e222c198888901e20c5c586807900ca2234196838911050cb6170832d110d0e26379828710f90e1630f839307fd0d96826806482a702640af84511fc611cc8f3831102a503862dc83650b7203821bcc65d050242221b5c2f7010d0386228810f093e03821b2d04d17c60d942fc435b8dd611921a0c5a308910cc6047809882f302843464139814215841cd814481731af42d6409981720d0408782cb125a0264032904d161a127c0af88ab024e001c82c83df124605e449a409987ea026405c89430c0a0d04087892d21ca248c198887708a601ac49a81390ada23aa198c92d12460c941fa82cb02160d6c198800686b70b2c1708917000e04a41ad409981720d040b0815f013221da1a1c3d10c9a1b5c7e840b98682043c1658633125e02e4032904d161a0f9c1ef815f124a24dc4568127000e05e62b0859a81730d04319810f125e0fd40bc90e5124a02e4229806b126e180c34040b9925e24942d986f50cda0fd443c80cd0686170405c88fe86870b2c17089190686001a0bcc633068205840bc887886c70c941adc0cd0a5a3f540a24343825205121a0c70511250cc6496887711fa348403284930c0a2cb2196c37f06850c7e18b8b0c836303347889068833f175407e8276833b414432f85a3015201920cbc63312d5030609380f10181063e0af8b028133019416588ab013202a41708d2082f30194165815f0c661224456410f862e2c0a060c43d077e03341b140b981ce16a204cc893128622ac1b0891680c303c40938497019a40dc82b405399ee063c758404f8006) (ReplayFast.packedGroup 6 0x1244032803717f216ac11b86f50dde119c35387390c3e076c11d4259847e095e31a88fe849f08fc25b825705b6093a12bc635096e2de4129c2d5049d026604c82ff047e094c01a8255995e449431785d70af619f410492090591094e25b86ec806f0b6c03283a50b5600da121c44b027e0da424c4099847e094c18380e304860262129c2430c6a2712121c243096e0b34127c0df0009090e11f8243060e038c1444243896e0d52120c2d70009030e72a819907da030a11fc019096e0802101c63517490806013800483fb011c2db41b1803236d20cec019186d065600c8c5a830b00640c24179893e13da0abc2250f11054e3699014829b01d430541458032116a0a1c07518ed04fe2e78706827300648164129803221ca092c01904ad03e600c825a81eb006412a40e18032094a06fc01905c500b600c802c81b700645fe40d78032060206ac019040101560d580548193184c09240c38ba61362058c019225d01de00c8be880b70064877405985ba0012027c445051a422200cc04f003201d406a8940809f013c06a80750c6624fa027c07501aa0b8448a800701aa013c0778065092a0fac02d8605095601d4165889111d22424094922d05de06d42e686b90d761adc22e866b0cee1d041be8609078a24cc2b580c3124210e402c88a901ea47f405886f880b301d444882cb02b6335c02c80c90e120514495404f809e035406f404f81aa01d4170891500ea0354170800700ee013c43a816300320b2c01585f901b6150404283fb061e1afc67d404f81aa0b8403a891501aa035c18b804e81b7181491682ef0d76193c33590970d1224aa027c2cb005617e42a0808520fa001c17081510b1a0f6435f804e81af01d443a407785c2035400c80750596197c032807707f621d404388a880b70b8402d8b3481ab0b8406a80190c6a246206ac007062e035414b801900ea19d406b80e10a82473c6ca90810b1a070408a4059814e335c070805901b6151a070ce610bf2093c61e40d788b243b48ea811a81ab0b2c00c863501aa038430380d7025204e401580f9027e198c84b8aff0d122a8c3b58b62827f02f435a813f0ed6439c5aa413f94fa16b454941398c72080c0878aae81f3035c094848f0056197c80d806507de198c33386650d6a1bbc385852d212203e453e8b5f06ae030207cc607036a48ac15282e503ea0a82070c63501c1035e4f5810f1439035606b8635003201d407088ed0cea0c5c00c82cb01f200ac519831113f2035474340f98bf241f42c683d881c3006443c40d7820a18d430380190606035c07086bb01f101de18b807681f301d416588950dfa19d409481b5197e18da070c66b003201d416588950cea197c07040d7803201d43764077820a0c0c2ea82790c6e090c91b815680b70c4c2798243058100ae2d185b91602019200cc0770032237c127802b0ba2352c22c8317220900ae00780110e55008e7958edb035a345a00cc02b0046006402d814d060a090c09c405b8056008c00c82e100b603e43c880d681f30064404806505c20b2c06b87d3106a1ec407c881a80b700ac011800700b600ac1658607027e1b0c4a7894505d20a8a09fc0191012035c3be825906421e3202dc05b0055035e188881080b70064404806500ea17446a589c905c2050c165805b01ae20441728313027e44b40a9810f23a6283450883790ce5054e4ee89db050206d4747413f9602033409f40d784b2168c580879f021e1e9a011c307243615ec011881120120c5c06b414d8bba15d483e86fa828746142f2413f8c96168c0fa85d8825f04ac09f40e181c2019207cc2f3010d038609483ee80ef001c03b82e1122e01dc01582e1015a050c45582cb121623ac174836c80ef01dc31c80df80ea224203bc02b015a18e403b40ad860e02b40ad80f902ae408c24290ed0c5e15ec097407780ee01d4454407780ee0b8403a8639122901de31c802b00ea050c18b890900ee019406f844d04fe38dc2d19249081603820a1c317048104fe176922a821f04ac1cb8c8681c30cf420640b58c7228ea015c075005608fa04cc639138500ae003802b10ee00ac05a838b01560b8431c807501c22702015c0b505c2026403a82cb127e245c21f81290772181c0158663126a1ad42bd91a9121616b44754099816a02841c580ab059615840d8806501c218e405582e100ea213442583171b0202642dd84f91b0a17a46bf40e18ac2028424d838b05960ee4303866d0e7a187c2f585e91aea0c4c6e58dc90afe13e4062c62f0c1a15a205ac00700ea02d443a80b98c7221da05ac2e1059602e40708639122e02d41728305060e0db447540b582521dd43b9843f092202d40808935021e0314491410f8ace0f8c0ca40e1862e01d449f807505c2245409486070ede1dc4165906700ca038418388e90ed622a2070c4a3096604042b385bb066640ec207841f0d5a18c42c2924a818b0f5425c870b0cca425c1f780c900ca128c37f40b980ea24b431c892a816b15ec337912281330c4408040778b4a38da03ac00700ea01dc0fe807700ea026408782cb016a02841718c8f018a038405c8bf102c2170490b80ab0b0215846908df281730c0401a8caf017201942e080e7027e267c4d589b705e609a209fc0610152021c89d82f304fa2d32070cc8f014203845f8816100ca170490b80ab0b02)) (q (ReplayFast.packedGroup 6 0x68c6888d0b0352341a118cdc31a563e2c1188f8886bb320410a8c1686b72ebc5d88486862732dc65a8486845b1464189421384320c5c1ad822d04263aa21adc219062e0d6c10b8e6a86b7086418b8e7c86af30846148213184d01ee75a807b1d410d5611786a8854f0a9c13b425780ea095c00c88fa84af037c12b8d1900320a4a12bc01904ad04d6064813486a708445e78f971bca07447b1405589da0d6402a434da412423a09cc2fd02710d1613680a505d202441624203840625d21a1c06f10f90d0643582d110b900ee01d88c0867b2cc41998d6707ee373a199c5eb06cd028e00386bf01461b141688c0915762d644cb828d19a10cc65d082d114910cb65f9850922ba046a193c2fd02723ffc80b432182ee000c73c422b8826000c73c822b0d510c7e647857303890c4e2ab81f684870b4c00240118022090a187c0110cb10c260089172860f0044365430580221912181c0110b4d040600881008227004408942f1802224e2177c0110aa50bb6008846a85d3004431e42e7802240d2172c01120b50b8e008861085c300442ce41f78022139a012c0110049041608286c903ee01da132c2dd12f62b943208ae8835b07747808edf034e344a0d1c1d9034634c40d08d1c834706b40d18f30849f157c6584205840a076466d81ad1b9508166648d87034e36320d2cd4d1a7207740e98cd9226e348a0c6cf391e8207740e98da5226e3c820c4c1a91b0d05fe0d781a51b3905ce0b981af09b505ce76c81a91df1026604c824e823b0b7408e415583b207746c640bf82e602fc0aa41739c4638941098e1c82df360c6b881e91af1055e20d853881033bb40eb8db680fb001c011c189086500861118eb4803b00740108f7104463e4a010c01d045e08547bc401d9cca393410b8e56802f055c3c5400f80220b8403a84e509c205b4010800f003a05bc26a801700fa20b4188817f104a132431c88311a3217444138d4b0fd22054040818d05ce008a03ec2e100fa004427080210622003c00e84d509ca05fc3ae407d800e0b84188817309aa139413285c52142112c03a82050bfe0c9c03e420580ea174403e417382da05bc0b9817704f63bec1028ed684cb0044270802105c20c44007801d09aa13940bf8075000e05b40b98017073e0b8c17285690b1a101c2fc91c70e4209943fb86390fe509960b6816f04f60992172c16d05c2003c00e8317000e05c4052811485c705b40b98421073d0b86170875909ca05c40b6800f003a13540b982190b8a4134052858f0ae10b86003875905b2001216dc47122b508860eb8ee8803f06c40c289312031004626f801f038a0044052800709a60b6c80c8221062e045216dc58f0b06122a16ac58f075d088626f801f038a15c2100ccad233e07120c5c18b1aa607746fd418b83b2075c6af4189831207640eb8d80831335b40ee8e78823f36246d481af1b65036618b836e816b069c6b7407b844239b202ec05d000e12dc18285dd0bde343c88b8019015a001416980b50f66062a02ec635000e12dc02e80190402001436c84690f7a0b4c2a98a3c80bb001c25b805d015a037c08e800480bb18d444a86350c72250c02e84b7006a058c10080a70c6a112c1a68ef511fe001c0bb8e6d050e1bb202ec635112a18d431c8007096e029c1008317089a0bf48808bfd00ba01ec57b8b830156491406c405d81fa175402e8278823b0b641698a1e80f7128c17e911707da03f42268693023a16640c4811f00f645b4203411f85fa03f40c49101023e445c7f68c6f1b2a10a42ef82712196169c08a82bd0576027424342a194d61022134c2df06f5070e2e1918f0385084615082691451055e10d8157044e084471842c994ea453a12ac25505910b36445803512550b2e4498035127d0a962e785fa84ab0a9444d82f504a90b2648688ad05e623b2105c12704150b0607c80c701e900ae015915282cb22a40b288fa84ff1b0413f82eb16ad0a9617b825480c30184456420b8e76082c35542a3937218cc4db42a184d228341778a328513186c6a7427f85ea1b02139c2d5170d09a613482e705ea28f2134ca0f05d62872125c0c70495096e03280e7221501fe43d88851102225444686b300fd08ee11d887884b31344104425591ba0be444f424f849e2e4a129caf3006a27da127c633172908ee3198876846f082410c420395a22ba20adc3ad18ca0eba0aace6b042a39b2071c2fd0ac502b625b80df0401029e0538065015a049c11b823f014e0a4a056c0350159029e0718127014e346411f8065046e095a09ec2f90df9038e0538d1901c50416020803f01f1029e11f8065014e0414093823711e1041601a88a081c700d431a88ac815b18e4455403782e605b407a4035806a02b401b40a7896e094a01bc03502b604f401b8bed096e038c22c80a706d2301408281550c6a2d6c5c4918115c5055631a8b78827b00d425b8bed04a5041600c820081c712dc8598202813318e431a8b96806f00d40ad830317da037c18c4035847e00dc01a8099060e095204cc23f006e0c1c0718035013232bc082863902aa245a082c639096e094c5bb4037806e026431a8259049e12dc16d8007019604c421f84b50cea1ddc3bc890d094e1e0c32d80650cca04f412183aa806f18d412c824f096e001c33a8309020a0bfc04c84b50c6e07d428e82db0196) (ReplayFast.packedGroup 6 0x33442718dc680ef178c2f5807701a6080c6f38fb107263eb203bc5e3051a0a0c151403d862a012400380ab02be058403a803d02e206ac066807714d6077c5e7858b013646748cf824500960ba47ef82c2813729ac2c581df179e3ffc80b831d017602740b880490bc612bc04d9019055a18a4004800d0b26135c26e8cad021212ec1f384bd0162062c1a882bb23fe0b8204dca6b0b162f3c0ef8fff063a02742f18075095e133c2688509038a02c404d8695057a062c8ff81a5031a121c25d83750d7e08c40f684111c0d062e2f885e91f2607746e74077819a00f40248007015605842f18075031606f42a889fb0ad2467c2978077010d06f629985f102ab05546e581d71e01062e066815f007a06ac05d83150092001c055816100ea127c8269059010a16242c78533031617c40aa8f911f1a07bc69840cd807a012400380ab02c2178c03a819d032e0564066904d0b1e05e629991970be21a6a066c0850f0e067400380ab0bc601942e0820100ee14cc8cb85f1030e3944066887c82b314240bc8cad0c5100f618a8049000e02ac0af81610bc601d40ac819d032e02140de816d0a121a0c7e081790b7a040414f868f1bd2466c53a821101e606641d5803c82b30c5402480070156057c0b085e3040a29ac2c5806502b2088434791750a0a324c0c28245067908861108da903a6372a110c22103a617c46f742218be236ca0acc0ab03ba07440c381591ece17c47a8415994d605b42f1858f0d1e07ac2c191750d921414649837506124064118815900120a340cd80d3202e040a102c049000e02ac2f180750ae2163c347904d192608140eb81d1066a17ac7774205866607820f3c5f11b26072c6d941e19b52072c6c641bd810a02ac3c381cd0686465a0d6c591209a178c0cb8094834706742c68f830bd63eaa0cbc0490bc601d482c8197093e1a3c2c68c93033b22f47c085e91f0d065e82c849f08e2001c02480ab02be05842f18075062a065c6ec8f831f2a061c2f885eb051a3e8c7d585870a7a3f9c31785bd1bd2034a0cbc3e706ca001c02480ab20b201d418a81971b8207540ed8f4b1df2077c5e7906b048e16947c34197862a416424f8471000e0124055815f02c2178c03a819d030e465c6e88dd70bd6161c29e8ddd0c5e16f47f381971bd241ac164419d862a0f9c82c849f08e2001c02480ab02be058403a828d050a06748cd91670206435c3178caf01762ffc0f08ab8833b0a340ce91430b0e002c34a8ca7117906763ab85610c662baa057c09d23de02bc0e0412b825606f20c7c2211b65059e0c5876082933fe40c1800d04b105160a281d303963c4a0a2cee703b23d82041c8db01062a041798b6c825708140d181ac81671754024845122a602ac32a85ff2326164482685c523be13743478de903ce15c2043c257000e021c44e80b3009246f40af88f5110602ac03290e5014223cc192856105ba37648558dd28167021c44e88fb006a220a043c12b11f6012447a88db000e220c05582dd014202cc86b83df11fe0d9417c8633010e23f4433816100f102ce46d814704ae23dc05d80b31ab104ae25b863511fe04ac68c82928257001c12b824311e1044e02480aa821f059c0c94073841e01ca02ac25d04fd00be017805482170a8413440d182e208b2060c145001d00de01b800e817b24d445580b311d5018623884c6809302f408584a10a360f940248893000e41641b2818f05ba22ac01d80c0809318cc024851b1286001c05e804907ca22544618365031e0b741468060817b0124250851b20ba08ea027cce503a63382024d04f08a6146c02488770092413c20f851b000e343c5fb89171156043c4754049800e012482783e5209a013c032841f1a1e2fdc2d282dd160202a44504049809e413c229841f21ae01d443880071a1e2fdc05d804910ca0b74435885f016608f2027d04f08a621740278bf710f5013e8278435083e128482c90d707ca03c41b28d0f092a169435980d106460fe437586f5017a19240a4812b13e6013c51a40d1a09e114c068841f1a1e0f94581904d051236ec19590fd04f2159c089819c84f30b6c13c419da3ba0672144c4a1075e120413cc3150c590476034802481a3034413c89ef0a3628944a6800709420f9403a8633209a12fc1f08a270b82019420f8a211a1e16940368085023a34fa13cc2790a360f94144904d0b81073e03a821d09621702068c0070a360f9403a904d01ce170403281cf05ae03442d58e5e839f0b740e780cd10cd073e0e78e5e851301d410e821901ce031c8b4427987ca0b7c0c09175076107e67208f4d1ea5073e2d288fc82b718540008ca3039e30ea052c47d08f60c4c0fc8c9e809312841f2809d02b609e40488049014909e604e84a107ca0ecc4fd904f089e111c288403980721864144406b83560f7c0af806a8357019c1c083df209e107423a4097885e03ec04b83c880d7027423a841d0989019e1b183df21ae01d42578007013a02ac826847500ca1074217842d08460d3c1a3806b097e025c0b083cb22864614005919f061a0cec18a858320d6019c7f8827903560d7c1b38255046308c42f885eb1f5d0d9e055924505220b7444941ab815606ac29980d3046217c4132c26513ed0d8e1ef809d08ea0d3c04b858707950d862b0888a835734440b98361034606ac0d98ed686c3)))) (q (q (ReplayFast.packedGroup 6 0x175405d807e80e300a418b802f000e00142c182d32322323c020402b80520c5c0038059005e001c0508029062a057c0b08765114a061c015918d00b6491417683ab0b1e0b741b58364805700bc014800702c2061c050807111ea031c09c91910056016c922402b800e0b44015407180e200a418b800705ae00140b0820f0b1e02cc826825a80e300bc01480c7062e001c16b800502c2061c06580a102be22941078315231a01c413e91911ca20afc3478fb88083016423140318c7e2242017c041005e152c2b4402f81020104063802901560c542c680c5203207ac004819b005e36dc6d98dad1b52366c0d4910e805f001c05580c7010200a418b8315008203142b49019001200bc0f5819b0a9e1a3c2c68a6b0d92163c1ba919922ea00c40fa8683012a028c8b3819506ce0192051c00b003e01741db909b0cfe057c1b28c5323ea0a4405e80a31ac207a46ad4031800e0afc0588271209a04140028031066218cc32b402f83d6066c2c68a6b0d92163c1ba919922ea44cc1068fc1048e09c4079802f023e0d4c16e8dda805f36cc666802f1b5d03ce6ce8da11b4a332c0d980f2823f079435f8cd50daa333a082cdb11bc2368c36a8dbc81cb2204474805d006a0952040c04100520c542c180c50052031c0558007062e06b42c6815902f201042c18081062a041431281eb0ad2151408f80e500ba06640b98ada823f097413181991b0e367c0e58d9a820b05d46d681cb1b210396312863b0e921d1c35887030ade07a408f8d891b5608941474041800e140c28084f90a0a1334063802901560c5c18a858f226602540bc81cd008203940b08be306ca039c08281bd06ea0992072c0070a9204640de88c08083001c0af825300820012063c02901561544072815f018e05f42b484f922660254165417d8aa206ea063c551000e15a428084f90a0a00a405581e3248a0c5c06340e581ca01d42a885690a0a14040e680e50aa215a4280850317c600a40b0919f13f5039601483170aa249042a880291c8e16342c183150eae163c04e83cb13f6004c072416fa48a02f46ae8d611aa6355c6ad8625035e2bda072c0ab000e07ac2b4819b0a02078c06380bd248a354c6ae817f01d9031e0ce809503ae0cd42f585f11e3100ce0e682c1018e08640434029805215442b485010a0a00cc06f82ab04ae01ee109807a806700a401985510ad2160c0be8c8f03e6140427c850503c608cc04382952496073a019c0290aa2001c2b485030a0202ac02d8b0d00ca163c4fd90bb242e002c00d924501ca1aba018c0ad11160f5c4444029831a00cc003816f015616342c786c914d6069c8cc8375006206240148cc71ae2043435f81b510d50636003816f03c101060b991c5031900ce003816f0156070c282901902de14148ba816d03d60b8c14b80410342091c8ab85830156001c2c78c53006235c46638d511afa00cc6c141a18156001c282856922ea002c2a785830b1a163c899814118a647d4018924b017a35420b7c0190b0602ac00381e70b1a0c440f5868f01be323c0b785f92382112c2ff85d52092066414a8031034105be2c180df191e02ac1888075000e00c40b7902a83cf00648ba40818102087a0f0c0ab0385020604081d10396365a0e7c711047e2bca0e6c0f9043a021a0dec1790f0e06360de81af039606320dec1bd03a206b40d98cc8837b06340d98d08835b07846e041ab9e26378c0eb8f948347055429981af036633243c381dd1a2506860698d7883133aac74781d11ae902d67598e8b016a068c0d091cf1cf105ce0b9818903ae07440c681a91da906260f0817f0311069e36491990235069664881a918ad065e0d28eb2816b065c759405380a6475c0d180b5034b3aac0ee8d74816b02d448f41a39d663a2c0d38d0280a70a2c02980b5032f3a2c0d48ecc816b000c0ee824d016a331a08ec42708460fcc08e4145828a1e020c7c2dd10f505560aa869e82f307340c781d102f106367718da903ae3d2a037c2dd00de37620c5cf1d1be6075c7d540af895e0fb424f80ae82b3001c0ac85f103990566003815903cd05e60e58d9282b3001c0eb81d11689054e3ab812d0c5a450c21283c0821302ac0114103813a179c05740cd988e074c0ec8eee80b700f403a8049000e02ac02d80cd2496163401140cd80b600f4066858d2495033601e807500b6012400380ab21ca178c9258c3f09fe18a42004095812a37c42f58dc8812b17a41cc405b807a01d402480070156439458685e3012a056402d8400812b00f403a8049000e02ac8728b0d0bc6025402d809b837a05e203bca6b067242ac19d84cf166e02ac2b8405b8d1e324a01ec049000e02ac0b085e300ea00f42c8858d209a0d9403b81ad0346065c61f8fdd00b613fc80c862900960a440ea834880b7178c61f80750ae207148cf805b039e021a03bc03d0b2241342c68587062a012400380ab02c2178c03a80770ae21d5c0aa85eb013603346cc81d91be503362e0820100b5026e0ee81d7030e3c6c789828d0c4a230a03bc161007a164482680c106ca16342c383150092001c055815f00ea054c58291cf09fe412c08090190096314c03b919b019a405c1388103048e0d04146809b03a207e2066c255233501de80c804b0bc62f3c3149017195a01dc04d81dd1f263e3c1fb8e568137372c6e68d571b8a) (q (ReplayFast.packedGroup 6 0x3d94033876d0d66385a01ec049000e0b74093847706d6168c30b9153231a3762018c01104ae001c31080408023001c310803d002200a4055805708c6011c01a82cd006215846e582871de9015e0038011015600a401e820f004a01d4015815f161a019407380cf05b239746b484cb03b6077c737402b815621ec0c780931149004602480070c42118c1208317007a011c003862108c6090406f80111a8a00aa008c62100220bd4072401184fa00f402380070c42118c12080df02620bfc25a80250196083c007801105f5011e31a88a8807b083c0038621028e03c401e804721c6118c16b80cb00ae00ac17b814b02c9015e3108463028e017409e8164808f00f401280070c4200a40238463093a0b5c09e91ec808f083c03a8b0d00ca039c06782d90b5639740548360807b0094310814702c6114403a84af041e001c0598049005202ac0478315010a0954061919b03be0554095827d116900b64498c4b00b6224a015c6351211009631a802b004a001c077844d17e2224447d824101be00b42ea82fd20360c5c7f6402d804a2fc4003802b01de23ec448824101be2fb44548621089a242417b8ef50cc209ec0bb83111df500ae0128bf100550096012802d000e01d488880290156016c9228893005f244c496402d804a00ae3108674804b009431a8065000e0b7401580750032095c06f8bed01c622a448482f7041500ae133800705ba00140b09111242e1cfc01480ab0b2206642fc832d0e6a01bc2b088ba804b18d4003889100ea058488892170052222c2b08079011e162444686c700ee22042b68fb280030fb40328001004a0fb4015901108f611b416a8028804b4774000c3ed07e60094017802507da00ac808805700d2091c04a805707da00ac808802500d2091c366803d02da011c00381d300023ffc048807122ba00b2038c0911ffe011c0b684cf1fe6420408e406987da00ac808805700d20d7c01240698d9a02040434057807a00941f6802b20220fc41f98019000e035c094800103aa2fac5ea919307ee2fd201ec02507da00ac808803d06be0a6201ec3ed07e600be025824501d500960178c911902009412b835d042e2fcc6604025805e320464883ed00564044659847b08da00941da8425084e328c03880011ffe09dc62b8261007a031c5168a2a807b3ffc62b809f19220984003816b07da00ac8088cb306362fcc01e84f50b2e01a414b87270d421a74345826f00ae15147f98c06813f0fc428a8513197a32d427f80d080af315c02b802b084a10640c9819103e2069465e824f0a8632d2034c59704c246149018cbd180e14540f88057021e1514693402f804a00bc7ff800100d201c6051800680d3095c0038cab24860754038402f87da0fcc04f804b005e0064075402f800e00bc04f8425084e09dc23d846d07da00ac8088025076a11fc03480c5020a2fcc13080b103ba32746548bc30726085c5c58b6f06b204e4052402f813e11ec23683ed0056404401283b501b62fcc00391cf005e187401e409f804a028406d809f01e50286012847b08da0fb40159011076a001c90f8425084e09dc1f6802b2022028400c8257209604346458be1177e303c646839306b2033c4e3410d821a09f409d811f17bd04ee10a82611815047e1f6802b202231f45de8c7f07260d644e3410d87da00ac808810d023e033c10a868518f9047e1f6802b2022304c60a8bb507260d645c5410d87da00ac8088beb17aa033c34240a1a43e1094213827708fe11f423d846d00d203140828261014218040ee8bd5021a0d6a050c3ed005640444a789b10d0a02845f5410597c2077464240c598f607745ef4069989e07745ed402582da11fc23e8047018a00940ac80d7058e3ffc048802da2060472012c04702da11fc23e83f30846109c01682c7020a3ffc04884cf004a45748818068818b001c09d8001023e00b45f980c503a6185c654411f827600048eb804707da00ac8088159243e05cc6598c91182e320414c8cb5179a48ec1ac810d023e0a744dd4173800e035c0e9811e82b319440928bfc8277011c0b68fff01221c7c90184cf22ba047208fc3ed0056404432886cc820b11fc23e9137058d03ce1f6802b20220252015ca6b0055028e0518ca303aa2f9201ecbf503ba3302015c02b000d00be21284190bfa32746548c85193e2f9462783930bda06a4574402b807a00bc12282510846106409c83770d92106401e802f04a2091409c84250bfa0064015810501e607740ea8c9d1952321464f8001072617b47ff8ae90352313a079c03d005e0944122813901e60064651811f01463ffc000413989fe061208fc03d005e32441228c8118ae0984212842704ee094420c85fd03f632d40d28ad8820b00f40178251003203cc5fa8be50c3a2fba051c1d303a22fba017c0a30832108c01740a3813e028c079c02b0155028e20c8423005e1b2405140c797de328c09d8c16818b328c30c8cc081632f9430e8bf4814700f400c8095800e028c3668299012a07745fa40a387da019204ac6cd053207745ea83f717d502060408c19044e3262040c229046a303a038cbd517ea088c5ef403d884610645fe802f86ee16441b9402b87c6108c20c8373239e0dc2014c02f005201c4003816102be00ac18a85830b1a163c01e904d248a03040f1845105da3fc42b485ff070e) (ReplayFast.packedGroup 6 0x3e80c904b009604940ff84ff02da4064825800905e2330c0069019001607040078451000a005c18a834b00aa466a00bc00d0801003e82882a5003d003618b800d000e006400b825722ea490c6558092801b001c00d8017062e045418b801b001a005c1158256801b037c1888317004a011400b8019001e095c03a826d06560ba46a48239001a0c840764025802e00641578fd908c2113401a40218052029433a401b8032003c18880290ace159405280750cea118c0168021014d005e12b80df0556009400d8016804b037c00c82ab062e490c01f81c5008600342e083ed05660092021c257003204dc05f403f8032133c8f581c724860c5c15982ab004b095c1ab80bf08060242010c019001e04fc225808080370aac12b83171956008200bc31700f5005603a8017002a438c00d80ab005201f200ac087000e0b6400a8183002e2c342e08075002e009401484a109860e848888b0d0085009603a8017000e008c0128015222a005c03a8219043a01141254025802e2c342e04017800e005c197849f07ea05840af802b00ea012402d836520b20f7c01280290652164418a85890346013c05d80d300e205ba012c01702c20cac04280aa803700540c14017802a060c0b080e700ea07340b080e7002a01d48ef8016802b006c03a80150a120cbc024805b010e001c16f8ffd0302019492282d90521006e0318015802a003c26684d100bd005600a84fb09fa2f8c00d816101ce01d40e6401b80ea001c08484a10982106401f40158226006c0b0815f099e1334015800700ea15c418a8ff3009e055404d804900d6021c2be802502de0a1c00a80d28037006c2868b0d00ea4394024807680372c34267800700ea01442b88ff302ce016c0358d27038a167c00d82cf017a01d400a806880a32c3405590e30b8100fe0038075095e0c640818050802b114432a400d88b200342ea907101fa037c153851f01b100360068019002a15e407b8249062e409200ac00d003200fc0039193011a071c00a8317059e43b486581c51cc2163408a408d8032003406f803f08b20da400785af0b6a07dc0468317023502361f68019001e037420183170622048c21580fb05d2032202fc303005100fe06f8019001a053c2aa845906d2095c8e2819f002a04645f68311007e034c046403f803200340a7845906d2471400a8119052a0064006814f002a00fc9008119022e095c1ab805e802b095c18b80be801b4234006831721d9003612b80190bf2412c0068095073d003684685cf20fa17e42798459003208247dc8015001a151c09040a58ace0402051c5f71fed028600382dd05a6221a04fc955047e275a02ac211015a015413940938006027c20940218042024c71782151d51024e10b822f1c450076049839503aa0072010cea10042389204fc3551da5025608c807a812703fc0498dbf042a373a049c22f044636e2048c2a905560ac409a408f8372473c07c40859a9213a2041c2c5090644242b880ab066e0d12040c36903ed01e67e7862d0a960b92039c8b907ae22fa036c06d1249005e00b80e1010d01b6461806d004901c62ea86ce80c713fc031406f806608dc0434069810e15e400b405788de0e72027c1ab009e07740ec8d90809f1d6c7824047836e00f604890cb039900ee22c8304806b000c08a8c310d0d00b603a8011128100ae0188113005600b42eb803b007a011c20f80750ae200d424f810a808f01d48ec80af006900f601d802d085a2fdc003802b00ea183c1808c8f028600f43d2809d02a6260c24f906b09763f9c34183c90136010605e8166807700b42ee85d7084a01d4259803b0082183c1808c8f029a011c2b891670266462407c40478c1e01d40a99143093e41ac00d919f01f20822020c03b005a17742eb842d083e2fdc003802b00ea06c4039808300823fdc90187a5230a0f340b3805b0179010600380750ae20514055831517ad00ee0248037005a107c2168bf7000e00ac03a80ab0076183c1808c8f0286053401e85571fe602740a982e50976142c27f83c906e2021402d9245017a010201ec0750602323c016841f22ce489a01dc03d02c200b420f842d062a04b4023904d097e3fa4238862f00b6001c055802b248a2fdc003802b00ea435c2c380bb017a0dc46af80850076013a023c03d02c2001c0558bf7005612ec02d90d720b2491405d80bd010a010601d8cc4807b001c0558075020d00d665685bd1a4e14242b84031809200a2016c04901562fdc86b80bb0056016c05e80490052001c03a9245000e357c6ac81d3005a3552017c5f10bd63ed2016cd0f1275005e00b821a80571144015874508e2188c879402b8b22427a012c02500562fdc43a803510b900ae003885f005e00b4432886b005604bc35d86770e960c3c42e90b510d100be42f8865005e0c4418b803110d604b48bf403190ea346405c402f800a0b7442e402d9a3200ae43b863900b621d2012c879002318840038025002200b433a807500b6012401480ab248a00ba012c025000e188442e86ed05ba01d402480290156061c36e886e8023009400880310056057c7f1847108de438c0148b0d23ce1144043814106d203042c885890bf217fc173843102a21572015c0310022095c0038087009200a4055808f005605a40328643007a222c2b086c71f3a37ac0eb81d11e2a))) (q (q (ReplayFast.packedGroup 5 0x14c09c801d249600bc04c40538a1216e48ae805280b7001c0018a6b076200b40158fff179e077c15a804907c6016c0c2801d099e07146ca805380a603b202dc02d0056001c284915d00a63bd2001c24d036e14248eb81fd23ba00b4089801f05fa1c3c003800324962302015c02b0602007a027c0390066183c0274059803e00ac14d88ad113e0bac450402f94d623040bd8281013d009602b801f02da001c02c80250a0a016c01140258032186430d8059003e00440ff824700ae05b40038f931be63ec40e88f691ffe3d0c131809902023f3c012876d09fe15ec70d802f0179016e307807880b3007c02b80070602008e01186d880af00441238007003b17e42c6800e8023006400e800702920174008401d803e007404581df009900760038019002201740a48007003200440539175000e412c00f8ff923263ff400585f9010e1b6418f801c801b00340514055801a020a029c00d00a501460068196809f00340a9404d801a0182025c00d0a91011e0069156808b00347e04043801a4422020c00d078100fe0068c76807b00348cd403b801a459a01cc00d20d500de0068570806b00341634033801a0afa016c00d0631004616c82dd1445000e00180b4800b00ac01a8049000e0b74014802b000a001c2b08011125d0016006802d000a01240558dd9006600d600888948067001c00883aa805b00340158004804b00341a64023801a016200fc00d0142001200dc00d0036008c006801b0ae2003c00f804900b6057c03380bb0081007e006801b000a007c30c818a803f003430d80048037044c006801b000a186400680cc8037003401e400f801e17e200cc00d0009003e006800f23ae00dc29b853b02ae00642258691027e175403781b105c61a1a00cc00d001e475c0e680450a6e14ec2c38019003e006c0068046803f003401981cd00de0e9c074401b801a056c0ab81cd006e03d400d908d0076173c02b820705c60e0c0ae401b801a00cc87e81cc803300340e6803309e643f2007c00d0a8214ec00c8591003617548a9800f0ae22f040e686910bf61064081801f0762129200fc04d067d006e2c8800d0032150429b853b003645742b880331b2a072418381850b4201ba00dc0190a8214dc29d8315033242ec00f801b001a014c095401f801a0ec453580228037003400d8a6b1fd6073200dc8bb00e6044200cc0370a8214dc29d8101003241f42c881990036473c80c904b0096023c00f801100d9007e00680388037003418c804f039a006c3ce812a8037003406991e700b2468200cc00d0a7617540078571039a00cc83e834b09e61a4413a8627198603a40ff80130381) (ReplayFast.packedGroup 3 0x7c02b80191a320bbc18e800d0072003c2848bf30c5240641568559037e0324004804722d602dc22c820d0242164404b82dd00fd005600b8003000e29ac0fe80150b16057c024845100520da400783150a120d7c01e8045203200240cd827100b1005600b81fd00060c5400f80570065004600a81810021005e002801f0006000418a8017049a452c01d80410ce9005e0018315003e0094027867480070074001800714d6005c014802f003e0094026858f075e097c2418034805f001c0188016803b0014001801101aa007c01682b90002027415b8487063a0c9c397805b094a007c01f800300220c9c012800700a2)) (q (ReplayFast.packedGroup 2 0x5c418090cf1f9e0c2c18f804f0202012c20f8431085a16242c3801300160924283837104d50046002801f000e4824007c009004500360148049001a00b401580090ce9003600f831500860084004c01f003234640138462800705c46dd80368003001c0b680030022005c00a8001062a035404481fd000a) (ReplayFast.packedGroup 1 0x5000e00240118001001a000c0058005003e0c047e7860f020200ec2c480548017002c0038005001d002e003800d0002006c002801f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24921 : (runProg 6 (evenMask 217) (s24921,get4 s24921 0) p24921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h62 h64 h78 h88 h92 h96 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u96 (R u88 Z1236 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1242 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1245 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1247 88) 96) 120)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4322 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1284,(R (R Z5093 u78 78) u86 86),Z1284,Z1284⟩,⟨Z2199,Z6136,Z2199,Z2199⟩,⟨(R (R Z3104 u92 92) u128 128),Z7098,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R (R Z4754 u8 8) u72 72) u78 78) u87 87),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1421,Z5236,Z1421,Z1421⟩,⟨(R u109 Z2325 109),Z6518,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3493,(R Z7309 u16 16),Z3493,Z3493⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4838 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u96 Z1602 96),(R (R Z5424 u86 86) u87 87),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2553 113),(R Z6774 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3737,(R Z7449 u92 92),Z3737,Z3737⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z4954 u86 86),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u109 Z1918 109),Z5646,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2869 120),(R Z6928 u16 16),(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨(R Z4058 u84 84),(R Z7736 u92 92),(R Z4058 u84 84),(R Z4058 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4412 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1316,(R Z5118 u78 78),Z1316,Z1316⟩,⟨(R u107 Z2230 107),(R Z6236 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3211,(R Z7175 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z267,(R (R Z4773 u8 8) u72 72),Z267,Z267⟩,⟨Z1489,Z5282,Z1489,Z1489⟩,⟨(R u109 Z2357 109),Z6584,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3561,(R (R Z7343 u16 16) u92 92),Z3561,Z3561⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4871 u8 8) u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5448 u86 86),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2614 113),Z6812,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3823,Z7496,Z3823,Z3823⟩⟩,⟨⟨Z991,Z4979,Z991,Z991⟩,⟨Z1981,Z5744,Z1981,Z1981⟩,⟨Z2942,Z6951,Z2942,Z2942⟩,⟨(R Z4124 u78 78),Z7783,(R Z4124 u78 78),(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1339,(R Z5171 u78 78),Z1339,Z1339⟩,⟨(R u43 Z2250 43),Z6332,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3322,(R Z7217 u92 92),Z3322,Z3322⟩⟩,⟨⟨Z406,(R (R (R Z4796 u8 8) u72 72) u84 84),Z406,Z406⟩,⟨Z1514,(R (R Z5337 u84 84) u87 87),Z1514,Z1514⟩,⟨(R Z2484 u128 128),Z6694,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3610,(R Z7377 u16 16),Z3610,Z3610⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4897 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1782,(R Z5500 u86 86),Z1782,Z1782⟩,⟨(R u120 Z2671 120),Z6857,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3882,Z7557,Z3882,Z3882⟩⟩,⟨⟨(R (R Z1089 u86 86) u87 87),Z5007,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z2018,(R Z5992 u92 92),Z2018,Z2018⟩,⟨(R Z2995 u126 126),(R Z6992 u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩,(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4735 u8 8) u72 72) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1362,(R (R Z5208 u86 86) u87 87),Z1362,Z1362⟩,⟨(R u45 Z2301 45),(R Z6412 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3439,Z7270,Z3439,Z3439⟩⟩,⟨⟨Z505,(R (R (R Z4817 u8 8) u72 72) u87 87),Z505,Z505⟩,⟨(R u96 Z1546 96),(R Z5370 u84 84),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2517 113),Z6735,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3682,Z7412,Z3682,Z3682⟩⟩,⟨⟨(R u96 Z822 96),Z4928,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1863,(R Z5561 u87 87),Z1863,Z1863⟩,⟨(R u62 Z2754 62),Z6898,(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨(R (R Z4008 u8 8) u72 72),Z7608,(R (R Z4008 u8 8) u72 72),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨Z1159,(R Z5064 u78 78),Z1159,Z1159⟩,⟨Z2086,(R Z6062 u92 92),Z2086,Z2086⟩,⟨Z3047,Z7010,Z3047,Z3047⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4338 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1304,(R (R Z5097 u78 78) u86 86),Z1304,Z1304⟩,⟨Z2203,Z6156,Z2203,Z2203⟩,⟨(R u45 Z3121 45),Z7137,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4759 u8 8) u72 72) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1428,Z5247,Z1428,Z1428⟩,⟨Z2329,(R Z6537 u92 92),Z2329,Z2329⟩,⟨Z3500,(R Z7315 u16 16),Z3500,Z3500⟩⟩,⟨⟨Z559,(R (R Z4844 u8 8) u72 72),Z559,Z559⟩,⟨Z1610,(R Z5432 u86 86),Z1610,Z1610⟩,⟨(R u113 Z2557 113),Z6780,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3758,Z7455,Z3758,Z3758⟩⟩,⟨⟨(R Z934 u86 86),(R Z4959 u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1939,Z5662,Z1939,Z1939⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6933,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩,⟨(R Z4068 u87 87),(R Z7741 u92 92),(R Z4068 u87 87),(R Z4068 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4436,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1320,(R Z5127 u78 78),Z1320,Z1320⟩,⟨(R u107 Z2236 107),(R (R Z6256 u16 16) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3252,(R Z7181 u16 16),Z3252,Z3252⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4779 u8 8) u72 72),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1494,Z5300,Z1494,Z1494⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6594,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3574,(R Z7351 u16 16),Z3574,Z3574⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4877 u8 8) u72 72),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1754,(R Z5455 u86 86),Z1754,Z1754⟩,⟨Z2628,(R Z6839 u92 92),Z2628,Z2628⟩,⟨Z3848,(R Z7522 u92 92),Z3848,Z3848⟩⟩,⟨⟨Z998,Z4986,Z998,Z998⟩,⟨Z1988,Z5793,Z1988,Z1988⟩,⟨Z2962,(R Z6961 u92 92),Z2962,Z2962⟩,⟨(R Z4138 u78 78),Z7791,(R Z4138 u78 78),(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4532,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1343,(R Z5184 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2270 107),Z6350,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3339,Z7239,Z3339,Z3339⟩⟩,⟨⟨Z459,(R (R (R Z4801 u8 8) u72 72) u86 86),Z459,Z459⟩,⟨Z1518,(R Z5347 u84 84),Z1518,Z1518⟩,⟨(R u49 Z2496 49),Z6716,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3633,(R Z7381 u16 16),Z3633,Z3633⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4906 u78 78) u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),(R Z5515 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2694 49),Z6871,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3889,Z7586,Z3889,Z3889⟩⟩,⟨⟨(R Z1094 u87 87),Z5024,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2044,Z6008,Z2044,Z2044⟩,⟨Z2999,(R Z6996 u92 92),Z2999,Z2999⟩,(R Z4198 u87 87)⟩⟩,⟨⟨⟨Z139,(R (R Z4739 u8 8) u72 72),Z139,Z139⟩,⟨Z1382,(R Z5213 u86 86),Z1382,Z1382⟩,⟨(R u45 Z2312 45),Z6420,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3455,(R Z7294 u16 16),Z3455,Z3455⟩⟩,⟨⟨Z509,(R (R (R Z4821 u8 8) u72 72) u87 87),Z509,Z509⟩,⟨Z1584,(R Z5394 u84 84),Z1584,Z1584⟩,⟨Z2522,Z6743,Z2522,Z2522⟩,⟨Z3694,Z7418,Z3694,Z3694⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4934,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1879,(R Z5580 u87 87),Z1879,Z1879⟩,⟨(R (R Z2785 u86 86) u126 126),Z6908,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,⟨(R (R Z4024 u8 8) u72 72),Z7628,(R (R Z4024 u8 8) u72 72),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨Z1163,(R Z5070 u78 78),Z1163,Z1163⟩,⟨(R Z2097 u72 72),Z6072,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u64 Z3063 64),Z7017,(R u64 Z3063 64),(R u64 Z3063 64)⟩,(R Z4262 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4358 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1308,(R (R Z5106 u78 78) u87 87),Z1308,Z1308⟩,⟨(R u43 Z2213 43),Z6198,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3150 109),Z7147,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4763 u8 8) u72 72) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1436 u32 32),Z5255,(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u45 Z2333 45),(R Z6554 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3521,(R Z7323 u16 16),Z3521,Z3521⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4851 u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u96 (R u88 Z1653 88) 96),(R Z5437 u86 86),(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨(R u49 Z2576 49),Z6788,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3774,Z7459,Z3774,Z3774⟩⟩,⟨⟨Z960,(R Z4965 u86 86),Z960,Z960⟩,⟨Z1959,Z5695,Z1959,Z1959⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6938,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩,⟨Z4078,(R Z7763 u92 92),Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4458,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1324,(R Z5135 u78 78),Z1324,Z1324⟩,⟨(R u107 Z2240 107),(R Z6280 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3262 u128 128),Z7191,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z300,(R (R (R (R Z4785 u8 8) u72 72) u84 84) u87 87),Z300,Z300⟩,⟨Z1500,(R (R (R Z5313 u84 84) u86 86) u87 87),Z1500,Z1500⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6620,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3583,(R (R Z7357 u16 16) u92 92),Z3583,Z3583⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4883 u8 8) u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1769,(R Z5463 u86 86),Z1769,Z1769⟩,⟨Z2652,(R Z6844 u92 92),Z2652,Z2652⟩,⟨Z3868,(R Z7527 u92 92),Z3868,Z3868⟩⟩,⟨⟨Z1005,Z4994,Z1005,Z1005⟩,⟨Z1992,Z5956,Z1992,Z1992⟩,⟨Z2976,Z6965,Z2976,Z2976⟩,⟨(R Z4146 u78 78),Z7813,(R Z4146 u78 78),(R Z4146 u78 78)⟩⟩⟩,⟨⟨⟨Z88,Z4592,Z88,Z88⟩,⟨Z1353,(R Z5195 u84 84),Z1353,Z1353⟩,⟨(R u107 Z2274 107),Z6368,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3375,(R Z7248 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z478,(R (R (R Z4806 u8 8) u72 72) u86 86),Z478,Z478⟩,⟨Z1527,(R Z5355 u84 84),Z1527,Z1527⟩,⟨(R u113 Z2508 113),(R Z6721 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3641,(R Z7392 u16 16),Z3641,Z3641⟩⟩,⟨⟨Z772,(R Z4910 u78 78),Z772,Z772⟩,⟨Z1833,(R Z5526 u87 87),Z1833,Z1833⟩,⟨(R u113 Z2714 113),(R Z6885 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨(R (R Z3984 u8 8) u72 72),(R Z7593 u92 92),(R (R Z3984 u8 8) u72 72),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨Z1103,Z5039,Z1103,Z1103⟩,⟨Z2050,Z6020,Z2050,Z2050⟩,⟨(R u107 Z3031 107),Z7001,(R u107 Z3031 107),(R u107 Z3031 107)⟩,Z4208⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4744 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1407 u92 92),(R Z5221 u86 86),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2316 109),Z6434,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3462,(R Z7299 u16 16),Z3462,Z3462⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4827 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1588,(R Z5407 u84 84),Z1588,Z1588⟩,⟨(R u49 Z2528 49),(R Z6764 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3712,(R Z7434 u92 92),Z3712,Z3712⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4940 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1884,Z5593,Z1884,Z1884⟩,⟨(R Z2810 u56 56),(R Z6919 u16 16),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨(R (R Z4032 u8 8) u72 72),(R Z7693 u92 92),(R (R Z4032 u8 8) u72 72),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨Z1167,(R (R Z5076 u78 78) u84 84),Z1167,Z1167⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6088,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z3070 64),Z7029,(R u64 Z3070 64),(R u64 Z3070 64)⟩,(R Z4272 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4376 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1312,(R (R Z5110 u78 78) u87 87),Z1312,Z1312⟩,⟨(R u107 Z2226 107),Z6226,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 (R u62 Z3171 62) 64),Z7165,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4769 u8 8) u72 72) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1467,Z5263,Z1467,Z1467⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6562 u92 92),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3553,(R Z7327 u16 16),Z3553,Z3553⟩⟩,⟨⟨Z602,(R (R Z4858 u8 8) u72 72),Z602,Z602⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),(R Z5443 u86 86),(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,⟨(R u113 Z2602 113),Z6800,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3799,Z7481,Z3799,Z3799⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z4971 u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1967,Z5722,Z1967,Z1967⟩,⟨(R u113 Z2924 113),Z6944,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z4100,Z7776,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4482,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1330,(R Z5143 u78 78),Z1330,Z1330⟩,⟨(R u43 Z2244 43),(R Z6312 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7200,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z4790 u8 8) u72 72) u84 84),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1507,(R (R Z5328 u84 84) u87 87),Z1507,Z1507⟩,⟨(R Z2457 u16 16),Z6680,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3593,(R Z7365 u16 16),Z3593,Z3593⟩⟩,⟨⟨Z676,(R (R Z4889 u8 8) u72 72),Z676,Z676⟩,⟨Z1778,(R Z5487 u86 86),Z1778,Z1778⟩,⟨Z2662,Z6851,Z2662,Z2662⟩,⟨Z3876,Z7534,Z3876,Z3876⟩⟩,⟨⟨Z1065,Z5001,Z1065,Z1065⟩,⟨Z1996,Z5978,Z1996,Z1996⟩,⟨Z2988,(R Z6982 u92 92),Z2988,Z2988⟩,(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4692,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1357 u92 92),(R Z5202 u84 84),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2278 107),Z6388,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3432,(R Z7255 u92 92),Z3432,Z3432⟩⟩,⟨⟨Z489,(R (R (R Z4812 u8 8) u72 72) u86 86),Z489,Z489⟩,⟨(R u62 Z1537 62),(R Z5360 u84 84),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u113 Z2512 113),Z6726,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3672,Z7402,Z3672,Z3672⟩⟩,⟨⟨Z776,(R Z4922 u86 86),Z776,Z776⟩,⟨Z1853,(R Z5539 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2725 113),Z6892,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨(R (R Z3998 u8 8) u72 72),Z7600,(R (R Z3998 u8 8) u72 72),(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨Z1113,(R (R Z5057 u78 78) u84 84),Z1113,Z1113⟩,⟨(R (R Z2072 u8 8) u56 56),Z6044,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R u107 Z3041 107),Z7005,(R u107 Z3041 107),(R u107 Z3041 107)⟩,Z4220⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4750 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1411 u92 92),(R Z5226 u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2321 109),Z6442,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3467,(R Z7303 u16 16),Z3467,Z3467⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4832 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1592,(R (R Z5418 u86 86) u87 87),Z1592,Z1592⟩,⟨(R u113 Z2549 113),(R Z6770 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3719,(R Z7444 u92 92),Z3719,Z3719⟩⟩,⟨⟨Z895,(R Z4947 u84 84),Z895,Z895⟩,⟨Z1888,Z5607,Z1888,Z1888⟩,⟨(R u120 Z2819 120),(R Z6924 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩,⟨(R (R Z4048 u8 8) u72 72),Z7728,(R (R Z4048 u8 8) u72 72),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨Z1275,(R (R Z5087 u78 78) u84 84),Z1275,Z1275⟩,⟨Z2176,Z6112,Z2176,Z2176⟩,⟨(R (R Z3100 u92 92) u128 128),Z7073,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩,(R Z4310 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4324 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1293,(R (R Z5094 u78 78) u86 86),Z1293,Z1293⟩,⟨Z2200,Z6140,Z2200,Z2200⟩,⟨Z3105,(R Z7128 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4755 u8 8) u72 72) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1422,Z5241,Z1422,Z1422⟩,⟨(R u109 Z2326 109),(R Z6533 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3495,(R (R Z7310 u16 16) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4840 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 Z1604 96),(R (R Z5428 u86 86) u87 87),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2554 113),(R Z6775 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3739,(R Z7451 u92 92),Z3739,Z3739⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z4955 u86 86),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u109 Z1924 109),Z5651,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6929 u16 16),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,⟨(R Z4062 u86 86),(R Z7737 u92 92),(R Z4062 u86 86),(R Z4062 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4420 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1317,(R Z5122 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2232 107),(R Z6242 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3215 64),(R Z7177 u16 16),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨Z272,(R (R Z4775 u8 8) u72 72),Z272,Z272⟩,⟨Z1490,Z5291,Z1490,Z1490⟩,⟨(R u109 Z2360 109),Z6586,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3563,(R Z7345 u16 16),Z3563,Z3563⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4873 u8 8) u72 72),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1731,(R Z5449 u86 86),Z1731,Z1731⟩,⟨(R u113 Z2616 113),Z6813,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3830,(R Z7512 u92 92),Z3830,Z3830⟩⟩,⟨⟨Z992,Z4982,Z992,Z992⟩,⟨Z1982,Z5746,Z1982,Z1982⟩,⟨Z2946,Z6953,Z2946,Z2946⟩,⟨(R (R Z4126 u78 78) u84 84),Z7787,(R (R Z4126 u78 78) u84 84),(R (R Z4126 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4502,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1340,(R Z5173 u78 78),Z1340,Z1340⟩,⟨(R u43 Z2251 43),Z6334,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3324,Z7218,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4798 u8 8) u72 72) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1515,(R (R Z5339 u84 84) u87 87),Z1515,Z1515⟩,⟨(R Z2485 u128 128),Z6696,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3613,(R Z7378 u16 16),Z3613,Z3613⟩⟩,⟨⟨Z696,(R (R Z4902 u8 8) u72 72),Z696,Z696⟩,⟨Z1784,(R Z5502 u86 86),Z1784,Z1784⟩,⟨(R Z2678 u84 84),Z6863,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3883,Z7562,Z3883,Z3883⟩⟩,⟨⟨(R (R Z1090 u86 86) u87 87),Z5009,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z2021,Z5994,Z2021,Z2021⟩,⟨Z2996,(R Z6993 u92 92),Z2996,Z2996⟩,(R Z4192 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4736 u8 8) u72 72) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1365,(R Z5209 u86 86),Z1365,Z1365⟩,⟨(R u45 Z2306 45),Z6414,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3451,Z7276,Z3451,Z3451⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4818 u8 8) u72 72) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R Z5372 u84 84),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R u113 Z2518 113),(R Z6738 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3683,(R Z7413 u92 92),Z3683,Z3683⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4930,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1873,(R Z5565 u87 87),Z1873,Z1873⟩,⟨(R Z2757 u56 56),(R Z6901 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨(R (R Z4016 u8 8) u72 72),Z7609,(R (R Z4016 u8 8) u72 72),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨Z1160,(R Z5066 u78 78),Z1160,Z1160⟩,⟨(R u120 Z2087 120),(R Z6064 u92 92),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z3052,Z7012,Z3052,Z3052⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4340 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1305,(R (R Z5101 u78 78) u86 86),Z1305,Z1305⟩,⟨Z2204,Z6178,Z2204,Z2204⟩,⟨(R u109 Z3143 109),Z7140,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4760 u8 8) u72 72) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1429,Z5249,Z1429,Z1429⟩,⟨(R u45 Z2330 45),(R Z6542 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3503,(R Z7316 u16 16),Z3503,Z3503⟩⟩,⟨⟨Z565,(R (R Z4846 u8 8) u72 72),Z565,Z565⟩,⟨Z1611,(R Z5434 u86 86),Z1611,Z1611⟩,⟨(R u113 Z2558 113),(R Z6783 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3759,Z7456,Z3759,Z3759⟩⟩,⟨⟨Z936,(R Z4960 u86 86),Z936,Z936⟩,⟨Z1943,Z5672,Z1943,Z1943⟩,⟨(R u120 Z2878 120),Z6935,(R u120 Z2878 120),(R u120 Z2878 120)⟩,⟨Z4070,(R Z7742 u92 92),Z4070,Z4070⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4440,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1321,(R Z5129 u78 78),Z1321,Z1321⟩,⟨(R u107 Z2237 107),(R Z6258 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3258 u128 128),(R Z7183 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R Z4781 u8 8) u72 72),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1497,Z5304,Z1497,Z1497⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6596,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3575,(R (R Z7353 u16 16) u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4878 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1755,(R Z5457 u86 86),Z1755,Z1755⟩,⟨(R Z2649 u56 56),(R Z6840 u92 92),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3854,(R Z7523 u92 92),Z3854,Z3854⟩⟩,⟨⟨Z999,Z4988,Z999,Z999⟩,⟨Z1989,Z5795,Z1989,Z1989⟩,⟨(R u62 Z2965 62),Z6962,(R u62 Z2965 62),(R u62 Z2965 62)⟩,⟨(R Z4140 u78 78),Z7792,(R Z4140 u78 78),(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4534,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1350,(R Z5186 u78 78),Z1350,Z1350⟩,⟨(R u107 Z2271 107),Z6352,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3357,Z7242,Z3357,Z3357⟩⟩,⟨⟨Z471,(R (R (R Z4802 u8 8) u72 72) u86 86),Z471,Z471⟩,⟨Z1519,(R Z5351 u84 84),Z1519,Z1519⟩,⟨(R u49 Z2505 49),Z6717,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3635,(R Z7384 u16 16),Z3635,Z3635⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4907 u78 78) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),(R Z5516 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2708 113),Z6872,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨(R (R Z3974 u8 8) u72 72),(R Z7588 u92 92),(R (R Z3974 u8 8) u72 72),(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨Z1100,Z5026,Z1100,Z1100⟩,⟨Z2046,Z6012,Z2046,Z2046⟩,⟨(R u43 Z3009 43),(R Z6997 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R Z4200 u87 87)⟩⟩,⟨⟨⟨Z141,(R (R Z4740 u8 8) u72 72),Z141,Z141⟩,⟨Z1383,(R Z5214 u86 86),Z1383,Z1383⟩,⟨(R u109 Z2313 109),Z6422,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3456,(R Z7296 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4823 u8 8) u72 72) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1585,(R Z5396 u84 84),Z1585,Z1585⟩,⟨(R u49 Z2523 49),(R Z6748 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3707,Z7419,Z3707,Z3707⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4936,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1881,(R Z5585 u87 87),Z1881,Z1881⟩,⟨Z2787,Z6915,Z2787,Z2787⟩,⟨(R (R Z4026 u8 8) u72 72),(R Z7688 u92 92),(R (R Z4026 u8 8) u72 72),(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨Z1164,(R Z5072 u78 78),Z1164,Z1164⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6074,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z3065 64),Z7018,(R u64 Z3065 64),(R u64 Z3065 64)⟩,(R Z4266 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4360 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1309,(R (R Z5107 u78 78) u87 87),Z1309,Z1309⟩,⟨(R u43 Z2214 43),Z6206,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3151 109),Z7149,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4765 u8 8) u72 72) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1437,Z5257,Z1437,Z1437⟩,⟨(R u45 Z2334 45),(R Z6556 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3522,(R Z7324 u16 16),Z3522,Z3522⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4853 u8 8) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u96 Z1654 96),(R Z5438 u86 86),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2579 49),Z6789,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3793,Z7464,Z3793,Z3793⟩⟩,⟨⟨Z962,(R Z4966 u87 87),Z962,Z962⟩,⟨Z1962,Z5699,Z1962,Z1962⟩,⟨(R (R u120 Z2887 120) u128 128),Z6941,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,⟨Z4080,(R Z7764 u92 92),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4466,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1325,(R Z5137 u78 78),Z1325,Z1325⟩,⟨(R u107 Z2241 107),Z6296,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7192 u92 92),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z320,(R (R (R Z4786 u8 8) u72 72) u84 84),Z320,Z320⟩,⟨Z1501,(R (R Z5314 u84 84) u86 86),Z1501,Z1501⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6638,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3585,(R (R Z7358 u16 16) u92 92),Z3585,Z3585⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4884 u8 8) u72 72),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1774,(R Z5480 u86 86),Z1774,Z1774⟩,⟨(R Z2653 u56 56),Z6848,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3873,Z7531,Z3873,Z3873⟩⟩,⟨⟨Z1009,Z4996,Z1009,Z1009⟩,⟨Z1993,Z5960,Z1993,Z1993⟩,⟨Z2982,Z6966,Z2982,Z2982⟩,⟨(R Z4148 u78 78),Z7827,(R Z4148 u78 78),(R Z4148 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1354 u92 92),(R Z5196 u84 84),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2275 107),Z6372,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3388,(R Z7249 u92 92),Z3388,Z3388⟩⟩,⟨⟨Z483,(R (R (R Z4807 u8 8) u72 72) u86 86),Z483,Z483⟩,⟨(R u62 Z1528 62),(R Z5356 u84 84),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u113 Z2509 113),Z6722,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3653,(R Z7393 u16 16),Z3653,Z3653⟩⟩,⟨⟨Z773,(R Z4916 u78 78),Z773,Z773⟩,⟨Z1837,(R Z5529 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2718 113),Z6886,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨(R (R (R Z3990 u8 8) u72 72) u86 86),(R Z7595 u92 92),(R (R (R Z3990 u8 8) u72 72) u86 86),(R (R (R Z3990 u8 8) u72 72) u86 86)⟩⟩,⟨⟨Z1104,Z5044,Z1104,Z1104⟩,⟨Z2051,Z6032,Z2051,Z2051⟩,⟨(R u107 Z3033 107),Z7002,(R u107 Z3033 107),(R u107 Z3033 107)⟩,Z4210⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4745 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1408 u92 92),(R Z5222 u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2317 109),Z6436,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3463,(R Z7300 u16 16),Z3463,Z3463⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4829 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1589,(R Z5409 u84 84),Z1589,Z1589⟩,⟨(R u49 Z2529 49),(R Z6766 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3713,Z7435,Z3713,Z3713⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4941 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1885,Z5595,Z1885,Z1885⟩,⟨(R u120 Z2815 120),(R Z6921 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨(R (R Z4038 u8 8) u72 72),(R Z7695 u92 92),(R (R Z4038 u8 8) u72 72),(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨Z1168,(R (R Z5077 u78 78) u84 84),Z1168,Z1168⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6092,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3080,Z7032,Z3080,Z3080⟩,(R Z4294 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4378 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1313,(R (R Z5112 u78 78) u87 87),Z1313,Z1313⟩,⟨(R u107 Z2227 107),(R Z6233 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 (R u62 Z3173 62) 64),Z7168,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4770 u8 8) u72 72) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1468,Z5265,Z1468,Z1468⟩,⟨(R u45 Z2338 45),Z6572,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3557,(R Z7328 u16 16),Z3557,Z3557⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4868 u8 8) u72 72),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5445 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2603 113),Z6801,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3800,Z7483,Z3800,Z3800⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4973 u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1968,Z5729,Z1968,Z1968⟩,⟨(R u113 Z2928 113),Z6946,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z4104,Z7777,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4486,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1332,(R Z5145 u78 78),Z1332,Z1332⟩,⟨(R u43 Z2245 43),Z6314,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z7204,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (R Z4791 u8 8) u72 72) u84 84),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1509,(R (R Z5329 u84 84) u87 87),Z1509,Z1509⟩,⟨Z2476,Z6682,Z2476,Z2476⟩,⟨Z3595,(R Z7366 u16 16),Z3595,Z3595⟩⟩,⟨⟨Z688,(R (R Z4891 u8 8) u72 72),Z688,Z688⟩,⟨Z1779,(R Z5491 u86 86),Z1779,Z1779⟩,⟨(R u120 Z2665 120),Z6852,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3878,Z7535,Z3878,Z3878⟩⟩,⟨⟨Z1067,Z5003,Z1067,Z1067⟩,⟨Z2006,Z5980,Z2006,Z2006⟩,⟨Z2992,Z6983,Z2992,Z2992⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1359 u92 92),(R Z5203 u84 84),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2294,Z6392,Z2294,Z2294⟩,⟨Z3433,Z7259,Z3433,Z3433⟩⟩,⟨⟨Z499,(R (R (R Z4813 u8 8) u72 72) u87 87),Z499,Z499⟩,⟨(R u62 Z1538 62),(R Z5362 u84 84),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u113 Z2513 113),Z6727,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3675,Z7403,Z3675,Z3675⟩⟩,⟨⟨(R u96 Z809 96),Z4924,(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1856,(R Z5541 u87 87),Z1856,Z1856⟩,⟨(R u113 Z2726 113),Z6893,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨(R (R Z4000 u8 8) u72 72),Z7601,(R (R Z4000 u8 8) u72 72),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨Z1114,(R (R Z5059 u78 78) u87 87),Z1114,Z1114⟩,⟨(R u120 Z2078 120),Z6046,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u107 Z3042 107),Z7006,(R u107 Z3042 107),(R u107 Z3042 107)⟩,Z4224⟩⟩,⟨⟨⟨Z176,(R (R (R Z4751 u8 8) u72 72) u78 78),Z176,Z176⟩,⟨Z1415,(R Z5230 u87 87),Z1415,Z1415⟩,⟨(R u109 Z2322 109),Z6498,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3488,(R Z7304 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4833 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1594 u32 32),(R (R Z5419 u86 86) u87 87),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u113 Z2550 113),(R Z6771 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3724,(R Z7445 u92 92),Z3724,Z3724⟩⟩,⟨⟨Z907,(R Z4949 u84 84),Z907,Z907⟩,⟨Z1889,Z5625,Z1889,Z1889⟩,⟨(R u120 Z2821 120),(R Z6925 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩,⟨(R Z4052 u78 78),(R Z7733 u92 92),(R Z4052 u78 78),(R Z4052 u78 78)⟩⟩,⟨⟨Z1276,(R (R (R Z5088 u78 78) u86 86) u87 87),Z1276,Z1276⟩,⟨Z2177,Z6116,Z2177,Z2177⟩,⟨(R (R Z3101 u92 92) u128 128),Z7078,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩,(R (R Z4316 u86 86) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4328 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1301,(R (R Z5095 u78 78) u86 86),Z1301,Z1301⟩,⟨Z2201,Z6152,Z2201,Z2201⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7130 u92 92),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R (R Z4756 u8 8) u72 72) u78 78),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1423,Z5242,Z1423,Z1423⟩,⟨(R u109 Z2327 109),(R Z6534 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3496,(R Z7311 u16 16),Z3496,Z3496⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4841 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u96 Z1605 96),(R (R Z5430 u86 86) u87 87),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2555 113),(R Z6777 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3741,Z7453,Z3741,Z3741⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4957 u86 86),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u109 Z1925 109),Z5655,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2872 120),(R Z6930 u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨(R Z4064 u86 86),(R Z7738 u92 92),(R Z4064 u86 86),(R Z4064 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4422,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1318,(R Z5124 u78 78),Z1318,Z1318⟩,⟨(R u107 Z2233 107),(R Z6244 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3220 64),(R (R Z7178 u16 16) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z4776 u8 8) u72 72),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1491,Z5295,Z1491,Z1491⟩,⟨(R (R Z2381 u78 78) u126 126),Z6588,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3569,(R Z7348 u16 16),Z3569,Z3569⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4875 u8 8) u72 72),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1742,(R Z5451 u86 86),Z1742,Z1742⟩,⟨(R u113 Z2617 113),Z6830,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3842,Z7513,Z3842,Z3842⟩⟩,⟨⟨Z993,Z4983,Z993,Z993⟩,⟨Z1984,Z5751,Z1984,Z1984⟩,⟨(R u62 Z2958 62),Z6954,(R u62 Z2958 62),(R u62 Z2958 62)⟩,⟨(R (R Z4128 u78 78) u84 84),Z7788,(R (R Z4128 u78 78) u84 84),(R (R Z4128 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4518,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1341,(R Z5178 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2252 43),Z6336,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3326,Z7225,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z4799 u8 8) u72 72) u86 86) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1516,(R Z5340 u84 84),Z1516,Z1516⟩,⟨(R Z2486 u128 128),Z6713,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3620,(R Z7379 u16 16),Z3620,Z3620⟩⟩,⟨⟨(R Z697 u16 16),(R Z4904 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5507 u86 86),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2681,Z6869,Z2681,Z2681⟩,⟨Z3884,(R Z7578 u92 92),Z3884,Z3884⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z5011,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2022,Z5996,Z2022,Z2022⟩,⟨(R Z2997 u126 126),(R Z6994 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩,(R Z4194 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4737 u8 8) u72 72) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1371,(R Z5210 u86 86),Z1371,Z1371⟩,⟨(R u45 Z2310 45),Z6416,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3452,Z7288,Z3452,Z3452⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4819 u8 8) u72 72) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1572,(R Z5387 u84 84),Z1572,Z1572⟩,⟨(R u113 Z2519 113),Z6739,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3684,Z7414,Z3684,Z3684⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4931,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1875,(R Z5572 u87 87),Z1875,Z1875⟩,⟨(R u120 Z2763 120),Z6906,(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨(R (R Z4018 u8 8) u72 72),Z7614,(R (R Z4018 u8 8) u72 72),(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨Z1161,(R Z5067 u78 78),Z1161,Z1161⟩,⟨(R u120 Z2089 120),Z6066,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z3056,Z7013,Z3056,Z3056⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4344 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1306,(R (R Z5103 u78 78) u87 87),Z1306,Z1306⟩,⟨Z2205,Z6182,Z2205,Z2205⟩,⟨(R u109 Z3145 109),Z7141,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4761 u8 8) u72 72) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1433,Z5252,Z1433,Z1433⟩,⟨(R u45 Z2331 45),(R Z6550 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3506,(R Z7321 u16 16),Z3506,Z3506⟩⟩,⟨⟨Z579,(R (R Z4848 u8 8) u72 72),Z579,Z579⟩,⟨Z1614,(R Z5435 u86 86),Z1614,Z1614⟩,⟨Z2574,Z6784,Z2574,Z2574⟩,⟨Z3763,Z7457,Z3763,Z3763⟩⟩,⟨⟨Z941,(R Z4961 u86 86),Z941,Z941⟩,⟨Z1955,Z5682,Z1955,Z1955⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z6936 u92 92),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,⟨Z4074,(R Z7744 u92 92),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4450,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1322,(R Z5130 u78 78),Z1322,Z1322⟩,⟨(R u107 Z2238 107),(R Z6260 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3260 u128 128),(R Z7184 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4783 u8 8) u72 72),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1498,Z5306,Z1498,Z1498⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6608,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3578,(R (R Z7354 u16 16) u92 92),Z3578,Z3578⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4880 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1756,(R Z5459 u86 86),Z1756,Z1756⟩,⟨(R Z2650 u56 56),(R Z6842 u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3861,(R Z7525 u92 92),Z3861,Z3861⟩⟩,⟨⟨Z1003,Z4990,Z1003,Z1003⟩,⟨Z1990,Z5799,Z1990,Z1990⟩,⟨Z2970,Z6963,Z2970,Z2970⟩,⟨(R Z4142 u78 78),Z7801,(R Z4142 u78 78),(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4536,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1351,(R Z5191 u78 78),Z1351,Z1351⟩,⟨(R u107 Z2272 107),(R Z6364 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3359,Z7244,Z3359,Z3359⟩⟩,⟨⟨Z472,(R (R (R Z4804 u8 8) u72 72) u86 86),Z472,Z472⟩,⟨Z1525,(R Z5352 u84 84),Z1525,Z1525⟩,⟨(R u113 Z2506 113),Z6718,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3637,(R Z7388 u16 16),Z3637,Z3637⟩⟩,⟨⟨Z750,(R Z4908 u78 78),Z750,Z750⟩,⟨(R u107 Z1827 107),(R Z5518 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2712 113),Z6874,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨(R (R Z3976 u8 8) u72 72),(R Z7590 u92 92),(R (R Z3976 u8 8) u72 72),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨Z1101,Z5029,Z1101,Z1101⟩,⟨Z2048,Z6014,Z2048,Z2048⟩,⟨(R u43 Z3018 43),(R Z6998 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩,Z4202⟩⟩,⟨⟨⟨Z161,(R (R Z4742 u8 8) u72 72),Z161,Z161⟩,⟨Z1385,(R Z5215 u86 86),Z1385,Z1385⟩,⟨(R u109 Z2314 109),Z6430,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3458,(R (R Z7297 u16 16) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4825 u8 8) u72 72) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1586,(R Z5403 u84 84),Z1586,Z1586⟩,⟨(R u49 Z2525 49),(R Z6754 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3708,Z7420,Z3708,Z3708⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4938 u84 84) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1882,Z5587,Z1882,Z1882⟩,⟨Z2807,(R Z6917 u16 16),Z2807,Z2807⟩,⟨(R (R Z4028 u8 8) u72 72),(R Z7689 u92 92),(R (R Z4028 u8 8) u72 72),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨Z1165,(R (R (R Z5074 u78 78) u84 84) u87 87),Z1165,Z1165⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6084,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3067,Z7020,Z3067,Z3067⟩,(R Z4268 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4370 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1310,(R (R Z5108 u78 78) u87 87),Z1310,Z1310⟩,⟨(R u43 Z2224 43),Z6214,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3153 u126 126),Z7150,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4767 u8 8) u72 72) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1438 u32 32),Z5259,(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6560 u92 92),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3524,(R Z7325 u16 16),Z3524,Z3524⟩⟩,⟨⟨Z592,(R (R Z4854 u8 8) u72 72),Z592,Z592⟩,⟨(R u96 (R u88 Z1659 88) 96),(R Z5440 u86 86),(R u96 (R u88 Z1659 88) 96),(R u96 (R u88 Z1659 88) 96)⟩,⟨(R u49 Z2588 49),Z6797,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3794,Z7470,Z3794,Z3794⟩⟩,⟨⟨Z982,(R Z4967 u87 87),Z982,Z982⟩,⟨Z1964,Z5701,Z1964,Z1964⟩,⟨Z2893,Z6942,Z2893,Z2893⟩,⟨Z4086,Z7772,Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4470,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1326,(R Z5139 u78 78),Z1326,Z1326⟩,⟨Z2242,Z6298,Z2242,Z2242⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7193,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z4787 u8 8) u72 72) u84 84),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1503,(R (R Z5316 u84 84) u86 86),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6674,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3589,(R (R Z7360 u16 16) u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4886 u8 8) u72 72),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1775,(R Z5481 u86 86),Z1775,Z1775⟩,⟨(R Z2654 u56 56),Z6849,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3874,Z7532,Z3874,Z3874⟩⟩,⟨⟨Z1044,Z4997,Z1044,Z1044⟩,⟨Z1994,Z5962,Z1994,Z1994⟩,⟨Z2986,Z6967,Z2986,Z2986⟩,⟨(R Z4160 u78 78),Z7844,(R Z4160 u78 78),(R Z4160 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4628,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1355 u92 92),(R Z5197 u84 84),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2276 107),Z6384,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3417,(R Z7251 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z484,(R (R (R Z4808 u8 8) u72 72) u86 86),Z484,Z484⟩,⟨(R u62 Z1529 62),(R Z5357 u84 84),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u113 Z2510 113),Z6723,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3656,Z7398,Z3656,Z3656⟩⟩,⟨⟨Z774,(R Z4918 u78 78),Z774,Z774⟩,⟨Z1849,(R Z5531 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2719 113),Z6888,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨(R (R (R Z3992 u8 8) u72 72) u86 86),Z7597,(R (R (R Z3992 u8 8) u72 72) u86 86),(R (R (R Z3992 u8 8) u72 72) u86 86)⟩⟩,⟨⟨Z1105,Z5046,Z1105,Z1105⟩,⟨Z2054,Z6034,Z2054,Z2054⟩,⟨(R u107 Z3035 107),Z7003,(R u107 Z3035 107),(R u107 Z3035 107)⟩,Z4212⟩⟩,⟨⟨⟨Z165,(R (R Z4746 u8 8) u72 72),Z165,Z165⟩,⟨(R Z1409 u92 92),(R Z5223 u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2319 109),Z6438,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3464,(R Z7301 u16 16),Z3464,Z3464⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4830 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1590,(R Z5411 u84 84),Z1590,Z1590⟩,⟨(R u49 Z2530 49),(R Z6768 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3715,Z7438,Z3715,Z3715⟩⟩,⟨⟨Z883,(R Z4944 u84 84),Z883,Z883⟩,⟨Z1886,Z5603,Z1886,Z1886⟩,⟨(R u120 Z2816 120),(R (R Z6922 u16 16) u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩,⟨(R (R Z4040 u8 8) u72 72),Z7697,(R (R Z4040 u8 8) u72 72),(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨Z1254,(R (R Z5083 u78 78) u84 84),Z1254,Z1254⟩,⟨Z2155,Z6094,Z2155,Z2155⟩,⟨Z3092,(R Z7053 u16 16),Z3092,Z3092⟩,(R Z4296 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4402 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1314,(R (R Z5114 u78 78) u87 87),Z1314,Z1314⟩,⟨(R u107 Z2228 107),(R Z6234 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3176 62),(R Z7173 u16 16),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4771 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1471,Z5267,Z1471,Z1471⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6574,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3559,(R Z7329 u16 16),Z3559,Z3559⟩⟩,⟨⟨Z613,(R (R Z4869 u8 8) u72 72),Z613,Z613⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5446 u86 86),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2604 113),Z6802,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3810,Z7484,Z3810,Z3810⟩⟩,⟨⟨(R Z986 u84 84),(R Z4974 u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1969,Z5738,Z1969,Z1969⟩,⟨(R u113 Z2930 113),(R Z6949 u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z4120,Z7778,Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4490,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1333,(R Z5147 u78 78),Z1333,Z1333⟩,⟨(R u43 Z2246 43),Z6316,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3317,Z7206,Z3317,Z3317⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (R Z4793 u8 8) u72 72) u84 84),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1510,(R (R Z5334 u84 84) u87 87),Z1510,Z1510⟩,⟨Z2479,Z6690,Z2479,Z2479⟩,⟨Z3596,(R Z7367 u16 16),Z3596,Z3596⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4893 u8 8) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1780,(R Z5494 u86 86),Z1780,Z1780⟩,⟨(R u120 Z2666 120),Z6853,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3879,Z7536,Z3879,Z3879⟩⟩,⟨⟨Z1068,Z5004,Z1068,Z1068⟩,⟨Z2012,Z5986,Z2012,Z2012⟩,⟨(R Z2993 u126 126),Z6986,(R Z2993 u126 126),(R Z2993 u126 126)⟩,(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4733 u8 8) u72 72) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1360,(R Z5205 u84 84),Z1360,Z1360⟩,⟨(R u45 Z2299 45),Z6406,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3434,Z7261,Z3434,Z3434⟩⟩,⟨⟨Z500,(R (R (R Z4814 u8 8) u72 72) u87 87),Z500,Z500⟩,⟨(R u62 Z1539 62),(R Z5367 u84 84),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u113 Z2515 113),(R Z6732 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3677,Z7406,Z3677,Z3677⟩⟩,⟨⟨Z810,Z4925,Z810,Z810⟩,⟨Z1858,(R Z5556 u87 87),Z1858,Z1858⟩,⟨Z2731,Z6896,Z2731,Z2731⟩,⟨(R (R Z4002 u8 8) u72 72),Z7602,(R (R Z4002 u8 8) u72 72),(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨Z1115,(R Z5061 u78 78),Z1115,Z1115⟩,⟨(R u120 Z2081 120),Z6050,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u107 Z3044 107),Z7007,(R u107 Z3044 107),(R u107 Z3044 107)⟩,Z4226⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R (R Z4752 u8 8) u72 72) u78 78) u84 84),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1416,(R Z5234 u87 87),Z1416,Z1416⟩,⟨(R u109 Z2323 109),Z6506,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3489,(R Z7305 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4835 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u96 Z1599 96),(R (R Z5420 u86 86) u87 87),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2551 113),(R Z6772 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3733,(R Z7447 u92 92),Z3733,Z3733⟩⟩,⟨⟨Z908,(R Z4951 u84 84),Z908,Z908⟩,⟨Z1890,Z5640,Z1890,Z1890⟩,⟨(R Z2839 u87 87),(R Z6926 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨Z4054,(R Z7734 u92 92),Z4054,Z4054⟩⟩,⟨⟨Z1278,(R (R Z5089 u78 78) u86 86),Z1278,Z1278⟩,⟨Z2178,Z6120,Z2178,Z2178⟩,⟨(R Z3102 u92 92),Z7086,(R Z3102 u92 92),(R Z3102 u92 92)⟩,(R Z4318 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4336 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1302,(R (R Z5096 u78 78) u86 86),Z1302,Z1302⟩,⟨Z2202,Z6154,Z2202,Z2202⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7132 u92 92),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R (R Z4757 u8 8) u72 72) u78 78),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1427,Z5244,Z1427,Z1427⟩,⟨(R u109 Z2328 109),(R Z6536 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3498,(R Z7312 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4843 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u96 Z1608 96),(R Z5431 u86 86),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2556 113),Z6779,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3756,Z7454,Z3756,Z3756⟩⟩,⟨⟨(R Z933 u84 84),(R Z4958 u86 86),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1930 109),Z5658,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6932,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,⟨(R Z4066 u87 87),(R Z7739 u92 92),(R Z4066 u87 87),(R Z4066 u87 87)⟩⟩⟩,⟨⟨⟨Z35,Z4426,Z35,Z35⟩,⟨Z1319,(R Z5126 u78 78),Z1319,Z1319⟩,⟨(R u107 Z2234 107),(R Z6252 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3237,(R Z7179 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4778 u8 8) u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1493,Z5298,Z1493,Z1493⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6592,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3570,(R Z7349 u16 16),Z3570,Z3570⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4876 u8 8) u72 72),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1752,(R Z5453 u86 86),Z1752,Z1752⟩,⟨Z2626,Z6833,Z2626,Z2626⟩,⟨Z3847,Z7514,Z3847,Z3847⟩⟩,⟨⟨Z997,Z4985,Z997,Z997⟩,⟨Z1987,Z5791,Z1987,Z1987⟩,⟨(R u62 Z2959 62),Z6960,(R u62 Z2959 62),(R u62 Z2959 62)⟩,⟨(R (R Z4134 u78 78) u87 87),Z7789,(R (R Z4134 u78 78) u87 87),(R (R Z4134 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4530,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1342,(R Z5180 u78 78),Z1342,Z1342⟩,⟨(R u107 Z2269 107),Z6340,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3328,(R Z7238 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4800 u8 8) u72 72) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1517,(R Z5341 u84 84),Z1517,Z1517⟩,⟨(R u49 Z2490 49),(R Z6715 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3632,(R Z7380 u16 16),Z3632,Z3632⟩⟩,⟨⟨Z724,(R (R Z4905 u78 78) u84 84),Z724,Z724⟩,⟨(R u107 Z1815 107),(R Z5509 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2688 49),Z6870,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3887,Z7579,Z3887,Z3887⟩⟩,⟨⟨(R Z1093 u86 86),Z5021,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2043,Z6006,Z2043,Z2043⟩,⟨(R Z2998 u126 126),(R Z6995 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩,(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4738 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1381,(R Z5211 u86 86),Z1381,Z1381⟩,⟨(R u45 Z2311 45),Z6418,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3454,(R Z7293 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4820 u8 8) u72 72) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1583,(R Z5392 u84 84),Z1583,Z1583⟩,⟨(R u113 Z2521 113),Z6742,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3691,Z7415,Z3691,Z3691⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4932,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1878,(R Z5578 u87 87),Z1878,Z1878⟩,⟨(R u120 Z2772 120),(R Z6907 u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨(R (R Z4020 u8 8) u72 72),Z7623,(R (R Z4020 u8 8) u72 72),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨Z1162,(R Z5068 u78 78),Z1162,Z1162⟩,⟨(R u120 Z2092 120),Z6068,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u64 Z3057 64),Z7014,(R u64 Z3057 64),(R u64 Z3057 64)⟩,(R (R Z4258 u84 84) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4348 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1307,(R (R Z5104 u78 78) u87 87),Z1307,Z1307⟩,⟨Z2206,(R Z6194 u92 92),Z2206,Z2206⟩,⟨(R u109 Z3147 109),Z7142,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4762 u8 8) u72 72) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1435 u32 32),Z5253,(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6552 u92 92),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3517,(R (R Z7322 u16 16) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4850 u8 8) u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1624 u87 87),(R Z5436 u86 86),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2575,Z6787,Z2575,Z2575⟩,⟨Z3773,Z7458,Z3773,Z3773⟩⟩,⟨⟨Z959,(R Z4963 u86 86),Z959,Z959⟩,⟨Z1956,Z5686,Z1956,Z1956⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6937,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩,⟨Z4076,(R Z7750 u92 92),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4452,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1323,(R Z5133 u78 78),Z1323,Z1323⟩,⟨(R u107 Z2239 107),(R Z6278 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3261 u128 128),(R Z7186 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R (R Z4784 u8 8) u72 72) u84 84) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1499,Z5311,Z1499,Z1499⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6616,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3581,(R (R Z7355 u16 16) u92 92),Z3581,Z3581⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4882 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1768,(R Z5461 u86 86),Z1768,Z1768⟩,⟨(R Z2651 u56 56),(R Z6843 u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3866,(R Z7526 u92 92),Z3866,Z3866⟩⟩,⟨⟨Z1004,Z4993,Z1004,Z1004⟩,⟨Z1991,Z5954,Z1991,Z1991⟩,⟨Z2975,Z6964,Z2975,Z2975⟩,⟨(R Z4144 u78 78),Z7810,(R Z4144 u78 78),(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4552,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1352,(R (R Z5194 u84 84) u87 87),Z1352,Z1352⟩,⟨(R u107 Z2273 107),Z6366,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3372,Z7246,Z3372,Z3372⟩⟩,⟨⟨Z475,(R (R (R Z4805 u8 8) u72 72) u86 86),Z475,Z475⟩,⟨(R u62 Z1526 62),(R Z5354 u84 84),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u113 Z2507 113),Z6720,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3639,(R Z7390 u16 16),Z3639,Z3639⟩⟩,⟨⟨Z752,(R Z4909 u78 78),Z752,Z752⟩,⟨(R u107 Z1828 107),(R Z5521 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2713 113),Z6879,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨(R (R (R Z3980 u8 8) u72 72) u78 78),(R Z7592 u92 92),(R (R (R Z3980 u8 8) u72 72) u78 78),(R (R (R Z3980 u8 8) u72 72) u78 78)⟩⟩,⟨⟨Z1102,Z5030,Z1102,Z1102⟩,⟨Z2049,Z6016,Z2049,Z2049⟩,⟨(R u107 Z3028 107),(R Z6999 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩,Z4206⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4743 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1397,(R Z5219 u86 86),Z1397,Z1397⟩,⟨(R u109 Z2315 109),Z6432,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3460,(R Z7298 u16 16),Z3460,Z3460⟩⟩,⟨⟨Z512,(R (R Z4826 u8 8) u72 72),Z512,Z512⟩,⟨Z1587,(R Z5405 u84 84),Z1587,Z1587⟩,⟨(R u49 Z2526 49),Z6758,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3710,Z7421,Z3710,Z3710⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4939 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1883,Z5590,Z1883,Z1883⟩,⟨(R Z2809 u56 56),(R Z6918 u16 16),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨(R (R Z4030 u8 8) u72 72),(R Z7691 u92 92),(R (R Z4030 u8 8) u72 72),(R (R Z4030 u8 8) u72 72)⟩⟩,⟨⟨Z1166,(R (R Z5075 u78 78) u84 84),Z1166,Z1166⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6086,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3068,Z7027,Z3068,Z3068⟩,(R Z4270 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4374 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1311,(R (R Z5109 u78 78) u87 87),Z1311,Z1311⟩,⟨(R u43 Z2225 43),Z6218,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z7154,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4768 u8 8) u72 72) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1466,Z5260,Z1466,Z1466⟩,⟨(R u45 Z2336 45),(R Z6561 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3531,(R Z7326 u16 16),Z3531,Z3531⟩⟩,⟨⟨Z593,(R (R Z4856 u8 8) u72 72),Z593,Z593⟩,⟨(R u96 (R u88 Z1665 88) 96),(R Z5442 u86 86),(R u96 (R u88 Z1665 88) 96),(R u96 (R u88 Z1665 88) 96)⟩,⟨(R u49 Z2591 49),Z6798,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3797,Z7479,Z3797,Z3797⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z4968 u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1965,Z5706,Z1965,Z1965⟩,⟨(R u49 Z2902 49),Z6943,(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z4094,Z7773,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4478,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1327,(R Z5142 u78 78),Z1327,Z1327⟩,⟨(R u43 Z2243 43),Z6300,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3270 64),Z7196,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (R Z4788 u8 8) u72 72) u84 84),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1506,(R (R Z5327 u84 84) u87 87),Z1506,Z1506⟩,⟨Z2435,Z6676,Z2435,Z2435⟩,⟨Z3591,(R Z7363 u16 16),Z3591,Z3591⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4888 u8 8) u72 72),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1776,(R Z5485 u86 86),Z1776,Z1776⟩,⟨(R u120 Z2659 120),Z6850,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3875,Z7533,Z3875,Z3875⟩⟩,⟨⟨Z1063,Z4999,Z1063,Z1063⟩,⟨Z1995,Z5972,Z1995,Z1995⟩,⟨Z2987,Z6968,Z2987,Z2987⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4676,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1356 u92 92),(R Z5199 u84 84),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2277 107),Z6386,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3418,(R Z7253 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z485,(R (R (R Z4810 u8 8) u72 72) u86 86),Z485,Z485⟩,⟨Z1536,(R Z5358 u84 84),Z1536,Z1536⟩,⟨(R u113 Z2511 113),Z6725,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3671,(R Z7401 u92 92),Z3671,Z3671⟩⟩,⟨⟨Z775,(R Z4921 u84 84),Z775,Z775⟩,⟨Z1850,(R Z5537 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2720 113),(R Z6891 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨(R (R (R Z3996 u8 8) u72 72) u87 87),Z7598,(R (R (R Z3996 u8 8) u72 72) u87 87),(R (R (R Z3996 u8 8) u72 72) u87 87)⟩⟩,⟨⟨Z1112,Z5048,Z1112,Z1112⟩,⟨Z2060,(R Z6040 u16 16),Z2060,Z2060⟩,⟨(R u107 Z3037 107),Z7004,(R u107 Z3037 107),(R u107 Z3037 107)⟩,Z4218⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4748 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1410 u92 92),(R Z5224 u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2320 109),Z6440,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3465,(R Z7302 u16 16),Z3465,Z3465⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4831 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1591,(R Z5416 u84 84),Z1591,Z1591⟩,⟨(R u49 Z2532 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3716,Z7442,Z3716,Z3716⟩⟩,⟨⟨Z894,(R Z4946 u84 84),Z894,Z894⟩,⟨Z1887,Z5605,Z1887,Z1887⟩,⟨(R u120 Z2818 120),(R Z6923 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨(R (R Z4046 u8 8) u72 72),Z7703,(R (R Z4046 u8 8) u72 72),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨Z1255,(R (R Z5085 u78 78) u84 84),Z1255,Z1255⟩,⟨Z2175,(R Z6108 u16 16),Z2175,Z2175⟩,⟨(R Z3099 u128 128),(R Z7055 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩,(R Z4302 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4404 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1315,(R Z5116 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2229 107),(R Z6235 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 Z3183 62),(R Z7174 u16 16),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z247,(R (R Z4772 u8 8) u72 72),Z247,Z247⟩,⟨Z1477,Z5278,Z1477,Z1477⟩,⟨(R u109 Z2356 109),Z6582,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3560,(R Z7330 u16 16),Z3560,Z3560⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4870 u8 8) u72 72),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5447 u86 86),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2605 113),Z6809,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3818,Z7492,Z3818,Z3818⟩⟩,⟨⟨(R Z988 u87 87),(R Z4976 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1979,Z5740,Z1979,Z1979⟩,⟨(R u113 Z2937 113),Z6950,(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨(R Z4122 u78 78),Z7782,(R Z4122 u78 78),(R Z4122 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4494,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1338,(R Z5167 u78 78),Z1338,Z1338⟩,⟨(R u43 Z2249 43),Z6320,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3318,Z7216,Z3318,Z3318⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4794 u8 8) u72 72) u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1513,(R (R Z5335 u84 84) u87 87),Z1513,Z1513⟩,⟨(R Z2482 u128 128),Z6692,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3598,(R Z7368 u16 16),Z3598,Z3598⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4895 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1781,(R Z5498 u86 86),Z1781,Z1781⟩,⟨Z2668,Z6854,Z2668,Z2668⟩,⟨Z3881,Z7537,Z3881,Z3881⟩⟩,⟨⟨Z1088,Z5006,Z1088,Z1088⟩,⟨Z2017,(R Z5990 u92 92),Z2017,Z2017⟩,⟨(R Z2994 u126 126),Z6990,(R Z2994 u126 126),(R Z2994 u126 126)⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4734 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1361,(R Z5207 u84 84),Z1361,Z1361⟩,⟨(R u45 Z2300 45),(R Z6410 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3436,Z7263,Z3436,Z3436⟩⟩,⟨⟨Z501,(R (R (R Z4815 u8 8) u72 72) u87 87),Z501,Z501⟩,⟨(R Z1540 u32 32),(R Z5368 u84 84),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u113 Z2516 113),Z6734,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3680,Z7407,Z3680,Z3680⟩⟩,⟨⟨(R u96 Z813 96),Z4926,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1862,(R Z5558 u87 87),Z1862,Z1862⟩,⟨Z2734,Z6897,Z2734,Z2734⟩,⟨(R (R Z4004 u8 8) u72 72),Z7603,(R (R Z4004 u8 8) u72 72),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨(R Z1121 u24 24),(R Z5062 u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u120 Z2083 120),Z6058,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u107 Z3045 107),Z7009,(R u107 Z3045 107),(R u107 Z3045 107)⟩,Z4232⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R (R Z4753 u8 8) u72 72) u78 78) u86 86),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1417,Z5235,Z1417,Z1417⟩,⟨(R u109 Z2324 109),Z6514,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3491,(R Z7307 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4837 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 Z1601 96),(R (R Z5423 u86 86) u87 87),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2552 113),(R Z6773 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3735,(R Z7448 u92 92),Z3735,Z3735⟩⟩,⟨⟨Z929,(R Z4953 u86 86),Z929,Z929⟩,⟨(R u45 Z1892 45),Z5644,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2867 120),(R Z6927 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z4056,(R Z7735 u92 92),Z4056,Z4056⟩⟩,⟨⟨Z1281,(R (R Z5090 u78 78) u86 86),Z1281,Z1281⟩,⟨Z2180,(R Z6132 u92 92),Z2180,Z2180⟩,⟨(R (R Z3103 u92 92) u128 128),Z7087,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩,(R Z4320 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24921 ok24921)
