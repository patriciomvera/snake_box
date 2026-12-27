import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s41477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445854497302812229816) (lf 9002839845076273135624) (lf 57349)) (node (lf 102816082649227) (lf 112161125400600) (lf 8707746011679214305340) (lf 102816082649227)) (node (lf 7084410014100092207262) (lf 9150368773764572102686) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2056347) (lf 9150593980134220103758) (lf 2056347) (lf 2056347))) (node (node (lf 109960357789828) (lf 141304224751841) (lf 8781695092272004923406) (lf 109960357789828)) (node (lf 131403384938639) (lf 138550009159804) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893181639) (lf 1116992771199516712) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 950373881590972452) (lf 7852564549) (lf 7852564549))) (node (node (lf 1243039678253408260) (lf 3227955) (lf 6567833615037838524454) (lf 1243039678253408260)) (node (lf 34638441930803) (lf 1117009268907638868) (lf 34638441930803) (lf 34638441930803)) (node (lf 15906513101) (lf 1117002670294368328) (lf 15906513101) (lf 15906513101)) (node (lf 13429788191944845590604) (lf 1153044111965552688) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 352291) (lf 3211625) (lf 7010609521500759752752) (lf 352291)) (node (lf 138001528610995) (lf 918836583665713176) (lf 138001528610995) (lf 138001528610995)) (node (lf 134704470204565) (lf 7379562420672666271798) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 1153051261945249900) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335431) (lf 70926889558125) (lf 7674728314962298044424) (lf 1335431)) (node (lf 130304007577765) (lf 819744752982736926) (lf 8560172060188781084734) (lf 130304007577765)) (node (lf 35738222010417) (lf 9297996769550045495326) (lf 35738222010417) (lf 35738222010417)) (node (lf 16980353229) (lf 950360685572194312) (lf 16980353229) (lf 16980353229))) (node (node (lf 1679499) (lf 3293443) (lf 8560136008302017871892) (lf 1679499)) (node (lf 4362477609) (lf 927848737836482614) (lf 4362477609) (lf 4362477609)) (node (lf 99135754527527676485877768) (lf 1008916274136809512) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 950373881725190182) (lf 7047274535) (lf 7047274535))) (node (node (lf 3825410071) (lf 3350935) (lf 7010609516003201613862) (lf 3825410071)) (node (lf 135802102669479) (lf 954849988058529816) (lf 135802102669479) (lf 135802102669479)) (node (lf 114912858267791) (lf 6863008546213539004462) (lf 114912858267791) (lf 114912858267791)) (node (lf 909415) (lf 950367285863284792) (lf 909415) (lf 909415))) (node (node (lf 1368103) (lf 3178869) (lf 8781587024572645507120) (lf 1368103)) (node (lf 12953559227) (lf 1008916274136809496) (lf 12953559227) (lf 12953559227)) (node (lf 1777863) (lf 9298167919530025418806) (lf 1777863) (lf 1777863)) (node (lf 16443662549) (lf 6493992579054663139336) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221568645) (lf 9445872513900345131196) (lf 9445831918823750402056) (lf 13221568645)) (node (lf 34637904994319) (lf 11544059944) (lf 9445777915210640457808) (lf 34637904994319)) (node (lf 141300197695665) (lf 9298077834343338311710) (lf 141300197695665) (lf 141300197695665)) (node (lf 843877) (lf 1153044109281198088) (lf 843877) (lf 843877))) (node (node (lf 96217938911367) (lf 3277077) (lf 6789194542823244169252) (lf 96217938911367)) (node (lf 12282388627) (lf 918841539252813888) (lf 12282388627) (lf 12282388627)) (node (lf 128107132035209) (lf 1135043453861691432) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032745) (lf 950363986388828202) (lf 8121032745) (lf 8121032745))) (node (node (lf 10671579275) (lf 3375437) (lf 7231916403891613597738) (lf 10671579275)) (node (lf 31339772715033) (lf 95669054717976) (lf 31339772715033) (lf 31339772715033)) (node (lf 663631) (lf 9297996778346138517550) (lf 663631) (lf 663631)) (node (lf 7449976881) (lf 1062965523153518652) (lf 7449976881) (lf 7449976881))) (node (node (lf 26940786663461) (lf 3416479) (lf 9445588747533616136242) (lf 26940786663461)) (node (lf 1548461) (lf 1135030259721961496) (lf 1548461) (lf 1548461)) (node (lf 8120901717) (lf 7600959383852160712768) (lf 8120901717) (lf 8120901717)) (node (lf 16712130791) (lf 9002758780282980319240) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11208302727) (lf 1056889) (lf 7010591488410552565774) (lf 11208302727)) (node (lf 97318524510351) (lf 138549404860456) (lf 97318524510351) (lf 97318524510351)) (node (lf 97926681079912863791333380) (lf 116559775957032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1153044109683851278) (lf 1892515) (lf 1892515))) (node (node (lf 401417) (lf 3162407) (lf 7674692301558441803812) (lf 401417)) (node (lf 12685090981) (lf 1117002671837872200) (lf 12685090981) (lf 12685090981)) (node (lf 8634004080183119200394) (lf 1008906383632629814) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 1004403883784994864) (lf 7181262891) (lf 7181262891))) (node (node (lf 999903581552459926) (lf 3473751) (lf 7674728333653995716650) (lf 999903581552459926)) (node (lf 1531963) (lf 927837185984806936) (lf 1531963) (lf 1531963)) (node (lf 123159329734856) (lf 9150503890549486485550) (lf 123159329734856) (lf 123159329734856)) (node (lf 8657707057) (lf 1153044112905076798) (lf 8657707057) (lf 8657707057))) (node (node (lf 31339370061833) (lf 10939072536) (lf 8781587028970692018232) (lf 31339370061833)) (node (lf 4228341791) (lf 837764099294576670) (lf 4228341791) (lf 4228341791)) (node (lf 680011) (lf 9298167925027583557696) (lf 680011) (lf 680011)) (node (lf 136905775554793) (lf 8707655911099364409352) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 90119) (lf 2056315) (lf 7674692286165279014920) (lf 90119)) (node (lf 8633859947400709554314) (lf 116559171977240) (lf 8781587031169715273788) (lf 8633859947400709554314)) (node (lf 864796144030826654) (lf 7527091324072197799966) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321741) (lf 9298276029010826690656) (lf 6510321741) (lf 6510321741))) (node (node (lf 1138699) (lf 141304157634784) (lf 9003074035555431710734) (lf 1138699)) (node (lf 8781442908838841073806) (lf 900827139535339566) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893165191) (lf 1008908577555300392) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 1071979317867429924) (lf 16443580645) (lf 16443580645))) (node (node (lf 14295408773) (lf 3424567) (lf 7231916401692590342182) (lf 14295408773)) (node (lf 65424767508519) (lf 1135030264486920288) (lf 65424767508519) (lf 65424767508519)) (node (lf 8707854109071898132676) (lf 1008918478260535372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 950367285460631602) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1400995) (lf 3195245) (lf 8707709976285125509168) (lf 1400995)) (node (lf 7010609527555859234970) (lf 1116994970222805016) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9002984002601856041108) (lf 9150449851752004452406) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867109) (lf 6493893499862860808200) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 1597579) (lf 114852675792889672658419804) (lf 9445615746041636225032) (lf 1597579)) (node (lf 12684992677) (lf 864780749256523806) (lf 9445669818923978719294) (lf 12684992677)) (node (lf 70922862567473) (lf 7822284265248361283614) (lf 70922862567473) (lf 70922862567473)) (node (lf 1827023) (lf 1004407179635572744) (lf 1827023) (lf 1827023))) (node (node (lf 112161729888388) (lf 3449251) (lf 6272640672762163413028) (lf 112161729888388)) (node (lf 105564995961004) (lf 1116999922186387510) (lf 105564995961004) (lf 105564995961004)) (node (lf 110514274869385) (lf 1008918473160097832) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1062972118746890278) (lf 16040927463) (lf 16040927463))) (node (node (lf 3825410057) (lf 3178821) (lf 8707709970787567370278) (lf 3825410057)) (node (lf 100617327796375) (lf 11543052312) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191291231262545068174) (lf 7600878309163263246382) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960527) (lf 1062965522885083192) (lf 7449960527) (lf 7449960527))) (node (node (lf 88859811084653856798556166) (lf 3309941) (lf 9445777897618454413360) (lf 88859811084653856798556166)) (node (lf 12685107373) (lf 954875276826345496) (lf 12685107373) (lf 12685107373)) (node (lf 2023635) (lf 7600923351756606799930) (lf 2023635) (lf 2023635)) (node (lf 16712114405) (lf 7674584199774221926408) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 11074183301) (lf 9445872510601273245884) (lf 7674593210272011567118) (lf 11074183301)) (node (lf 25841409253391) (lf 107214866432040) (lf 9445804936808404729936) (lf 25841409253391)) (node (lf 1153027620231151792) (lf 8265096195010743402526) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 942183) (lf 1004396184921784334) (lf 942183) (lf 942183))) (node (node (lf 783713206178758790) (lf 3424537) (lf 8560081973902582349860) (lf 783713206178758790)) (node (lf 133603213631667) (lf 954870336271843392) (lf 133603213631667) (lf 133603213631667)) (node (lf 8560226109437932765320) (lf 918829993038544942) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915977) (lf 1044951123436044330) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1269909) (lf 3359055) (lf 9445525692740786323498) (lf 1269909)) (node (lf 66524816023593) (lf 109962706092056) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510223437) (lf 7822284274044454305838) (lf 6510223437) (lf 6510223437)) (node (lf 8657952849) (lf 1099000917242314812) (lf 8657952849) (lf 8657952849))) (node (node (lf 31339370061863) (lf 3539325) (lf 7674692312553558081592) (lf 31339370061863)) (node (lf 1564735) (lf 819741997224230942) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 7600977398250670227520) (lf 8120901705) (lf 8120901705)) (node (lf 1117028513516142774) (lf 6936741458422261956616) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 13355835527) (lf 1056833) (lf 7674692289463813898254) (lf 13355835527)) (node (lf 131403519221927) (lf 107215270019136) (lf 131403519221927) (lf 131403519221927)) (node (lf 125907840344261) (lf 819750793317302312) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 1004407180440879124) (lf 1990851) (lf 1990851))) (node (node (lf 1225023082331226120) (lf 3309863) (lf 9445579732637779984420) (lf 1225023082331226120)) (node (lf 16443187365) (lf 954875282128011340) (lf 16443187365) (lf 16443187365)) (node (lf 59929625468997) (lf 927843789363068986) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726091) (lf 950367285326413872) (lf 15906726091) (lf 15906726091))) (node (node (lf 253977) (lf 3473755) (lf 9445669807928862441514) (lf 253977)) (node (lf 33539064487963) (lf 1135002771930857496) (lf 33539064487963) (lf 33539064487963)) (node (lf 1745107) (lf 9150512897748741242926) (lf 1745107) (lf 1745107)) (node (lf 13577380159482652917808) (lf 1153044114113036368) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 89464347826477860678582280) (lf 11543273496) (lf 9445777902016500924472) (lf 89464347826477860678582280)) (node (lf 4228243487) (lf 927836091842150430) (lf 4228243487) (lf 4228243487)) (node (lf 1810643) (lf 8265060189303468556360) (lf 1810643) (lf 1810643)) (node (lf 136905775456441) (lf 6936777487219280986120) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980599027) (lf 9002857859474782650376) (lf 77978150488493595035746308)) (node (lf 103915728511147) (lf 136350381572120) (lf 9003056046445689634876) (lf 103915728511147)) (node (lf 35738356260913) (lf 9297978755151535980574) (lf 35738356260913) (lf 35738356260913)) (node (lf 8389369933) (lf 1004393985495842824) (lf 8389369933) (lf 8389369933))) (node (node (lf 1171595) (lf 141303889002688) (lf 6936723450620822208532) (lf 1171595)) (node (lf 1450033) (lf 1008901984982138926) (lf 1450033) (lf 1450033)) (node (lf 57729796874311) (lf 918839882200645672) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 1004396186532397094) (lf 15906676933) (lf 15906676933))) (node (node (lf 3691192343) (lf 3277113) (lf 6936777503711955402790) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 94568603435032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12322920481182758551622) (lf 1117005968829251662) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1135037413930598604) (lf 1062965522482430002) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1315106069458231330) (lf 3285391) (lf 7674701315354766327856) (lf 1315106069458231330)) (node (lf 9224218816401005428890) (lf 927847081589604376) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 729111) (lf 8265060179407863906358) (lf 729111) (lf 729111)) (node (lf 13724918087124272316500) (lf 7674485120582419595272) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 2483101701) (lf 114852675792886373586534460) (lf 9002947931467330224136) (lf 2483101701)) (node (lf 1433647) (lf 918841536971112478) (lf 8781713133058793504830) (lf 1433647)) (node (lf 96718788228421268288241712) (lf 7527172388865490616350) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 12987084341976316444752) (lf 1044951121154342920) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 3154370575) (lf 3383707) (lf 7010510435711887654948) (lf 3154370575)) (node (lf 12886352046) (lf 900827140340645946) (lf 12886352046) (lf 12886352046)) (node (lf 119311039013061) (lf 1008919572671741992) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911015) (lf 1153044111294464038) (lf 16040911015) (lf 16040911015))) (node (node (lf 3959676955) (lf 3342661) (lf 8560145025396877279270) (lf 3959676955)) (node (lf 9076653869361651925142) (lf 105557411561496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1712209) (lf 9297978763947629002798) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 1098994319904112696) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 127005875364007) (lf 3424633) (lf 9445804919216218685488) (lf 127005875364007)) (node (lf 139100906021037) (lf 954876376337989656) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826967) (lf 9298023806540972556346) (lf 1826967) (lf 1826967)) (node (lf 16980549845) (lf 6272640657369000624136) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1006706695) (lf 1720445434587889726) (lf 6789194530728616263694) (lf 1006706695)) (node (lf 61026049810447) (lf 112163272884264) (lf 9445795942803289505896) (lf 61026049810447)) (node (lf 581699) (lf 9298167906335885885470) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1004406080526581774) (lf 1892581) (lf 1892581))) (node (node (lf 927837191354310790) (lf 3473695) (lf 7674674287159932289060) (lf 927837191354310790)) (node (lf 12416606357) (lf 1116999922857476160) (lf 12416606357) (lf 12416606357)) (node (lf 1663051) (lf 1116988376643207214) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 1071972721200316458) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1810621) (lf 3375445) (lf 7010591503803715354666) (lf 1810621)) (node (lf 11511308769138242404392) (lf 123156845821976) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 794705) (lf 7527172397661583638574) (lf 794705) (lf 794705)) (node (lf 7315726417) (lf 1004410481794383934) (lf 7315726417) (lf 7315726417))) (node (node (lf 57728185999399) (lf 3441023) (lf 9445579743632896262200) (lf 57728185999399)) (node (lf 35738356211759) (lf 918821190502776862) (lf 35738356211759) (lf 35738356211759)) (node (lf 14564368585) (lf 9298077853035035983936) (lf 14564368585) (lf 14564368585)) (node (lf 70926621122617) (lf 8560054936911655288840) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 1122313) (lf 70926889590849) (lf 9445579720543152078862) (lf 1122313)) (node (lf 105015105904807) (lf 113261241720910) (lf 105015105904807) (lf 105015105904807)) (node (lf 8412634141899923931268) (lf 927837185984806952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 950356289404665892) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3195179) (lf 8781587017975575740452) (lf 12013707411)) (node (lf 16443220117) (lf 1117004870861127756) (lf 16443220117) (lf 16443220117)) (node (lf 12249124504285802504266) (lf 1135009372222488634) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040943787) (lf 1044951123838697520) (lf 16040943787) (lf 16040943787))) (node (node (lf 794655) (lf 3440993) (lf 6936804530807277813808) (lf 794655)) (node (lf 34638576050203) (lf 918834384642424856) (lf 34638576050203) (lf 34638576050203)) (node (lf 1744981) (lf 9298113871936450363438) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 1071984269629177960) (lf 7852679219) (lf 7852679219))) (node (node (lf 10994736874783047434250) (lf 100066497314840) (lf 9445804923614265196600) (lf 10994736874783047434250)) (node (lf 106115691405471) (lf 1135001674701570078) (lf 106115691405471) (lf 106115691405471)) (node (lf 1827019) (lf 9298086864632337252424) (lf 1827019) (lf 1827019)) (node (lf 136905641238713) (lf 9445534681248343408648) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1335429) (lf 16846250171) (lf 8560145008904202862600) (lf 1335429)) (node (lf 130303739125925) (lf 107212987236382) (lf 9003083068043453907004) (lf 130303739125925)) (node (lf 4362592313) (lf 7600896314765679738910) (lf 4362592313) (lf 4362592313)) (node (lf 1843421) (lf 1004399483054063624) (lf 1843421) (lf 1843421))) (node (node (lf 11476787339) (lf 3195139) (lf 9445525680646158417940) (lf 11476787339)) (node (lf 4362477615) (lf 1135002774548742190) (lf 4362477615) (lf 4362477615)) (node (lf 57729259970569) (lf 1116998268757737512) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 1004403883113906214) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671546503) (lf 3244349) (lf 8560118003799113007142) (lf 10671546503)) (node (lf 105015777091751) (lf 864777994168942616) (lf 105015777091751) (lf 105015777091751)) (node (lf 12322920480632667160590) (lf 1135023665873649748) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1135037413527748780) (lf 950362887816708152) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11611185285) (lf 3457393) (lf 8707746005082144538672) (lf 11611185285)) (node (lf 173727132655674) (lf 1135012667535654936) (lf 173727132655674) (lf 173727132655674)) (node (lf 974871) (lf 9298086854736732602422) (lf 974871) (lf 974871)) (node (lf 136905641320661) (lf 7674512142180183867400) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4630814725) (lf 139105067245805) (lf 9445777875628221857800) (lf 4630814725)) (node (lf 61026184060971) (lf 1008913529518686238) (lf 9445777908613570691140) (lf 61026184060971)) (node (lf 141300197744817) (lf 7600977379558972555294) (lf 141300197744817) (lf 141300197744817)) (node (lf 1013431976714764496) (lf 1071972718918615048) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81605370723245044522893318) (lf 3375377) (lf 9445480653445977653284) (lf 81605370723245044522893318)) (node (lf 11289920815357227327522) (lf 1116999922454822970) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 119310502109321) (lf 1117009263874179112) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 950360687853895722) (lf 1908841) (lf 1908841))) (node (node (lf 1269907) (lf 3408201) (lf 8781695105466144456742) (lf 1269907)) (node (lf 1515577) (lf 116553870016536) (lf 1515577) (lf 1515577)) (node (lf 5436465225) (lf 7600896323561772761134) (lf 5436465225) (lf 5436465225)) (node (lf 1076488969238724782) (lf 950367286131720252) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1035927981531652258) (lf 3187075) (lf 8560136024794692288562) (lf 1035927981531652258)) (node (lf 16980123837) (lf 1008922871206674456) (lf 16980123837) (lf 16980123837)) (node (lf 9076798002143725928598) (lf 9150593969139103825978) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 991351) (lf 7010510420318724866056) (lf 991351) (lf 991351)))) (node (node (node (lf 2617434119) (lf 8658067577) (lf 8781442890692871716878) (lf 2617434119)) (node (lf 61027123585039) (lf 123156241842216) (lf 9445804952201567518828) (lf 61027123585039)) (node (lf 1613893) (lf 102266124582952) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1062972117136277518) (lf 1876131) (lf 1876131))) (node (node (lf 5435940873) (lf 3227941) (lf 9002839860469435924516) (lf 5435940873)) (node (lf 16443220147) (lf 927851487487967304) (lf 16443220147) (lf 16443220147)) (node (lf 7181295691) (lf 900819992575541302) (lf 7181295691) (lf 7181295691)) (node (lf 1925227) (lf 1153044111562899498) (lf 1925227) (lf 1925227))) (node (node (lf 10551816850382935736334) (lf 3539285) (lf 8707709972986590625834) (lf 10551816850382935736334)) (node (lf 16711622839) (lf 837765192095219736) (lf 16711622839) (lf 16711622839)) (node (lf 123709085556937) (lf 9150485876150976970798) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315529777) (lf 1062972120357503038) (lf 7315529777) (lf 7315529777))) (node (node (lf 57727649128485) (lf 107215269134371) (lf 8707718987882426777656) (lf 57727649128485)) (node (lf 34638576148527) (lf 1116979577059868702) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711885001) (lf 9298086860234290741312) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445950943288) (lf 6936768480020026228744) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 40134926082057) (lf 8658034785) (lf 8707800029585975410702) (lf 40134926082057)) (node (lf 131404458746027) (lf 123156846370912) (lf 131404458746027) (lf 131404458746027)) (node (lf 5302198343) (lf 837769590141796392) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 950362886474530852) (lf 7047258149) (lf 7047258149))) (node (node (lf 1220629) (lf 3326251) (lf 9445777891021384646692) (lf 1220629)) (node (lf 1098981675520901268) (lf 1008919579315667022) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 15906480331) (lf 1008911881190768704) (lf 15906480331) (lf 15906480331)) (node (lf 1941613) (lf 1071972721602969648) (lf 1941613) (lf 1941613))) (node (node (lf 6510092313) (lf 3162467) (lf 8560118009296671146032) (lf 6510092313)) (node (lf 105016045559987) (lf 1116992771199516696) (lf 105016045559987) (lf 105016045559987)) (node (lf 102762974726248130400632900) (lf 7084387493895012302902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 1071986467847127148) (lf 16443662515) (lf 16443662515))) (node (node (lf 96218878664843) (lf 105564055535640) (lf 8707718990081450033212) (lf 96218878664843)) (node (lf 105015911309487) (lf 7527055295275178770462) (lf 105015911309487) (lf 105015911309487)) (node (lf 2056403) (lf 9298113888429124780108) (lf 2056403) (lf 2056403)) (node (lf 141303956054201) (lf 7674674271766769500168) (lf 141303956054201) (lf 141303956054201)))))) (node (node (node (node (node (lf 90117) (lf 9187586568371679461560) (lf 9445561702846107680776) (lf 90117)) (node (lf 129205167055019) (lf 112163272884248) (lf 9445615774628938547260) (lf 129205167055019)) (node (lf 864796144299327662) (lf 9297942726354516951070) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9224371956932425629850) (lf 9298276019115222040654) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 109960357789828) (lf 141304224751809) (lf 9003056021156922195982) (lf 109960357789828)) (node (lf 131404458745999) (lf 138551552737404) (lf 131404458745999) (lf 131404458745999)) (node (lf 15503794375) (lf 1135007169977434152) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 1004417077119418404) (lf 7852564517) (lf 7852564517))) (node (node (lf 1220755) (lf 3277107) (lf 6789194543922755797030) (lf 1220755)) (node (lf 31339772796967) (lf 1135023667417153620) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832738501) (lf 1135017068803883080) (lf 14832738501) (lf 14832738501)) (node (lf 139104127639757) (lf 950360688390766642) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 417827) (lf 3342697) (lf 7231970450385677025328) (lf 417827)) (node (lf 105015911211163) (lf 927843783054671896) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003002018649834406084) (lf 7527136373262611120182) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867123) (lf 1153052361456877678) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 1597575) (lf 70926889558077) (lf 8560172030501967134728) (lf 1597575)) (node (lf 12685025453) (lf 878301993499017246) (lf 8560226103384309628990) (lf 12685025453)) (node (lf 4362575929) (lf 7379562407478526738462) (lf 4362575929) (lf 4362575929)) (node (lf 1810637) (lf 1004403881100640264) (lf 1810637) (lf 1810637))) (node (node (lf 1417349) (lf 3318163) (lf 8707709960891962720276) (lf 1417349)) (node (lf 401449) (lf 954870335600754742) (lf 401449) (lf 401449)) (node (lf 99135754527527676485861384) (lf 1117002666804314152) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 1004417077253636134) (lf 7449927719) (lf 7449927719))) (node (node (lf 1677893641) (lf 3375425) (lf 7231970444888118886438) (lf 1677893641)) (node (lf 105015642841255) (lf 1008893184392282136) (lf 105015642841255) (lf 105015642841255)) (node (lf 131405666967695) (lf 7084369475098456277038) (lf 131405666967695) (lf 131405666967695)) (node (lf 909391) (lf 1004410481391730744) (lf 909391) (lf 909391))) (node (node (lf 30239724216359) (lf 3195253) (lf 9445669811227397324848) (lf 30239724216359)) (node (lf 106115557187757) (lf 1117002666804314136) (lf 106115557187757) (lf 106115557187757)) (node (lf 2023641) (lf 9298276005921082507318) (lf 2023641) (lf 2023641)) (node (lf 139104933028069) (lf 6789140484234552836104) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1220741) (lf 9445872513900345000124) (lf 6936714440123032567822) (lf 1220741)) (node (lf 61027123601455) (lf 107214061027368) (lf 8781713142954398154832) (lf 61027123601455)) (node (lf 869299194305118384) (lf 7822347315643144585246) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 876645) (lf 1004392886386851854) (lf 876645) (lf 876645))) (node (node (lf 113810124955783) (lf 3293461) (lf 6936768495413189017636) (lf 113810124955783)) (node (lf 16308953267) (lf 927847087293972544) (lf 16308953267) (lf 16308953267)) (node (lf 128107668906121) (lf 819750801236213806) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047028777) (lf 1004407181917274154) (lf 7047028777) (lf 7047028777))) (node (node (lf 12550660251) (lf 3391821) (lf 7674638261661448142890) (lf 12550660251)) (node (lf 66524279136297) (lf 100067101294616) (lf 66524279136297) (lf 66524279136297)) (node (lf 5436448841) (lf 7379562416274619760686) (lf 5436448841) (lf 5436448841)) (node (lf 8657952873) (lf 1062972120223285308) (lf 8657952873) (lf 8657952873))) (node (node (lf 31338833174565) (lf 3441021) (lf 9445669812326908952626) (lf 31338833174565)) (node (lf 16980091053) (lf 1135043453861691416) (lf 16980091053) (lf 16980091053)) (node (lf 5973385241) (lf 8265042170506912530496) (lf 5973385241) (lf 5973385241)) (node (lf 16712130743) (lf 9445480638052814864392) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13355786375) (lf 8658034785) (lf 8707691943194918322190) (lf 13355786375)) (node (lf 131403519221931) (lf 138551552344104) (lf 131403519221931) (lf 131403519221931)) (node (lf 97926681115941660810297348) (lf 123156845821992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1004393986301149204) (lf 1990891) (lf 1990891))) (node (node (lf 663561) (lf 3211559) (lf 8560136017098110894116) (lf 663561)) (node (lf 12685090965) (lf 1135017068199903304) (lf 12685090965) (lf 12685090965)) (node (lf 1679437) (lf 1116992774689718326) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261412394) (lf 950362887279837232) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 999903581552459918) (lf 3490135) (lf 8560226092389193351210) (lf 999903581552459918)) (node (lf 34638710399027) (lf 954858784151683096) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728595) (lf 9298077843139431333934) (lf 1728595) (lf 1728595)) (node (lf 13577380159482921549904) (lf 1044951125986181200) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 57728186064937) (lf 13086556184) (lf 9445669815625443835960) (lf 57728186064937)) (node (lf 34638307647519) (lf 864785697058848798) (lf 34638307647519) (lf 34638307647519)) (node (lf 1007691) (lf 9298276011418640646208) (lf 1007691) (lf 1007691)) (node (lf 136905775554745) (lf 8781442887394336833544) (lf 136905775554745) (lf 136905775554745))))) (node (node (node (node (lf 155655) (lf 1024123) (lf 8560136001704948105224) (lf 155655)) (node (lf 8633913990596238000266) (lf 116561319460888) (lf 9445669817824467091516) (lf 8633913990596238000266)) (node (lf 860289795624386718) (lf 7822239229252087496734) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8389402717) (lf 122606687248422) (lf 8389402717) (lf 8389402717))) (node (node (lf 2885804043) (lf 141304157634752) (lf 9003083042754686468110) (lf 2885804043)) (node (lf 8781505959783715651726) (lf 918841538044854318) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8486430125394151096454) (lf 1116994970222805032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 1099000915631702052) (lf 15638241477) (lf 15638241477))) (node (node (lf 1745045) (lf 3522871) (lf 7674638259462424887334) (lf 1745045)) (node (lf 34638307680295) (lf 1135043456478969976) (lf 34638307680295) (lf 34638307680295)) (node (lf 1695823) (lf 1117004869317623884) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 950373882530496562) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1466531) (lf 3244397) (lf 8781496952580097933360) (lf 1466531)) (node (lf 9224227824150620029098) (lf 1135009369000722456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003002017000365523092) (lf 7822320307239519846454) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867093) (lf 6789041405042750504968) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1597587) (lf 114852675792889672658419772) (lf 8560226073697495678984) (lf 1597587)) (node (lf 15906218149) (lf 864777994370547742) (lf 8707908142365311565886) (lf 15906218149)) (node (lf 8657575997) (lf 8265006123018195828766) (lf 8657575997) (lf 8657575997)) (node (lf 1826975) (lf 936823494854443016) (lf 1826975) (lf 1826975))) (node (node (lf 1171471) (lf 3482023) (lf 6494001601647080685604) (lf 1171471)) (node (lf 105564995961004) (lf 1135014320695902262) (lf 105564995961004) (lf 105564995961004)) (node (lf 128107132035271) (lf 1117004865827602472) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 1071979318001647654) (lf 16577798375) (lf 16577798375))) (node (node (lf 5973155865) (lf 3195205) (lf 8781496947082539794470) (lf 5973155865)) (node (lf 135801968418983) (lf 95660598951960) (lf 135801968418983) (lf 135801968418983)) (node (lf 8781650092566125297806) (lf 7822239238048180518958) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 1062972119954849848) (lf 7449731119) (lf 7449731119))) (node (node (lf 88859811120682653817520134) (lf 3252619) (lf 8781713125362212110384) (lf 88859811120682653817520134)) (node (lf 1548475) (lf 1008918473160097816) (lf 1548475) (lf 1548475)) (node (lf 1728663) (lf 7822284280641524072506) (lf 1728663) (lf 1728663)) (node (lf 16712114389) (lf 8560027915313891016712) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 13221666949) (lf 8657952831) (lf 8781397854696597929998) (lf 13221666949)) (node (lf 61026049810471) (lf 105564055535656) (lf 9445831958406169002064) (lf 61026049810471)) (node (lf 1153027620096901296) (lf 9150539910550412492830) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 942187) (lf 1004399483456716814) (lf 942187) (lf 942187))) (node (node (lf 927828394254614662) (lf 3490073) (lf 9445525689442251440164) (lf 927828394254614662)) (node (lf 8929061901273685835922) (lf 1008911880586788928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8560262138234951729288) (lf 927837192293302318) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 1044957720505810986) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1548443) (lf 3440975) (lf 8560090984400371990570) (lf 1548443)) (node (lf 66524816023577) (lf 112161729380376) (lf 66524816023577) (lf 66524816023577)) (node (lf 663629) (lf 8265006131814288850990) (lf 663629) (lf 663629)) (node (lf 8657952817) (lf 1153024867290472508) (lf 8657952817) (lf 8657952817))) (node (node (lf 26940786663433) (lf 3359103) (lf 8560136028093227171896) (lf 26940786663433)) (node (lf 35738356244535) (lf 837756396002148382) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973286937) (lf 7822338327135587500096) (lf 5973286937) (lf 5973286937)) (node (lf 2039929) (lf 7010528434717234380808) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11208417415) (lf 8657838145) (lf 8560136005003482988558) (lf 11208417415)) (node (lf 105015240155279) (lf 109962706837576) (lf 105015240155279) (lf 105015240155279)) (node (lf 117111478853765) (lf 837765192095219752) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 1004393987374891044) (lf 1990819) (lf 1990819))) (node (node (lf 1204243) (lf 3326247) (lf 8560145024297365651492) (lf 1204243)) (node (lf 16443187349) (lf 954875284275494988) (lf 16443187349) (lf 16443187349)) (node (lf 100344827939109294114947140) (lf 954865387127341114) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1004410480854859824) (lf 15906726059) (lf 15906726059))) (node (node (lf 4362330137) (lf 3318163) (lf 8707908131370195288106) (lf 4362330137)) (node (lf 33539064422427) (lf 837769590141796376) (lf 33539064422427) (lf 33539064422427)) (node (lf 1728707) (lf 9298086850338686091310) (lf 1728707) (lf 1728707)) (node (lf 13577380158383141290032) (lf 1062977069569114216) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 1400875) (lf 13087637528) (lf 8781713129760258621496) (lf 1400875)) (node (lf 96111964126363120197550110) (lf 954857689606422558) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810635) (lf 9150503904843137646664) (lf 1810635) (lf 1810635)) (node (lf 141303956283625) (lf 7674647250169005228040) (lf 141303956283625) (lf 141303956283625))))) (node (node (node (node (lf 1106053) (lf 16980599019) (lf 9445579717244617195528) (lf 1106053)) (node (lf 11879686315) (lf 136352529055768) (lf 9445777904215524180028) (lf 11879686315)) (node (lf 4362592317) (lf 7084387480700872769566) (lf 4362592317) (lf 4362592317)) (node (lf 15101305045) (lf 950352988990685192) (lf 15101305045) (lf 15101305045))) (node (node (lf 1269899) (lf 1157563659344150720) (lf 6936768486617095995412) (lf 1269899)) (node (lf 35737416622121) (lf 1008913530592428078) (lf 35737416622121) (lf 35737416622121)) (node (lf 57729796874309) (lf 927847081589604392) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 950356289538883622) (lf 15906676901) (lf 15906676901))) (node (node (lf 3691241495) (lf 3309881) (lf 6936804525309719674918) (lf 3691241495)) (node (lf 93696104730989123407757334) (lf 783713199668314136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12322785372643846045710) (lf 1135020367338766414) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1135037413930598572) (lf 1062972119552196658) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10773348921001831055364) (lf 3375473) (lf 8560145030894435418160) (lf 10773348921001831055364)) (node (lf 9224227823600260169882) (lf 954868679756480536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 680007) (lf 9150503894947532996662) (lf 680007) (lf 680007)) (node (lf 13724936101522781798484) (lf 9445372551661757775880) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 4630585349) (lf 141304224768245) (lf 9445669789237164769288) (lf 4630585349)) (node (lf 26941189349415) (lf 927848736225869854) (lf 9003074061943710777406) (lf 26941189349415)) (node (lf 106115691421873) (lf 8265042151815214858270) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345474257) (lf 1044957718224109576) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5301854223) (lf 3178761) (lf 7674593222366639472676) (lf 5301854223)) (node (lf 12886352044) (lf 918841538850160698) (lf 12886352044) (lf 12886352044)) (node (lf 128107132035269) (lf 1117005965339246632) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 950356289807319082) (lf 16577781927) (lf 16577781927))) (node (node (lf 3959644179) (lf 3293511) (lf 8560226090190170095654) (lf 3959644179)) (node (lf 9076626847213796245654) (lf 109955994943512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53331750412365) (lf 7084387489496965791790) (lf 53331750412365) (lf 53331750412365)) (node (lf 1076488969238724782) (lf 1099000916973879352) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 127005338427527) (lf 3449251) (lf 9445831940813982957616) (lf 127005338427527)) (node (lf 16980091067) (lf 1008919572671741976) (lf 16980091067) (lf 16980091067)) (node (lf 2023623) (lf 7822338323837052616762) (lf 2023623) (lf 2023623)) (node (lf 16443547861) (lf 6494001586253917896712) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2617319431) (lf 1720445434319454270) (lf 6936768483318561112078) (lf 2617319431)) (node (lf 34637770711055) (lf 113262784528424) (lf 9003083092232709718120) (lf 34637770711055)) (node (lf 1614019) (lf 9298275992726942973982) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1004407180038225934) (lf 1925349) (lf 1925349))) (node (node (lf 7600842271574514024582) (lf 3490079) (lf 8560118002699601379364) (lf 7600842271574514024582)) (node (lf 16443187379) (lf 1135012670153392192) (lf 16443187379) (lf 16443187379)) (node (lf 5302231115) (lf 1135002775152721966) (lf 5302231115) (lf 5302231115)) (node (lf 1117020816129425608) (lf 1071979318270083114) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 120958896783508) (lf 3391829) (lf 8707691958588081111082) (lf 120958896783508)) (node (lf 11511308769138242404376) (lf 136350985551896) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 114912858317001) (lf 7600959373956556062766) (lf 114912858317001) (lf 114912858317001)) (node (lf 7315726385) (lf 1044951124778221630) (lf 7315726385) (lf 7315726385))) (node (node (lf 57727112241161) (lf 3473791) (lf 7231979461982978293816) (lf 57727112241161)) (node (lf 4362592311) (lf 927828389891735582) (lf 4362592311) (lf 4362592311)) (node (lf 16711885013) (lf 7822347334334842257472) (lf 16711885013) (lf 16711885013)) (node (lf 66528306077753) (lf 8707628889501600137224) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2751668233) (lf 8658067553) (lf 8781505941087655018510) (lf 2751668233)) (node (lf 96218744414351) (lf 113262785298510) (lf 96218744414351) (lf 96218744414351)) (node (lf 8412670170696942895236) (lf 1008901980485435432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 1004399484933111844) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013723795) (lf 3244331) (lf 9445669804630327558180) (lf 12013723795)) (node (lf 16443023509) (lf 1135019269370642508) (lf 16443023509) (lf 16443023509)) (node (lf 12249124504285802504260) (lf 900825490133680192) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16846250155) (lf 1044957720908464176) (lf 16846250155) (lf 16846250155))) (node (node (lf 6510092319) (lf 3473761) (lf 7010591507102250238000) (lf 6510092319)) (node (lf 67624193450027) (lf 927841584031383576) (lf 67624193450027) (lf 67624193450027)) (node (lf 48933972254741) (lf 9150593962542034059310) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395719213236274) (lf 1099005866588143720) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10994736881380117200906) (lf 107214597963800) (lf 9445831945212029468728) (lf 10994736881380117200906)) (node (lf 106115691372719) (lf 6715398556030482104350) (lf 106115691372719) (lf 106115691372719)) (node (lf 2056415) (lf 8265069198701746569292) (lf 2056415) (lf 2056415)) (node (lf 136905641107641) (lf 6936804508817045258248) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1597573) (lf 1135045111048913082) (lf 8781505937789120135176) (lf 1597573)) (node (lf 12684992683) (lf 94568940027934) (lf 9445804925813288452156) (lf 12684992683)) (node (lf 70922862583865) (lf 7822257243650597011486) (lf 70922862583865) (lf 70922862583865)) (node (lf 14832804045) (lf 950357387037261832) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624270987) (lf 3219847) (lf 7010591491709087449108) (lf 13624270987)) (node (lf 4362477615) (lf 878304194132918326) (lf 4362477615) (lf 4362477615)) (node (lf 57729796874249) (lf 1135012667535654952) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 950362886608748582) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12282224791) (lf 3277117) (lf 8781478932684030279718) (lf 12282224791)) (node (lf 105015777091735) (lf 900806791724777496) (lf 105015777091735) (lf 105015777091735)) (node (lf 131405666967755) (lf 1117015864433901664) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 1004406083345154104) (lf 1957999) (lf 1957999))) (node (node (lf 15369347237) (lf 3482023) (lf 9445615768031868780592) (lf 15369347237)) (node (lf 1423205656265465914) (lf 918844280247222296) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 12618104419557378146326) (lf 8265096208204882935862) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16712114419) (lf 8707529810309797806088) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1122437) (lf 141304224719085) (lf 9003074032256896827400) (lf 1122437)) (node (lf 34637904994343) (lf 1116982328389730334) (lf 9445831951809099235396) (lf 34637904994343)) (node (lf 106115557171377) (lf 7822338308443889827870) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564942040) (lf 1071979315988381704) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 96217938911371) (lf 3408145) (lf 6936741473815424745508) (lf 96217938911371)) (node (lf 11289920813158002606098) (lf 900825489529700416) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 128106595131529) (lf 1135023662652096552) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032807) (lf 1004403883382341674) (lf 8121032807) (lf 8121032807))) (node (node (lf 1269899) (lf 3424585) (lf 9445777892120896274470) (lf 1269899)) (node (lf 35737953558569) (lf 123151745089560) (lf 35737953558569) (lf 35737953558569)) (node (lf 5436465225) (lf 7822257252446690033710) (lf 5436465225) (lf 5436465225)) (node (lf 7449976937) (lf 950373883201585212) (lf 7449976937) (lf 7449976937))) (node (node (lf 1035923583015338118) (lf 3219847) (lf 8707709977384637136946) (lf 1035923583015338118)) (node (lf 12953559213) (lf 1117009263874179096) (lf 12953559213) (lf 12953559213)) (node (lf 1777753) (lf 9298167921729048674362) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 7674593206973476683784) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4765048839) (lf 1056893) (lf 9445525677347623534606) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 123158389325864) (lf 9445831973799331790956) (lf 91277957943850287122137102)) (node (lf 46734412161093) (lf 105564659515432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1071972719321268238) (lf 1925351) (lf 1925351))) (node (node (lf 401423) (lf 3260709) (lf 9445561718239270469668) (lf 401423)) (node (lf 12013838485) (lf 954873083104755784) (lf 12013838485) (lf 12013838485)) (node (lf 13893214411) (lf 918834391085056054) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 950357389721616432) (lf 7449976939) (lf 7449976939))) (node (node (lf 105014032031887) (lf 3359063) (lf 9445579735936314867754) (lf 105014032031887)) (node (lf 136902151184567) (lf 864786790262095896) (lf 136902151184567) (lf 136902151184567)) (node (lf 114912791199944) (lf 9298059828740921819182) (lf 114912791199944) (lf 114912791199944)) (node (lf 8657903697) (lf 1071972722542493758) (lf 8657903697) (lf 8657903697))) (node (node (lf 31338833158153) (lf 123158389325859) (lf 8707746009480191049784) (lf 31338833158153)) (node (lf 34638576148511) (lf 1134993975837786142) (lf 34638576148511) (lf 34638576148511)) (node (lf 1117015867454554312) (lf 8265096213702441074752) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 113643749955258445950812216) (lf 7010555456314998652936) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 79791760605869319544422404) (lf 8658034753) (lf 8781587005880947834894) (lf 79791760605869319544422404)) (node (lf 131403384971407) (lf 123158389948512) (lf 131403384971407) (lf 131403384971407)) (node (lf 6912860231) (lf 864791188308672552) (lf 6912860231) (lf 6912860231)) (node (lf 7852630117) (lf 1004406082002976804) (lf 7852630117) (lf 7852630117))) (node (node (lf 1243006692703223812) (lf 3457327) (lf 6494019617145101828134) (lf 1243006692703223812)) (node (lf 1098981675118133396) (lf 1117005970372755534) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 130306155323589) (lf 1116998272247857216) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742797) (lf 1071979318672736304) (lf 7315742797) (lf 7315742797))) (node (node (lf 794689) (lf 3195235) (lf 8707691961886615994416) (lf 794689)) (node (lf 103916399648939) (lf 1135007169977434136) (lf 103916399648939) (lf 103916399648939)) (node (lf 102762089264516544363790356) (lf 8264979114614571089974) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 1071986468652433516) (lf 16577880243) (lf 16577880243))) (node (node (lf 129204361732267) (lf 107215269134360) (lf 9445588753031174275132) (lf 129204361732267)) (node (lf 105015911309471) (lf 7600842271570151194654) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728667) (lf 9150593979034708475980) (lf 1728667) (lf 1728667)) (node (lf 136904835801273) (lf 8560117987306438590472) (lf 136904835801273) (lf 136904835801273)))))) (node (node (node (node (node (lf 155653) (lf 9445854497302006923448) (lf 7010609499510527197192) (lf 155653)) (node (lf 6862972516324592599178) (lf 113260637044760) (lf 8560226102284798001212) (lf 6862972516324592599178)) (node (lf 864796144299327646) (lf 6863008537417445982238) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810525) (lf 9150593983432754987092) (lf 1810525) (lf 1810525))) (node (node (lf 13422895238) (lf 141304224555201) (lf 9445777878926756741134) (lf 13422895238)) (node (lf 7010555477762724118670) (lf 864786796906020910) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13490512007) (lf 864793387331960872) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 1044957720103157796) (lf 6778560549) (lf 6778560549))) (node (node (lf 14295408787) (lf 3359031) (lf 6936768496512700645414) (lf 14295408787)) (node (lf 34638441930791) (lf 1117015863829921888) (lf 34638441930791) (lf 34638441930791)) (node (lf 15906480325) (lf 927853684967718988) (lf 15906480325) (lf 15906480325)) (node (lf 139104127639725) (lf 1004403883919212594) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1351843) (lf 3457387) (lf 7674692308155511570480) (lf 1351843)) (node (lf 138001528610987) (lf 954865381221548056) (lf 138001528610987) (lf 138001528610987)) (node (lf 8117540287063797563540) (lf 7822284278442500816950) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306159701) (lf 1153055659991761012) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 1204363) (lf 70926889492541) (lf 8781532959386884407304) (lf 1204363)) (node (lf 130304812916909) (lf 878304192522305566) (lf 8707800055974254477374) (lf 130304812916909)) (node (lf 70922862567481) (lf 7527136360068471586846) (lf 70922862567481) (lf 70922862567481)) (node (lf 2072797) (lf 950362884595482632) (lf 2072797) (lf 2072797))) (node (node (lf 1679493) (lf 3326211) (lf 9445579723841686962196) (lf 1679493)) (node (lf 532529) (lf 1008913531129298998) (lf 532529) (lf 532529)) (node (lf 114912455614661) (lf 1135017065582231592) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 1044957720237375526) (lf 7986798631) (lf 7986798631))) (node (node (lf 3825410069) (lf 3522881) (lf 7674692302657953431590) (lf 3825410069)) (node (lf 105015642841239) (lf 1116979577059786776) (lf 105015642841239) (lf 105015642841239)) (node (lf 131405532717199) (lf 7379517380278345973806) (lf 131405532717199) (lf 131405532717199)) (node (lf 909359) (lf 1004417078461595704) (lf 909359) (lf 909359))) (node (node (lf 88858040197222780681601030) (lf 3228021) (lf 8707908134668730171440) (lf 88858040197222780681601030)) (node (lf 12953559227) (lf 1135017065582231576) (lf 12953559227) (lf 12953559227)) (node (lf 1777815) (lf 7379562422871689527354) (lf 1777815) (lf 1777815)) (node (lf 139104933028053) (lf 6936714436824497684488) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1351813) (lf 9445872513899808129212) (lf 7674584203072756809742) (lf 1351813)) (node (lf 61026184060943) (lf 107214597963816) (lf 9003074071839315427408) (lf 61026184060943)) (node (lf 9445602264933595545776) (lf 9150512888952648220702) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 942181) (lf 1004393985898496014) (lf 942181) (lf 942181))) (node (node (lf 113811198697607) (lf 3375385) (lf 7010555471708161441828) (lf 113811198697607)) (node (lf 12550824083) (lf 927848738507571264) (lf 12550824083) (lf 12550824083)) (node (lf 8560262142083443769540) (lf 837765199745728558) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 950367284923760682) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12550627475) (lf 3457357) (lf 8560081977201117233194) (lf 12550627475)) (node (lf 66524279136281) (lf 102266124582936) (lf 66524279136281) (lf 66524279136281)) (node (lf 5436448841) (lf 7527136368864564609070) (lf 5436448841) (lf 5436448841)) (node (lf 7449944145) (lf 1071979319478042684) (lf 7449944145) (lf 7449944145))) (node (node (lf 22542605918217) (lf 3473789) (lf 8707908135768241799218) (lf 22542605918217)) (node (lf 2072765) (lf 94568603516958) (lf 2072765) (lf 2072765)) (node (lf 8120967257) (lf 9150485886046581620800) (lf 8120967257) (lf 8120967257)) (node (lf 16577880247) (lf 6494019600652427411464) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134610055) (lf 8658034753) (lf 8781478919489890746382) (lf 10134610055)) (node (lf 105015240155303) (lf 102266125443130) (lf 105015240155303) (lf 105015240155303)) (node (lf 97926681115943859833552900) (lf 136350985551912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 950352989795991572) (lf 1925315) (lf 1925315))) (node (node (lf 5436219401) (lf 3227943) (lf 8707709969688055742500) (lf 5436219401)) (node (lf 16443220153) (lf 1135017070347386952) (lf 16443220153) (lf 16443220153)) (node (lf 59928551710789) (lf 1135007173199233078) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 1004406082808283184) (lf 16040960235) (lf 16040960235))) (node (node (lf 999903581552427150) (lf 3359067) (lf 8707800044979138199594) (lf 999903581552427150)) (node (lf 34638710399019) (lf 1008901980485435416) (lf 34638710399019) (lf 34638710399019)) (node (lf 696403) (lf 7822347324439237607470) (lf 696403) (lf 696403)) (node (lf 13577380159482921549872) (lf 1071972723750453328) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 57727649128457) (lf 11543011352) (lf 8707908139066776682552) (lf 57727649128457)) (node (lf 4228309039) (lf 900814494077878302) (lf 4228309039) (lf 4228309039)) (node (lf 12765696388744587329562) (lf 7600977402648716738632) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 141303956300009) (lf 9445525674049088651272) (lf 141303956300009) (lf 141303956300009))))) (node (node (node (node (lf 155659) (lf 8389615675) (lf 8707709954294892953608) (lf 155659)) (node (lf 8633913991695749628042) (lf 123156241842200) (lf 8707908141265799938108) (lf 8633913991695749628042)) (node (lf 1581121) (lf 8264961087021922041886) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 1004380791356112904) (lf 6241820749) (lf 6241820749))) (node (node (lf 2885902347) (lf 1157563659344150720) (lf 9445831922122285285390) (lf 2885902347)) (node (lf 8781505959783715618958) (lf 927848737299611694) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1646665) (lf 1135009369000722472) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1153044111160246308) (lf 15638241445) (lf 15638241445))) (node (node (lf 1237015) (lf 3178809) (lf 8560081975002093977638) (lf 1237015)) (node (lf 30239992635415) (lf 1135043458626453624) (lf 30239992635415) (lf 30239992635415)) (node (lf 61028331806735) (lf 1135019267827138636) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307497500845) (lf 1044951123972915250) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1351717) (lf 3260781) (lf 9002857881465015205936) (lf 1351717)) (node (lf 9224227824150620029082) (lf 900825483422728216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 729159) (lf 9298059833138968330294) (lf 729159) (lf 729159)) (node (lf 66528306045013) (lf 6936615357632695353352) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 7158066364012550996100) (lf 114852675792889672658288700) (lf 8707800026287440527368) (lf 7158066364012550996100)) (node (lf 15906349229) (lf 878307491057238046) (lf 8781695118660283990078) (lf 15906349229)) (node (lf 4362543153) (lf 9150449838557864919070) (lf 4362543153) (lf 4362543153)) (node (lf 1843297) (lf 950373879711924232) (lf 1843297) (lf 1843297))) (node (node (lf 3154239499) (lf 3514795) (lf 6789149506826970382372) (lf 3154239499)) (node (lf 11879694508) (lf 864793393975787578) (lf 11879694508) (lf 11879694508)) (node (lf 114912455614601) (lf 1135019264605519912) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 1098994318696153126) (lf 15638257863) (lf 15638257863))) (node (node (lf 84628054252196339615170568) (lf 3260741) (lf 9002857875967457067046) (lf 84628054252196339615170568)) (node (lf 7010591510958326464662) (lf 100059182333976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8781650092566125265038) (lf 8264961095818015064110) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131407143362735) (lf 1071972722139840568) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 88859811120685952352403462) (lf 3375481) (lf 9003074054247129382960) (lf 88859811120685952352403462)) (node (lf 16980091067) (lf 1117004865827602456) (lf 16980091067) (lf 16980091067)) (node (lf 1827015) (lf 8265006138411358617658) (lf 1827015) (lf 1827015)) (node (lf 139104664461525) (lf 8781388844198808289288) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221798021) (lf 1720445434587955310) (lf 6936741461720796839950) (lf 13221798021)) (node (lf 34637770743823) (lf 109962102112296) (lf 8781713156148537688168) (lf 34637770743823)) (node (lf 1597507) (lf 9298113863140357341214) (lf 1597507) (lf 1597507)) (node (lf 876611) (lf 1004403881503293454) (lf 876611) (lf 876611))) (node (node (lf 927837190347636870) (lf 3522841) (lf 6936804524210208047140) (lf 927837190347636870)) (node (lf 12685090995) (lf 1008913531800387648) (lf 12685090995) (lf 12685090995)) (node (lf 8560262142083443769480) (lf 954858790057574446) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020816129425608) (lf 1062965521945559082) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1548437) (lf 3457359) (lf 8707664936990316838954) (lf 1548437)) (node (lf 66524279021593) (lf 113261241024536) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510223433) (lf 9150449847353957941294) (lf 6510223433) (lf 6510223433)) (node (lf 7449747505) (lf 1153037515701092412) (lf 7449747505) (lf 7449747505))) (node (node (lf 57727649128487) (lf 3383707) (lf 8707709980683172020280) (lf 57727649128487)) (node (lf 35738356244527) (lf 864777994169024542) (lf 35738356244527) (lf 35738356244527)) (node (lf 8120901657) (lf 8265060184905422045248) (lf 8120901657) (lf 8120901657)) (node (lf 66528440295481) (lf 7231889363602151653384) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13356032135) (lf 8658067577) (lf 8707709957593427836942) (lf 13356032135)) (node (lf 131404458762415) (lf 109964250415176) (lf 131404458762415) (lf 131404458762415)) (node (lf 8412670172896167502018) (lf 864786790262095912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 950352990869733412) (lf 1597603) (lf 1597603))) (node (node (lf 3422724115) (lf 3457321) (lf 8707718976887310499876) (lf 3422724115)) (node (lf 12684927125) (lf 1008918479804039244) (lf 12684927125) (lf 12684927125)) (node (lf 12249052440094493458500) (lf 1008908582655885370) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846282987) (lf 950373882396278832) (lf 16846282987) (lf 16846282987))) (node (node (lf 6509813785) (lf 3375457) (lf 8781451916583824146480) (lf 6509813785)) (node (lf 67624059232299) (lf 864791188308672536) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990867) (lf 8265096203806836424750) (lf 1990867) (lf 1990867)) (node (lf 1990771) (lf 1062977070374420584) (lf 1990771) (lf 1990771))) (node (node (lf 10994520702000933650442) (lf 95668450738200) (lf 9003074058645175894072) (lf 10994520702000933650442)) (node (lf 106115691405495) (lf 1008900885134966814) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056413) (lf 9298077857433082495048) (lf 2056413) (lf 2056413)) (node (lf 141303956283577) (lf 8707664918298619166728) (lf 141303956283577) (lf 141303956283577))))) (node (node (node (node (lf 1138821) (lf 16980598971) (lf 7231979435594699227144) (lf 1138821)) (node (lf 130304007577771) (lf 138549404860440) (lf 8781713131959281877052) (lf 130304007577771)) (node (lf 70922862583869) (lf 7379535385880762466334) (lf 70922862583869) (lf 70922862583869)) (node (lf 15101305037) (lf 1004396184519131144) (lf 15101305037) (lf 15101305037))) (node (node (lf 1400971) (lf 3162371) (lf 7674638249566820237332) (lf 1400971)) (node (lf 3288719401) (lf 1116988376039227438) (lf 3288719401) (lf 3288719401)) (node (lf 44535120437257) (lf 954868679756480552) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 1004399485067329574) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671546515) (lf 3391803) (lf 7010591501604692099110) (lf 10671546515)) (node (lf 105015777091763) (lf 819741997224149016) (lf 105015777091763) (lf 105015777091763)) (node (lf 12322920481182758551566) (lf 1008922876307046484) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1067481769849749676) (lf 1071979318806954034) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10773348921001831055364) (lf 3408241) (lf 8707718983484380266544) (lf 10773348921001831055364)) (node (lf 1548349) (lf 1008911876090232856) (lf 1548349) (lf 1548349)) (node (lf 974919) (lf 9298077847537477845046) (lf 974919) (lf 974919)) (node (lf 13724936103172250566740) (lf 6789068426640514777096) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 2483200005) (lf 141304224768237) (lf 8707908112678497615880) (lf 2483200005)) (node (lf 34637904994347) (lf 954870333990141982) (lf 9445804926912800079934) (lf 34637904994347)) (node (lf 106115691389105) (lf 9150485867354883948574) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345441489) (lf 1062965519663857672) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 5301985295) (lf 3293449) (lf 8560036937906308562980) (lf 5301985295)) (node (lf 1466419) (lf 927848738104918074) (lf 1466419) (lf 1466419)) (node (lf 114912455598217) (lf 1135020364117164072) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 1004399485335765034) (lf 15503777959) (lf 15503777959))) (node (node (lf 3959644171) (lf 3342663) (lf 9445669805729839185958) (lf 3959644171)) (node (lf 9076653869361651826838) (lf 112155286634520) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5436465229) (lf 7379535394676855488558) (lf 5436465229) (lf 5436465229)) (node (lf 131407344681134) (lf 1153044112502423608) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 127005875298439) (lf 3473785) (lf 7010591508201761865778) (lf 127005875298439)) (node (lf 12953559213) (lf 1117005965339246616) (lf 12953559213) (lf 12953559213)) (node (lf 1630359) (lf 8265060181606887161914) (lf 1630359) (lf 1630359)) (node (lf 9298276040563618513108) (lf 6789149491433807593480) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 2617368583) (lf 1720442135784570942) (lf 7010555459613533536270) (lf 2617368583)) (node (lf 61027123585063) (lf 116559171977256) (lf 9445804950002544263272) (lf 61027123585063)) (node (lf 1630403) (lf 95669054717992) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1044957718626762766) (lf 1990885) (lf 1990885))) (node (node (lf 122889) (lf 3178789) (lf 8707691955289546227748) (lf 122889)) (node (lf 12685041829) (lf 1135014321366990912) (lf 12685041829) (lf 12685041829)) (node (lf 7181279307) (lf 837769597792239670) (lf 7181279307) (lf 7181279307)) (node (lf 136355080093896) (lf 1098994318964588586) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302559) (lf 3473749) (lf 7010609518202224869418) (lf 1302559)) (node (lf 11511308769138242289688) (lf 138550008840216) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 123709085573325) (lf 7822320302841473335342) (lf 123709085573325) (lf 123709085573325)) (node (lf 8657936465) (lf 1044957721847988286) (lf 8657936465) (lf 8657936465))) (node (node (lf 31339370061861) (lf 3506559) (lf 7674701319752812838968) (lf 31339370061861)) (node (lf 4362592303) (lf 954849988058611742) (lf 4362592303) (lf 4362592303)) (node (lf 15101272265) (lf 8265069192104676802624) (lf 15101272265) (lf 15101272265)) (node (lf 70926621024313) (lf 9445498652451324379144) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 4899151881) (lf 8658067521) (lf 9445588727742406836238) (lf 4899151881)) (node (lf 131403384971431) (lf 116559776604244) (lf 131403384971431) (lf 131403384971431)) (node (lf 8412670172895966150788) (lf 1116988373152940072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 950360687451242532) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013756563) (lf 3260715) (lf 8707908128071660404772) (lf 12013756563)) (node (lf 846777896962130068) (lf 954876383787122766) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 130306155323595) (lf 918839888643194944) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772246187) (lf 1062965522348212272) (lf 15772246187) (lf 15772246187))) (node (node (lf 532505) (lf 3490145) (lf 7231952435987167510576) (lf 532505)) (node (lf 32439015923739) (lf 954863182198259736) (lf 32439015923739) (lf 32439015923739)) (node (lf 64327672045589) (lf 9298167915131978907694) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577896691) (lf 1099005867393450088) (lf 16577896691) (lf 16577896691))) (node (node (lf 90068884532267569981440010) (lf 102265520603160) (lf 7674701321951836094524) (lf 90068884532267569981440010)) (node (lf 106115691372703) (lf 6862972508620426952734) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826971) (lf 8265096220299510841420) (lf 1826971) (lf 1826971)) (node (lf 141303956185305) (lf 7010591485112017682440) (lf 141303956185305) (lf 141303956185305))))) (node (node (node (node (lf 1138823) (lf 2072701) (lf 9002866866674037407752) (lf 1138823)) (node (lf 15906218155) (lf 107213927727134) (lf 9445831947411052724284) (lf 15906218155)) (node (lf 4362592305) (lf 8264979101420431556638) (lf 4362592305) (lf 4362592305)) (node (lf 16980353237) (lf 1004400582565707784) (lf 16980353237) (lf 16980353237))) (node (node (lf 13624500363) (lf 3252619) (lf 8707691946493453205524) (lf 13624500363)) (node (lf 401455) (lf 864791194952532022) (lf 401455) (lf 401455)) (node (lf 99135754527527676485877828) (lf 918844280247222312) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 1004406082137194534) (lf 1892455) (lf 1892455))) (node (node (lf 12282159239) (lf 3162431) (lf 9002839861568947552294) (lf 12282159239)) (node (lf 135802505339063) (lf 918821190502694936) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912858300559) (lf 1135030262943416416) (lf 114912858300559) (lf 114912858300559)) (node (lf 909419) (lf 950363987328352312) (lf 909419) (lf 909419))) (node (node (lf 15369281669) (lf 3506545) (lf 8560226095687728234544) (lf 15369281669)) (node (lf 173731159187514) (lf 927851479636181016) (lf 173731159187514) (lf 173731159187514)) (node (lf 1777875) (lf 9298113876334496874550) (lf 1777875) (lf 1777875)) (node (lf 139104664576213) (lf 6125057697579801018376) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10000343173) (lf 141304224653501) (lf 9445795890026731372552) (lf 10000343173)) (node (lf 26941189316623) (lf 1116999920575774750) (lf 8707908152260916215888) (lf 26941189316623)) (node (lf 141300197728441) (lf 8265060166213724373022) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942032) (lf 1098994316682887176) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 113810124955787) (lf 3457297) (lf 7674611236765148987428) (lf 113810124955787)) (node (lf 11289920815357025861650) (lf 900827140743299136) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 128107668971721) (lf 1117015860944044072) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121032805) (lf 950362886877184042) (lf 8121032805) (lf 8121032805))) (node (node (lf 1532059) (lf 3457353) (lf 6936768498711723900970) (lf 1532059)) (node (lf 35737953558553) (lf 136347495235608) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510223439) (lf 8264979110216524578862) (lf 6510223439) (lf 6510223439)) (node (lf 8657952877) (lf 1044951124644003900) (lf 8657952877) (lf 8657952877))) (node (node (lf 1035927981061849222) (lf 3375485) (lf 9445579740334361378866) (lf 1035927981061849222)) (node (lf 139101174472877) (lf 1135023662652096536) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510288981) (lf 9298276008120105762874) (lf 6510288981) (lf 6510288981)) (node (lf 974903) (lf 8560036922513145774088) (lf 974903) (lf 974903)))) (node (node (node (lf 9597689991) (lf 8658067553) (lf 8781451897892126474254) (lf 9597689991)) (node (lf 97318524510375) (lf 136350381572136) (lf 97318524510375) (lf 97318524510375)) (node (lf 55531042086981) (lf 109962706092072) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 1071979316391034894) (lf 1990887) (lf 1990887))) (node (node (lf 663567) (lf 3309861) (lf 7010609514903689986084) (lf 663567)) (node (lf 16443138213) (lf 954873085252239432) (lf 16443138213) (lf 16443138213)) (node (lf 15772278987) (lf 927841590339813430) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 1004400585250062384) (lf 7315742763) (lf 7315742763))) (node (node (lf 105014031999119) (lf 3408215) (lf 8707718980185845383210) (lf 105014031999119)) (node (lf 16711688377) (lf 900815587817930776) (lf 16711688377) (lf 16711688377)) (node (lf 123159329751244) (lf 7822338317239982850094) (lf 123159329751244) (lf 123159329751244)) (node (lf 8657903665) (lf 1071979319612260414) (lf 8657903665) (lf 8657903665))) (node (node (lf 57728185999397) (lf 89620801110040) (lf 9445615772429915291704) (lf 57728185999397)) (node (lf 4228341815) (lf 783720903766032414) (lf 4228341815) (lf 4228341815)) (node (lf 761931) (lf 9150539929242110165056) (lf 761931) (lf 761931)) (node (lf 113643749955258445145505848) (lf 7674638242969750470664) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 9195012228) (lf 70926620958785) (lf 9002947934765865107470) (lf 9195012228)) (node (lf 105015105872015) (lf 136350985904248) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302181895) (lf 954863182198259752) (lf 5302181895) (lf 5302181895)) (node (lf 7315693637) (lf 1004407181514620964) (lf 7315693637) (lf 7315693637))) (node (node (lf 10182981044251920580612) (lf 3162419) (lf 6936741474914936373286) (lf 10182981044251920580612)) (node (lf 1098981675520786580) (lf 1135020368882270286) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 14027432133) (lf 1135012670757371968) (lf 14027432133) (lf 14027432133)) (node (lf 7315693645) (lf 1098994319367241776) (lf 7315693645) (lf 7315693645))) (node (node (lf 303139) (lf 3228003) (lf 8781478938181588418608) (lf 303139)) (node (lf 105015911276715) (lf 864793387331960856) (lf 105015911276715) (lf 105015911276715)) (node (lf 102762974726248130400632852) (lf 9150422830154240180278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 1099008065611399276) (lf 16846315699) (lf 16846315699))) (node (node (lf 102815948431499) (lf 109962102112280) (lf 7674728343549600366652) (lf 102815948431499)) (node (lf 105015911243935) (lf 7822203200455068467230) (lf 105015911243935) (lf 105015911243935)) (node (lf 2056395) (lf 9298167931624653324364) (lf 2056395) (lf 2056395)) (node (lf 9445854497302812360920) (lf 8707691939896383438856) (lf 9445854497302812360920) (lf 9445854497302812360920)))))) (node (node (node (node (node (lf 548869) (lf 9445854496202495295672) (lf 7231970428395444469768) (lf 548869)) (node (lf 8633913991695816810658) (lf 113262784528408) (lf 8707800054874742849596) (lf 8633913991695816810658)) (node (lf 864796144299262110) (lf 7084369466302363254814) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510321749) (lf 9298276022413756923988) (lf 6510321749) (lf 6510321749))) (node (node (lf 13422895236) (lf 141303956119745) (lf 8781713106670514438158) (lf 13422895236)) (node (lf 8781505959783715651750) (lf 878307492130979886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15503843527) (lf 954865381221548072) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 1062972118612672548) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220741) (lf 3408183) (lf 7010555472807673069606) (lf 1220741)) (node (lf 31339772698647) (lf 1117015865977405536) (lf 31339772698647) (lf 31339772698647)) (node (lf 15906611405) (lf 954875282731991116) (lf 15906611405) (lf 15906611405)) (node (lf 130307900154029) (lf 1004407182454145074) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1368227) (lf 3178861) (lf 8560136023695180660784) (lf 1368227)) (node (lf 138001260109995) (lf 1008908577555300376) (lf 138001260109995) (lf 138001260109995)) (node (lf 9003002018649834406036) (lf 8265006136212335362102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415253) (lf 6272532570977943535624) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1335435) (lf 68727329366077) (lf 9002893888271801679880) (lf 1335435)) (node (lf 15906250925) (lf 864777994168983582) (lf 8781587032269226901566) (lf 15906250925)) (node (lf 4362575921) (lf 7600923336363444011038) (lf 4362575921) (lf 4362575921)) (node (lf 1843423) (lf 1004406080123928584) (lf 1843423) (lf 1843423))) (node (node (lf 1679533) (lf 3350935) (lf 9445795896623801139220) (lf 1679533)) (node (lf 106114751783085) (lf 1116992774085738550) (lf 106114751783085) (lf 106114751783085)) (node (lf 128106595147973) (lf 954875276826345512) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1062965521677123622) (lf 6912794663) (lf 6912794663))) (node (node (lf 31337759285257) (lf 3547567) (lf 8560136018197622521894) (lf 31337759285257)) (node (lf 135802505322675) (lf 1134993975837704216) (lf 135802505322675) (lf 135802505322675)) (node (lf 8781650092566125297862) (lf 7527091332868290822190) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449731119) (lf 1044957721445335096) (lf 7449731119) (lf 7449731119))) (node (node (lf 88859811120685952419553314) (lf 3277173) (lf 8781695110963702595632) (lf 88859811120685952419553314)) (node (lf 139101174472891) (lf 927853678659469336) (lf 139101174472891) (lf 139101174472891)) (node (lf 1728711) (lf 7527136375461634375738) (lf 1728711) (lf 1728711)) (node (lf 16980582645) (lf 7010501413119470108680) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1613957) (lf 9335178535360133824700) (lf 6936723447322287325198) (lf 1613957)) (node (lf 34637770743847) (lf 102265520603176) (lf 9445795929609149972560) (lf 34637770743847)) (node (lf 1153027620231151800) (lf 9298086841542593069086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876647) (lf 950352989393338382) (lf 876647) (lf 876647))) (node (node (lf 113811198828687) (lf 3408153) (lf 7674638258362913259556) (lf 113811198828687)) (node (lf 16308986035) (lf 954868685058244672) (lf 16308986035) (lf 16308986035)) (node (lf 7969930299079227113608) (lf 900815594529030190) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751456828358694338600) (lf 950373881993625642) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12550627467) (lf 3490125) (lf 9002803834970951778346) (lf 12550627467)) (node (lf 35737953443865) (lf 105564659515416) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510223437) (lf 7600923345159537033262) (lf 6510223437) (lf 6510223437)) (node (lf 7449944113) (lf 1098994320172548156) (lf 7449944113) (lf 7449944113))) (node (node (lf 57727112241189) (lf 3506557) (lf 7010609525898806263864) (lf 57727112241189)) (node (lf 16980091053) (lf 783713199668396062) (lf 16980091053) (lf 16980091053)) (node (lf 6510288921) (lf 9298059838636526469184) (lf 6510288921) (lf 6510288921)) (node (lf 16577781943) (lf 6789167505832317108232) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208351879) (lf 1056865) (lf 7010609502809062080526) (lf 11208351879)) (node (lf 97318524477583) (lf 107214867365946) (lf 97318524477583) (lf 97318524477583)) (node (lf 117111747322053) (lf 138550008840232) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 1004399483859370004) (lf 1925283) (lf 1925283))) (node (node (lf 663601) (lf 3260711) (lf 8781496945983028166692) (lf 663601)) (node (lf 12416491669) (lf 927853686511222860) (lf 12416491669) (lf 12416491669)) (node (lf 59928820162629) (lf 900822191598796858) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 1004407182319927344) (lf 16846266603) (lf 16846266603))) (node (node (lf 8191210140077751713934) (lf 3391835) (lf 8781587021274110623786) (lf 8191210140077751713934)) (node (lf 33539064487979) (lf 1116988373152940056) (lf 33539064487979) (lf 33539064487979)) (node (lf 942163) (lf 8265069182209072152622) (lf 942163) (lf 942163)) (node (lf 13577380159482921353264) (lf 1153037517043269712) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 57728185999369) (lf 11544059928) (lf 8781695115361749106744) (lf 57728185999369)) (node (lf 4228309023) (lf 918828892587393054) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 7822338331533634011208) (lf 1827037) (lf 1827037)) (node (lf 141303956299961) (lf 6789203534629336137736) (lf 141303956299961) (lf 141303956299961))))) (node (node (node (node (lf 548875) (lf 1007675) (lf 8781496930589865377800) (lf 548875)) (node (lf 97318390292645) (lf 123158389325848) (lf 8781695117560772362300) (lf 97318390292645)) (node (lf 35738356260921) (lf 9150404802561591132190) (lf 35738356260921) (lf 35738356260921)) (node (lf 8389369941) (lf 1004392885984198664) (lf 8389369941) (lf 8389369941))) (node (node (lf 5033517067) (lf 141304157438144) (lf 6936714443421567451156) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 954870335063883822) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57729259987013) (lf 900825483422728232) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 950352991003951142) (lf 16443613413) (lf 16443613413))) (node (node (lf 2080579607) (lf 3211577) (lf 9445525690541763067942) (lf 2080579607)) (node (lf 34638307581975) (lf 86864103194648) (lf 34638307581975) (lf 34638307581975)) (node (lf 61028197523471) (lf 954876382243618894) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127393965) (lf 1044957721042681906) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1315073083908046852) (lf 3342701) (lf 9445579739234849751088) (lf 1315073083908046852)) (node (lf 9224227824150619963546) (lf 918839882200645656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 974937) (lf 7822338321638029361206) (lf 974937) (lf 974937)) (node (lf 13724936103172250681444) (lf 7010402333927667777544) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 1089541) (lf 114852675792889672121417788) (lf 8781587002582412951560) (lf 1089541)) (node (lf 8707709976289488486564) (lf 900827138461597726) (lf 9445777905315035807806) (lf 8707709976289488486564)) (node (lf 8657575993) (lf 9298023791147809767454) (lf 8657575993) (lf 8657575993)) (node (lf 8657838161) (lf 1004417075240370184) (lf 8657838161) (lf 8657838161))) (node (node (lf 5301723143) (lf 3547567) (lf 6936723459416915230756) (lf 5301723143)) (node (lf 105564995961004) (lf 878307492936286266) (lf 105564995961004) (lf 105564995961004)) (node (lf 128106595147913) (lf 954876376337989672) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1099000915765919782) (lf 15638257831) (lf 15638257831))) (node (node (lf 1269787) (lf 3293509) (lf 9445579733737291612198) (lf 1269787)) (node (lf 9076653869361651925158) (lf 102258474024984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8781650092016033906830) (lf 9150404811357684154414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131407344877774) (lf 1071979319209607224) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 100617059360903) (lf 3408249) (lf 9445795912016963928112) (lf 100617059360903)) (node (lf 12685107373) (lf 1135019264605519896) (lf 12685107373) (lf 12685107373)) (node (lf 2023647) (lf 9150449853951027707962) (lf 2023647) (lf 2023647)) (node (lf 16980549861) (lf 9445471630853560107016) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1105927) (lf 1720445434587955262) (lf 7674611224670521081870) (lf 1105927)) (node (lf 61027123585067) (lf 109964249595944) (lf 9003074085033454960744) (lf 61027123585067)) (node (lf 565315) (lf 9150593953745941037086) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 950362884998135822) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 927837191354310794) (lf 3440927) (lf 7010591500505180471332) (lf 927837191354310794)) (node (lf 12416606373) (lf 1116998271643877440) (lf 12416606373) (lf 12416606373)) (node (lf 8560262142083443753096) (lf 1008901985586118702) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136355080093924) (lf 1062972119015325738) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1810581) (lf 3490127) (lf 9445534699940041080874) (lf 1810581)) (node (lf 11511056563710617518104) (lf 116559775957016) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 663625) (lf 9298023799943902789678) (lf 663625) (lf 663625)) (node (lf 8657936489) (lf 1153044112770859068) (lf 8657936489) (lf 8657936489))) (node (node (lf 31338833174537) (lf 3408255) (lf 9002857885863061717048) (lf 31338833174537)) (node (lf 4362592315) (lf 900806791724859422) (lf 4362592315) (lf 4362592315)) (node (lf 15101272277) (lf 9150503900445091135552) (lf 15101272277) (lf 15101272277)) (node (lf 70926621122665) (lf 7674611221371986198536) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 7305658333200028598407) (lf 70926889590881) (lf 8781496933888400261134) (lf 7305658333200028598407)) (node (lf 131403519221903) (lf 112163273670732) (lf 131403519221903) (lf 131403519221903)) (node (lf 7822338331541218279556) (lf 900815587817930792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 1004396186398179364) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10134659219) (lf 3162411) (lf 8560226089090658467876) (lf 10134659219)) (node (lf 16443220133) (lf 1117004868713644108) (lf 16443220133) (lf 16443220133)) (node (lf 12249124497688531386436) (lf 1116994973712973882) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943819) (lf 1004417077924724784) (lf 16040943819) (lf 16040943819))) (node (node (lf 532511) (lf 3408225) (lf 9445534703238575964208) (lf 532511)) (node (lf 34638576115755) (lf 900819985864507416) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728659) (lf 9150539919346505515054) (lf 1728659) (lf 1728659)) (node (lf 8255348851) (lf 1071984268823871592) (lf 8255348851) (lf 8255348851))) (node (node (lf 10994736881380318601250) (lf 107214061027352) (lf 9445795916415010439224) (lf 10994736881380318601250)) (node (lf 106115691405487) (lf 1116987276192055326) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810587) (lf 7822347338732888768584) (lf 1810587) (lf 1810587)) (node (lf 136905641238745) (lf 9002812823478508863496) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1204357) (lf 16846315707) (lf 7674701293364533772296) (lf 1204357)) (node (lf 11611234469) (lf 138551552344088) (lf 9445795918614033694780) (lf 11611234469)) (node (lf 35738356228145) (lf 7527109338470707314718) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980386013) (lf 950356287525617672) (lf 16980386013) (lf 16980386013))) (node (node (lf 1663115) (lf 3187075) (lf 8707655917696434176020) (lf 1663115)) (node (lf 3288719401) (lf 1116999921649516590) (lf 3288719401) (lf 3288719401)) (node (lf 57730333745221) (lf 1008911876090232872) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 950360687585460262) (lf 16443547813) (lf 16443547813))) (node (node (lf 12282159251) (lf 3178813) (lf 7674674288259443916838) (lf 12282159251)) (node (lf 101717107957927) (lf 837756396002066456) (lf 101717107957927) (lf 101717107957927)) (node (lf 12322920481182758518798) (lf 1117009267364134996) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1135037413930401964) (lf 1153044112099770418) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1315106069256880132) (lf 3441009) (lf 8781505959779352690736) (lf 1315106069256880132)) (node (lf 68723839311931) (lf 1116998268757737496) (lf 68723839311931) (lf 68723839311931)) (node (lf 581655) (lf 7822347328837284118582) (lf 581655) (lf 581655)) (node (lf 139104933028083) (lf 6936642379230459625480) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 4630683653) (lf 141304224768189) (lf 8781695088973470040072) (lf 4630683653)) (node (lf 26941189349391) (lf 1008895937332641822) (lf 9445669822222513602628) (lf 26941189349391)) (node (lf 141300197744825) (lf 9298059819944828796958) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005191888) (lf 1062972116733624328) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 43433863667727) (lf 3293455) (lf 8781397866791225835556) (lf 43433863667727)) (node (lf 11289668611578869858322) (lf 1008913531397734458) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 128107668906181) (lf 1008922871206674472) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 950357389318963242) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302683) (lf 3375433) (lf 8707908129171172032550) (lf 1302683)) (node (lf 9076653868811560468630) (lf 113254932480024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5436465229) (lf 7527109347266800336942) (lf 5436465229) (lf 5436465229)) (node (lf 131407076245678) (lf 1004407183125233724) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 819750800901554310) (lf 3506553) (lf 8707691962986127622194) (lf 819750800901554310)) (node (lf 1581245) (lf 1135020364117164056) (lf 1581245) (lf 1581245)) (node (lf 2023575) (lf 9150512904345811009594) (lf 2023575) (lf 2023575)) (node (lf 2023543) (lf 6936723444023752441864) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764852231) (lf 2105473) (lf 7674638246268285353998) (lf 4764852231)) (node (lf 61026049777679) (lf 116561319460904) (lf 9445831971600308535400) (lf 61026049777679)) (node (lf 1663171) (lf 100067101294632) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1062965520066510862) (lf 1876163) (lf 1876163))) (node (node (lf 3288457225) (lf 3195173) (lf 8781478931584518651940) (lf 3288457225)) (node (lf 12685041813) (lf 918844288233209928) (lf 12685041813) (lf 12685041813)) (node (lf 5167996939) (lf 864791195556511798) (lf 5167996939) (lf 5167996939)) (node (lf 136355080077512) (lf 1153037514493132842) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 4228112399) (lf 3490133) (lf 8560136020396645777450) (lf 4228112399)) (node (lf 12953526455) (lf 819750793317302296) (lf 12953526455) (lf 12953526455)) (node (lf 123709085573321) (lf 8265042160611307880494) (lf 123709085573321) (lf 123709085573321)) (node (lf 8657936433) (lf 1062965523287736382) (lf 8657936433) (lf 8657936433))) (node (node (lf 26940786647049) (lf 3539327) (lf 8560145035292481929272) (lf 26940786647049)) (node (lf 4362592287) (lf 1008893184392364062) (lf 4362592287) (lf 4362592287)) (node (lf 16711950553) (lf 9150512907644345892928) (lf 16711950553) (lf 16711950553)) (node (lf 113643749955258445950943320) (lf 6789194527430081380360) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 4899282953) (lf 70926889394241) (lf 8560226076996030562318) (lf 4899282953)) (node (lf 105015105904783) (lf 116561320181844) (lf 105015105904783) (lf 105015105904783)) (node (lf 1630279) (lf 1135002771930857512) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1004403882979688484) (lf 7047258181) (lf 7047258181))) (node (node (lf 7748434236364146507923) (lf 3309867) (lf 8781695104366632828964) (lf 7748434236364146507923)) (node (lf 1098981675520901284) (lf 1008919577168183374) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 14027432139) (lf 927847087897952320) (lf 14027432139) (lf 14027432139)) (node (lf 9224444023324234301610) (lf 1062972119417978928) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 794649) (lf 3514795) (lf 7674674293757002055728) (lf 794649)) (node (lf 94905178124558541550600218) (lf 1008906378532012056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 64327135043605) (lf 9298276001523035996206) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 1153049062921994344) (lf 16846332147) (lf 16846332147))) (node (node (lf 102816082665643) (lf 107214866432024) (lf 8560145037491505184828) (lf 102816082665643)) (node (lf 106115691307167) (lf 7084333437505344225310) (lf 106115691307167) (lf 106115691307167)) (node (lf 1728715) (lf 9150539935839179931724) (lf 1728715) (lf 1728715)) (node (lf 141303956185273) (lf 7231952413996934955016) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 1204359) (lf 68727732019261) (lf 9445588724443871952904) (lf 1204359)) (node (lf 11879686309) (lf 878297595452440606) (lf 7674728344649111994430) (lf 11879686309)) (node (lf 70922862583857) (lf 9150422816960100646942) (lf 70922862583857) (lf 70922862583857)) (node (lf 1810645) (lf 828737103797354504) (lf 1810645) (lf 1810645))) (node (node (lf 1417355) (lf 3285391) (lf 7231970434992514236436) (lf 1417355)) (node (lf 4362477609) (lf 878307492667850806) (lf 4362477609) (lf 4362477609)) (node (lf 99135164195684672269221896) (lf 954873077803057192) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 1004407181648838694) (lf 7449944167) (lf 7449944167))) (node (node (lf 819742003734659206) (lf 3211583) (lf 9445561719338782097446) (lf 819742003734659206)) (node (lf 101717107859607) (lf 927828389891653656) (lf 101717107859607) (lf 101717107859607)) (node (lf 131405666967751) (lf 1135043457082949752) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449960527) (lf 1004407182856798264) (lf 7449960527) (lf 7449960527))) (node (node (lf 1026915284114751620) (lf 3359091) (lf 8707800048277673082928) (lf 1026915284114751620)) (node (lf 173731159212093) (lf 954873077803057176) (lf 173731159212093) (lf 173731159212093)) (node (lf 1827033) (lf 9150593966940080570422) (lf 1827033) (lf 1827033)) (node (lf 16980549875) (lf 6272631650169745866760) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 11074084997) (lf 139104664527037) (lf 9445804897225986129928) (lf 11074084997)) (node (lf 61026184060967) (lf 1135014319085289502) (lf 8781695128555888640080) (lf 61026184060967)) (node (lf 141300197728433) (lf 9150503881753393463326) (lf 141300197728433) (lf 141300197728433)) (node (lf 1153045214564909264) (lf 1099000913752653832) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 113811198697611) (lf 3178773) (lf 8560054952304818077732) (lf 113811198697611)) (node (lf 12550856883) (lf 918839888039215168) (lf 12550856883) (lf 12550856883)) (node (lf 119311039013001) (lf 1135030259721961512) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121032777) (lf 1004406082405629994) (lf 8121032777) (lf 8121032777))) (node (node (lf 10671579283) (lf 3490121) (lf 7010555475006696325162) (lf 10671579283)) (node (lf 66524816023607) (lf 138546786926616) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510223439) (lf 9150422825756193669166) (lf 6510223439) (lf 6510223439)) (node (lf 7449976913) (lf 1044957721713770556) (lf 7449976913) (lf 7449976913))) (node (node (lf 8486322024707295297670) (lf 3391869) (lf 8707718984583891894322) (lf 8486322024707295297670)) (node (lf 16980123837) (lf 1117015860944044056) (lf 16980123837) (lf 16980123837)) (node (lf 5973385289) (lf 7527172407557188288576) (lf 5973385289) (lf 5973385289)) (node (lf 16712130803) (lf 8781397851398063046664) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 10134560903) (lf 8658067521) (lf 6936804512115580141582) (lf 10134560903)) (node (lf 105015240155307) (lf 136352529055784) (lf 105015240155307) (lf 105015240155307)) (node (lf 46734412128261) (lf 113261241024552) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 1099000914155307022) (lf 1892547) (lf 1892547))) (node (node (lf 5436219407) (lf 3326245) (lf 7231970443788607258660) (lf 5436219407)) (node (lf 16443138197) (lf 1008916280780783688) (lf 16443138197) (lf 16443138197)) (node (lf 13893197963) (lf 954863188104085558) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 950360688256548912) (lf 7449960491) (lf 7449960491))) (node (node (lf 999886538786652302) (lf 3424599) (lf 9445588743135569625130) (lf 999886538786652302)) (node (lf 136352328261814) (lf 918829986595848216) (lf 136352328261814) (lf 136352328261814)) (node (lf 123159329751240) (lf 8265060175009817395246) (lf 123159329751240) (lf 123159329751240)) (node (lf 7047094321) (lf 1099000917376532542) (lf 7047094321) (lf 7047094321))) (node (node (lf 57727112224777) (lf 107212987154456) (lf 8560226100085774745656) (lf 57727112224777)) (node (lf 4228341807) (lf 819749700785061918) (lf 4228341807) (lf 4228341807)) (node (lf 1007709) (lf 9150593972437638709312) (lf 1007709) (lf 1007709)) (node (lf 113643749955257345633878072) (lf 8560081958509419560968) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 109960357789828) (lf 8657838145) (lf 8707908115977032499214) (lf 109960357789828)) (node (lf 131404458746023) (lf 136352529481848) (lf 131404458746023) (lf 131404458746023)) (node (lf 98531217785703672605851654) (lf 1008906378532012072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 1004410480049553444) (lf 7315693605) (lf 7315693605))) (node (node (lf 1243039678052057092) (lf 3195187) (lf 8560054953404329705510) (lf 1243039678052057092)) (node (lf 1499191) (lf 1008922877850550356) (lf 1499191) (lf 1499191)) (node (lf 14832771277) (lf 954873083708735560) (lf 14832771277) (lf 14832771277)) (node (lf 8389501005) (lf 1099000916437008432) (lf 8389501005) (lf 8389501005))) (node (node (lf 319523) (lf 3309923) (lf 9445561724836340236336) (lf 319523)) (node (lf 105015911276699) (lf 900822184887795736) (lf 105015911276699) (lf 105015911276699)) (node (lf 134704738771141) (lf 9297996782744185028662) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 1099008066416705644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 129205167038635) (lf 109964249595928) (lf 8560172059089269456956) (lf 129205167038635)) (node (lf 105015642808479) (lf 8264925058224903012382) (lf 105015642808479) (lf 105015642808479)) (node (lf 1663131) (lf 9298276018015710412876) (lf 1663131) (lf 1663131)) (node (lf 9445854497302812360888) (lf 8781478916191355863048) (lf 9445854497302812360888) (lf 9445854497302812360888)))))))
set_option maxRecDepth 524288 in
private def p41477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5480b832313454b460c2825d25be067c328865325a1133e10f81850302060c7e78feb04ba4b7c0cf86510ca606e415f84cea5bf004c00a81bb0cb608224c4c21f030a0d841a98fcf04ba133c1028653002a067a1a9c36506de0d4a267c25d040d0d4e2678fea85ab4b4c7cc821f258e40843b790310aee1a049648ff9030a01140cf868d0d2640ac81687d313120d4c80482d513473fac3b892db0f2223f444dc9b913410d4e7cc85770d023fe420788270f2a268c44d890f24c60d4a4c4c693205a19443b7903101fa087c9648ff9030a0bfc18081bd03723fac033823104ba0b547c88fcf2012022c207882713120e6a96dc0ed056d34661238d191f9d4aee44f89029a3308c412a82532575162634b8588931307b44c0d2dd122d22c60c2819e9153498c07d40fd81fa40c43b7c697043e16260c292e0860f0b747f540fd9f76087c0c280fd060e4b8c8154307843e4b6c7f592c91ff20c1480b82d5201205fc35081d1060e20744138823205a40cc34984390e261b6437286eb205e3f3c125848f1f22022c06888e3113623c40f8448f84d60aba184c423168d0c1e10f92c91ff2074435087d30cea4b4c7cc85890d8e123448987951342225c10f92c91ff21f4c33a92d31f32074435085890d8e12344898795134e227c4968309060e0c143c08981092e123c810449788a6013434c8470891f4b4c7cc848d1226087c9648ff90fa619d43c08e2b1c5a113c22c8037092e123c232859b12b6257c45888a912da274496f89890ede40b4274874f0c62346481988811a291dbe4bc86a10cea05fc34987150db21b94327902f0ede1d0c4274989843e4b247fc81d1197126069698f9909c62604810844f006e11924c0c21f25923fe4182901725a638b4229804d0d3211cc30d85870ba6173c4c08505205926063a7903308722242489c5710aee4084461c453009a1a642394589843e4b247fc87d30cea4b4c7cc8981113626244d187950f1e15c42bb864b2042114c026869908ea138c2828701205903f607e8fba899f0b5480442ab8ba6162207ed2d31f32087c9648ff9258e40842278681006e15dc973902b0fa64ba43ca881d01fa238444b892908ca138c37f8717205903f67fc81d10d4205fc0d384cf0462002c7cc8ff9055610341a89263122603f4451c8a311854ba60e886a102fe26844d188971136238448781a706a208c420682aaa5cf087c972c18525c71a34970c045033d4b7e30f858aa5bb26e447752db82fe4b4c7cc821f25923fe4076877106060aec47e8897125226849639021089e1a0401b85770f22118c3e587d3091a1b5481552d3843e061402492d3205a1a4c0cf52d991c64b5e4dd88fea5a7012410f92c91ff2061417682db05e640247f59031104e060c3b8867b033e1944329868d20561f4c3c789a1112e238447e92d31f764b5c15c836106ce3f3c04a820aa5af0bfc18081b904ca405a969c18303a20c0c96952d5829a4022969c4cf00160aea968c1bb003a0822967c5d1259b187c2c352c9830a4b1c81092c9002a00bc0248f99059e0ba41708feb206240240c180ed0ee215dc07f88bf112e23f415e836106ce0d8c7e790172597097c10252c9a58e40840c2819f05ce0b3c17482e10ca619c43498f991fd640c4804902d01da15dc0c18771104e1e4c4d0889711fa0af41b0836706c63f3c80b825f040d4b1e0c2804d0d32067a962c98b258726ac46c52c18cfe00d40cb52bf8dea027410552bd913a25f432752bb9f2240bc04c86f104111c6630985cf0c7108b611687178e2e194c38c40d18302015412481a8819f033c00e80d09bcb153c2a585411bc94ae61a4833f06962cb295bc343069a2db2813d02723aa472420a91e2a04f409c905840f2451409e20d842523e93f2e8049033084a3fe27e2c0530d4206a27c7c44f007211942308f8f092615dc7cc4f8fa062124c8134f8998ca1b0c6804f878782066408382fc927b1de434487b49197232c49e8fcb046e3e3a49ec241046a3e1a465cfdb1f1209347e248ad8d621b9439c46d78dae2f3c3608c34915726d44db88ab115a24f446584a10b2e04b295ac99b12794ace7dd8fdd04663f3a958cb1b0d7e2c9236bc6c30d7e2f6236ac6d70ca21b52957c6270ad2173c2dc52ad839a07047d552ab8c4e155426d8528a55304dc0af52838c524a0a953c4b7094e16e2952c6f10e654a8e7758ee90b714a863798208a53f102473e529da52a1cba94dc391102f206440b866ea4f349e40b39299828200b2267c6a10355132626785a109914a5e22985810d2a11d294ac6ef0dda180a949c139027600b2948c96f251f27044a9528d938225ba945c6ff1b4113b626984eca513137c297494f915a253a943c6290902136c2a98528a50b20540fb83b1071d4a0e240852ca503120431385570a5149fe31385590c2a18da93ec815108d49ee7d98fd703a23f7a39bc6f104191cd639b865b0e690e2e1028209027a1bcc37a860287130e2c3008388a4f3045409f8166a4ef0a040df52758d121b32939c7030e1219ba938c7050e1619ba937c14302c149b62e683450fb549ae3a2873f241949969328c2d1bbe05b45cb5265a4ca49a6627816b177d499e09b8160a4cb05e40b98b24a4c73e640928ff8a4c340bc81687411fb9024e04980970c05497e0c0824f06ca07ba92ec17d0325) (ReplayFast.packedGroup 6 0x19543bd90090b721e4c46a89b911de21247e7933b0ff61b3a9a0cfdd00b21ac4357902f0e8e40aa424c08b109149de02c8317031606f2483c907062e062c3c988d5137223bc424808b1f2249dc13e933da05e405c92fc6df24bd4cee8158fdd00b24cce13a8747205d212607e8fa902fa07c499586df06ca21248175327831608c49939329803a00940df865d05954c9e118818b264e06fc00f806705963e44331823726514c9e118865b0d62083481782391f9d01667ee818b1f760164118823d256608fc11d8f91205e405c04c86f106fa083202cc059137223543c94907859a40223c9c0fd1f5215d416990308b131a3c07e8fa9005e00e401a90211f32114c2c085888aeb05f4341819080b33eec7ee8339056a062c07e8fa902fa2384477932705a20b341698f99201240c499d933d1f9e4ce41b6836506d6405c9998059103a208c8198575205e1a8c36f931a8aeb10dc201888b05061fdc7c8902b0d42034202cc0fd1f5205f401a818f11b626444d386831c564d040f886470c961b840d381a90f1e1e4c02c87bb0aea0c442f289071382259a9a0c0fd1f521a0c0be8009035219243508793205615dc3439021008e2332999c0fd1f523f740be902d0dba49840f88757011640cc7c8843726654cf699e86f1267f1bac930533da01203f47d4817d1fba00d40c788d91356246404a820b041a0874816882724c209e480b8411073d4cee07e8fa902fa3f747cc8035031e23644d589191f760d8499c93371f9d4c9e47788e101fa3ea40be82ff264e069434e86470d46002402a902f1f2207c47e786f104f61cc299cc8ef11c207bc0f68647001206a299bc36106fa405c2088398a66b0d8407e8fa902fa4b247e7837d06f6405c8048411104e0e6a999c28308054cc646c932f93564cb648c8398a65705f40f65329841a3f3a993c0fd1f5205f417f83171f7607040d353258ba216e2991c7f11ff14c8695386d0a63f1abc0c380fd1f5205f47168e2f032e19c434186852062408436786d10fc24a9c194806b03794c760be8679032d201e03681bc8fff012c94b41478ffe168c4034145828e0514016414d829a3e6298dc18111c223bc0d49319801207c298bc169069d225e4778897122e0e7a98ac62110854c4e81782831f214c4647992d301a14c3e36f902ea61b036c7ee530b86c20e841cc9008a6130d841cc5307828a0e32982c17f06060ae2977c23125d2015480b92ef03514c0e3bc9030a6031a4c38952ff9356246297ec625108d4bee0bf8231034e06a41858055202e09dc7c852ef8d4609e481752e9846205fc18281a7034a1a8c02a902f04f63e420a8c095075605440a592bf041626a637986029343036c7c848cd8ae215dc81088af88a616262828474899f113c340857708c903f602280fc860f26e447e42ab915e233207ec307206216247fc80fd0ee20aaa07ec5891ff203f4155c2cf1fd503f6267902d01fa3f74155868d0ea640aa155c2ab20124bec7cc80ed03060ad44d0889711fa0af41b38fcf030a085c0cf48a38f2603fc45189a893430c1c81882ab2012133c81688270cf64bec7cc898713421e4c2b885772042114c34c847509c64bbc38086dd1f9d133e97d8f990b123fe41559009060e40c40c28693033e08641678fcf25d23fac0c083670ee203b415e84cf120226ac47952fb8b120b9c7fc484984fe405a420c8410bda212297cc8ef112e4bde48b8398a5eb1abc0de86cf00d601b43fa87e50b714bce03485b8a5e3114c23a52ef88a60c1c81882ab201240b4413867b01fa3f740c28e2d1c5e1c0436c875324c240ac354866f0d9e1b443df84a70efe17f4398872f04f614a24c6c6a90da1227e35486ce913b24b43cac991134d162607e8fdd055640242108307206201142c4821704563f3c974902d0302209c3ca8f9905b63fac1b384cf13020e6a3cac0fd1fba0aac8048421008a16241158307206240b4413819b0cf6085c7e786dd0f2a15c42bb902108a611d42718701131a227c48d839e8f2b03f47ee82ab2012108402285890456066c18390310556402481688270cf603f47ee875324c240ac35486cf0f961e544d2889d12320e7a2c4c0fd1fba06140cf868d0d2640ac3a9902c85570c1c81880fd1fba061471682ed05c23e647fc80450452067c963868d204240ac2bb81e30fa631841558c64860f0c1c10b8588a5db019c0dd52eb836e06e400e865b04194b86357902a860f1a5c0c292e125d23f3c0c080fd1fba0bbc8048307099e23bc17488971ff2245c2108398860f3f3c1b38306a5d33f3c07e8fdd256608dc97480671f214ba67e780fd1fba061411892b3047206ec358902e931f193c47189bb12f5229e453898ea5c726e447052df8d521fac36752d3913a2392964c6dd03dd268e38889898dce1ba430149138dca1cc244dcfcf1fba4acc11a8323202d2256337802d036a19bc01687c7023a0cd2267c1ef0dba08ac816435391c60b564dd88f081fb087c07e82d5202e09940c2835325c10b5607e84cf13120b521a9d2d31f321a5c818821f01fa4b1c34684c912264b247fc902b0fa619c432892d11f9e133c8108037089e06140dc81bb009e019c7c8808b13460d4c80b83231fd603b43b880110f22226c44a49a385fe4b4c7cc86972062087c07e92c70d1a132448992c91ff240ac3e98671099e)) (q (ReplayFast.packedGroup 6 0x246a9b9c0f1031603f47d482cb0eda1de416b903120121a0c2ba882311b61e543c7535f9ff210bc07e8fa903862cc2486c02f1ff203f47d481c308ea084c7e78e2f087240cc486935f26e64dd431e886716754dd69ba8b3b10e6189459f53758c7e175c30b8b3d10da2cfa9b9c02f1ff20d1493193750c324dca9bac02f24c638bc31e9373805e3fe407e8fa9038605dc6398cbd05be092c0a3902f26e31aa4398535f965a05dc9af8c7e921b10340178ff901fa3ea40e1817d05fe4dbc48689111372264447088db031e0644000864103554dbe0178ff906a20d3c3e8926326d70b7c818536586a2235c4dd890e88eb00bc7fc80fd1f52089c111902d20124d947dd81c308ea0bfc9b5536d811609240f8536b81fa3ea40be867f005e3fe40c888d91356246446b89bb121e108c1a7926305be40c4413839e88eb084c7e793651f76089c816822308e94c6e125931a88eb03f47d4817d005e3fe433f81c30322236c4c888c10cc6062c23a8361059603ac07888a8a6371a8c98d48a981fa3ea47cc8035115111d607e8fa902fa3fe4804867f0386064446a89b911c223bc23a901711b226ac48c935526d240cc7e5882507354da621c82b088eb0c1423a5365805e3fe407e8fa904464024113902d0cfe1b6432d82131f9e05f49b2819700064d9c80b840f06ca4be40f953678316099419181b8a6cb088c80486d901fa3ea40be88d5137223bc9b381f306c24d929b3c65b0316022c7c8806704ce06ea9b2c6d901fa3ea40be81f303e20d94118901706464cea98fc02f1ff203f47d4817d032e063c33c81c320564c7c7dd53638c26161a9b0c17d038609540d340f581fa3ea412e825f1f76405c0e192e8805f03d415f802ea6bf186431e535981324d629aec62510854d4647088ef08e94d2607e8fa902fa497c0f6902f011609bc7c848498c8e06b202cc15707d500be017902d01fa3ea416990310d0603d41b0805902fa21241119009104e4d2407e93511f51212607e8fa926a200bc81680fd1f520b4c818868301ea0d840be819711b226ac48c88491f9e0dec1be9009202e209c209839a909323544dc88ef005e40b407e8fa901ea0d8402c818b02fa4b241188849202e10d41574f8fa5ba2352017c0f51f1e04f40174849849a091c4248f9100ce3eea7c7c0f500b203f47d4817d0dce205416882d31f3240c401a8683032e23744b5892f044e03f47d490310d061c4c38b86910d0e138c8108f8f205500be7168e2f268a00ba9adc96b125d4d661308208805f0164113802ea6af207438886510e6100be0c5802f0dd64d5c04a8208a6af1bac02c80fd1f5205f4118825d04c609847dd902f1f221a8c02a87150ce21a443439021205600e40e3819503524d3697188d4a63b212c819402fa69a00bc7e780f506c20164166838f086a4c7446a89b911de0abc9aac0fd1f5205f4118826d261e07ba98ec0fd1f5205f498e902b0d0e1c5432d93538d9e1fc48188683032d4d369a68716a6a300d41688f98a63b03f498e8fa8a69f05f40cb534d815238b4717862501254d2e1688152a693065c9a3c8d9135624641ce534589f2141c30152bf838e3eea424c231048e06dc7dd40f581fa3ea416990310d060b447cc8035059a402402c818b02fa065c46a89b911c223bc42480f505960bfc18a8317202e3eec23a8fcf042602544d382051a321bc4130902f1f221a8c466c055035911d6123836503de07b43238009035903d607e8fa902fa1a0c01a819711b62644460818b01d603d416080ff0056005c0128e2d1c5e15c42bb902108ea23347e744758426269c95f86530de611d42818602919b15dc81080fd1f5205f43418035032e23644d58919131623343458691205640b4413839d073e1cec1b2840d205e405c1368402919b15dc81085710056005c07e8fa90d0611d446684e3205a209c9a1c6dd0e014cde355866ea5eb10d413582b0934f084c105484980b20b447cc82cd20120b4c81892f50f960b0c07e8fa902fa1a0c01a819711b626444d3884920561f3c819844106bd4cd6242802ca5eb1db4331865501fa3ea40be8683006a065c46d8991134e1e3c3c8881d104e15dc81690210a0a1c42424c76d0cba195407e8fa90d061b3c3e587f70f1e208c8194059831603f47d4817d1c5a38bc7ee8059038207647dd902b062e1abc0de801f00da01ac42482cb05a20b4c32a877b1f3240c42dc80350d06065c3fd88dd0da625ac24692a7125e4084483c44f0aee118a424cfdd01fa3ea402c81c11f760c5c0c581d920561abc0de80671f22008c0dc823102fa0d8416382d105a63e6481880350d061e4c7e781970406235446c866f137226ac34388ef12324cd4816479382fa022c0f688f3135623640cb40599fba01644248361268608c497a8fcf0f26241c07e8fa90d621abc817902b0cf24cda97acfdd00b221249a18317031638b47178275205e49843a3874b205640cc34392f4a6870c5c0c58793036d4cde07e8fa902fa08e436f934103dd1e4e1b080fd1f52019c7c882cd20121e4c46a88d9137226ac4778919266e3f3c11b808b26554d0647989ab11b20642424c059062e062c42493410cba06e29a0c18b062e0b2c00f81b6a677062c32d8663037e49de00f82ca90933f7402c8317264e062c7168e2f268249dc00f806d00d6019c1658f91059a) (q (ReplayFast.packedGroup 6 0x243c1a887cb11360dc4817926124be24343a3874b20123e44815903300ce03343578687107a1b34116848109f2149a1b8c02f1ff203f47d480591fba07541bf8fcf046a105c23a88d71376243c1a887cb11ba25ac49788d5137223bc0c5817d1c5a38ac717871b0d62244c816867f0ea61b749648757205607c41b883730006003c047808b1f2249dc194832b0f721cc44268653139e1b344e0848d254e259c81085e509d21182489c6b11225346662a83b518d9226e02c8fdd06fe3f3c11a80fd1f5211d446a89b911de05f404481f10db21b7c68c902e86ff02541bd805903161cdc99f820c86f700bc7fc80591fba0d841bf9017082e226c7e7837b20124cc423a52cb860a1a8c9b052778d5e4dca44dc02f1ff201647ee837f202e0d8407e8fa903aa05f411a889b08ea23544dc88ef267207b40f78fbb01161b643588f9105021cc244dc37f202e01647ee823501fa3ea41b0817d205e1b7c0f788f31356236423ac02f1ff203f47d480591fba07547e5437f86c200bc7fc80fd1f5201647ee81d502fa0df41bc838106fe3f3c7e588d5137223bc23a902f04721b7c0f74475805e3fe407e8fa900b23f740ea8fcf1f9623544dc817d08ea08c413f93391f7511d60178ff901fa3ea480480591fba3f3c21081d51f9623644d58919073623544dc88ef1c5a38bc23a86d90dba40b49a2935688eb016407e8fa91f9e062c0be81f303de022c959889b26e90c26267902080b301640c5847506124b2c93b8fcea59702549655277a4ee3f2c46a89b911de0164985926384da4c3c931530b88ea0ab297fc18b2651498e07e8fa902fa08c413581f101163e42184d27700b211d401780fd1f5205f41b0837d06f23f3c8048fcb11aa23644dc89ab11de262c9aa9263205a19fc36e81f30112022c7c8830909c61c04412903308720aba931c05906fa3f3c07e8fa906f240241b0802f24ee3f2c46a89b911de4d541bf838108ea05f47168e2f268a498c0f6808901160c247c8527780b200bc7fc80fd1f52070c0ee8fbb267a40aa931ce2f1c5a01641c0837f268a0df47e7837908ea00bc0c5823124c600740488f9104a209248178fbb0d620c8c0df5263846240241848f9104a249dc372902e86133fe40548013008603241f89263061149de1188251049240bc7dd8d198d621cc248fc68f10850536118825d26923f3a02cc059057e053216cd2ff11b105360a6840d00b20d8416c83a120124cc47e542d986c200bc7fc818b01fa3ea40e181dd1f7640ac35781b904ba3f3c48f88ef1372245c16c441b8bb216e216cc40d2615053680b8475005e3fe40a682d905ae106a16cc0fd1f5211d480b814d05b240c4341805906c200bc7fc817d1f320bf401a837b032e3f3c46a89b911de247c62d8c57067a2ca248fc02f1ff2062c07e8fa902fa070c0ee8fbb20561abc98181b91f2208c404581ec85b300bc7fc82d9083740242078cd718b60d045a3414d857e016680b8475005e3fe40c580fd1f5205f420d81c303ba4d9c7dd902b1f9e4c0c7c8824d01160534804840f06ca2d140f6834111e226ec48f8058829b00bc7fc80fd1f52070c7dd81dd20561abc68c8475029a40b49b786870da2176416c8801087e0aca68cc18b0ef60cac93b81bc8837405c23a8d191f9e4dec804802f1ff210649bc82d711ae26ec487926308362cc421f9032a6f70d9462c4d199a32405a9bcc0fd1f5205f416c82d720623e6434180350329346623a802f1ff2062c68c80f526ef23844dc88d51f95346662a8205040e346400e865b03763eea9b3c475005e3fe40c580fd1f52070c0ee8fbb20561abc9b353758d623e449b9c067037d4dbe34393518d5e1b3a20dc02f1ff2106c1aa87d126a1053607e8fa908ea00bc7fc818b02fa070c7dd86af26063e449b38fcf0dba022c12681f111e626ac46c92c102994d9e12e8205003a06ea9a8c2d920614cf60c583230d5e09940dc531b8dbe4c6a970c18b01fa3ea40be92e10372007c033865d0d620b2c7c8902f06c2022c36f825103e94c7e8178f91121b1b7c128808b03e111d64868fbb08ea099c1098fcf0446402403392e1a5c23f2c46a89b911de062c0dd81b70d620c8c99e530384ce1abc97652e1805e3fe40c580fd1f52077497081ba88eb24347dd82131f9e3e4423a824d04a24c7c80b447584263f3c045890d1f7603f47d4817d0446402423a93031f9623544dc88ef03e21b7c98fd02f0d624d9a7e5c0fd1f5205f47e5530381fa3ea40be901706ca07b447989ab11b2064433f8227205911d60178ff901fa3ea41119009121a3eec23a82131f9e062c0be81dd20561abc9b39017081e0d940f688f311de26ac4dc88d9122e4c7c1cd8039044e408481684530d16209c981866e921b084c7e7802f1ff203f47d481c326a224347c8936980aa09240be93690352190432381911f1e4db29b4c17d11c2238c4dc89bb11aa23c40c8864326d94d4607e8fa9038605f480b8305044640249a889b911aa3f2e0c88575031e19fc8188589205924360178ff901fa3ea40e1890d26d2088c819802f01fa3ea40be8fcb044e40b433f819111ae26ec487936ea6d309ac9b4490d84d64da4486536b81924d7e03285b8921b40cc135890d05fe00bc7fc80fd1f52070c217935f068a498c9b9836106f240249b585751046236c1cd891b9322) (ReplayFast.packedGroup 6 0x3f47d48007202e08c40be826104ba098c7c88fbb205e0c2c02a86a305724b640d6405981fa3ea410880f50ce21a1433f9021205a016410a86eb0a0a1c5202cc21101ea001c80b800f1fd603f47d48fcf06de0bc47c882671f76016418588f31356052a02cc007202e003c7f5836f01fa3ea410880f50cfe40b4118934900b240220a5c64502fa052a178c007202e0bc481780fd1f52084407a8679205619fc81680ab051e4dbc3f5931c85e3084407a8641000e405c118800f1fd603f47d4817d04c609a41378fcf1f763e441b7830b00aa022c0d6835303e9084600390170462003c7f580fd1f5205f4323814d1f760c2c108902f04c609bc7e78f9106de015404581ad11c626ec47881ec8423003c7f58007202e05347dd830b0c8e193436c823101fa3ea40be86df0db63f3c816818904c208542c48f9100aa06b447189bb113208441b0836304164024044801101da0bc47cc4211846203f47d4817d029a3eec323800f1fd6001c80b830b0dbe3f3c1308f9100aa06b447189bb11fe192c15c414d84ba09a49878fce81eb001c80b8231001e3fac07e8fa902fa03d40a6830b06023eec7fc825d04d2099c7e7902f1f220dbc34f808b205607d43f888f326de26ac81688d906e1053634e8007202e08c40078feb01fa3ea40be814d205e098c134826f1f9e3eec7c8836f0d420154045902b03ea1a2447989ab11ca06940e193230d9d05363248007202e08c40078feb01fa3ea40be86a31f7609741338fcf1f220dbc04581f511e626ac0a5c901057103d60a6902d029603d4817414b800e405c118800f1fd603f47d4817d04c609a41378fcf1f763e440a5830b00aa23cc96981ac81eb05348168007202e08c40078feb01fa3ea47168e2f01ea26ec46b88f111fe052c7e7818906120d8c804821102a10c260078feb000e405c12e8fbb061603f47d4822d82fa0adc112c005032d052e0be836f259103d60039017263a238c003901701fa3ea407a902b0d121fac0a58ff925964d447dd414b8fd61a2400390170462003c7f580fd1f5205f436786af1f760c2c0d6800102960b9480440f591c6053481680fd1f5203d47fc82e52012052c01a82eb1f3103d600390170462003c7f580fd1f5205f407a81dd1f9e0dbc9a092c8829b162402c90090297003c7f580fd1f52001c80b8363046205f40cb88d51372238447781ef029a3f3c7dd8261061623347c84059844a1a3c41f87130dce1c5c7168e2f02964d12017c1ad001207d2003c02f000e3f3a017c02f01fa3ea412f82711fba07047dd4007805e03f47d4817d000e26ac47992631fba07047dd827f04fa4c7a003c02f001e3fac07e8fa902fa23644be8059061209941368fbb205e070c36f86a31ff2001c8188371045a40b2003c17d0ee2001c0cb437181fa3ea40be83708613016448088d9005e03f47d48fdd03823eec13f830924c10dc617592c11f310c260078feb01fa3ea40be830920621dc40cb8005006a0af47cc836725a90c2607e8fa902fa08b62c4819680b32404017800f1fd603f47d4817d0c8a1a0c81880591f3203b415e836720120c247ee81d504590c2601780fd1f5209947dd81c3045b0b947fc405981fa3ea434190310cfe40b434290210096141494b402f81fa3ea40be802f1f7609c413f827d1f9e40bc7c8890d11e626ac46c8fca805f00bc7e780fd1f523f2c9b488d51f2226e4141931b205d001e003864e805f003c7f58279205e1a8c9bb92fa801f03f47d4817d005e3fe402c8fdd03aa11d446a89b911c2003c7dd822d0612405c1b88fcf04ee4bbc7c843718612405c116800f1f7611d446a89b9005e3fe407e8fa900b23f740ea931b26d24c4a184c22d0462003c7dd847511aa26e447788e1005e3fe407e8fa900b23f740ea817d060a4ba40d381a51f9e191c98c422d801e3eec23a88d5137200bc7fc80fd1f5201647ee81d506fe3f3c98d902f25663154470817d085a346411786e5045a06a434e8730845b08b47c8802f1ff203f47d480591fba0754007837f256611d40488a4311b62644460818b009e002c45480f105af010c016422d801e3eec1bd847511aa26e4470802f1ff203f47d480591fba07540c5817d047a4da402a8fcf03521a8c81780950e6d003e1bd847511aa26e4477818b01fa3ea40be800f202e0c8c16b933b25fe08b41068f911f9e243481786b103710b5e007901708ea23544dc88ef01fa3ea40be827104fe09f498f8fce845b019c0db400f805e3fe407e8fa900b23f740ea837b06e20bfc9938417001e08b468c9008845b0dfc7e7837105fe11d446a89b911de4b82007c0591fba0dec1b882ff264e03f47d4817d08ea235446e89b912d623bc49783731f9e244c7c88281205e498400786df24be1d1c3a581f1201240ac81980030fd620f4818822d05ae138c28283091f31244e02c930c86e70dec02c818b12250dc602c837b03160dc41b98fcf122709d4930889b8dd6025410e820a86e70dc4118802f1ff201647ee841701fa3ea40ea847511aa235c46e89b9137625ac477890f125e0d443e5800f05022682007cfdd01fa3ea40be902f24c21b7c92f87470e9607c4804902b2066000c00786af0d0e20f4366822d091a138c28290210d0a11821b8c02f1ff201647ee841701fa3ea40ea817d1c5e0dfc7e7847511aa235c4dc89bb11de)))) (q (q (ReplayFast.packedGroup 6 0x2d22997c7b9265d244e0c48912a6370f9498d532f8e4a1da4429932b9206264a2c8c5910b1e0c4a233c56908cd086e2b4821aa6531da44ccc99b13314c9e36087dca64707147eb531f8f5e211a98ecfdb220e43160e290c4a4df18ac937527ba21a079c93d531b83460c4a4dfc9d311f7266c47d432f865e26fa98cc91d0fb54c3e08182d6a59f18ac08d814302cd4b3635f84a0a567136c3014c6789a2180a632c60f12a50cbe4e089ae865b0cb42db832e92a7202c3dc85650b821e2c4a94c63a5661f5a630c5ed0bde0e3262cc5650f1615f25e2c7b10b0d1c6631587189653148c06748d991b22f140b48b2892a715f44a98957138225dc4d789cf138e315e3eb884d0e7620a248ed28f135d239e1db815291b3236446688e6922b1ee41bd48e58ad24b3a46cc8e7076e2362470c9c11229236648e8c6311b22f144708c67259a23946328c570f762ca498c85fb261e18644708c6711ca31943c0878b18b231842e78586a6332474631861911b22f1459488e118ce4b344728c6518ae1eec0a98c59261f49b44d68ff1939a272c62ec80b11a5315601d80a8920b2734482491d923a236647388d918c60edc594861911c2319c4058137259a23946328c570f76054c62c926d135a27344e58c5498b3238463388e518ca1e2c0858c6094830efc312813d18be0bac0a948e191ce290444288e0948323646318b29261e315c4728c650c4e239c97d8b29068a175462e85a50c4a0efc9668a41026e499c94b92a902a60fdc62c8091010a081403a8fd52006404c1b382d11fe14c5e09e930ca627240c4d6495b939a256c2cd530f82d22f12966c8e510c23192493c569259924964938924a61b18941e28152a617274c4a6c99b12994bee44292ef8c2e18ea974c5c90d7e1f72164c81705914b861f4897ca5b30fb41d28442919b04dc49742c987f20e341c782c911994b5635786d0a597204442148a98c4e175c45452b38b2a1282818c7c31001317e1d3903098ab18ac3de884f109a0f241ee83e50e46316462a8c5f0286031c0b152978c564a5a953c5af0b6e4a5e1f8926ea51b15a49b15277862224264d98908919326cc46452638dfe496a3dfc7c10f7e19ba930c625102a0ecc4215031902a210a816c9cb054a27344918430934b26ac4d245838ad2161a233c4670b05408634387129fd715a42c1497592ee25d27e5c119010f12142dc4085810a004c0434f998d523e4634386d09c5f1c6c3b44e2d8f361ea43374e2b857e0e2268cc80d072e20b262dc35d088d290e312884493430afc1c6497d8e4a2142497c62b07ea046c0b048e5965224bc62d88e502d62f12485c927121524be41f8c6311ca24760b88bc48d3f1a7c4a9483f8c4e175c41f49138dd60822487c96d120727344e548ff857e0cc247ec7c3023623c615f8359066123be3de83d3109d239631588e511b2318c2eb863b110e239e62d81751651239630c88e198c623660bb8b2891a71ef41f3884e919b080c33748c783620cda459c11b24cd1936313864c9153186431d489989021332424c9c1137d20fe30c88870c7520f6251880792a6270449c471987f6046c937437b9016217c1bd884f0db726fc34fc9c1139d1a764a989c1118d19362eb83ea8c8b4a344df45898f2e1e8c337447592ee234a1f5c617110218ea1bfc97512ee26da1bdc85f06e3202c41643098c4e1c62178c5d31001064e01c8192844b174430f85848437186c2338584842323844dc88b2832f1ad435985b880b31bc4398402f830e1ad4403400f8cce196c03081ba800f01640178fdd0462003c7f580fd1f5205f410d8fbb000e40ac0ec8fcb11aa26e447788fd032e0af4006932b05e1065e0178fdd01fa3ea4003902b03b23f2c46a89b911de086c7dd8059046205f432581ef26663f3a003c0fd1f5205f418480070ce21a2c0cb80392041001e18482251ff201641b88f99000e003c7f580fd1f5205f41bd82bd000a065c341821086f7003c7f5877104230bac8184007805e3f74003901704224024208805906e74cbc48043718612086c7dd82251ff21abc07e8fa902fa00d49a94309800e405c0178fdd04224024208805926610bc67e78273134108960039017005e3f74108900908220164118800f1fd603f47d4830103aa0892108c059005e3f7400390170462003c7f580fd1f5208447fc830103aa105c112cfcb11aa235c4dc89bb123a243c98b83ea842301640078feb01fa3ea40be82e520621a0c3b882e31f3200d40768210843700bc7ee80fd1f5207040078feb000e405c1858059046205f47e588d51372238447e81a500160ada108c197057a065618388d482a31a1c367414d8d121b3a0a5c68b254e1b4a07ac6870e2901660039017001e3fac1b78fcf03120d8c804821b1c5a38bc0a8402f800e405c118800f1fd603f47d4817d00b240c43418771005e0dbc1b18fcf2012098412e82631f223eec817805506161a8c0d688e111c626e44dd88d511fe0aec00280ed032a3e640e182e31ff100be0078feb00b240c43b880fd1f521a0c118817d01ea3f3c0178fbb04ce05347c8808b03ea23cc4d588d91202089415e402f81ea3f3c0078feb00b240c43b880fd1f52001c80b823102fa0c2c15c89031322239c47a814b1f2209bc81786df0d4600ba0a5c08b00aa21240fa40f5801e3fac02c90310ee2) (q (ReplayFast.packedGroup 6 0x4f3e405884ca79b202c9e5c72310994f263e282c30efd4f1e2f1884ca78b024c05453c38b364ad425049bb8b9e26ea9e0c94d0a294efe40587b910994ef646993131fc14a560a18166900f0aac4eb41178946201c2bc40f7822e03da292d2950a4a13829bcc34526f14eee2408528a7734e1c42153b7814200b29dac04108dd26e608e89b8a75b175c4408636a72725144aa53918a2e4c2c42853778af64a3c4b78630a6db183422d93930af5253e4a7899ca6b3042c3da52cd88f24b329aac11500594ce63dc932f9016213a98dc6ff0ecd4c0e2d28cfaa5f725744e8885481ef0b0407b52ed8d2a11c2975c4db0a4d4b6e2eb92d18c3218e2967c67924b94a46303886f0f1618c4948857ca593045407b49658b16125c17e48a191422592960c80f109d4ade0ca82baa55b1a2c23852a9a5521f5a950c6bf09454a7e4b0929f254211643c0858aa553165424e52a18d7e21e43ef529f9276258435f8879093a16543ee528989a6144293fc2bf065949e64a48510a4db1c941f288529f8b1c8c2884c658f86200a4e6c03d008216124e0c0630b7126ee30986369373045c01649b3929225024d8c861265d254e43089528f2708dc3c948ab8b9622aa4d3c62b24f10e2e0c4838a933f1ef498d499b90c231924c8c62b253d064e3428192930b062497549838312269a4bfc17f26d925ee1a492b692f3072c956418383064b6a4bbc1d31f8925ae0c092c892d305f496041a582fe069215dc18305750ae60c182b8857b060c15e42b783060ada0d4c17f035106b60bf81ac834f05fc0d341f1830207c20f6c18103d907ce0c081f283df06040f741f5830207d2230c44f08c1118e227846288cb113c232419182fa06422bec5650af915e62b28578831f05f40c7493592ee24d249fc977127d258e4dd8962925726ec49548d79376235a371c99b0dc525164cd8944917b266c45e48ed933623b24aec9b312b925864d989b092bf27044af49439382250a3b9c9cd0ee524864e68960914b248445249679242260a498c921126111fe4b5847e916f25ac45b48b592d622d2488c991122123064c888c08c9f26e43274773933e1dca371c9850dc5193e4bc864e92cb25fc327496392f6193a2f2c9690bc925864b285e492bf259c2f2459b92c2166a4aec95f0b3524d64b1859a926725742cd447f926611fa452c93508fd004645280108c371a840d5c17f0355119e2e8861b08cd3f863dd926c844b15a41124fcb8c4e4bea267c037099d24360c0890c9f5306249ac4cfd830e4bb267dc62b255133e60c492a099ef18a4944473783121cda236c45308d911ce22984728eff15b43bf40f78ade03da0dec187037906fe0c381be840b0624102463d8c4e18f231cc6270c7118de31386368377061c0dd41b9830e06e20dbc187036d162e2b4858a8b0b15a42c244e188ae1382237c45308dd11c622984708a5318a4294463f8c4e18fa245c455091508360c4820c840f0624103420b8312082a104c189041114ae314852a8a4f18a4293452d8c5214b2297c6290a5d03f607e8fa88597062c16541658c5605920afc62b02bd0586315816099eb17549c84cf387f64b3a44dc1891135335e0c3930297c7083c9684a698baa49fa1f5ccf914d233ec43083ea968f186431dc6270baa18ea534c3eb132f215c45448b38c4e175c31d43eb87d633ec46c86c1168e0d341598073054622cc04286d51fbd22ce2e686190c4e175445989b11366265c31c853119ee1da2459c7b90fb90fae2eb86190c4e2d1c46c8a6907d60acc03982a31f9622040b4863917c622cc679808526721b0c70b83411fbe335c3f2811b255216e403485210d5a122a459c6190c4e18e467e939119ee155c67a87170dfe45ec8d583410e6a335c1ff88b29f972d1c46c80730bae189c9aa86371fca45fc2608341275a20121f5c5d70c32189c5a388d907d618ec3fb87e7056601cc151816917c64ddc46c82a3168e01cc1598cfd0c4e4e4467a87170dfe3bd47f08fcb27494ece02e807d002a032a9bbccf3010a4dda9d8c137275f046c1ff81678c56059a9d6c7c319ad499e31592668b0f174c2c346cb8c4a17643d383c51002051c42187c10d964e1a2c3c61f0ad2042c2c353ab890616e22c3c7ab0b0d4ea60a183fd02c718ac0b153a7a6261f6a9d2c03b00f94e8e34487b527431974367539f878a210a67ccb4702ee33e25e2c61f0ad2042c5e2539d8c5212042dc539b895e16e29c8c627272133de313871b0e4633dc24085570a4e17ac31c539985461da29cbc9c7128f25dc4a3495792ae271a9cac68d0da14e4e403849ca72318542ac8638a71f0cbc416538d8c2a4e2e2aa8508a7131e9c40043eb8c4e0faa9c3c813102219ba9c2c5ef27071804423493b936624ea9c0c7dd25df26b44e5c9cd1396213a4d5c62725dd24064d58900a6ff1f0c3d3835910014df640783dd0f7a213a9bdc34326f31eec3ee457b8aca15ea9bbc6c31fbd4dd6313863aa473116c91c537388f212829b4c76b26cf26c44d98996a6c7116c24e419f85ee067c17c48a1802225ac450536183ce3eba9abc56501f215f20cfc049033d4ca63ee8723265226d24abc97712ad4d5646c808526663f929a9d0371f5a071c7df4949939a25229a4c815075a1e9c42153418d521cba99fc815075a268299cc8d9010a3f5c999c07300ee) (ReplayFast.packedGroup 6 0x1a2c0208472a85716fca1554478c1618c2a02c80f288d144629e87232a9a21342c785950c625014288554d93a627544a689750a22163431853f58e4653643de93f4aa970254106554980821a2c25d8470aa8f1b0435f8ca0aa8b05c458a55058f725412aa1c2a70e6155065838aa514b62a4c360834303464462a9fc2cb05f554f6a9e90d3216a073c7d5553daa7a070c0ed8fbcaa7b3fec0e29118aa77296ca9cc17713c554de4cc8972aa6b187431092f0aa671234366551d8d221a544204fb39f6607640e681e51f393ecea8e81df038e3ecaa8ed51d1f413e2646c86c11f1154c617e952f81e20b2aa96c1c7032154ae0e381cd218554a6280855caa4f1ae4011801b08a6297c03e84cb0d7e293aa92c6931161001633c83670736001448c891725864b749a7800303e553be0c381bd004649c2002c64b0c860d9c1cd8919258624049a7800505792b7e56f853915f1526ea4d817729dd548ea2f86ceaa3f098ca8f552186fe1f72a8fc6f1040d54760e990aaaa37184c2e79374aa331aac3e454bb8f7252eaa8bc3bf0891543e2da81150232543c29452c18f724b02a8ac6090c61544e30485470c615446061950f817a00b2468c61f1fd5233e30f94cc8a2723444a688cf016611e44ae85e10a2513ae30884eaaa1b178c288550b82ca17fc2da852e89d7202c37f85cf0c264dd442b83090a62134c9eb89cf1286212427593f9105150a6269872309e250a4426545ba8b60e32a84d271108917b62f685ef071d541e42c880b2a0b1f6c989884c89bf137c01655038ba2086aa80c6e909c153fe2e884cca847010ca11459b929a166a94cd4ed02ca058c08c9298a9fb024406654fb8a965162a7cc1370c46054aa7bc3f1089153d640789caa9e7050c0b154f18b4a16d426554ef82e22c5aa76c13f022a0582a75d43308c14b2609f92c8a9d30fc40b154e7822a4a5aa72c625077e538e09b8152a9c3148c2ae54df89a61452a6ec1f70711536e40a838ca6ab04649aa54d98a86134c23c8fc4a9af17042e48b9e88d71eec2354935926a1f729e1c4792785535640686ff105d534e0638162a77b202c9de54d18cc61c52a67c13909c2180a9ead3d502b1533609e83a502a550ae306845b2855532e0bb8b26a9931eeca3b54c78b4a4dd28a3c85910c636ea8a2d14722921f3c8a254c581de047aa61d4c3298a0fa41ef8c04a98b2fcc1f08d20a9870f941ee83e717e953064308725246952fe35f89b0a9671714a5954bd80964bc2a5dc7bd16f14bee23c92fa88d7218423554b9a6261f72a5bc853121f243c31854b58226044459254b38b8217345dc54b18c1a15f2a57c4bd095616e2a56c6ad0d5616e2403c807025952ae2a1883c8b8f2eec2e38e04a953303c0b48b78a8bf1a24a2f54a78302064aa52c19105b30b641cf544da89a04b2a51c607294315444e5549f8f7a272e4e58630a93b2ddc0b48c0ca93730740b48b86a93318ac2054f819f02209c7c2549788b615ea4abc95706e152561f383e91a55524e40593a7a74e213aa48c7db06ff0dfc318548fa91e2c940b88bbea91f05dca46c169189d522e6b983e51b3d33e61c68cf9071152265e0948782d23142489c21d122552165e1948382d2314aa40c3ef28ff07dc1c7547d82d2312aa3dc1ff0cdd51e648589d6a8ef17043c5860f27e551d603a812ca8e73f84a38d31326f951be3de9277a4ee2742235d3a726f904262358109044951b6a2884c49397272c4b6546b8f161f6aa34c01500fd40c61f9844492630d6c818401192620042a33c72510a5519614e87250ed1518e04c802ca8c31e9c0a3545f8d0e2102a2ec6b905221daaa2dc09919f1516637f84f08c9f193c49453018dd64c029ead3d50a2d515e04a8208a8ab2414462545380c24e92a28c04125e1513e22b8602a89b01c4264544b8d2e1ed2a21c3bf288551260d7802ca88f0f7c4be5425a84a0e620f4c34d0d820a8c03981e891ff16942d183ed11fd51160a1933ea8870fb4a1f54418f721f6aa1fc13d102a2682a1ec6e50cdd50ee19682f717c60e2262bc80b0f72315a399c2690e6550e6101838ea86f15dc8ba5435a69e50ce49888dea863466c2bb9098a85f1a442384141828202f40af542d8c324dd2a15c579272613ca4d9c9b309e150a64a389d4923b24743eb49b7928213c249ac935136d509e3de895d13a1509695e8918a847011c2c254218902149a9efc6ff27be13aa9cfc6250f024e7aa0fc04708dd507634a8472a837059ca0cc0bb018200b2a0bc62527074c341e29382a82b1b149bd5413a526054a1d6c815075a211a631c0770d8a318aa08c6c511b1503e28b80d70ed150363de932e9c5f02ac06b8e2f0a5d502e34c92f0a81317a40a9540785ea24f417e5405929a25caa01c4c7099a1a2ca00c04725e14ffe2f184f0a7fb12042ae53fb8dca1c529fcc4590f023faa9fbc5cf17894fd64a689d310a520f622d860d107a15ea9f9d3190af94fc60858584a7df011c23853ed92ae20a29f5c1110f7a24d44ea884ca7834f044e953e98a224c2c42653e7818633ea9f2c09101514f8e08d8cfaa7c313c49efc5e310514f7617582e502a54f6e03884caa7a704f41d9881527a54f6602e807ea7af21b440593cb8f724f2a9eac94d11a1021e0328086a7a7211442186030d1e1ba438a53578f024d5a9e8c6f909e5))) (q (ReplayFast.packedGroup 6 0x3b41b382ff056d3d662d785b105d20b7419895d4915b3cdcabd86290b5e16c4af488ad0d623d640dc88271ebe0ba4ac04241abee090411b8ec2abef3b9c1268eb4ab3355ecacc82171f0157ae0f181e51c4557567738f1f039207840f195b1ac023a7aaccd599103a568aaccc183015655ecaf88f812bd2575420f959925ae0d7442f8428ab33390478052d78c4e2174733c8591ae510a63138e66883f0d5c4d08429083e3b9c7808ee5082a56fa4d0c5f50be6268220fc6270c56107c767cbf71a9605b45ad441f872e56c420f8f4e885318ac6998bf502d62d620c1c81d2af6189c3158ecf0812101caca82ff06c20afcafb835906322234af895eb2b165844b0981831d2a3ac47558429048a399a0c1c6270306070411e8e8d2b32399e42e8d4a8307015476e8efb2bda095c35182eb035a399c47192d70305584e73d8ee503823a72b08cecf2c07084caca55ebabce0854af59603038e3ddc79f88251ed957de76795750c56102420382bf0b6216bc199959503fe55ecafb8f32ac1358240f381db1d09582671981dd1c1d57de0c4881d0be616bc313859f033657c4179888d279257fc4014f3384263e02767cecf086e10e4afb8f1b2af63e04aba82f304563ccc4138f2aabef3b3c21b84392af657dc0e496092bea3a72b04d57b1d9e10e421b8f812c12583e1799574ac1355ecafb81e303c207247678439086e3e040cd96092c1b0b6caba560b86465802b04c1850be616bc3bf822b1eea581caff800f1c6e209c71f56079d52209c75755ff8d5e571aafdc6290e693dd67b688271ee957deabd8ecf087210dc7c08ee52aea0bcc77f882704563bda7c0d5691f0257fc77081c303b657da7c0d5692c0e39ca767d57b1d9e57ec7c082912ad257fcb03ce770392078473595f31c1d57fe0e081d503ae3a64af98e229f0357ec767957b2bfe3e04b049607044e39cab04c2271dc1581eabd81c303b6089cafb55718c4e18ac19182f52c0e389c70e95711c2957deab48e952be638627c0d57b1f0257dcb01d6031d1957de0e181db2bd60c8c17a95f72c0f018401e807cabef57dc713560580c206eaaffd607044e581474695ff1e69581eab48e731dc21ae40e181db2c023a52b02d6032bfe3e067c08f1aabff07740e181db2c0957ee2fa862b0bce0d5c20595fb27ba57fab02d6012bd5580e73d88251d0d58060dc81b70d5e018471955ff843a3d22720ce8d0382075c7588e412bfb01840db55fb8bea17ccafcc3911e2f0b44aba4ecf8bea17cc31595f11d9e0d5c167839108153b3eabd8ecf1e36087c77295f51e27072474e4ecf845657c42fa85f30c4e18ac7a482dd07223b3c4128ed92ae23c5a767c6270c563c4c76755f1aaf6086410795f12bd63d2417495f52bde3e040f081e32bee01840dd86af1eda20947bb55f79c6e209472055f59dca3c6c0f081e31c4e3cfcaf9c0611eff1abc0dd4f499efe3d247a788211e8557c6af88ee51e9e3d0c0e488211e360ba47a455f1abde07247bf82e91f033cac4128f349eff3e0441288231efd57be78088251ded57b6af28ee4abd73a7475888251d5157a6af4822f2b165634af355e98c52567445695e7abce57a473581d91d4957a60e681c11d09579e7398ef3038e3a52af2cf0110463bfaaf1d5e310ba216465e55e39982218c65f55e19cd608fc74455df87d20f945e455dd849e093472e5567848e559c4568e94abb70d749c455d9882610747724417882e3b942078ee0abaf18ac1be8406abab5754adcd5b9048656eaadcd5b91dcd575672e8f5d04823beaae9cee7084e3cdaae8c6830ee21e3aae7c62b2b9b0f5c1e983cf180931c63928c70ab9717d42f9862b080a1024ae4c1f70721571e0dd95c5804619baae1c1b5066557061f383dd182556fe3158d3307c22fdaab5c2732ad556f60299596ab7708c412c82551c9655ac74a55b98462091411f8e532ad63a7aadbc6b1037556d6126808b03e156ce02981aaab633cdc2148f60ab5f17cc31385e7111e22443d38846a76718a431593b2ab5b1404a7040d38c5218ac02e80d2882f104420b8f1aab5718a431580ceab531b7c0f855a780ba0332ad2c0670122034aad1c62711120d7444755a180aa095cacb55958c565654204559f88463b82635cc6b07c22f1aacec6a90c521b94397559b81b6390aaccc627084210a473b8e8d0fee2242acbc6a303515656ac28406ab2718aca6155918c5218ac5fa80b31a711c1e383866eab1f0244065558d8c521bc43588738ab1718a437886a90e7156261ab8334ab0f026439b55858bea17cc15f8390ab070c0c641558185ba0cc2abfc05d019555f610b821f1d6955ee313862b2af355dc5eb8177161d55de0b88169167555d62fa85e70782054aab9c5f50be6189c31585e702a60b6c1c8949a9e273c4cab8c367293555be3588cfcaad718a4315956aaadb08c4314862b046a09047698e5d2ad7026403380d2aad355a47938ee103b239daab4d5691de60774739556983aa078c74255679dce3ad41278efaaac7558c0ee81db203155961ef83e917c1558e87581e71f4d1f3e78087cf1de555860ec81df1fad557e17b858105e95576018925caab71bac10a8fa8841309ec104538991064e22aacc72b10a1555e0b68173172555565758ae90059554e3dc8861109955463728710a673216499c554f8976) (q (ReplayFast.packedGroup 6 0xe7220fc41f030618a470ac7250e4635aa20fd6030bea17cc7ae8417ab32095e7ac956707be396210dc6290bea17cc315821b082e095c20f8435019e1cd47ae8e5d04263b4c1c783652bba564220fc257083d383635881b8912f18ac60183e71a61095e10d8357112e18a431580cf1c963dec12b8e95036e018406a8e18912f18a431584350882033c44b8e611096394a44bcf7b04b209441098ec2882f18a4772843508821cd479b8f4f10963d1210dc6290c4e18acad5821b1ca23b9439a8f4504263afc1289610843756ac20681832af6086c20b8e4b1f023b84afd8efb112e3bcc0f38e1900c206dc2148eb504321cec77b4897882e57ec77d957b1f0256ac725821b081a060c35781b92afa10a648688f512360e6c1b283671dce0c8c76e4417843656ac3148735082e10a410f8e88885355ec0c1840d2b56086c1098417043e39bc44b8428882f55ec0c182130c521cd4206818d0852383470a8e1d03ba076c765960104a2561420b95911eaa0d9cb058f0e9c3b3aec44bc89712193856abd86290e6a383435781b9037656140308e1503b63aec12884172b223c7c1b3933d1e09385670a8251082e56447148367267a3872706cf2f03ba076c7b895f31c7510a67268e4303ba076c72a95f31c19086ead5957b0c52086c39a8e491cbe083c7bd84289cbf55ec31487351c92060c72f8f7b8c52189c31596109cbf103472e8eab1da610a41108f7b0dba225c4bf4e498426392472e8eab04923b4a724ce5f04ae092c7244e5f9c8a094474844299d563cbc0e18e88843756acabd8e4b1dc23a540e88ef30436095c1248efb2b163ad210dc21b083f57ec77d421bab56392c74a80551dc255ec7c0840d03061a8c10d890d0483085c75a421b91e623d4969891b035a0e6c17f830506c252647734183aaf6060c120841f1cbe392c21495a51d2a587c10d8ee1039e586210dc81d0b3e568c1ae95ed2bde1b5434482eb02a2196c32e871104361ed272fc6290e6a09040c1957b1cbe5694ab5958925ae57d4af893b32ae157d6afa81c9047e3cbaafaceab1d3208e40f08e911c2256fe04c80d2a5af5624abd81830482397cad292d72b7e3a640f093b31c2156fe0e481cb2766388a96bd56b1cbe2074abd95a306ae0d74af892d71c815626ab5957b0306090472f95a51c8a07240e08e4d2be2390aab5d57b0306090472f95a50bea17ccab595bf2b1239140e481c12b26393472182cf071956feab586290e6a207474f8f5d2baa08fcad1835d25ae3d82ac4ce5f2af6060c12095a52ad617d42f985e72b260e341c7809901a655c416d94ccaad716bc2d895889cbf18a420f8735103a17d42f98627111e216c72f96072c2a3e0c7b08ed9071e093c20895be883f09040c1957b1ca23b9478996292c2a3cdcab59625083d3c4e77295f51e263c6ab14c2411dca060c728957b06ae55acaf896132c4f019c0db556baaf617d42f98f372b260e341c781fd059e55ac0699570ac4b08ec11a8e9d2ad63afab0ec38d2b265872af8c2cf06ae17d42f9862b086e102caf88390ac4717cc2d7862b27921dfc163840aac430b9caba561f9d2a3bcc0e99619a7663862ad2c6290c565864ad28e4aac335864b0f8e550d5e06e40dd835700c239340f08e0cac3f078c0f28e4d1c1a0d5cafe56198c5218acad255ebac3257ac719561d9c5207947aa561b882208ec72c561983ca078479355bb8bea17cc1c78e912b763a7ab03c4291cbe2074abd86272ad6026406995712be2086444696192c0e38443f681e11d3158660e481cb039a388c3fb8e328853397cb0a8241103a55ec3138429111a585cab580991d2a034c70c81d3039e3bcc3fb8ee0ac2f3b9c2fa85f31d6a0e3caddc3652acf559c7acc3d51eb1559e3158e5907d2304a214c2411cbe585477386291e0257bc20a84292b76559c75a55bb848255ecaf895bb2bd23beab0ac241103a55ec2d786270b6218ac20484072b2a575c0fe956b01a60ccc1ac888d2be257deab88e951c3207147395571aae207040e58e0eaae338440eb8e6a9cbf09040c18e4b084e55ec0c182410c5618a40678e4b052a189c7674e598c5656fc4d08d228483060cabd86290c561cd412082b1019e394472e8e5f1cc2209472c8221042a390c724824f0496394c72284351c9a07740ed96012b0a55c272fc81d0c4e10e422088891ca63934aee8e49041e08547218e5903ba209c72a87eb1cbd090631487350c56033c72e82412b031c8c5fd42418c521cd431580cf1cba1c8c31486272bed060e31486270c56060cac082412bf63d74b08c72317f657de0b88d668483060cac082410c52084c76182510e6a3d72ac0c2410c52560412c824d0e6a084c76955818482060c2fa85f32b025666109838e9a47348c5fb83d317e5348e1eb83e71a45560610984169eb318ac1e783d717e9105e314862b2b221cd41f08bfb0e463d141b28ed28483060cabd85f50be616bc2d89599071e090420b8ee72b26107c7c088adac1a0cc220bc1832b3209042fa85f3071e22b4ac9841f082e110cadf441f903a189c1ab8359111a107a456c183103a55ec79b88ad1d3e07240e08f1f1cfa0ba47af88232b463d82456c1832b323b0c79b881d2af6189c4568f5d121a23cc4808f591ebe208c7b0888f2b46110a7accf591f0239f417582d303b2075c7348f072c02) (ReplayFast.packedGroup 6 0x382c44682f3030a0f040818e5504563d2456a4417aaf60b0474f8257048616bc2d883312c1a105a121c62b080a090c75f48ad8782095c72f85af0b6239344c888ac9c9b095cabd8ecb2ae926460cd8185001e17cc2d786270c56167c0d8827104fe583c40093c913222b34516816d13f526462f985f10c4e19bc37b9271111d1e4e1e082571d3e0b04007957b2ad2107c121841704e209f413f8323045e0bdc34787eb0f56393417a8043115e1e4c4c84e4d9d1a1d2c744479383aa1a1401c8f1b1d76393478283670f25105e78f81d51cf9095e74f82c1078255ec3158ecf2aea0b9c175841706b2101412b8e7c882f189c705888d1cb2105c435885910ba377a20bc62b1ec23a342028319082d3966313888d1c923962767ce9f05820f043158ee7080a0d647208e639c16398a765c5af0b62107c16d8332848718ac2028ee71e3e07240f082429d873b0c74c81cd1e4d3b0e0e481e31d493afe78f81e31ea93a7e1e0800f0bea17cc0fb83912c1a3a7c2f983c10bea003c0fb8391058e5614abd85af0c4e167cab4822f083e1a1c35794ef111e1b3c4008eaf85be55d274fc5f3078217d400781f72bf13a4632f81b3005939fe7398e1903be3bca737c06100f939a635781bc9cc7189c4468f012bda21aa72fce5f084e567a72fcee5085a3c6a72ec06100ba0a2272cc4271e9d392642f886a85830f0400785f50be60f24a3f83c12bb224d41e4800f0b5e16c46ec8e49066a0cc40c381af05823956aba81071ca7027c0164e49801e16bc2d8957505a2041c081809f066e061ca244e418bea179c9ee4e0b8be6189c2f38891108537663158aaf07c228b24d0cc2908b6308a4c8c5ad0b5e16c42cf8e7f2546075479149358c56573cae095cf0c56301c44bc3e11af1143e4868f8f269d107e20f8ee11ce6070c74a441f883e39ac0ea8e98883f07240e08e76882f0704758425783b207040eb8f5504873a7c714821b8d5e066603081bc83071b740f840d38cfe4d3a007c3c101a658840c1800f04360a44abd81992baa090c11d823504ae3a647558e9103c6562c752425784863834ab64199801e52641b080d3042e55ca0c1c00f0306526406985f50be6066410b83908333034c007818329320d841be9572830755ec0c1821b01a6003c0cc82910bea17cc2f395d52b26225c1c6838f05ba0864423419984ae17d42f985e70b3e0b3c17482e70b0606641c695931d3e3d7c7348f07039607343b880ed1c523d54aa78f51006e15dc34088a2833318ac0cc42578c5606e40db86af00c257ac16782e904ae066620485f30bce10dc421819884af17d42f9961c8333189c3158d75180605b45b4400faaf6086c00781990522036cad24199801e0d5c06985b10b5e5834199400faaf6086c00782910332109c7894199801e105c069821b052217d42f982cf06320e3412b95d2801f107c20b82ff01a6066c0cc818504360a440c1957b0c563c4c00784072b2a575c1b081fd03fe56341cd89191202143c0da95c70eda588c15c879f1bb23c52287c1bb0cbe1abc01680eb056e3c140f18f0e801f16bc2d889a10662095c1618f1f03c607847aa8e29001e57fa20fd62101a5105e06996210b5e16c419a83332bae5652069c21b052255ec7c095e9082e584c20f835701a60704af084270c4e18ac76740d3aaf6086c1488f81083e0d641ab84172bce1ae4ab89613067257a431486270c56382c7558e491322101caca81fd01a639142138d4b17ee2d6c6a38d4d0b8a1ee4431810f0a1e24d24c8c9a104ae3a7a20fd57b04360a4420b96131f02060c31589910382107c2048e9f0822390220fc21b2af6105c4c881c1052257a475596131f02060c206841f1c81392612282391c8a56fc7484e418bea17cc74f959306c20e341cd82d305a224647578e6325861a0c01a934e932355ec10d84170522584caf48f81030617d42f985e72bc23a247358991083e39f4ac98897071a0e3c169821d108d264631584092c36264220fc2911f0210dc3a58e40882f105c0dc81b70d5e018420f8e851a470794707441f83b2075cb00441785223e041ab83191342095c73e81d903ae348a10dc21b083e3924aca841704263b8220bc21b1c92565420b85b10b5e107caeb83332b1a0624315840703fe394c0cd820f04323bec77b8e552b8e583cb114e558d5e1cec7794e539ca6086c7249595082e16c42d7841f2bae0cccac681890c56101c0ff81832af63e0417b8e89042a3a1c72a8e590d5e1cec7424e598376571c03086892c113956313879f0f3622344358e8c9ca7107c10d8e492b2a55ec0c68f329ca30adc0ca934e9c93105c20f821b2af616bc2d889a11c920cd412b8f1f1cfa07740ed8d239eaa57cc7144417883e086cabd85f50be618ac2048d231c92105c78f8e7d038607740ed95b09c93087c691c41f043655ec7728f81042e585a20fc21b2af617d42f9862b083e3b9472484091dce585c12b838d059e57a477d95b91a45392610d862706b222441ac821b083e060c2fa85f30bce3c0443593dd1085107e3148735083d21ae3138e4910ca21ac7044e498c4e37844318de29bb318a46a7872b1bb1390e6f08171185d107eabd85f50be6189cb01841f2b5e2244110821506b21fdc1c782571e6e39f47aa81c703be56ecafe8e28883f17cc2f3841f1c3b089c42249819302))))) (q (q (q (ReplayFast.packedGroup 6 0x177c4184e1d8b8a4a42104c0990de20822708cb4519aa4ef46774dd99bb2003c3138e0f82e2382e0b48b509bb3003c313862b162205dc5f64dbd8b9a51c49bc4913812a244c1f7889a8487090c7724d238026007405448af808e1a4445749a5993232543c58c9a92ef05dc58a48f98c52189ca9448ad90ce21846b9486b82ee2c4a3e7c72b1bad1e3e9ac82f68e030254489467b831606241c842bd8dee19ba0bfc17f12ed06560ca82bc8beb17d47358e8503a6383a2fac5f51c22071c71945f5838a077c75245f1857e102220bc4171cfd16be0229524885f1b7c0f7441f8d5e06e21b9c77105790cde34682c1807e22c2120c65b0e29003e00783c104820a9c1b9800f04820b04136826504be09ac15383c1046218ac19b841f0be23d3c76c8e611f063ac448686a300aa23cc47a92d3123606b417f93090809107e19b800f04820b0413583c10c5217d431385e702a6029c2ae841f1cc203747b4441f8582003c12082a7078210bc724842b1e360b441ac95ca866f09041e085f30bce3872160c00f04820a9c1e085f30bce0b0419b8f1f1e6e107c7b084250cf50cde00783c104820a9c1b985b10b5e0b040078241054e0f043c78935066a061c0d88331058618a42f985ad0c4e179c2cf8337108a1c3c9bf952324e215742298dd9098a379481343378b6216bc160800f04820a9c1e0878f126a0cd438083368f1f17d42f9947e8e030b040078241054e0f042fa85f30b5e16c412e838f126a3abc19843378782003c12082a72af616bc313862b0b3e2004932833710b23d2479a8f8504421f4c7468f7703864dbc75843378c560f040078241054e189c932957b10d63d3c79a8413069a2e62160cf170bce0f0420f85f30f1e2114380800f04820a9c2fa85af0b620e3449a82c104ba0cda3c7c22704811c0620f800f04820a9c1e085f30bce3cdc7b0842b0cf738742f8c85b0c4e219c6f0441f801e090415383c106e7089cad742c1801e090415383c1126a0d6416086270c563d3c76c836529350b0642d886a8487389c0eb8e7a848309047208242850b0dcc15e4243848255ec1e082430be617d4007948106ae0d7414282c1083e588470c8eff1dca10347398e7f038a1a0c0188e95269e236c48d85f1086e57b41cf45f19dca4dbc72f442983f607e474885f0883f0b04142824304820d5c2f985f50782003ca40957b083e588421445f1ab8a06f2214d571045e09c421481d71c4e38a471f8e551c6d10a673d867b1cf9107e142824304820d74abd822b2ae24dbc20bc41f1c66075c74242c1850a090c120835d0782003cabd85f30bce210c4238437043a08ac1608e7f082e107e0ec8d22882f0a14abd85f103ae38ca142c24304820d741ab85f30bea0f0400794810bce105c20f8eff0f1e10a442188470e0a10dc31493b3043a1c0414286b10e5d10a6313862b08523b9c21b93b3291e021472587cf09820374777478f882e107c1e08ee504822074ad195e4883f0f042f3841f048217d40a982e72766566a33dc5f30bce085c10e8e8b108e395474345f1848609041ab85f30bea0f0400794811d0a3cfc7aa822b0cf5107eabd841f031a17c2380d3b3043a0a2a33dc5f30bce3dd442384288be3514caf3441faaf6090c12083570382086c9d980db1c89105e12082eb2ae90906abd8241082e3b8477981d103ce3a54a298e18882f3b0ca2995ea8483107c121800f2af639641f987010d5e09fc0de8061048208ac456841703c21d0479744178e8238ea120c7012af6003c1218e5907e61abc0de802304fa09fc13883c1082e107c0cd818504823ad477d8e4b121a23cc4d2822b0f9617cc2f88ef70dee38b43378eff0eda209c33d878e8e0355ec1e0800f048639641f98417083e066c1208e0b1b7a3a5473187eb1dfe08ac10b93b32afa3bdc1448e4b0dba209c33d86a912fe1b4447c84c10976229c7778eeb09ce1c02731c3c10896090a6dec41f045655ec6de841f0336382c3ac87411d1207247978e631e493a267518eab1cc713044c64e5f9dce3bfc72a8ef69c17382c7708e19039e3a5272cc3c10886090a72ac8270851107e12183c1001e107cabd424184860f04007957b0482107eab4841f0d5e39340308257037939367268e551ce6076c70c4e5583c207547074e4d9dc239dc0eb8e22848308ac120499189820202160d59d26de0a1a120d57b07820b0420b800f04861034118899105ba393477b8edd04821b741b392f903dd3936abd819b1c9a514c9a895ea9c9b55ec0cd800f1c163b0c10b93b3113e0a22705ce0b0392072c7114e0b9d3207847084dbd9e56072475449918be6179c1e088470486189c444844a915b3cac0f081c91c6e06647544793a28e36f2214c62b085235fc1f38c20885318ac1f083dd1821105e7728f1b03c607840e48f3f1c4e086c74e42c18782003c121825787e6110a121c3c1001e55ec1608e9f04ae090c77384171cc6583c731862b080a55a420f868903621b3a20bce9f0c560b041218ee7080a0f0477282571cbe003cabd8627115a55a420f827104fa09fc1918eb51c963bec76e82f706ce10a43f58dad10ba3c02121c2571d3e0b04abd8243082e22b43c94417882e55ec1608e9f04ae090c1e0800f132255a420f81b104e205441174991aaf60b0474f825704860f0472f800f0c4e39340d7957505e6) (q (ReplayFast.packedGroup 6 0x46342bb9092a2ff45fc211842d231d45fe8bf842723a14d4e9a98423083210b48c05353a6a645cc21391c6a6a710742099170a6a3133426393498d164bc2994c05d264b00ec04051c3a2d2470c1b3920aa63708ac17d53198272062c165866925254c3e2b2860d12bd49e639192f90ed2163493c8992a613537c4a78768a5f31ee499447d98fb2163c3ef52df8a861afc41e52d78f724a8e391929190a649be98594de9c6717047194cf785fa0bd43bc82ca944702fc67b4a219442288c016526da6561d9a932c20103ee02a2927d3d1282d0dee1e7839706f5451e1fe926ea273058c0b285ef298d41f62a1907ca1ef4c3c9864ecf9092250c3c58ecea117187c09e83ab2107042c0a950818f72203c39193e8a0fb183422d85cd25d21afc4d789b5251e4ad42bd81230945409e1d993170086409a1bdc7b90c1a1e2c1bd50378baa155c31c5027902a4a141c7820101513ece1fc87729f0b18647c24f8f82de2c9a7c2c5cf0216160a7c0c11b07fe499a7bdc7230a6a1d9a7bbc16f1621263e3b8898f03513dd630694969ee30464077802c9ec31b0435f8b329ebf05bc0bd8b228a23219c2884f5d8f72541a7acc61129a93d562df94aa8a4b17ac292483d8b7e20f27a8c5bf26d93a460c38e909e930f4cae04f458d124b7a79fc1dd2ac13cde3de926c9e6b04540af4f338cf254b22e3d4b30b8d3cae1d19480914b17349bc4773878a50fa2b3c5670ee5114622888a488ff114423f4f1b90ca3c6a772c3b91dc938de3038e369c4f202c7134f278d520542792c5cd29ad23fe1ab88fe83270feca22417d82fa064a714c5cf1c513c8e30b93ac9e37203c1e78f149e2f1c8ca8688509e2b1ee442744df8a5a14ac24484de9e2726643b54f0f8ad24c92783c78b263215e2292c09b0a493c1617e82f50ef21ed277fc14302bd3bee229887d8c3e4fc243bc87d10ee21bc568487d95aa21f45864ef7901e1442779c39729a93b9e442951a9dcb220c770c7a710813b761f7844294df29bc5414ed98d82493a767c61127c129be37f8a6e9d97273c75dc84910513aa637f8e8d8a6a50a24a9c76508a619a432b883f1d76254c41f8ea90cca197c30c8e8d1db23b2c37f863b0e5e00a40aa802301963b747678afb01663b8276ed08902ae036c919843923593b663b28edc9d1b254c41f87651db22bcc67a8e8c9db300a40aa802312a6032c332865f1dca3b3c76c8cf515ce02cc397872321153b9641f8af1014e29fa770c723210d3b6641f86570cbe1b3401481550046254c0658ecf1db2029c77080b314e53b8684186bf14d93b6601481550046032c2ad8de515ce02cc83e4953907e3aa43b28ed315ae3b845798ed91d9e254a770ced30eca3b2c76ec169142d2b5e22984572719254e43684531d7e006c01580290046186476e955515ae183c2e086bf0f72254c3eb80f9135a53344818ab307c24ce276ec45308ae4e2a76cc45308ae4e345784ecb907e3b2c0b48a129d973b3c7654ed38baa155c9684ecf88a63afc3c5816914153b2e41f86570cbe1b3437f8ea9249e3b0e35f86c1149d3afe2e786131fd53aee75887b49d6b114c758c5cf0c264fc2757c3b50895396672c935303a6077c85b4e8d8cbe1994397802902aa008c06586570d9a3a32755c81b0c053aa632b86650eca3a9638980a70e213a365868afd15ca1afc7464e338f1638ca3b2c765110a3a52751c62502161ec49c14e9f8c52398a74ed23d233a1d0491f4e998f7253d2743c7310a5d1d963b286570cbe189474a863b0d9a006c011807f0c7a0efc0148e8702a6180442285010152089c115844b06ae3a62743ce951d0e1d9432b865f0c4a3a5431d86cd0036008c03f83bf08960d5c1738e99837a25e40b489e29d2b05c40b48a0e9d0f18943b2801b08ae199422a80290cbe008c0aa863d0c763a1c2aa80a9054e550c064852e9d0f05a432f86650e5e00a40aa80230196195c3668e87140e3a3639180b321013a2e30088449d0f284c35f89fe9cb340dc89c81c521ed25e67d98e5912f242d40eb8fbc8ecb0efc44186650cae0d743d38e870896111c4208e4505220f2437c88090e2a1404441835d0f4e051c35c864d08ae1994334866d08aa197c32b8e3f0eca240c74588508ecb199433686690cbe195c71f845708aa264c3b28e8b8e361c8c2938e89940e05dc57c4e8791063a163d383bf10820d7473fc22708950e0e1c186029cfb1514a154e7b92261122739d54b045d39ae40a88449cc7189422b856b1cc304f472fc8150c0539667d98fdf219207148864e4b878a210271fc8671c7d39161e2935c8b0b187c2c24e4192260e4271fc66f1c7e21a45664e3f8cde21845838e451c8238fc2198e4a9c7f2184583835d10ae00ac0148023088e216c58487a71cb2051c1539543267a296c3688a930bb21c949bf938905962a9495381a31472032471f904a9cb30d74223802b0f4e210438a862126920b2c1fa8e3b9c76283a720c66f10c22c1c7228e4b086619bc4308b0706ba215c53d8e410f4e0bdc72ac2211081392e1ae8857076e111a722c66f10c22c1c1ae8e449c930fbc2244e4590ae112c1df8e4190b62c2271fc45708aa02ac05b852f15f138ee0b48a38930702544c14e378b7a18c2719c60f27da15f2716c54b263538a630985849c4f217c47748318d521bb4337482b9056) (ReplayFast.packedGroup 6 0x1ee4a154c598b8231628a9c3c91d9544de085824ea1eb147430150d5890a132a853c6910dd21c4284ec0390d0a118c9ad88dd24b941fe34386cd1f37196c3884f05854e095a76cc3ed25b20afca1d4e11904e4942633cb3906862dd2467c9032671225630c86270292319c278424f912a233c12784e3103a1864a6683b702a604e47cd83570c221bfc76c907f0f9638443c587b91e0a1b542ea90370c7214c40b48bb1101650a2782c78b06ae1864782843702d22dd459c83e70d8248aa708c33924b6384422082a3235941feadd822b2a7d3b6640e871706ae0ce430c8153027604e4a6687cb0152004c022803b05f60b2c32a865d0d9e06f47828ed908821e2c4bc816916713b6676c8e10a06b017403e4f9b876e1bfc17e86111f36087c22183c91d961e2c0b48b390f721b042a582a329313e6e17e80450c32054c09d84e301513b2e4058eca98e308ac38b424f919e186444a8611103a138c3e5878126360edc127833906ae0ba416993a30dfe0a147828441086e31c2782c63b24a205a47b04c718c32054c09d94cd18e208bcaa58e110d8243d48d2922b02ae070483f8273226d38463dc880b2b3e17042e68b3898e31f2c105914d1c210a1632986630f69093e46786190f96225440e83b709c64e5c98d8781050a4e8c3b78f050ca2194c32b86590ce21bfc12784390c7647bc92890a7024a3d82127c3b70c3253344c186ff0522054c09d840d09c6427481a82a72a86504c6388f9b0d824834915916b249a0d941278b589f372cbc59583e10e4a48c2638c6ff0c223e6c1a6808500c6175481b84c50a6231c4405882898e3271c4e28947133213c43b384d318e140d6054803b11b21b0487a81db206942768ec909d239a476c8f2915321aa00dc3608365266249728e2d1e521aa077c7fe4f9b824a04a47cd476da3b2055c83142858c321f2c40e83b702a604ec09c85ff0bf604bc271931b299a1034225844307921bfc9d195b1030a0b7434b804511621ed410b865d0cc619a43b6877525260a149c594d70d820d341a191c5241a45ac1b38b6aa9af05a459c880b29ad4e2e31383f313721cc41998cfd00da16e429785d50c6a37949218e9d0e8e467a142d09d239a46dc9c580ed050956c640e87cb1e0a0bd432886530caa0b2c1f9954b0e62501ca5586c121ea07548d254ab845e2362a03d17b23ca1d1c8f548cf8dfe2254308881d09c6233ca0395cb2956496cabb95c5054646caa55d5cb280e1104a5591ad054655daa55c43d086e572c40e8717043a56c4a5555cb8f1656e60b48bb8a9570ce4a5555b18bda5332a03c81d0f964c6c9d195b12b724942467c6ff112a207427195b1119e0edc22595c523de429c92d81250f162ee2467c6ff103a138c3e5931b076e47bc853844b024a2d443e5821f280e233c59d559380765006109959aa72f1a54a00531bab76564a467c6c124a1225646785cf06124a3471485310f02116437f880b26351bde22182a7043e084c39a82f50dee062c44a82caa6371844279939710510c9e34a87172b761c441dd866702a6504cae2822b27de04e422182f5090a0b2c192c327064a16e2467c61f299a1bfcad883b709c61844467931b06721f2cabb94ab0d821e0492888e50da94c6e30f94cd103a187cadf87110dce1ba4add8717067215a41ab800f0c0604e4165931a892f187c1748496a63752ac3c0931aab930a7469655c7853a2d92467c4e3076e187c2c187812b62055437f8611119e111c1e4949b101a3b2e7659338ab8b089c38b459f8b3e180aa55c155293655dc40686c1295620a2ae0c2b505e956fe34786910b1556ee32a86630e2156e63609576ab631f2c40e8888ab5f134c299872b2a9a214aad5c7812961081e3758206ab4b0b7c720838cab470b7c1c8559fa75a1f6aacdc095015156561f083e91a79125e4728496ab271a3c3da5591868a1eec4b089091fc20c443c082b505f15636244852eab172394238858aab13187c301558583ee0a1aabec0c5005955ee5c588cf177955d630f858aa89b11642bb944caae701d46c654d7a9ae273c99c557189061adaab6c3df139503de09c80f6aad705dc590556987c24b02ab3c2bf0712085c17a5561857e0e2417a8095008a02a24bbc17112ed533e1e294ceaaab4f9467d552d8a92272a7b8c13724ce058c0488f70a7fb132c9fe84c8aa53202c4e5552580c20202a6bc849251e18442e0878b0af2535c98755078a5614bc240856092cb0a9c222458392ca160aa6bc4e5105125962e88964892f125c2c554d5830a0bd25e2c5d1178922863c288a0a99f189408587b112c9531e37c8781108d504e05183c1282552ae19787d8a9334fc43b554818e4e51244a78766a8ff152c3939449129e38b2a24c72729bd51160098015019150fe2ea855711310a7e14f88d8a6d34da43ee542b81f2042ca3b8c86a7ff0f1c09e88152b914fc64c989951206250c42785df27fd4fb609e83f925094f4637e86fb12c549fe1fc927ea77b251c4ce53ad865e20a29c6c4d308f242029c5d1cd22a60d9c8db51bf9dea3dac3a38f78a37730bc0b48b98875f04f41d7947ea2bb05a4516514da29a45748df836723f145368dd915906c645328ddc36f06ca46ea9c4c4550ad616e2012c0250ade533a9c1c1510d0e09029bcc18b030e0cca9b6c6250c0220dc0a9518da306))) (q (ReplayFast.packedGroup 6 0x134c987538b85360a8463947b382161eca2f8c3910be20e3a3d9c7b3124d4cc635f85430ed14bb60cb81bca55b195c32f86ce9f3719447cd52658cbe19a43e493889d5719a433284571d55494632b865f0d993a1ea0082a727ca0a3a41ec65f08aa199422b8e868d8b01dc2a286c5107948e632c86610d9d47b62e093f2a10b024409d424f842a1c5a09dc05d01910426084813b02d2093c27183bf110a3f2c2ea8f1f0c3218f42ce86270f96156c7b086d5010a40e48f680d5210a038429191a924aa1c945ae826b054e48bc9e983e116fd47b68f680771671093e127813b02d2186427187b9247240dc5db854b01661c8c96b94df07920fa41f0894d16d22e2c4e983a5027a53344268809008649941c75239849e04240b48bbd09c61f2c5d286bf08b6507c59f86d5010a01dc8114e2f88b6150c35f85c10262203c78a89cf13a2274c4ea930f1276266423a84d1093a128c23b85971c5e0562919c04d281547b635f9238a3cb1bac1065051824a04a496f503b88b62e1278fd51d08d93c761df8885089504ee084824f296604ec19c816917822cec1c586c1170e3b763dc880f07c24e021c5c13d074a189498b82d12075095e329865b0d9d04ee27183b70276095c0b4838b1dba2e1a1c5c38b02d204245dc8257296604c440783e11e2a273c4e9928f261e266478f8f1d16c93c7e30682910e4a152c9199464871705a4084825702760edca5991ed170e0e2c78ec2a716a10e2e40a87b916ca1c941f488530716274421c8961273e1f6a76ecf1d102a04f43128439299a3b74ad18c5e9e3b205409e838f1dbb1894a66804328010e2e40a813d0c4a0e3c04a8213027a3c7478f838b071d095e08483b7296605a45dc905123ca3b743dc854b0c1a1594098880f07c23c544e789d113a62754947930f133211d426884d31766095c5bb811302b2257405580db08ee14bc38d876924671d9c3e984e50af147962a58b652b8e0fa48f289b0a0a305a42a58109076e52cc271905123da3b7676e8b86a3db1ee440783e11e2a27444b087dd23cb1b0459d505196ca571c058872522ee45f4a709050a3b7130436a51d9aa620bda8a9c0910191042608487811f0a454a8b5c6530caa206a8a9c13b1d4604243c084e30216239630f858b11ca56fc9f751378f723c5436094b88277093c3b64109849e0424845813a912b1afc44a50ed836e06e403581968def05a459f413b8216187c2e7813b09c63f2c18485310ae24a347148695284611c481b835702d255ec5bd8bb707b643b2193c5cf251a4bb4714413b89c644dc085951b087210fc2e78fcb1df6189c30f8569251a38a40a98695064e508c9f785ff0c0204e409d9037278a1e8437b51378216138c2e78fcb061214c430f928d1c521a5485383bb08860f249f7903702d22edc876c0b325ad429e0b48b54939b12d44e68470a0c7052430141098216042281dc81507220e34489843710893c3e04e820c993f121478749c38caa5342105c6eb0415042630f94cd021113be1f483e71a590e0627785dd09e504264e18339049e0424751838098fb240c78a4c6787c20f9c6bd4381978236ec2e687b9101e0f849d3410989c6270c12783b70eda0ce408480a3044e0e0422483c902aa526cabb880f0d823c5498987d88213093c1db876d09c61f2c9c1861f02a604ec05480470212162c2b095471076152c92049c38c3e093c27183b70eda1ec42c1476d82d22f022bac5a30b4a0cca1c0c61f107656fcac5424f849e270c89b903b0702186485383a500860d843c4878b0dfe1034271876d05ce0b441ab857507124994acd8213292a46548fc90ed07322464961816903220a5c5b14575867215d23b6c339103a138c38b821d05a20e242bac3c9086e4dd431d85bb193d0e0685383a500861e2c3c083811db215d4633834d068a31f22bac6ff09c647bc3b6857508720a9ca4a91d88aeb45ec0b482a316710e0685383a506c21e2c3c0881d081a138c38b95c504564b6422183c907de0bdc15a83810aea1f4c633834522a515d63c587b90aea4ce436089d122a6242408983108edb47bc05480910eda418c21c80db22f5454e695854b112b0a744d845758dfe18444059339139e250c424882f0732246496185751cea152c44a50a7a2d60edc3c590a70522454c3c591b782d22d3a8b5c3570f161bfc0b48b3916ea152c15186c118ba4cac3b55153854e05a459c8b8516c6152c36083e11361429e22183c90f161bfc99c89d3133205a459c854b05464226360876a993f1ee499c89d112c24ba43ee86c1193d3c4e98992e8938b3c4c4e2503ba26e572c4e14e33a14e1a4430188190e21321e25992ac9387093c37f861109c644dc643915322d6010c4e1925b088210dc8d6923302ae422481a80e12075270e1d2813d067203e440e8717043a46dc4048e331052270c3dc89612b3e1f642e686c1167146de1688390a2d7184407c86ff22a60ce43dc880b13363b2c1f0959f0b9a2e128a9cc870dfe03e430884e3076e454c8f6804313363b2c1f483c902ae110c8448091206a02a481d82a702522d8a8a9c4e30c221bfc1db881d2b8a454c2214c878dfe184440e84e30f964c6c9d183b7020e0b7c1758c8722a6110ca008388990f1bfc30891530dfe03e4308916b13363b2c1f08b85069a321a8b5d1cd23b246dc8f283630d82) (q (ReplayFast.packedGroup 6 0x597465e908b2a36322c42b937c8bc314ec23c965f0bc23f12b2fcb3d02ea32640b48bd9119a32043de8111129625344e993cd1946172c23c895d0aca239c65c53cd967a05d464c965d197a05a45ec88cd19021ef430c85d50c763f2c42b93cd198155669859558acbb05dc59e565b80ba53f2b2cc0c72761595e30c90370daa328ca8d863d26ea2cf40428cb90aaa169403a8cab08b6507c81490230e8605a48128bd90a4633ea951c535254508a611492e49eef05d47bb565581da03eab29c1c503ae443ab28d6492c9f4ff42b04f5f9ebe2c640b88b94ac9b00a400d80a8ac97009c00c80a8ac9317642eb856089bb1374297564790d2219c6ef52d78a6a4b5ab22ccad1956266c65356439f360542b0ec3ef2c39590639193c6ac7f08bc423927d10260832a90c5c52a4158f687681b90d5e105ab1dc099041958e6b1c91a90e8a468ab1cc74d0e8e4902b1bd30b0a2d58d6098811307b60562669c67702fe33362308cc99256238a473c1370c3e042c4734cc7999233342e088612c6a266c6698617110a26ac31d85a5198e1afc94b8cc5101e23349338cc307920d149c0563581f20edcb19c61929c53326b198cd3168233240b48bdcac67546c442944907d53326a8d88610b9a1f2c40e880b1116332466386bf211623346628cc3068a0f749c04cc9861233d42ab8cc89c830efc09e8e40ac6318ac09b944ea78f252448193c6ac5f0fd4b16c357088d58ae0d1825aac53175c31f562580aa08f40d45623a182434c0e690acac4304dc0b143138f7a0c4ab0fc625102a0ecc422561d854e0e8c221561b87aa519a9e3c5170a2a16549e3451990a64c2c28c561989321182b0bc08b03d958561be8736a89705d41f5544982ea2d0217cd44b05f14cee9f28ccba626389a664ccc909d6332a67cc13d0142029c67c53198a6a51227bac13d26313bce43a8ef28a4b17fc2924f358b7e3dd209fc13f1e693c3e37a8f0ea5ff0c8c138837d25fe4cec1064429830e10a2aa0d2ad2a81315e42c8c56a81f1504a07529f8b924a7aa93c4552a4d4f4e31293d28a2714ec28941178b7e045a77bc8671ded3bce3088ef2ac231b243fe560f8ba6220c3d28930a0630d6c8185227816602c46b45225a44e489439d9222ac1b0e341c882770811582e03b86c3207120be405882eac131e9c9304f1790a6165478b56078e4635a2b01c80b10a158061a0899e8aa74a1c13785529c0f182c3038e069dd33ba430155f987f257e4164531f808e4c7a950c45b25414e9e02293a6abff0fa499c544f8ad6513aa25d44b05e953560c594d4abf70d2c5b555678ade15b41655561aace558216bc20105ad4ace31492b2aafb021436a8978817f02fcabe55f983620a3207bc10301ed57d63c587d68aa7136c2a99420abe70f143d8810b11ca2102815d02b21de0714899491d923a15f2af8c297136157be24385b8abdb52b436755af8c1256ba9bdc80f270141f6360937a918f0fe44635051a0a241f2ad5c18b030a0bd417b80f92b554c7e978931f2bd71a44978467b827a19eaaf4c0f90259579633f8190abc3042465453818f724e0281dd03b170131f64d685df18f957760e290ce8f6f1edc2dc55d982122e6aa98c2bf2a61575e0e595bc816f2cac05b8b36abab1b041508768aba7062c0c48388ab9f042c3d888e51d45572e348868f1fd5540e393894e88cf540c1758466ab7f05b45c755b193a225843eb469fa6721a7c62c535f80d24d7a7a8c5431ea1568e02e802ca8d71704a35559f8f16508a9efc61127bd20ae4e2882aa82b1724a0a558b89124aaaabdc4fd283d55de2f592809a331e2c68c53e1a7c225ba45fc8bf01f5551e0fe8390aa871a149a7553f8c324aa2a98c3f9298d535e04984e0a9a3019c06454c78752537262cc60f18b1327636086bf193952e62aa8638a9231714a48494f8ed2253c28b449d8d7e17244b0849d0b2a4ba2a11c5432845525e2138ede912f0f9c44b5027827a409aa4ac6c10d7e323aa11c60d08b61afc63153ed8f8e4eaa9d3c2172b354aa61d594229c5f13442974c638b924aa2279c3f9075d042608484f3274d2516058894492ab1ebc3cf866e89e705bc279494581662d82279c16918c61ee42798b91016614dc95183e707c20fa45b68b7d16b64fb41f544f382d21864a5c8169292a2e4c631854b0f72186435f83c51c5e2df440a845b0c1a170498b80f9292e25549478945135e13cca6387d69c5f0f8471754b9a06e2e32a4cd41f246d1f7e07c87810fbd52569fb8c62a6c7150c9b152b58baa155c31b52a98af2255494792b5135e4aa2631c16f18c5520636087d89da71bd427044ed8a6e13b2631c1691732152c6318b9109a602cc9eb87232781318e7698c62a8db26543b54c6382d22e643088b8d0b921514a368b9308b61e2c2bc8955251e4ad44d78c63166151b627193f8a87f1afc452528d8b9e4a32a1dc5d50902155c263533588aa4cd29f0c849105523ae4a1884927c1080e40a838f250a080c38a445183521144475542b8a960a74a40542988b20e027a8c60d0d7e525c7a8928f0b2a26bc9745423827a054a9fcc10b064f18642e79423064d493e2ab84810baa51b4a1f47df9272250c927449d92c224ec3ef93f90939502e04f89b88b27164c4af53f38dfe20a29f2c7bb067e1f6a9d3c16902122e540aa8f5ea73f) (ReplayFast.packedGroup 6 0x4f1e9e38e36a93f203ca4f45df8a7e1cac9e088530bbe55322eec5c50f72178c2ee89ca8b2324242c856bd99f618ac011802924ca3e0406654938f161ee4a4956bb93a622f40744f6f8e821d4c7b74efd9dc6209c77e56b980ba4e92b5bc811279157ce31287b10216162c1e295f30a0a2102b5ac613206d5ace442863cad63175c443863ead5f221c45956ad8c3a180aaedc5b72bb55aae0858926ad53175c44556a78dde1382b52c5d927395a4e09b83a507e25a4a5e5c3df07d22f2aaf6c68d2bd95a8e6398177165531e61ef83e907ca2f2c4668c78ad43062c0c3832cac33219c42d8cbe8cef19dcb0c568d8c9206aa004c6a30dbe092c0044647a5c64b74068864712fd16b62d685a10b6a169ca5684af0da106360c690b303a640aa0c6c18d03be40aa8b0c8650f72214a7e7d16109323f3aae0c6870e21569690d915b049644ba48ac60f0f162452a2ed41904ee53b29ccc6c127314be62a092f894830ee44418ee5028e112c37c945c8ee70f245f68a4117be1dcc5f083cf07d60d5c442844694830f4c1e483eb110a111c1ee8a4117c1540e22d8380a9af008401380cc8727062c0c48392a893183437f946b0f1623ac4d75195816a540a14fc29f07d5464e8c991970e764652116c36f045950d664e849f0d8637aa935d4d70c0547ce2ab80ca99a3061c0c48288999f056c87a4cc797ba333a47ec3fb11f92f765a091f319a205d40b483eb198e2f728f9d449107e0faa20dc6d10d9e1f0c20d47db8fb6256693592050e76481a3edd209241e1d4490a42ab85565a9a178d5a5262d0aae15596a91a590aae3ed8d7305e247cc1558b650222203c3de82f1086610d41e48c730682216c42789d112120c443b795c085572d9408887db1ae60bc43c080f90f5635b430785c30afa25641558c7327ab0d04039812ca67b474487481c3225d47ce3d38d748fb721843dc8b650b9a5a841788781086610e41e487db135a240c99c8f151aea20244078625108a34f472082df262d478e07c94e49ca31b046394e118212357a3e8c7b92b6255a2178c433087210d41788e51028e35cc667822118e621043608d752d4a21b43e88e1124ad394697382f185e231cc5b283411a5a0fd472847d1a3c61f543e89210a3c748743e99212a3bb076c0e790aea39f44940e190e0a1b3216c6ba42f1886610d421c83c905220bc4b4690d9223b089c15650d9ad46473a178cccf18e610e421a82f1028e35cc36096a485e331cc86c843508660bdc21c933d05e235cc36a8861091a447c86d81c50d06400c26084bb23c647742a58d57807250d423042f1886a10cc17b8c7321b24f5417e80f908720bc46ba8823104e089c8f742f18d722a4c5488ee524e21c3c3e086c91abe0bc46ab8d6d16ca01e47aa50d9886a10cc17b93d508722a4c54891f321b2333c63988611ae6051c99e911d10b607146ba90011dca49c43648084ad4f34f41f896a6ad435aa4b508d2cad530fd4b53cbff02d22d929ead3d51ae6197432a8439086a31cc36786c12d4a0d0c1618d2cad4b21848f456a3908247344108d74ad430d0c63953d58ef21dec32e8655087210d440085d9087210d436881469ca305a45ff41178a8a116c08b490188f214ec05993d4845b08b447981f300060034728422da5862404116569f807a40d29e0c72b016a4f0442656378e4658dc9eb569d8e4615044058e2d13265a6e4a489032512165442656938c325a4aa5cc61529713aa63088ea8ad3307f4016569787e2111aad2c13d11062054b0f95a524c15a561a292e8ad27054c7b8c1071ee15a461fb8442ad1f1aa439886530d9d25f6405897cad1b47448c7843523f55a2e0a183fd25095a2614d94be91e31f0c478406d80da06ea9e3d3c712d95a1e08d9266a68b205409e9344ad0b210c0a388010d564e1a9a2d3452c3d5a0e3d48687028d5a06405885b109959fe08d8160a6f70f7c9bd567d84de4c4629187348c874c444bf41ed898202120cac1ed03de000c00686430c9606549a7567b85061cd2b3cc2730d5e33f215ec56b0ada17dc2fc82bcacef219c42d8de0aceb1a2c23955b58dba56d2b39c4e7092a1182236c4b308d9227696e896a8f2315dc483889d0f2159c6a5786d4acdf169418f9668ac8f2184b23566d8dba07cab35c6af2cd300bc0de806b0b7121de43b9667959a2c244388b06accb10d415856638e961d843ab9242acc314bc2ad5469803a51a2b2fcbc110b22efab2ec86310b2522200ac01d002a01f2a8cc67f269e235496e86dd12fd437e18e87e9213f1aaca8c86550d9d423e84780350072427a847d08f006e437ab2bc4c30109534e3fd84bd0da95166341803524b94f360e1925c801306a400481f09917217c417449f967a597465e817502d232645ec88cd026e320424f8cb30bc231d4645899312063cdc42b96569917597465e8619093e32cc81b8ca30a9e322c24f8cb32cba595c65e4fc590b638b2645cb3d02ea32640b48bd9026e127c65985e118ea597465e8725053a215c442876719821bfc7e245e187ee534a24fcb3d02ea3264b2e8cbd093e328c67a85d5279a32ac7e589cf09a614dc66089430c22516224fcb3d02ea32640b48bd9119a32043de81110b9601d423c853b0bc2256c4ae893713a2127c6458cb908b63f1665580a711b1322e59e8175193205a45ec88cd1902)))) (q (q (ReplayFast.packedGroup 6 0xfac326817513d202bc4cb8b530b920f4c15286bf15024be49c08bdd169a203c06393a9168902ee40385130ee6193405d83eb1f961694b6e87bd0c2e18f42aa85311f9616ec2d285a30b42167405786270c5a265c1df813729ca33ec93383c907ee010c28094fd198e1cd4a6b8b491082008c033880910261e049ee89551e3a1adc14886b905321f5c688847923290a664cb92ee8177193405d817516a605d414c49e9867a0cfc5a940bb8c2e4dd42d2817513d6279c09b8cfb0176030487b47738ee627a41f58175168527a62898773100e185c442864d19c63f2c2d2863d0a6202bc316926707920fdc44a8cc68a27201c3b98f7707d62214a1685bb0b3a185c31e864d015e189c4f48b5316222d0cb6c87bb17ca15549a28b4d168a02cc28949e98c7a50b42dd951b015e01d40b48bef17d62f7c3dd81110aca2fbc298848d132e5bdc82893c317ce15545f44773900e1dcc4f44cd988f214e4391950d2aa51dce30b89970ee6336467283eb110a20fc1df942d07e62f9431e80af16a611242dd84470aaa1afc148833925f22d32672c77302aa3dda66cc77302d60fac44283bf17e30fccb1647739f023ecc5f0880f0c9a2fbc58880af0b96123431689972dee0f143b9938106720d2c1f5888507e6111a5aac1c322f12d2630184f727892a0e3cf96b693d3201c4f48a830c9a2d4a541c62d198e185c54183eb110a233458880af0c7a0fa42988894950718b46638a81015d0a663168cc7081a185c4cb8299055e1c948d8873515024ad45a44a818a9e29aa4f4c175100e27a41f5888506ae3364057864d2daa01d44cb88d9010a0d348014a738f720d2c789916094d70f54b444807900e33948538bf116aa27a6466944a900f2d54403816917e1201e5aa811115062a044cb8a6b1a3a27a40578d1f0b920d140ba807507d6186409b9693076e33c40a9937d01f2201a535c17716a927a641f83eb02ea2d524f2c90312921c8c2a08f16936f174c493498f9016184437f854b131d164e2c989ce931f134c391969b136d02be0578d0116911af606393a8815f29ac6808cf5169617541f589970c3240dc5a682a5015e5a745aa40af854a186431c853113ca27a45a5862d132e19345a981090f721c8c5888a7313a2274c4b08909129a2664a6f92890ed23decaea80ab016a02bc2cb858d08f61af437d8cfb2c42046c1e48b43067e4f94189898f06213406535944a99b709bc136962094e7265c42688532c36203c1e483d3198e409c66a8f8117c129c69a6955c94d729ac66c85d51f9633d44cb8619107e233453890371a16336c5a58d0d1a0a17341a2880b0e4654143c0878b1f0a341a538ccd90baa3f2c31689970c3220fc46690370c7214c45388a811506347c68987b92d26134c67896e1101e4b5c9e080ab198e0fdcb104a718c22233441f89970dfe29c46718d1110161ef47464a71919a265c67f8a7114e62d34b7e8cdd2d26173467483dd2926239c6874cff8f72202c7544ce78c223a3266cc5d51f9633d44cb8cd917e22f9c30c883f0c2240dc5f786ff17d213ac9eb880b17d6273c3c58eba99b333d40b48be58c5a265c5a5883f02122d4a536c35707423b62535cb49107e340430c8a6b14da265c0b48be5119a5a4c66c8ce726fa27444b08fe111ce0edc3c08cff0f16340c7e588851082169431e85012aa9265e430899716a605d44cb8b531c1e215c1f5885b1a3e185cb7d863b0a62340403a96ff132e215c707885b1a3e26ac2d2929719de203c3168f89119a499c67d8f1d19c60f241fb80ab05221ef4663872501d2215448188b8adff265cb7f570190ae4dd2b7fcbef02d22d4a289c5132c695bf666e834516995bee70788570c795bde5f786bf17c9265e4cb8e0ea8a31a54a2856e589821582b69c3f32c094c5698a9177222e07048685315a62a431c0e490b2a62b070c0ea910a9c1f383c98a81772da558060889600ada721745aa552f9fae3ed40e08fa2a62b383c42d8d1c9c1f383cb724cc587ca0f746624e0f9c1e219c53c8f8910ae0ee417f96d30f4e3b94b4189c3033e498400bd52f05960bf400b88b09387204498a89c29c1f383cb7b96f982ee2d0a707d6f71c1e5bc47c4885707ea0ee422356f79c1e33844668becac5f0ee4b1756f5874e5bce1f68446ade305dc5884677806619dab77c16917d95bb688c81d922055bae8ee8fb6a20344148298249227943ee87d910506ce4402b74c27f1c195b9e18c8e0c9f133e24b72c86907d55b8e08c8cfaadc333941ee8cf09f130d747c442f1874e0bc2b6fd31729ca102a7c4cf892da55b665a181131621555609b95552667010c0a94f89adb2215ca1686190c7a18eca8d886119c6345c2b28d0111b22d4c03c81110b76534c7c496df283e4ccc68556df8a62155468887bd27855b76a7281072aa94cce46c933308b6021481156db88b6408a08bc60d022d5b661ab96d910ca0faab6ccb5306ae512ab6bc35707d51a7634e812cadab05a45f756d390c2219c68d56d18c3218f2b67c17516a5321e27e8c86ab6f09a4adb52ed8b720c8497656cd86c20b2a483c037120d5b2e02f807cad9312d403f437381da0dcab63c62711215b16246807e914715dc01b80ed0ee2228ab61c5d5111650b2a68c26729a15b06a19817cad7f4d542dc453b88f214ec28b53918e564e42aa6c80f10a1) (q (ReplayFast.packedGroup 6 0x27ea56ccad902de2a8256cc17b02ea0d845078ac58c5615ac30c81370c9a3aaa550c17513bd2a361e78a3294a70444a13937c9467203c3918850940f189c30c813d289d26ce014802302363e040668cfa892312445628175140d12465198afd0c4a12445198afd102a58c44d94a418c4e398a519c4912116124409e8a3315f2290457d83a514a603e40a9862315ce2bd43c5881d0cd2195c3da86650e22151c37f855d2489294e5208afb15ea28cc57c85511c3928ce40e849114822bec22986690cae1864a6680f926b23afc4cd8af48923294c51988e70921294e503895302da2be2248c49115fa290457d8af50f1619a432b87b518b22a8401582cb140e006c32f802314a606f403e80731fde3f0418581a302d2407454683f7146512462488af9110a008ca1685a513662ad69338cfb07ee53f2248ca4115f6316455087bb156a17143b28a33101e0f74431884f139e27444ea928f12c223244ba8d0715ea15943038e370a62539407c857d0af6281c1a28111114a257435c8491289a2b62683c76511ce28ca62ccc59119a254c5194c6f87ee033262cc8cd1d2a28ca520c83f1d1126ce3b28a3292c71f0c315811b271123a641d8710905b17e42f985b88f1b17bc7454785874a0e2231bc6150c6d1c7e1338cfc8ceb19d424c89068a2b1bfc30884d30a6a1c7c4d985148e3f1bfc30880db1c5a4ef427844d98e36541a23fc3f507ee11fc68983c907ee136423f88e710ba50344ea89750e3e05dc23f471f96c6154471b447f89b211fc1fb871f0c1e343238fc3c909b20fdc23f885b07ea34b43de932f139e21241f88d3d101a13ac6b9881d198e0eec0538d5f0dfe20a43c0835d16ca1c7cadd822b23b11c7e1558d2d18e6166e151834122f513ae23f84d90f96207468784d910b20fc41fa83f70792171430584eb1a4215443de952889d7136442c880d0c1617141e487b92941136647383f107ea0fdc1e484d909d6219c38f8d411a62166c6b8471f90ce0fc41fa83f70aa21c7c69587851a5d1c7e433871f26fa34ec69f87859c6e0d743d389731332290238fc9d313aa26644ba8e371ade1b8e1ae87a71481166e40787bd0b7a528a275c4d908fe0fdc1558d751ae60ee644183b917dd136623f83f107ea0fdc1e4886109d613640bb8d2d1a7a0d144078e51270113661fb847f09d60fc426c8d1c89d717142e08d6c89b30fdc5b183c910c24b044ea897513a2258423f83f507ee136471b8b6489b31544696907d18e511fe1fa83f7079213ac693859b0baa3f2c4168d3110c24b044e8896118b235c42e0907d18ed0dd643092c113a225842e0907d0aca24244e989cf101e04441a28fe1114a0c4c188895d0f1a1e1435d805b0352238c474896327a211fc26c871f0dc60dd49874c598792349c1fb859b0baa3f2c416886107ea34c469a8d630612546c2ab843708721cd46b5872325ae2da41a280db22f920b64738d2710da13ac406859b1a6a0fdc1e49339139e4a3c4248c6f18b2183c3c580f9105a0e54b194c6f90da357430c8cff206e35922cdcd351a4e166c1fb83c91aa221846378d5b0dfe1844765878b1a0d31be1e484eb0b360fdc6938861258227444b083f51a4a3f2c2dd907d18dd34d61fb862d014e331a693c59b07ee349c30a8cf52d5e3562693c3f71a4e20fc4738d6e9a4f0fdc2cd8d27107e35646bb85d51f95349e30783f71a4e20fc6b04d2790b613ac407859b07ea0fdc37f883f0c32356469790370f7a3a346b44d0590da567a2cdcd0507ee216c4308ebb07ee0fd4682885b10c2349c3de885709d6203c69a85bf0aca239c1e4864d1f96185c5b385a50c7a04442cd85552c0e4bec6b4459b87ee21845b38a95152e16fc24683f50b3604dc1df8cfb2aaa027c06190f69a4f34c43268d2e9a0b34d427583f507ee0f247078d051a62349c41f8d2e9a4f4ce43dc93131a7134162a785bf091a193444286171a5e2d5c31e92c10d7e01d44e8896112764a849b98d270aaa3412707c4eb26fa27444b087bd1c1e5a5441f83f70c5a273c69a8cc7251e0ed409b861902a6029c07c8f351ac13aee41f8d769c1f13ac9be89d112c20fdc7078ebb282a2caa75dcb670c9a2da2707c4eb26fa27444b087bd1a6a34e41fb883f16cd34e62df86bf2be934dea0793729a6b239c27583f507ee34ac69b8d3516c534de42d88611ae219346b74d358f7a4df44e889612d2a20fc6b744eb87e20fd41fb83c91a421ef47078857110a221c6a08d3f265e27444b084eb1a6a1afc4528b5889d733d469b86ff0c223b2c3c58d3b061213ac2ab8d389c1f0fc41fa83f71a420f24a8d8d3b285a15943de859d0b76175c2ea8b591a7e34d4088807510c20d1435f854f29264f0c9c090511a8234e44048d370c2e04dc9594d558b4a50b26a9cfd91a53036c7c64d1f9a3e2cac03a8c6e9a3f01cc03b8b5c9a3b34f41fb83f11a39343e1fa83f7079234b46b98b651a1e35d268ec17716b1344e0bb8b569a1f17341a28859292634364738d6c9a0f239c6aa459b90c234bc6ac8d611ad235bc08887bd08f253642b2859a9a0b34a4a1f8d529a07218c42e8d769a03049434f4cf190b2524a672cfa5039642ba5f7c35d08952f962de89ca97bb02ac67d4b49874253da4f4c7232d351dce29e8723278d144e1f295ae85331afc9c040bb900e144c3b980bb110a) (ReplayFast.packedGroup 6 0x276450781751569276655a80830c9a12444ec8175142d276643482a52d3a2ae40ba89d8957305d45014ab581062ad441f8ab8931f216c4c74ab98bae12443268ad5285a215c28ac72307d6029c28a8ac0956b080c566820300f22adc1f881430052008c0b180cd14da0fc438c8a7b0cbe008c15381bd2b0929b6332865f0e5d28660f181dd1f41080e50c8083040612445368ab90c5a157401180290196124429f86650cbe1cbc55a4ab9816605ec5164a6d8c5a1574011802901961244332865f14da1cbc55c80b31462144451f4ab98a7e2ad6391907a94db220c31684910a7e341a101c083143200a40118a6d1246050c55a83f115fa080c06681670b4a576a101c14307e20e9c32b82031dc92ad650c892314da18ac0bd8e6315a929b624881770a22280a51ec17702f627ea517c5d90995144630484d31016144250cc17713b3029c4f549b38e461ef4426492380f217760bb89f68623050ca74408380f22ae4248813d01060c4405580b329d228f2188c0791572020c2ee83ef1366281c3138e630cd2195c75a87b5027a18645368aa90f7a284c58085c30aca2c3440484910052008c18880cb24ce1694a16863910ae14c4391968127d6274c23c894d15c2537c67a8af08bbb020c03c8ab9027a284c0148023019a0c46a748d368107284c0ba8ad080f301e456289b3158a01e418889230bba28f401180828bbb1774491c079158a248c4d9cb0702ee284a491cac500f20c4430c83610cca19a440d963112a628f241bc80f27951ce63c58afe89d71ee427545df901e0f744e544eb8b8a203c431956c80f313ac74a80788bbb1d9418844eb80f2254c188437594161e2c50b415d8f162b9203cc31106c215ac011815d0c4e186403c813706d33aac041cfcb0b4a2ad203ccac502ba3ad424886650cd2197c32b8a3500f228fc3da878b010628bc92886bf0e5e1c8c9294083947e21b467a898f146101e6562831102ba1864442863b24a21864442863b145e1afc4ef801b00462864041807910c240e20aec15d1a2628e20aec36906c200ac3348311119a0b2c09b862b158a197c32b802324ca1b3c0de815d076e13ac31294e527ba0b9c1ba84410036008c03e89792a750dd656286570cbe1b3c1b0849108a6006c0118841113601f4a78855f06ea2b7c8e144eb8622233456283b706c200ac33482cb026e18ac332856b0052195c01188891d56188c38884eb2c42112406682a704c229bc8a644eb8cca15ac1b081370c563aac3118311119a2b143348889076e0da4932802b059600a41fb820d158a195c32f86cf08a6006c011807d0aba53c46f288612385057618888cd0cbe008c0de8ac50922057444483b7088e0f2427583f70bba55020aec311119a2b14315836924ca0d84015866905960efc39c844302ba177a39cc31108a62334562862b06d2499432b865f0d9e008c00d807d29e2157c31283bf2c6206f4332872f08ae00a439c815d019a111c74388350a111ce61b08311119a00ac33482cb0bbf23342489621079213ac2ef85dd8a7e218c2ee45df8e722a922eec7b90bba177a1bac6650cd219b432f86571c7d0da618880290046169467d8c6f24cd0c461ba8d2702ea283c1ba89d91aa205bc24885d50c3218ec31c88570a620c441e7872313ca264c9cc8a1886232b144ec86190c76222c332865f0e5e175431c853110ae33d41ba81751aa2124422989b32c625af46a089f314061ee4404810d1d7e0cfc1e58f1b0e46279426982a51416273c4e8892313261da49878909106e0da41884d19a7b604b2197c32f1a3123462e888d0865f0cbca354d51958a35445094a8d90d22a326a8c17506e93506a1688332c6120de43d8837106a20cc90a92190ea61f4c21849d986ea276456289ff82ea284a4ecc49110f63c6c39189d113a624ec4a6899902ea27644ff4d3b82de277a69cc865021134de0b48a3c99170f3c48a46db8db6322a69ac17513fd2be657c89e29a4f05ec1ba4d25821655d2690c175141d343e2e88efa9a1b05dc566437586ea165e6878acc86eb12445628ad110c21c8c407955313a224ec4e9894d1332276455e89d508ea1504686859706ea04c41f08d1d816605621bac61909222b1456888610e46203caa989d11276274c4a6899913b22af451696312d8626cc67a8a9f06ea2b02686d28919ea2b024ecc5410b921afc23c8d3686eb0f7443087b9101e15044ec8453089a134c9c693c1157a18ec4198ebf13f60dd45644af980ea01cc5274ad985020332562cac515b2343457c8a1714063b9438789ea95f305dc57c4ac595f23434562817714052b165628af91d2a19a41b08665103a206c31196311a2705dc4ef4ad995f22b64687c17713f5343657c849118b318242698ef695f3124456c8ac5159a2be45848ee51106316457685371a0f124433286690cda197c32b8e3f0e461cbc2ae924898b3124433286690cda197c32b872f1c7e1504391850124912be6562866906c2199440e881b15b22b341ae849100560edc62c9631026e233431182cb154a2bb43de83dd0e72058c22380ab10ae4a8a39cc4910cca00a432f802308fe0fdc05a872b0e7203340df8af898b32b1471d4afd82ee285a57dd18b06ce45b257cd05d20ca0c0c8254af582e22b3256fc53f15bd2b1656c8af5107e0d845628a2c95eb2b6441f8ae782d2))) (q (ReplayFast.packedGroup 6 0x332e02a80531c8e31be5aa8e12978b3b0418285a9067216ac0d08335038617ec2fc856d0ade0e541c782cb1d6e0d8c15b82b900165a325aac03b0ad615bc04895a28b3f16742cf4b0383360bda580c7251c592bfe32886530e612a5e2b495888193008c01480c89527152c2a88de886a71b7c12595bd06a607c21c1c38507052a3e448888f0fd6211a545c7c5266d2a262498986950f01d481149ef95262bfc543883f00f22a4c22a84570cca197c39885270aae2a244f7855515162a5c43087b920a23ad45474aff82ea27ba549ca9302ee27ba57ec2a5053a2a1a16cc2d9269d0e6e1a8839b05fe5b3256cc0910a46019c56c4af590b65a72579c5b72cdd2b7e0198cd29483150c5204a3590c228d2518c29d146128863078a20930f00e44c3483790c220da451c68111450e961d296968cfb19f4b394ad78cfe4d0a566c8692c352b165e294ce93b71a144ed4ab984324c0255bc27f2dcd241e3408906956721649df4ab184f2585241ec83d00f114962fb85248b5f08ac2d7409d813a3b4a555cad700f12a8e66895f895370444ac84a7387565582536c86124f115362a6929e94831704950491d8b82247251fc5c11ea128f64309080946b14d49c64a31816a51fa512c535261128862e08f06943f02d4a154a078ad63aaa4fbc8591d95277e43092d6918f1f1c463489787ae225a24bc10b092d276e01c8464909b2134985853a93b31abcb69821a9317188c30f92f0930f1a14a75817c92fb0184adb4953880611fc205494b808e22bc28294ff285d0a06140956e924719fc92e490f930e262c96e92c30306000c9a748d1a1a6074c8564809995231fc6588c730f7a0f94951479183960724a974765a86246ca39cc6810f211ca6394873924f6078c0f08fbc8e731ca47da910303ca4462394c7290e72072c0e68ffa8e731ca47eb81d322f11ca60e481d1039e3f7a369c7290da6588c0e481d121911ca639496ed03aa07748864729a15a42ac0f190b48da707040e38b548cab400c7fe873d1ffd177631586030b5605822c5c5510a962eaa2b3c67f2ab914f609190948a2b09ecac34491824a0d3a22ecc4918a21e2c627438b985e30a43c58c2c86e319549d0436984721b7c1b381ee840721d41ea897c81071ce4584407980f2080c74a8953040501e603c820302aa020c3e584910cd200a432b802306d20dc456a8acd1d6a1ed4564878b10b2032c059888b211901e6101816f00f2080c3b28af480f3290403c437182de080a03cc20300f205a44fb436982e2080e041807906e227dc1b48aaf0696080c1c58ab70c3258c440481370b9a18ac24884530ad61154755886508ba1694086811b285a2a6c9b683d311de03e4391938113a229cc35c88c91a322ac222ec07906e20da4557808310ca1ee4101813707162adc30c89f7069658c4404849124ce057c1e480ab1e2a27444b092e925ae2ac467a8ab286d3080c03c838b06e22adc30c81370c5615ac011836886e30e2c101862b010614f45078e631612162c4669297154a16943dd83451df62bfc1b880f9089b2164a3b4371871614f404182030c56398c2c592970b4a3bec57f88cd154a0e941f8840d1612283c4ed807909221134a6694f918c22bb415a88590f160d142e68f5d0e52202c30785650f7651ac78389ad135e117428a884908f60dc42b394248b1714f41c582030c56398c5848083141e17343e58acd2cce0d2c2ee8aa50f761b4c2c58aff199651aa2c5c62b1cc62c24229861f0b161e0499d46d3941e2a943dd8acd06961f2cb338b0901f251dc0858afe8bbb1c64101453d84061c6410181431572020c3e584910a7a169430c942d140e3bec31c8857101214c444594e9299a02ac07c85dd142e2aac58185cd0e4626cc2b289d327d6253423c94df15ca33d457945dd8da617744cd8a0a8da7266c55145dd8b9a1eec1a294770e4658dc67f950508f22bac67a815c8a7f38a41758ebe8a7b080c0148023228e033477f45339296274466c438b840628f403c838b0bb914563dd811112b50e2e1f894f30e320e2c0148023019a006c03f862d01061f2c248865f0cae145413382a70da654e4761855f0a7e22c481545158036008c03f87cb0cbe195c1d08443037a1b4ca9c8979059e531c458438b82ee0e2c49180830c561454505878b1cc6285a1c5cd0f12460fc41c5862b0106124400d88cd074a398c0bb8a17141627cc30587bb0a7a280c2998e1d292203e419c94cd088650042f6453d8c56398c50b94f901f214fc70e45158f02114c468415d82ba2b721c5c8630105080e1c58491040628e429e8665010621842e28079144a197c39787231f06398c51f860b121e4f5a1c5c079144a124410180830f9629b444888890e46510c73189df003600ac014802314420d141c58f2e840701e45128203148228fa101ceb50106080c5168079144a124451a878b0b8221c400d802b0052008c50388090a2a5414a49872b07a6287c5109531143914561a589de8407189c03c8a2501063ad430c8e63146a533451f80f91335020e0418203107e14544ec8079144a080c31384911cc628fc5168869054a5a7451880a714391456101861902de080c0418491158a2b7c42b88810a2a2b5256fc0831166080a562c0832d5e080a55cc62708ae15ac30b8e5e956b1c8c43488528407080c71d89d98406) (q (ReplayFast.packedGroup 6 0x17ec2d585e90b3a00f4042807d206a12342608061269e3b1c74788dd26b611842738ecd044e3acc31c815f038255e215dc0f9035717eca04417f891a0212090c17f1d66000475c81ab06a2384c01885fb0bf2048466b92f51d1e3b040e2818f11aa4b8c1cd82b108760e3c63c96a28357384c764823b1d9205fc75980b7060a3b1c15d8ed10e7606aa182c17f1d6602dc11383048577384c2488ec91c26077c1a8842529c105fe70982bb1c2605fc219c0d71c8d05fe0bf8433091a0d44291855e8867384c0bf823b1d92123401881d7031e23549718ed108223a3c3578f910e823b320bfce1303ae00c40c780d71c8e2354971835100023ae40bf8ec9084a538476884110e961d047478ed71d9a1abc1d4c7f702a105fe0eb8031031e035c72388d525c61d1c7688ad91d1e0a740bf435187520d42212c4e309fa261c7624411847e575a1d4c0011d720ea42f4859d08824dd21d4ce1305620ea40ef81c51d923a3c66b8490875300c40c788d525c612441cdc23104de099c76895bd1d1d0d56354839a8357089c76640b783560acc05b423b8ad208ea166c49915bd06ae0d58781016e000475c85fb0bf217a42ce8435088210ec760838f1dae210c9ba8ebd104615b42b7835706ba0b2c75b83630f2506ae76a80011d7206462fd85e927b902de0008eb91d6602dc0c882e51da906467598683016e000475c8191059a0b8c0ec81c103ae3adc7328ec91d1e384c3b8803501da086c9a782ff256d064634180011d72064446d88c105c6399401a81ab059a3ada0d5ceb905c639944cb8ed7087a0fac0ba9654816f02dc76481d911b102de05b8e8f0382236205bcebd00023ae446c81d71c26086c18c8ec108225b5a000c0011d1e02dc1aa81aa873715b42b5868728790d567598187069e391c0708c6e869f035c06f8e131d8e088e01d8061132106ae05b8eb300023a3c0c381ab06f2384a0d5cec9016e06ac75940b780023a3c0c3856d0ad602dc76886b112fa384c01881db0c82103411186e50cde19c4343868f24ba3b2476a88db0fa6244409483548447190420680011d1e02dc768897d1c26076c01883a9031e236c4888223069e107a111c22300023a3c05b8ed112fa384c01881db0c823af40c788db0f2a246c4888ecd081a10942b6856f1d9210cc76285631daa1f4c41395d107363ada2b1c5690b3a4e5c02384fd11325072219c0011d1e02dc768897d1c2600c40ed818f11ba4d6c766867d1d8e2b642484425816e3b441d48734869f0bfc1a740b787520ac405b843302aa000474784391d82055c2b18e46816f10cc38d83a900023a3c2fb85a71dae212c76084250bba335c4ec8e470a5e384c0ed8129016d17762ee8ed6869f04a41a74433886619061d482b0884b0ea41118ebd00023a3c21286410c921abcb028e1303b631b43958c928c93215c19c85a90b3a3b2440287d50f9e3532320c71b00023a3c2fb85a70a5e335c2eec7431d9110ce2198ec107521c942ce85e908724dd476b8867055510ce38d83a9044617ec2fc85ab07920e3c0b0843307be56040008e8f0bee169c297856381225342219c72517e90ea60008e8f04ca099c7608e4702ae000474785fb04ca0ea415385ab04ce059c2d385f704d214bc2198be8887f1304992443380023a3c13487231da10ea61118ebd00023a3c1328ec1081e17ec2d5826702ce391c2d385f704d214bc76881570e46309a111c0011d1e0ea4a298e1303b6158c11185fb0b5617a42ce843f08664dd40b095788ac7099c248c0d51c8d118e76a83390b52167476488030fa6127a1d4ceb30752038470943a99d660004747818706f32d5406d8e468477123424c849b1d8a55ec76341ab80023a3c3a380d71da20a04723400b8932328a000c569035608ec46d891b000215b42b7800b05fe0c0c75b82cb06c20de475e842307310d4670980e11d65048672380d51c25002e11d88d5060e4b8c00081c302423af41d4800b1c26014cad981a50d463b441a88e47047a118a1a8c35108c73acc219822384460aba1a8d3111c260aee0728ec680170ea41a88eb308c6069c0d286490016015415d8e471d6e062c5aa4463847a08fc7238ed100ba53f429180e71d8d0ea611881a7034a1a8c02a8ed10506391a1a8c43304460aa4118826d034e1a8c768412184760ea4762803911b624440e18395084612441a8834f1cca04a409581210086384c2fd85ab0bd216742318ec9206a02140af84c10c7255e2231c8dd26b6235497183390ac6186c3e6804f00b6015403f89331c8e12349478b5508c256ac2314491884612421d4c8df12ce237445a81c30ad2011c2ee8ec707523b24aa796751c2612340188053025201ea2eec0470ad2321c27e8ec9272e11bc3508ed5091a1f4c36343a98ad20e8645783058ea23b3211dc1c3032215a40d540018ad200040d5c6850cfe3b144578ecc8003000447188d703860642000cec1060a070c2b4823b060e2354000861b03563b2432093cd007200c4762954f1c2500060e185690002014c9e692cf1c261a14764954f1d8908ee7608305038617ec2fc85f70bd208ec0d395b30462094c7098e470bba421211dcbc51d7a3b0418281c30c9208ec75b82bb260a002c1ef81a484773b0418285a9067216ac0d08335038615b42b7818b05960e841d48ccb034a08c411d82af1d65) (ReplayFast.packedGroup 6 0x219c5e547958586028c300843924ce53b4a9d81190f1f1f3c729460185860ed400782a7014e028c41f8619093e027c10f878f0c0218f431c84390f291e3e09b962102be10e46aa46018c3204dc0a9810301f220fc47382910faa10e44429267023253f42ab8601005a062c32c866b0f1d1f562988619026e054c07c8447168e0f2423f855b0186180401694bf1499180657c8a57149e4b7c52842e3968e156a161d579107e127c30c82e3054e1ee416180f902161804a218911014e31e441f849f10c231aa300cc7502d22f6c4cd8bd485870b8cabc83b50c3220fc24f800f054e0a44a9f80a702a6244410f82270c020bd417e82c31486259c63787d513b24ce44e9899918d62c045e84c6b82d231ac59a4c6f92ce244424f86192a362d1c31e87b5010a14c457f87d50e4a52fc81f91f102522cca521c88514850b8eabc82a705c620fc30c849f0f7231bca9f908b014e03e41138c7902d231d4442961e98f32c3c5ea8bd110c2414434f8bcf17b6221431d4c75967e266c59c4c6f876a003c153840b088e221442b883f093e186405182e3043e029c4ec8c6f01f2042c34f964518d62f52637c2f519ee054c00f8f748fab1f545e34c6b8c5a20fc084849e98d332240bb8b2e979716f4a4f4bc593261d9a595c13d15bf2054acc49d990ae32b45ed8171021232fc443849e938b32a40bb8b3493232cb40bb8c7e92cf216c4308cc09267218463a4911979631aa44cc17718fe32a465f961910471c9479b87d3a65638b23e7c7cf13c11f36430886719791496113961e801f10d422082a706ba0d5c3e6800f05c6127c3e985250fab05a459547d3aaf22d1c36a86d7245d1496abc80b120ea530459496d085c7577c1718c68801f0a9c220843506ae1f341ae800f0672127c3dc87d313c2278c5958b2d0e4a0f9479b923513a21cd44b092e91666029c93380a32c422d1ca7085252a1d1f4e1ab87cd086a110415380a724ce028cb1085a5285a54ec0bb80ab1012296405e93548f9f05dc52c47cd86ba218424f47958b4a499a196c2bf035e0cb23c9c79303b607848644793a2f2075c8694763816a4e42363c6392d5218f233ed68126561d8a338c5550c2a18f2324c60f1016217c1a587b90f164e3ca3546419ebe19040bb864582d230aa320c1751ebd186e24892b9068e0cec5bc45dd8c4a0eb22e9c11b07fe506a2e3c13726aa4f9c87b456b84f60174291856381320332248c49116624ae459e4491892231ec1a28c9889230cf495c8c8088db148c2ad44638cf2077c92e42418ca2090221ec5d308e510ee30b903686370c6c2dc44338d1a1b3a212c5d9098d0e862e394b30b7a170c5df439b845e265a1bcd1fb237a0dbc8ad434f869e3eda1a8c64510510d3e89381df215d0c2e74f807885df1bfc4e28ef285db0ff4a0d42e582460402171c3e7178d048611f812085c31a2c236423b896a4ed211cc8271ee508a61918126837f148cb3d41a7863209f4b1341278d6209fc0df41218d46069a05bc8271c49002e11c95a880030004736800b016e3acc0c283788017002c0008e6d02420b8475c412184523b2470980011cda002c19c82ed1cca049c2ce85690b520bbc76a88030fa62eec2bb8ec50242230a114c0011cda08a4005c0b71d66000473681850bf217a475e81ab05e60b6c1738ed5001608ac0cd8ecd108e209c18582e31c2608ec76486af057a0a0421942e38016000473681ab05ce3ae475e80b71d6610842f485f905e608ac4238ed51d9a209c1a782db061617ec1c882e513b23b240f184628017000473681ab05ce3ae417982e300150d3e05b8eb3000239b40c28c9b03c607240f08ec91d1e384c5aa834f1c8d08ee70980b71d66000473686b903ca08ec0908ca486173adc75c80b71d6616a42d58e8f06660724ac142e59d6e3ae42d485ab1d820cc418083631afd0b8e05b8eb3000239b419b88d903c63b2215dc1c9060631ea090c5690b4e167426584cd09fa48ca05bc0011cda087c0008e6d0ede02dc76a81210017000473680491daa384c2d385a90b3a4b1c17388b11d8a3ae43468ec91006132c3e981e7001504860008e6d02424b9476441219cca000473692c71d8a15dc2d3859d016e1ae42658e131d8a12642b48123173d02de0008e6d0bf217a409082f31daa02dc16082ed0d263af44238ecd104e201a090c0011cda087c73281211d72000473685690b5216741608337258e1a5c7648ec51daa200c2bb87d319720744a298e8e8243000473682e91daa0b9c73280b705824b1c34982e1059e3b147668ebd1d6e209c45140b78002087c73640018bf617e40008eb902420aec76480b71cca0b8c1688eb707220b94b4f94531c8e3a3c0e386a100aa3ccc46a92e30c3606a417f830b04623b0421a840285cb02dc7328121007a0b9481a8e4685cb036c75940b7816e3b5407c80011d720b940d54305808257aa05bc03505763b2433c934f11aa4b8c1828ec5016e3a3c15d8ec90d42071c0008eb906a2391c02a962503523acc11882532cca3b021a8c12100820aec764856900ba020425a83a11d8d02de2b5856f024201040c38061005a027c05b4305806a0aec7648679269e23749ad835102410aee09080011d7215a4aa78ec500721a141828e6505760b9476a934f11ba4d6c1a8c17f120d0c1609085692a9e3b143428039016e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x357a769c29d17fd2fc67698ecb164630746278ed517e2303276acdbd0d822f5a769cecb1322307461e8c4f2582274c4cc8bed17fe1c94627854b053a4e64007918e9d973b2c084948e9a1f343c2254ed18d82003a766c7171d16485a765c16917553b262ae8df30a82482a763d2031d8b2c74590845b16353b0e61b845b18993b060ba8b1c9d7f05a45c74ebd9bca156c9054eb79342480a417c611105d305661286ff185d2c0e75b8ebd079e2c0c60a4ebd991e2c6275bc3d7191e0f845be4eab8dae484a652ceab194a463c30c8b470c7a4dd42eb8ebd20fe484c3a38eb69d7b18645a3863d242e463c3a08eb7a43611b406d9070994b3aac65295c5242d329630c93750bae16942d1951b168e507c901863d1d6e3af410f86ff1e9a3d3c0429671202631bc909849919493af67a68f4f2ce250d49094ebb968e3adc30080851d73463c07090129d6f02ec37f8b4b02d22f9a300c601168e20fc04286d5043e31ba755ceab2b8a463c759c2a32af13aae32092171d2a3a2a4d4cf0f13513a56abc8e95231e0a9c4c891fb086a0aac392921b043e3a7e8e890e9267a076c4be90129d2b039c06d874124163a3e83894e124353a2e40386ff1a113a26610937d182126864d08c249467203c9cf89cf14653a1e6d58daf0f1636c2736c1cb2171359e3918d669cd70f94a064e659112111a731c3e91a0d349e3918d26991f01d40398c8e8b2714d42c94e5f8e4a1c8c6a34e5393a224244cf493b874624ea728c3df07ca35ea723c2972c5524ee1f684428e571cac29b80b5252114ce35f85c90a9e1ee4426853308f2252449d80d7094133661fb85e1018e542a50fca1f1705318eaac9318965f1ee4a33931320f90bb60a182ec94db071473845398a72252635f894890570cfcafd45098f161afc2a78c6308b2142437c882a85431b041508a6c92931c8c3b489931292240c66c4b0380ea01dc597432f8c1e0cba39cc0370e71137e5e584de87870f0c581461b881a186a678c5c119e12bce2d58af29c8321a4b3b44638062118a643c047190d38ee43694489c3b218497c4871aba63dc2197c871065d333e3148cce9c27205472049c3938621020c6c0710319383e0c4945c9bf30cfc1a58b1487274d541c94df78c521f1caf74d558a4216e2539c45508ae29ca19ec33d1aa937d604290128727050c1fe839305d937a61e993f49bcf15a4ae589a29b97552c1cd4d378a5201e219ec33d068e31fa2f1c6ff1a6d14662f185189ac7358c17b41ff83fe07f4337802d0f8e570a581c7af160536ce1e983cf1af5363e90290e1038e44923fec5a50b6e1ff26bec3d5079e34f26b8cc1508b6305a5e2c5410e4627945e24d6faaee4ad26b5c735019e41626b1d35705e9065e062958a80db16e40cb806c9abb1a2c368495787fe59fa386c11d13720514aa3457d92ae15f2251c6c309451c1e38687069a7f116c61a43d19aba35f41e88d3e9abb0f341e58d2e9ab313dc27f86029aab2ddc19d8b3a9aa34b1456b4d41a24e1d3c8944d378a8e1d9a0a0c141018600b2566c72b0a6e49bc559453b8e4e02d429d43b18f722b3216ec3b105b9164e40785929a4f14d4a6f4d198a9e14cc49d85cd00ea4b32689c1c121c1343e22382a70815341e36095f085bb0b7493e4cff99a6310a673d3f11c59334e3dc86ff1016216c6734ccb8e461c946b24ca787ee031c89c45458a8a001a289c7bd0a2530eea83855c975317ac2fe8842909b1c8c4264aeb8a9e5192574c3df297d22562a788948d2f1a3434b880294e714bc03c4887816a4162196c88306b65bd216ec2dd045d0c46441962e85c70b8c6fa817717510b8e171885714e630ec5758ae91996372c4438df7119a5a4c5d48d8f1b6636f43608ca685c70b8c6658dca85c72ea45398c3b065a37e442d82e32d6218fc31e8df70b4a17542f792971bce24bc6d986bf1b7a363a171ca7318760c446ae847f2272031c1714311865a37e45398c3b10b62ea467f8311227236cc1fa94051b1e27444848cd299ff29cc61d872504620cb46fc885b262233fc6d9871907e2363c1f2923499ff29cc61d832d1bf2216c392823126222ea4a0283df13a248d448483f51b1e334eb008ca6865b0cb45398c3a865b0cb46698ba906960d146e58d8f110a58ba669c8610f722ea46698de70baa3f2c0ba8dca99a71afc2a7807525d205d445591e31b9529ce0b48ba8865b19346fb42d787f20eac1ac80f7065a29cc16b8e2a999705d45d44ca38c2e5aca64cc27d19f931ee0e38fb498f302741c14a3387c228ca41bc09d0c05164e41b84d30b2628f24edd6c113b531d60c4818b07de0e22637d01321d2077c9094c6b8f7654823e4c7750f9131a640a839098cf03cc08f4bcb88aa115c293807896030b149834af998ce30341ee8c1c949b0d74a3043a7874e39aa521d03b16fd26464c8959507be2ffa4ecc23d21f927162b496ac9323565460e4911a8324a6244cc7bf100120262a195028fab219ca8947cf8b8a18c23cac6e526e10cc62d585a906611e3e0078442876b003c46c42c38aaa18f208ac075179d003e161813701461804007815f02320454a9d878e801f18043e780a32a76027c16183b5001e1e54223847f07920e9405588cd11ce029c1538291138a31a44c882270faa2cec44c8ee50b8e127c43088088fab152c0bb86091672) (q (ReplayFast.packedGroup 6 0xa4437c862d1e9a3d3c29888f70ac21574ae28241091a1204103862500f6484c076871b0dca4feca8e9203099616ec398823104d244bc1668767042354dca8940eda02600c424684811e9e3d3410395c50c4a01ec909822701da1a3ca8e921d1086480c2fe9507012202a402190a528b250cc33a40edab8a18941138f4d1e9e1c544c481372af101ee1138f4d1e9e1a1c9fd80f52436262426e814919ae429489795a50246014cade821100f5002e005804504560cf48c7400ba026463c45b9013231e18b4005921301ae1d1c747400ba1d2463c64392030d0a18b42b0848d0a62075c37c955d213a261c46a86071c6e4b8c96e896f01ae250c83884f129c2135c90d800b0822456c89782730e01004602b8011007603b4256821f0de7005405444ad895a43a2300c3210b7112b690b862d00a200eca00915b2dca484c2b084b524061bcc45a4081ad96020425684bf25d903b690b918f0022015c07686010e3d29be06f907092d71ac413a80588e3f463c328c0e72415180626081278ea6484a076c96b00a315449054011a026049c0228601043e4b9c9098a6f03a6079c3b792c7116244bc8e8921d240619445f182cf05ce113c019871f22b646f485290710302022c076867500a20042537c21f11b118063008056946f485c9098753231d18068c79013242e22dc8c79013146e18b4a7087412435049e80980570c02049a51bc0d720e122de072920a8c03485c87490130c5a154490588f70c02321c45b921292d718b42b048f7a1d2404c7a68f4f18de07140ed912f23a215742b086af29a62bcc24085b90fd20c8484f4601a406482c31690130ac212343009213241618b445bc0d520e2538445ac73b243518060be88dd116a00c445b912f19ae180245bc05302ee01ea160c69304420b02379d4e112fa41c4897824f838e082e32388d502f9081e10a824f27a6547c1038a230415118624984608a171aa49ca40b9a02643a463781c50d0e4b5489740578172142c02b46a785b64292300c0d520e1142e7a68f4f0a1618049e98717242e29bc35382b3053e463a353cc752d263aea300c6010a1607dc1188361044e456c90b896b11e64b0c5a380852026087c874867f00624d3a285cf4d1e9e142c15693d3231e1c5c14f921716923aea285c50b0c03463c5a38a368a171804158433da02602a406b809120e1055e69f8b1a8173015c0ab86a7067a35c4379850b02aa0d8411883fd018e07dc94a907122b60464b0b808b014623dc45b80b900a201f480946f3856213bc8c746a7867a23341f883a5169247ecae9926729da53cc00782a71ae2046405e835d2916028c360802d255a484a02dc6a700b606a2236cdcd1bb6116c6e1415780ae11b48c7815709df0a941518c9682af11b4724815688db0cf40ab82a70c81055e0ab846d231e4e2c14e8d4a88db0ac40abc33d02ae463c76981692b8d055e007846d23f6111c0ab9071288a40d480984ef06b63b2c0398b2289df527427783e517fd055e0ab8bff049a084c8ad446d87da0aaca4e87250346486cb74912e867b3d347a793d31d99049e070918e821f005462a4057821e3d3409b8057285a5b4430c85a50baa054c933815f00864f6475e846d2026031c6678127067a03846af445181ee00b219ec8cd08fe589cad241278de658ea02bcd71021e1144b2c80572416049c19e938b1abd11460938057241635f406380dd20e10cf62a58dcc80af049c09b8561091a12046b380c72cb2015c0b183c9067a05d45c38b77205a4df202bc0c72cb241c4118850b1e9637346d68d87172a4df43de83dd0222273c4e8884912c224247ac8de10c4a57cc6ed85c312ba015c2288ddf0f4e325c42182a30bfa463c35dccdb0a5d11460888345114a41f418986bb08a1359e09381371afa046c0af8d6729c21c9490d4d7d880647ec6be8e511a95359e6a5817516c9357e158918e841f1c946b341279ae2233409b85e1024e482c2c5854b1b6a3b546c88d5f280a037407189d1231e41c48098909017a00ec0549601001d049e09b85e1119a049c8fd8e511be9049e23f87252436148c838815f0232049c8978249047a456c8c7951f041e10d474f800e9beb34f41ee8d2c9ae31574905854b1d9134feaec8ba2994b2e3403b8b3097e3045458d8077161d04560398114946f036c07090712652404a498d5e1093d04ae03b8ba0821f329408786410c9a32940878641025605bc0b488e0825724c430b89ab2a3618ec09585bb1e3e480c5f88c33069628da619cc3f1a7e312a5f8cd71183528de1e7880f0dae4e02498c6172a3618ec78f8eb691c32e3c0848b968257185ca8d863b1e3e3b1a087cca5021e1934652810f025605a45a3942d0b9e507c90186d5242650d40848bbb08b62e8a365cb5f02122d9a095cb47285a173ca0f9203194604ac8e88ec5025237d2095d42d168e534c755410f994a526c5f8810f06ee04aca4e937d13a626640b4858b0dc504ae60e8c3d025630321bbc3f306b6111a095ca3714724df44e9899906ba1b2c37185431865043e5f8899123f6102cb07835b23a2112c155812b0522526c4078725280a04c490d89cf13a62754470899908ea0ddc498810f02520564809824912fa44ba498c58b16a23a543b3412b9646307461e8c49024a04aca0289cf251e52c479a8781186617644984ed5853a) (ReplayFast.packedGroup 6 0x216c4348b9880b345c422281d104fe4412008c01117de002c2278011861e002c00880592312135c20d4059ac8e0e6c0fa8058866f07147ec40598736462402c86a908350c3e008800b061e0cdc420850b0f461894b0f839b108a14540c48811095a1bb4354898d0e5e35bc71f450b8c4a2114376961f1b960e6c13c851510821124b2384ad0d521cbc6b79274899f133c0e081cd21c5133e85781d9224d12be97288b106ba1ea40a3430f801612bc454830e895f004400584af099e12b426bc68d113d133e1cd86f104ea133c30c84ad0d521b5495a872e899f1d5c3e690e5038244a2257caff113e12b63ab875d241912862c3923288e318acb5f4237a6aa33ea0b3d35502cd08ce11b904d0466411a230c283089108de11b89d883eb09e42244089811207d2228c17d2bca48021c3c3870efa0b2a227cee11c81106e3a79186861f39041ae830e876b26e41994065819601949794373892e48ca19ecb4701090cde3c6884105e64c32187c44b1c81019603280ca841308248088f9711463fa2186cd031cce35d2004d2dd001108f641088a2841340344109010835f06bc228420781c234a2040c061007602020facf8d01be40220f8c1f11f4a079487141f183b2075c805405399ca075c0e08fb68023002c0088052835312342ad41a581ce481a008c0110015060606d906c817302e48c240ed814e265a072c48d08e10366072920681730364829408981ca035c8344053a3161cf48c4405181aa414a008c7570e964852005c0890b5e014c008808900163d347a790e900a23a7c05c901312fa44bc0e392130d0e16b47cc8f2709861fa42dc80d180765b2a05cd0e90dca01c40e28c6f017244bc3548cd7250e1cca028c08900a60044005818120260144076915b12fa44bc87484f9035241c40f892130d42069466480d083e31b9434386a90b5a14a439741a9844e09bc156418180a2038c90540ed8112014c00882630e010146028808980a6004400592170112484c33984e3028a456c0c086dd035243a410f81f10ede4b1c90e9203089e07d4809897d225e1a8407641f5a58e480c0e981e70cee44bc8e88929156e0b9c1678307214a46f41bc837283e306a4874821f028a456c36e84e303e2404c4be912f0d420ab410f92c724061dbc90e897d225e05148ad82312d7209b4838808b01a2238c16a892b03ea133c353837883e306a4874821f040e44bc0f8814522b6138c27e9203059a0924b3e9070840f09a415641a98352404c4be912f038e25f489786a1028a456c36e864320e209bc02e94fd0a4607c63a8920a8353138c23188dd26b619dc901875109fa482a044c0530022022489786a9242e4b9c874814522b61b740d481c520265ae4838897f11e6081c01c81f083534b9c874814522b61aa40d490710c8e23542b3817d2026081e90184bb1ab906a613783b50561051613186f1028902260298011001609a405382ac80a702242d78052834b19e427185010a0a482c901803908c1014e90d80532426022400585010e8a482a029d0e9034a022490d80110016138c3438209225e06a4ad285010a0a141c905920300a6404c2d692eb040a4cf4b5c90710a1a18f410340538d0a00e40e28053092a3334acb420999ae41c4280920b01b2514c80942078aa232c2102c2ad05665ae421a828e835302240d2800b1e9a3d3c37581a9204107c6961954283534d1444d41a58112089c00840ed83a2474417382cf01da4292044d21b242e022439d9212828b084ca2b408980224b9c04440eda37a133c3b8864e8113485c90d8089202607b439f920a811343a433f921b002202248ad80ed225e569402981c50d4629c40d440ed806219fc66b850f20e102260088213011244bc0e288d88113025400882130016097446c8205083e076c8e88319062e33e2008c0890b5e0042044d0e9231e022490981d901da482c008800b09c60512044d0e900160044044918f034a44bc0e084e30a0a480c4c3848d1f31069635486e51f320a04943872e824f141c27c889b07061c0401d8127206a0a32093c68703121c04030821b2cf2049a044c0110b5e03b49058011231e002c27190e90112484c0ec81458a0a2a249014089a1d203b4905918f011229ba093c03b113605145514089a31e486c0088eb90016138c093912f038214140d2920322b6261c2468088834b087446c412781da2f2c0088eb91e9a3d3c10d86af030e1a1c01d8091265226e4257841a81db0144008407b842e082201fc03f206900460088a3680af00fc73740119d72015c008833680b713042854057a31e194490b918f1d72002c27184fd2406049c8748039242e463c35c8223225e0704491898713b623542df92e30e82486ca55853100e23d2c04a856b20e208f402a962500b6069435284a1126e256c187830d23f62ac48de40518a02002a008c0a70017015c0088051044e043c00540518b5e002c03d80508113529c46a92dd121a4ca4838407ba1d2463c01d86f90c5a14c4b72921303b207c4acd80a922b60224048807b20e2486c11b93fb0ac21c5ca8e848d01d907c631696e52426076429886f9043a456c03d921b29c21584838848d096a08dc04580eda406529c84e898711aa181c71b92dd12de07c44a186e109e101eeb7287472425002e2d7800b2416038c809400ba02643a4018800b044e))) (q (ReplayFast.packedGroup 6 0x43a093d647040e0044343810f0836197c17082b32c261a1c3758715053e3b8c09342078dc2081c029844f0022043cb0c84458d0e1bac44d821d1226205438a84450c42193a370c20700a60b82356c6691c7d19469c3935c883739043758189086638fa103c44f00221a1c08786eb03120854aad80f50e2629cc219866f0d921ab437082070022043c1b7c215055a106c12f836f0ca11b8608780110dd6113c10a86870e2603d431082e10d4e1fc442188151305113e22780530f99113e008810f042a1bac07a8501089e1f32352c6a523161d0c8c346a58e961d7490746758cea449c0f191128ceb07240e691ca8c5f21845df410f821e16b62d780108a0f219c86c44ad8eb61d24907430f98760c3c2f585fd123d10ce3cb89c2861f1c54102c6e91875043e219810f040a0c3c352829d061d0816377810f040910ce0878011044e0ab437782058f9a0d74377810f046208121b7c5510a82152c2a78cb11952154c6504205888e11fcabc410f821e014c01d83372c260044b65836f040a10cc2568e9b038239e2102c33700a6584c91c91db040a133c5aa8e4f01be3b8a1b7c6ef021e112a102c1510daa130ca56410f8dde00441138733021e571481085010cb6054433a841a821f004411387330d0e1bbc38f841b040a5ae42d68a7306de14b4370862f021e141c38180850bb21b243be854115ed1df62c49684821f089c0874733869e081411e471f844e4e0c280844f0ceb0814b5c86e101ba411c82181c320bd113e22787490ce91bbe17084f500a61bbc37696468ddf017472e823306551bb619b8053007610fc26786ab8ec210ce19b80532c263b8c88290c3095a10ca352d105227a092c8c544cfa30a344c8924337899e4414a95918680a70cdc02991048553089c15446778b124ee2328d1f510964822195c8690655191e323904685c321a4170436f8d0e16b41b7464f8fe2210a27ac011044e0aca1b7d6e50982081e27a836e83e31abca9140b983e2430c7ec81df230d022604480b91fb101466a9820700a11456246856089af038c90344bd8d52148c95244af80be2702119c233220111463f087ef08a112b63f487fb2d9611469cd80848867070c0e09170866f014c19b90c286df14bc2af432b90ce352a180c30106de35e2126c24d061f219c63942e190ce325a12cc6af0865082640285d9010903b6433885b178101b6430886710b63822008c00b01da08240368011043e0ab2104c01100da08241348267008a087c00580a9012e30ec327420980da0114008821f25ce002c3b78d23056612bc3e693a51a82082412c81d1039e402a12cd1cd0e9e472a036c4d7061e0964358801112fa14542ae86290ac21a942068e0d03760bfc035832b0f9659241ad87c300da327c4028e791c4a3c6417081db26ca1142195c6b1095a00444be800b0d62383457f89670d9e0c861ab850c84b3135c00885150aba18a42b086a5061e061c00582ad013e028c33b8c3b14e617ac2fb85fd108a514c12c964921da26e43e1806c84b30c344b383210a1a599412c43218d5e3dfc20f84bd029a01ac036832106560bda26bc0110a2a15742b084810d4a0c3c153826904ce30ec51184d68a2b1a94187800b00221c7c327865119ae145233bd627119a5342256c6250ced0c3e00886a5061e12b435586ed0ac213044108c5a8ddb0044005835d001e1b843aa90e52252070c8e646e1a39e4722355c6a5002212b400786a508360c3a33bc8450dda1cc228ac6a90e6a1cc457f86ef27762632256c733055a004220dc35d0d4d0c3e352800b00220c3c28a871f061a106c15696e5042619dca7084ad049919de33b800e8a2b002c399864f2d1e1942227c44f201112b621a877c88370ab41098514861f004400586a50c4a211440984ad10821e34187961f130617f42f985f9083624cc35593dd04791aae00596e528be227c33b44ad8c9e19443549522883715742b0848100160ab428a809f014612f4a2f9239029a4ab444f86ab0dc230ea187c00b054e348c187841b0f990c3e153964d2c9615742b084810c4a0c3c51184ac8a2b0ab405188210f9a14541264821886a08f4007477d8d4e003a399c0110d4a002c38fc2a7132d1b86238936a8dbb153c54946a58016390477086a48d4f1a9cb7591128d4f1a9c0e291dd21991a9e7d281c31fe51a96b23800a8cef19d439e90e5225207148064675a256439c0e2900e8ca31944903874f240919463aa875b2419193e32792090e7a481a327c7490eaa48522b1c0392a31143e033856287370d7411ec39b047a472c0e190e2889f43840e2912484b3113c907906b04b247da167c2cf23fe126c803424d849a143a167c493092a402a0a3c359028d082696382e7059e0822323d06b038e410a129d20521c2077c804424d849a411c123904c849b094c12690fc8a2b40d41a7450fa0ce44841249154847b08f41cd450d8a1a438c7d281e72199143628681db03ba402a286d1cb03be3fca285c0d501ba001a20dd3a5069d08f60e881c72199082620d82090a16074c9069211214208f48dc450ba25244b4848823d2221113e22781df201e3e3412c9004889f439c821825921b90d3e1a7844f038e074c7d244d78bd617fc256d3330151113e871900b038a449a20dd1ff200e074c891439ba24e42bc0ee9112861f2044a2f883083eb) (q (ReplayFast.packedGroup 6 0xd0464845898d7e1f422bec131146511862288b7d101e11822a9cb2702122eba294c97b06823622284cb7d26fa2db2283d35524cd13d613882732c410f861f083df17ed133e58c83e716d912b671080e11dbd118658c8b8d172211840598599109911865be8b1902621182243cbcd02d22cc2230cb19171a2e443918900884b225c212432f876e0cbc187445196fa0f8458c441b88362c92227c54f0d7e01d445592e88533172414c4445a9da2442212cf49180d106e1f08b888737183c284437b80e63fd218fc31f27f10cbe154881d081a222c15488570736175ca5c841b02ea103430c881d0d8e14c42c383ab0782202c5a283cf015e2d3c5a685bf08f215943918a8d0ec627444e9837b129a1ef428b832f12b9106e1e08f7687370aa442b83c1072a05d47bb8b4b10160dbc4de8903040623bc1bdcb431f022d021bbc16f16390dbe37f882e866f1504b20432f821a2f7218dc31d06350c8622c8eb11d850c7e75884fd06110c3e1e083ea859f05d41e08b5285830b041678b4f122a0dec1e4968710550b3e1718c8b17010b065a787b905820dec5218a2085830b8c1978b80856705d45a742a9878202ea14fc29f079e2454121429f962e192460d42538c220b8a126c175163d090e0ba8b20848317043c5860f0af908ce4bd8490842b238458c420982ea3e3a0f8c61924ce169431c41a78c324c0c31c410f82ea05bc587409b82ea05bc59240898a5a14ac2d085eb0c71016603980771745002e005801180b202240d382670562016404481a703e2099cb0286b52bfa25f4008809b2cb6149c2ff892e8137099c06794d10136149a008c0590112069c0f88267021e01b400882ad0e1e1f3403395fd042a58141608cd70aba158425f8df706ae082210ac11b288a01f2104cf3d1cf2077478c41f180b2069c044801104ce0aa40f885ad00b202240d3826719ae589c1b7806c83e316b404481a700b2099c66b962703e20c843e641f180b2069c0448cd71499069e0d396b90111069e02c80890412019c7bf81a7002216bc0f84209834e39040d3964704121f0c02c81b1002216bc0d3818705c202e412186870da2176410a831f0fe24e24328421580b208240d880110b5e069c17080b90d0e1b442ec87c3030e20043cb8e3f0e0a265a104c0110b5e016404481a700ce39a40f8c0b905c1069e02c80890896069c22441bd859e0a7a087d6050d6601847bf95fd06b60822044c05928a60224008911d00a1022600881f1044e0acc02c945303e202240878011054e1c5c28085af00b209a41299618821f07c402c8269011200442d7810f0f9a06f42808252837b07c404480110b5e043c3e6850d054e01641ab82411a4606f2102c31f0c0107c602c945300a1043e526808980221a1c02c86af030e1b440a885d9011209a4539810f05663904382821524e21efc11986770ada0c5c126410f802201643578151040a004404482a703e21c5c02c86af02a21a1c368810f0a0a10941bb802e821f004404482a703e2043a102c377043507c602c808904d21abc00882a7030e29cc0a8843324e6348c1bb8e688113004402c86af02a2061c0f882051c820c3ca298088861f29cc280830f18761c1419b42058d5e054434386d10bb2061c37283552b3a1cbc35687bf1c824e74579823283e3004402c86af02a240c410d808900b2004434386af02a240c41cd81f10a02081438841f18d5e0544818839b1cd2008c28084451a4607c4145439b9cd2008c35781510d0e1b442ec81870dca0d54ace87bf2cd10dbe1ad850d2c31094e2568252866f16245d441f18e0a1c2c0c386af0da207c411992710cee17643df83190ada09362f396688467061c35780f58da2176407a42158f7e162411942078c4a04e4301410f8a021c5a07ac589113101661038059042a03d4008824d002256b4087429fa40a402424c91fc849b11843ca420780b2085410385ad05c2014c02e86ec821f043c3b0875b230d08ce9c3877f24e1043e8c2875d24090166103824d021e0a7c0088337021e093410a820701ea0d745268059157208cc2834337821e093410a8207066e0a7e5269618821f004407a86e5040e0854ace86a90e5e3e6424092870d0e1c4402886872dca043c29485eb0bee17f433b884300325b2c228424d842a0044170829f002216bc00880f50dca1aa43978f99250e0b8410a820700a65b94267803b0d55085607a80110dca085413787310e6a121c988836f040e0ac4156841b049a0d3c007424d810a40d42ec80410989085600880f50dca081c1b784f508360e6c227821510420a9c126444f8022081c1b784f501ea1b9420d839b055a336cabc441b8d260884526871286df004407a86e50d0e1e543548f990e5e154c11393fa840f004407a8f270f9a081c14fc5af066d081e3e68f27044e0ab413785af069e00ec32380dd1b1e140437940598cea01648c3410f88aa115c69b40f581ea1a940878011042a1bac20d829f00da081c389429f8b5a004408782150836556c53980f50dd6062444d829f0e1214043108c5f089e0dbc3df85892ae20212227c7cd095a363a20dc10f00220854159429f8e2a1a3c930420786ba5a0a093c6251cc103d600885af0022043c07a8e7b024d03d6093810f0022085437580f50d0e1c4c44d89130c42317c09e93dd088d049e0088127043a) (ReplayFast.packedGroup 6 0x6dc30c885f014e0e8c09e815301f205a43624899836e186442f80a7074604f40a980f90d8a0ce41ab85c302d23044601807302225804a2a812c8d8b20fc3168553175e2f0c42b8b472a362e943628bbc90bf06dc44c88b706ae217a47bc2a31201217e053883f0c5a422c171947d10b204245fe885f181522de44c81b7014e20fc316908b17760b8c59088b190b2042244cc35711320e8c0db8619027a054c07c883f067211340b48c0f18020e6c44b444d8f72113244cc357074606dc30c813d02a603e441f83390ae21184458899b16f121be41b8faf03823f0a41bcfe52ca6432a1adcaf5163d0c363139037106d06de1d1830d07e2574ca7394f3036e028c37641b786ba0c3446683f1036e4a5c43788e7116a028c32b866914b62a945078b0713de020c3da81a32d9601cc7e0430d916e0d7418683c906b6187c437833910e205a44224871989e31446788c48908b2efc5e08cf117710c361ae83570619188e5df8b2302122eaa186c35b0c4621bc422830d10de21c2186c86f06b60e8c63082b50bda0c341098448861b0ce442b8b230c46187c18683e911ee22646cf8cf11b35240636083e38dfe152c9b4435b90de0d6c1f680a7299a0d7442283e310e305a45ff8c4f12023142422d5e311c10f8e59180f906720c348458bc1177e216443883e31b3d0d6e1ab835a861b35cc1868e1086b70d6ca66835d1089213642689792bce243eb6589c100f9211607c80a710de0e8c19c908b05a20e24109844910ae2384a43884517fe313c480c85f18192116a4783e38f720424a3b82e286b721bc1f1835b17822c8c5df885910890f8e437833906ba422c5b28bc116462ddc5df8bb907c633c247bcdfd02123822470c93117ad21be43788b787de0e8c0fb85ed0f0a0b44a66486f90de22dc0bb8a17116922de0bb886f06ba233419c88e7116a27bc50589f307ca33c450948b581464a5c2da85ab0b4a4a9c1d183f12ba6027c238486f86ae05dc43788b382e22c9a437c35d02ee22ca1bfc60b10de0dfc83e48b1916a53244588b3c916b2c8459c887116c522ce19c9545115605c458748ab90ba22ac458cb2510e22d9a455c85d02e22c4c845887107ca33c459048a38f72202c42c878b275a51aa44cc11307ce51bc62e4897ac020f94a3c940c90e3044c7298c5c90cb2c541f28b1290bf58041f2890913a24ce2426d5fd2c79212e0b8949c908b04240538baa907b2184627439b90c20e6a064c0c9107920be40a8f2a877321e459242ad8f4e3b941ae82fd07720884156470990a250343928bf288670edc580419f831606143844017833e10cc00b482b85460a7463648218cbe19943988bca9033224492444a380ee128a400c725296d1aae3558f368ff70f2407c869e8fdf0f2434f47e9a4520d948b447e18fee25e23e8c18b030a0bda17cc2cb05f111161fb84448f830edc1798e548f131cec8d04783831619640c2866b0f6a0bda390c7c127551c765598c570e421c743c4878325791e6e1fd8143076e1d6c67982bf28b51e565bc83d916cd1e4629a89e880830104b6445bf8b7e4d8a3b9c3b723b1160e1db8cf68477273411d4529876e160a25ec8670ee50d1e1a3852884832164120427b84f612f2103c56f040d14e643085388ddf0a44377478d8cfe243a3bec3b72abd143e139850e8ebb220c526475b876e38aa399c5b115e50bee1db82fa85fb0edc17e42f7876e0bda17ac3b705e91c7e1db94d483ff06240ff419f876e067a2f8c3b70be11c5e1db8a9a8e130edc6b1467d90b619f2177c87505dd0be61db82f887570eac4384703876e4c7a379c0b515991bbe0d087908ddb031c03c94188dc32064a1c46db87ca2cba356c29d16d1178e43985e28d5726fc72341b7ac4e06dc08c92948d4b0edc221844906ba2222008c011231d193e42b801082d705ac61e43e1879e0f821e0c175170d0ede32783c1076e512c14f8b508c9f05ec3274693869a4c9a33bc6c11b79194684b91990aee46b2299c79b27911466a258b5089b705d45e043c58aca183c4af4395982250fc61b436f82ea2e8a197c17516350c3e22d8b8c859f216c1b742c390d237a214fc32f11520a7a160c1c71f850aa64348b96853f0edc18782cf075605d41e2832f0c32546c31d816f0cee0b0c1ca82a9053e0f04160448f90b6371a161c3b705851186430885b17850e6e42d8c528587185419788b3073619445cb832f14d2218424784db07660b0c23044db90c20cbc5348b8d1732202c29982c31721123e3dc886114d22e34b68942d026e15542d28161172233ec1e484790e4614cc055851887370f1430a832f11660a94328832f14d20e5433b848f0d26191c0b78615164a2c9c58f855509b626ec1cd8b208d2719dc152832f14d21504323816f12922c92323c16f1635123e328832f14d20e54b68942d026e191c2aa85a50b9e058467d83c9091e2ed45db89151761123e1ca83c90d2602ac33b82a50d4a0f0424746a588f214c47f284fd23361264391894e8d272e945d18915173d19de432885f178519d64308dc48ca305d418742c38c2a0cbc1614425ab9a1092129c60f04a5193e1db830e8c8f33d430045538aa62f0a310c85110a6202c40787bd1afd018e02f8063255d180630080232649180699294690026008402e82368bcf1b6c71345ad973222045cb45999b06)))) (q (q (ReplayFast.packedGroup 6 0x3f9406d8f92852f0d741dd81b706ae18ac46680a7026e0ee414b8619013e054c50388e70146040c17383d9197232ac6608a5d1902183c37f880b046e4d540a0885b0f7a3a3465943d98c32233433b42978772127c1dc82970dee382214bc06d06ae239c1dc83d9119a06dc224843508fe0fdc14b882f221e068c6cf817716f111260538253074223341dd81b708920a9c24e880d0f0a05dc6cf88971ae51e165df858b0f2a52ec4e543d986ae028c1dc88cd036e10dc2209621206a12743c282a300e605dc7ed8b07160a367c1ec84451ae51e165bc8a13142211143ca883716cd1bde0bb8bc2893b36e40bb8b8887730d5c09b80a7119a18ac1dd81b70772127430c809f02a61ee450380a302061bdc6418c8d14c232b42229355046e050443083dd18ee1cac65a46f78c3211acb6893750a62169493383c91a0e11fa24ec3b906ae029c0db849d11ce028c65d8cbf191a29845318cad0c0e11142a384eb18ed12760368357014e0ee405186c111ce233419c82a311121bdc039849d0aa2152c6fe46f796f62f045de858b0c0e31aa1dcc357026e029c31583bb036e0ce41dc86f70c32027c0a98a07014603e447381032c8a113452a802d046e334c0618cae8def21b41ab88e7014e0ee446683390dee05dc63f8ca9196e1eec48846f7965a2cec45b8b3887730d5c09b80a7119a18ac1dd81b7077218640a98a0701460b9c33bc46b2da24dd45a385a50ab6499c67d8ca7086a589cabe446b85ce10dc22096211ee240d40c3923912f10ee61dc8357014e23340db80a310da1b0423580730546222424e85510a9619dc6c8446b8d8201cc151846b093a154437b446b854601cc21b844129da588481a817708d61bde2a58db487730d5c46680a7036e0eec47383a10b160ee4406886d04a60ce436088890f0a0a9c3dc95210dee2d923c2c6c108920f249c0449d893a10d4b109267206a16942d585b50b6e40cc81c855d255a48e405e8470893b468c8d491db1fc911ae7ef8fdd255a48e4a88855c87732dac1bf8b8686af0d5c1dc446798a204246fe441b87c605dca4343e391662f021dcc3b929520ee423581b707c6106ca4185cf02d22f6475880a70f660a8c48093ee8837546c220843710ae0c242e794b50c3e0ce45c4841b26fa274424f89091d623e1444c84670f660a8c189823b05d243147ed43e3a91e0ee6235861f036e0ce41dc83e30b9e546c18484410a6212740b48bc91d621ecc36082a300e6029c9f784b304763f7a24ed51b10ae173c316861f16d62c54084956916e2274467a849d16dd0f8e1dc83e312ee30321f1c84b077311ac0db83b9061214c41f1863d82d2546c42b8eb11f0a029c22c87811fc226b44818e891fc226bc424894328e64f7c60b43e388d6546c42b81b706720f8c58b937d13a225845878f850f0252021f1c46b2a36215c31681b70212546c42b83391f0a029c3c08b81166a51c4a4043b9877218f43c28c5110da17343dd833917ae1b0415180a707c630f23c2c169077118f60bb83b9867218f45918b0f164e0ee42a886c10f0918f60538171178221b4311446b88d652a431e948490f305a4607463d90b621e4235863d11ee2f6459280730546240404286d50dae40e42208fde9203186467a9037187e2bd462248f7836e11ac43c863d02d218645c48bbb07b6226467a9037175a15f45da4899967a0a8c04280590daa22645d1463da91a2efa235c46b0c7a21b45bd885982d2304231ec46b10ae21e40db88f710da31446108bdb164e18649ba863d067a01cc15186c129a63f7c21a82a710b2406247bc46b0fb305a4230446b836e0ce423588f718222f246028c0b101a1b043c5860f0fb226bc053884927e6302247bc46b10f204240b480a716e111ae43c8901122611ac05388f70cee2f6a47bc5cd0f760ce42e08bd511ee0b8a2e0c78b28e511ae489890106722c9c590878b0b8211aa489c1691225247e05385529227042448083db0672029c2a98cf105c524063dd81b7067224046108c1b014e305c488c54b1c7524060848169036e029c5c0487990f218b4a474879867221e44bb890102e2532a480c1712ad6182c3dd878b0aa2524245bc60b0f7618b43c59491014e162a426c437109919de430867691331b0c80c84351fbd21be8e0836722bd217e6bd81a310c2213242cc3d9180520de14a81a3106d2136417910e906f441c4c28e0d2c4e094689f919704a24152417c9851c1a589c8a491b104a2416a3c2c60b18d51bde36d8b768de7303436d8bfe836f06dc09e882f0de61bdc1f684372dbe587c16f8e128def06dc1d188150de604f4169838c8de704f40db8815074617749308437043a0e3a317c8670c5d1b164308b3c87df21bc41b96531cd906de1d181b707de07dc1c485ed027a4d2a0dbc1b707460ce4362871902860fc4ae992a7252e16942d5883f2d26422c30c8785014e054c32b865f00360b9c367884d14c6297c5288a570c221bfc45146c5836e0e8c05386c50de61bdc5ed46f38c3204f40a980f9107e0ce442f816917b22f1c5e887b910b211343798bd517a65ad42278bce90bf2c3c41f862d167a22c459a47858746186409e8153086a084c16887848d8b0e8c0db8619027a054c07c80a7107e0ce442f86c5113222dc6298c03189a17343dc83092a3614c442b87250d824e649b387dc916f) (q (ReplayFast.packedGroup 6 0x54c09c94cd206e01e42ea809f000a20fc3c1858328264cd4919821f042e06dc17cc2f90cba198c1b8872f1cba132a26cc659030a062433395d30e2210e4117444980b220ba1d2c005036e530c89b800e86f7173c1848feb0a6250a2129c25306f6029c43883a5154a36846c88d2d10b64a2cae4854b0e4a1d9c4c98903280a22d46bd43a584a60e9422443f7853a1c942f143a586f6094c0bb855110e621c405383a516e21bfc5ab8b6b053a1c949369404874b27cc45a437b84a652744bb825390ba094c3de837b10e235d41f2872517820e946dd880f10aa275c4859601197d0e961dd800507e20e94a79854910ae23b21bdc85d2912094e42e83bb09b2094c053887101460dfc1fb837b08fe166c1dc8857281a274c4cc829d0c4632a22cdc85b112d0dee1dd800524ce152408c834100fa0dea1bfc005074a215c44c4297a23e57f4801425386fe161c26c885d000a0a5c153880b014e094c0b48c49187a216c37f879515f250344e789d11092232441487811f0e2f5c2e183410b360a8c37b95eb286d1bde08893d4852f217414b86f7014e1c2237bc16909b115f6b0e8c1c89b3217426c80a710e203b45d58b652b8e208a26cc85d014e1bdc591837f10ba202c153858707760014b0e844b10ae31744e789d313aa266423a8bab17722e1c098857d2c6a4c3c5d980ab01b6134426c46f790ba029c14b8b65175603b437b940c89b313647e2470990162ffc61e885b0e121bde14e87250ded21760bb885d06fe219405388710b0e2da4433828d177a0f943de85bd100315444004865916621760b8837f0b0e21940bb885c913321c41dd83f1116a152444b89ee90bb21c4053880b0f7a2174305858b11ee22ac1ee937d29ea274c4ea85bd133225d444c8b6291ef21c41dd83f1116a53cc2a489ef11db02ac125486582ee1ef442e85870c1621943de8b21162e16f42efc5510bbd2196405885d0c1600142a8961d0b0e2c844328be4916f1ef45ac8b810f1f0f943c748ab8f7a2d645c283e517c9226642e85510e4a0a7471b8fc505c51e3e14e86ff0d574fc4311c7251f891526002878e87730014007844a86ff0dfc473948f06fe239cb2e8899293a22641bf83bb000a0ee42a48c510c460f242754623a672274408587168a9305a41dcc899077113ae0028e6486ff01b41bf84eb1b3e38245df948f10e235cc44b8cbc89d70dfc275862310e215246bd8da11b362ddc35588459a0233c22a4c8710c4615241a2811107ee21146ba8dbb25822744484899f197d21c61dd8005054e5a42422c34507ee33c46b68897196d188e00288890749152605180050f06283c45a844507ee21141a18b3a89d70dfca4e800506fe0ee4275834502d221c4b0e8af889d70d1414b816910e10ee6053862286ff0e84002878306fe381c1dc81770146029c5bc8a1329762eb422288b50a922d9c1f294f517110ee6a47837f913205dc053828d014600143c1837f13e62dc422288b50a922d5c2758b6a86ff028c05380050f060dfc50b8445116a2da41f283b886ff029c1d080051112162c1bf8eae913305dcaa283bb000a22247578447054e003c20588b3068622aa1bfc37f001d0d4637f83512a25217e61b8c03112a314a426c9a90419212e3a891868f9b1e2c4fb4795800a587209dc085027635ba390c5d90e411bde9958fc48d570f741ef8d2c8cef2d9421a8b768b2343e48f481db20710e8e00283a32de511ae42d8da2886b0d0c21a4441810a347c36a8ffa886b068c79b83e50db616444e843f787ca0f7469e429787ca0f9c5ff424b87ca1c9435541b7853e102c22141a18f721e2cad89338800b0d7414b81a129ca0eec051809f014e23340db800505d60b4417384351082089c44d951708fe0fdc2208fcb19462d1c19e85a529a6156c67d85232c4e25e4235849f053a451487d824b15f511ae5238a490b8d110614e801108d611046dc8d9f160e2c140d182372c4e43ea235c7cd086e3222220c85f10c210de8b78367229110d60d08005052e028c312809f29ca10dc442844124ce58c42358a5926a900160bb862d0342233447383a1052e539417382d105d60eec05180a7103a06dc19c840d0b1618bc33b844110821be4113889b2a2e0f2423f83f7000a2cf421a8b78800b1ee414e9369002245bc86580052291110614b94e505ce040c17583bb0146189404f8437088220d4b10963f045e06243764677a9ca0bac3129631108610dc23589e11ee10a36304860705c506861ae81a083d31c1493887bf2c21068614b83bb014e19dc0d08ee71f96328c44285d529a60cf478f86d717e240e481188611865068633b80a7036e0ce437b8c1d189e2c8c61e8bd7107a203c3dc82a30d821734039854b0fba4dec9c089ad136a2ffc1e4890311da22f4153955303d21c6c0d0828d015603a237bc0a70cee55e44338339291e1b162a886c102ee2c7430487b92a4119de0538297036e0ce433b862d1dce3f2c65188850b761754a69833d0dee1e5424f81691ec21b1476e479587760a5c78f83390f2a20de02c8169105f2eb45dd8ba30d865b6a3cac6c110c23b7237bc6f702d22e2237bc861021205a45c04677814e05c4765849d82d218ba1dccbc317162f045d787b910c617141dc444982ee2dea21ac1a3106e0a5442643b9901e0ee21ecd65f0c450ee6304952c86af) (ReplayFast.packedGroup 6 0x3b408a88cd164604541dd80051e0a03b40538115119a2c74589872507ee264c4ce890312ea4f3c2c787d484a738dc590406d80da0454466948e81db05a4076817104a61db219ec13d071d0cd6b5080a3013e0c9c0d78334864f028ca05425382d204541dd80051e0a05c41298b8716ca029c5d582f9a80a1c9414e87d284a704740b8806d177d047608a800507da5a8408a80f7119a0fb4478875b2a62032408e80a32d3101b612987cb00d9094e08a88cd014e094c233817707c5094e053811507761f2c466888909d60ee41d183c90d82094c2e6834d293620349c042538f960f642c585c5288e233c4b6422582e22c7208ac3bb04a620fc30c8115044a029c09b887102a60be46d18aa9154e11ac6978d931ee25a4c14e87250a961bfc1e487672656188217cc2530776186408a8225014e21c409b8153064e0cf45a3885705f10cf607c88e7067a3634ab98d9525be367219ec7b91336362c1718d2b0d7e153c37f87250cf90be612983bb0c32045411280a710e204dc0a980f9206e0be419e8d311b2a1ee46cc8d7f07be1caa19ec99b11ce0b8c6698d96864f20fc5bc832716de239c5bd8b711a0a2dd2193c619206e2dcc5bd8cd316e108960028253022a20fc1dd8371044a215c5a383b9067a1b5443c886d069a1b04ab98ffa844b0dc41298115107e21e41b8811510b2094c08a83710c5a0894053837b0c5a00144058619077653341938395054e110c1e483a4844b094c08a83710c5a33d4112837b81f2266c085837a844b18b40028cf5101618642ea86390a620eeca668395054e110c1e49339139e250c42483a5251a08943c0845927be05a460443a5908a0dea1cac5cd074a102c1a6854886e304545bd8253022a20fc1b8886d16f10dc61298115107e2de412981150c5a029c1b8437b85c604246054371962a04245b84115800a094c41f862707760454053887106e20dec1ca88572da250b422583b9067a16742d185a52ce2087c113834100e647143a78ffa872b094c08a80a710e218641dd80a306e204dc0a9809f107e0f745858b0d1aee37fc11b83e50f7a1cac1ca8e0287bb094c08a80a710e218641dd80a306e20dec09b815301f2027c3dd83450b9a0f7422787bb15ca37b45718d5b046e166c1ca8df087bb0eec30c813702a621c481b80790e6a0f7470a837e87bb11fc54c8f7086ff001414e86db001e45f21bdc83f06fe11841bd437f907e2f0a1bdc7bb06f62da45d28baf0d5a152c1f294be86f7186481b8b69176e166c5d7437190b60eec1298619022a04dc0a980a310e2029c04f883f0c4e0dec1b883dd0c460dfc50384d90c7b11fc54a8f7089b31bfc2a584d88c4737ac5778af11ac201d42a78237053a3cdc05596ba87bb0dc430c8871107e175481b82f90c72202c29886230c221ef437f8e8d1b6e35a41ee829d0d55188e41f80a710e2358444b8caa86e30eec30c813702a603e405180a7013e1eec1a2947706e2239c17180f928ee334c2278add1bde2b6c11b8395820654421b8c3bb0c3204dc0a980f90f760d14a3b8871014e40dc39a837110e2001466986ff11ce332c6b291eb053a089c8be437b84a6045443880a7107e0dec1ca8ba316ce2eb42a786ff09b30f9414e87250f7a339a1cac619206e2ed45b38a3117590dee1dd82530c32045409b815301f221c4053839511ee1364308899b0dfe152c45b83dd26fa27dc4e7878112860dec5cf889516c513665af8b9b07ca22521cac3bb0c3204dc0a980f910e2029c2ea903705f218e429888b707ba1a7c1b88cd311ce2ec21b8c8e705c50be630c903700f22d1c05383bb09b25a4a08ac00504a620fc31383bb022a215cb68942d168e0ee419e859d0b461694b3882f908c1045608a8253107e0dc4a418371022a094c30c87bb068a188c0b48395186e26b4227890301f2533474446238b9a0d143dd8111000a18641dd8cf5206e05a46208c470b36300c153961d08863a241e489d12546232438b80d52bd1166e1f2872a86e30454129883f0c5a247a08ac00504a620fc31383bb06e2045442b96d1285a2d1c1dc833d0b3a168c2d2967105f30d040dbc0731ff605a436b411584a60dc4053883f036e045440582f902d230fc60f8c350c224df437f89cf1286212441487811f0a202462542f98f7a001441f961d02d230fc61a8c010a9e1e3a08ac1b704a60dc4002883f068a05a436a80850dae04547fd41b784a60dc40538619107e40dc0db87bd101605a461f8ea9188906de1298619206e0dc40538345036e03e4a648169021633fc17141b7800a094c1b880a70c3240dc17c85d50c7214c403c83bb013e06da17cc3450c3218b4a6680f92992042c1718109131e310a0dbc83f02a604e4051871f0b06504c99a821f042e06dc31e858324660be21b8c253107e118412980a70c3220fc316880b06e22c945d68c5d0c221bfc4e789d3128621244a688290f023e145dd859b176a40dc40481568b3702cc6934371814e094c31683710c4618b430c94cd0b360c9c1ee937d1e4a27444b0907d1ec2068459c4371814e094c31683710c4703e44cd810b05c60424590459b9702042458b437184a618642ea86390a6240dc0538005077653340a9812f02720dc494682250f0211642c1821f08860f24a0689cf13aa250c424847527be2c745d381131a390dc61dd80a30c32))) (q (ReplayFast.packedGroup 6 0x34e007885700da0ef40028d0e80b3003c42b806d077a0014af980592da250b45a38f1d0772029c2d2941f0daa02141538131069a034c4668cfb044e087cb139311238a1cf472c40d3869a1b540db405980da003c42b95f30c4a055408983bd103a0014206864f01ea0e7c46680a71232112c1dc80a300b2089c10f9397258618bc1a6807301a601f481a96e281a73e8c7fb8ffd0072034a02cc05910810556007885700da0ef4002815502b257cc5a383b9014e507c36a808502620d340db4159893a003a0abc617194618ec2ad4131810a1b544308448823b089c420411590ce367a089c00f10ae01b431283a7077a001473f40f590ce20f202cc22100b103b62fc85f3295a4e1a058d3872a1101669658772801f01b41de80050162003c32688830896111c1538059055603b419683f5183a50144e98999014e30f42a586e281db001403683bd001e220c22582a70c9a111c02c82ab077202c40768b23181a01cc1a081a3052d0166007805901db01b41de80051106111c1f8831108960a9c3d38ee5055a1d743e887c10e161c143b9865d0cd203d202cc00500da0ef4007888308960a9c058886b00da003c0588059065a583c326949b280a27544ba855102ee094a02cc00500da0ef4007888308960a9c22382f10815003e058800500da044c31280ed022a189c78e8fcb1946221431d800f0b3a168c2d29671010a0164801903903ba087c7d74115813e2c1c6278b05119a029ca7288711ee2367c6fd80a30c7a0f243de872b0b8e3802076c06d0c4a001407686271e3a3f2c65188850c76003c2ce85a30b4a59c404286c1043e1642076c06d0162044c04f811d119a539443880ed014604c408a8b3b0b9a1c94007829d10e2029c466800518fe296452d8ca9068a0dfc11b854b262245da08ac6770b9a0d3408a4131952227bc098411d877a001459181571e0a04745ff89910f72519c4e8896117ae1734349415796462f5c60685cd000a1b046de857d0de504ee2a58766822b1b0421a937b1af5044e058811310e2045403683bd000a044c15388712c3a110c0538551079204ecae7828c82771ee42e2862d29ea526a089c11300da0ef4a7280ed0276056405180a7119a027c0ab415993de18f20abc177142618b45c48a11175a2de440782370c12144c3c28bb507420414a88413b919a04ec4f789531ee205dc4f6413b8f72171405388cd027615241e4880111ce0a3209dc5510b8a1b6c683817707be2daa098c9531ee1044e058806d022604560bb8b248227044c08e83bd026215241e48177014e0452098c86b0aa2341c0bb83df162d044e1de80a7022615241e48177022b1ee42e28b13163a182440041138d8a0d341a18b1481db0c2c45a40b1800a01b41de80ed0c9a220c22583b9088e0a4415383c9014e0bc40b882ab0e4a02c40aa81692936162ca0289d3117a23ec4cc825b0ed2074c07440ed80da0ef400281131e0a03b4312809f02aa029c08a8f1d19462214773863b001e156c78f813b0daa20da08ac155291d03b60368113000a0ef47828171021203b4053816916bd03b6036815502e20fa408a80ec823b0ef400283ed027a2b7c96c4115877a328c44285311a0e0ee2089c15500da0ef400281131e3a221415384470a4a102a089c171022a01b400283bd1b3e044c1f3811d1b7204c49be880f139e274c4ea899908ea056406d80b1016603746b98e01054e110c0538ac51bf602ac702930f09a21354a83871b04f209fc3b487670df21394117923322ea44248a086a103a2190a08ec00502aa029cb0e8d730162092c470411580da189400283bd022a18b478e88850c760424153800f014e111c36a8085193a5b7c3e08590822b05c40aa80ed814e3b2a036c115119a01b441f811d01da001408a806d07763c1430c883f119a055c6298c03053a1c940538c410a960cd481b8c3710be172499883c9133a152449f832109450cd608a88cd02ae03b4036883f000a0eec78280a71882300c392829d18a6311c0678735016a2894768905882af03b408a806d107e18b446680a702d2154a076c11500da20fc46680ed023b1f641cd40ed800a01b408a83bb1e0a23340648619013e20fc31380f7014603b408e80a702ae0a440078073066a300461f8a3b12021c9451882f90a961bfc01689b90dae1b540428c45183e19f4718848911fe1eda19ac5cd069a1ee436087dd1c3a26b44818ab30e4a2fec81b844082af0454466806d107e00141dd8f0501da029c49d844307920dc430c8157206e0cd430886ff13ee1e043c58f8518360be45fe433597f222546184157819e1cd40ab8cd318320be45fd415797f230e414e8725110d04765928b13053a1c9455989d313323f1458e8cf525622bac58d40ed82d201b408a800507763c1441f862d119a03b400780a7023a055c36a80850d8601dc81c8439066903b60368115000a0eec782883f119a24ec22183c9014e03b4316861902122d7c058829d0e4a225469f90371ad50dc66008c1f05f230fa19ad01907d21b2a08ec619107e18b42ea90370c7214c4405811d0212398c5af411d96ce489c5da8bad07d2318a076cb6717120be45d6406d822a2334076806d29963142036c85b01da0454466800500da1f0c1b88a39023a0fcc19a411d81da0454466837100da029c08e8c1d187a0be45ff437182ee) (q (ReplayFast.packedGroup 6 0x2a400d845708aa008c7c080c70a5e058c67d807f04f209fc2d289ab106a08bc17387291492297c52295271b7a278a100c017000a06860d08596805701e400d8457005619b42ab8201250100a600d802904b502a6129865f0cda19a432b86651c7e01e442b80a90ce206dc578887b158102a603c801b00520014b6885550151094e42b81b700f2006c33286690cda00a432f865709c638fc30b92b50d9a094c125825b800a02a2129c1b710f627fa125c01b004601fc0db845315a22b2455e89fb0d7e116c54342218442109c21691cc84434624211917a836f067411089fb036e193412d41b7849608840ce89fb036e285c43a825304b705ec5074253942e01e433286690bae186405389632c62280c4f9881b0d7a13644f7424b8442067469d89fa8443088430c85d7033a01e4314824b026e50b43268963140e52e442b86bd13de05d456a8a9f09b22b02125c19d02ea4572115c493203108860ce81751a1908063768820836f199432b81b70e261c54280819d1e46165c690819d1e4605ec2cb41b7833a593455585972c9a2aac0d0c17b1a4106760028016832f0f1c00b41598856193a0abc15717ea0f5c699415787d20f5460941558c4a11642bd857901f21e040a988af270902be30f83b72105005e00b8177002e05c405741178b8a3a62057c11707d602bc0aa88e7162102be05783eb022f05ec00b40bb8b7a181c1a840af815e02ec46681168177005c0b880bb022f5bc400b40bb822e02ec403830b033902ee0ac896d1206055c3de89971cd64f3c38d80bb168233643918b4c82b3265c00b8e370aa2005a0abd6f9002d045e00b85bd0c0e265c0ab8cd50aa205c43188bdf12da04dc4819405198611fc08b415782b2201c40581570f7a005c2de8607132e15440b8863104022f844b68cc5026e240c2f089b319d105660ab8a6514ce005c2de8607132e1544318896d12063cdc0b88be129ca11fc7b841578f7a005c2de8607132e177a08bd6210bc202ac25e8cdc817705dc00b40af82e2005e4cb8017017602bc0ab81590f16183c08b80f90f72504448e4117802e06dc1f5829f0c32054c09b822b143a286c09c94cd0176055c0ac878b044202bc246883f132e2c4403a96f70342045c68c956517ce2fa466380a5032e4eda115c017036e0fac30c94cd02d2005c05d815702b21e2c11080af132e16245a24157802e06dc1f5883f16a6005c0db83eb107e5b540ab81550aca005c0db83eb107e29fc53e8221015e186414f8997026e24bcb49815316a6338c67780f90086294c9be847708f2273c0818d11251e544479a92ab1a15055e0ab80168443005c0db83eb015e20fc2e485cb16a506de00b80bb101606dc30c829f132e02bc11083971eee04dc0a9822b02ea27ac5a283ab0e320ff45a18cc711de13644e98b4b129a52e429d8b4c8457175cb674221802e186414f822102a604dc7bb42219eee088466383d5002e0a7c057848d036e1804115824b02ea103430c829f16a6175c1528639055e014439281bf2315092e7b8900500ea27aa115c17513cd088600b8619008606dc08196cf0bae18e414f80af091a18040ba89eb13ce506467d823700a216d4050809719b659820dbc1b70696005c05d81590c92104c67841b7802e06dc0b789eb027a056430c80bb053e2c440a987fb075506de00b80bb168a0f3c1cb81b683271f841f740178a32064c68d824b19c2005c4038b51044233b44cb81690b822fb447381548327092c6708b51044233b44cb937d13a205a44648bed0b0e064c0aa80f90b8608aa125c24b16a1005e5a8801704972334b774017877e088453c824b0f4e1d741ae888328be005a125c24b19da08861108b508497265c7058bed119a239ca728b5119c20e8407c937d13a22324115c6f711b1064e0c98ced026e4c34403880d076e53e40a9860511ce05544668ce1132e4df44e788490b82346c11587811d1620a2115c35d076e53e46848137261a201c53c8a7b132e0bf4022844505f2331a110d6ef032729e453d822119c223340c94221a89623641f89621076e29ec1d594cd0bda06744038997112e331c13086a4833b0fc41d594e483270afc07b83b7027a265c47e819302361e6c67983fb111a231c17686e107120b2446c82731f52067401d83ee8403182ca9441b7817624540ac41a384020e4a0acc15502af02bc246831e82ab0acc0aa8d1514ee29d44cb83eb107e02bc68b91b717d65a4c4668ceb169e337ca088dbc82ab05dc5a7406d852201b406441318e462b0a08ac18928f5044e81c81c5227503f639d873f248103d6b1c91b124aa1d7c92440d381a646748d2873f234d034e06987510e8a46aa069c789233d032674e874d0eb24932036c7470ebe490a007c18d20564afc07e4005800a003c42b8e8500d9016617e822b108100160368059001e215c1de80051e3a5b44a168b47054e0ee422380a70b4a021436a81570192233423f8cfb043e589c29187251cb1032603683bd001e215c02c80051e3a04743d7879f168e1b54042942d0b4a168c2d080a30c2e027c15396d10226034c06480f726f200b405881b500de2ca435b405980b2003c42b806d077a0014af98131119a539407a83b9088e045407c81a3079218bc1d086f702220d044628905062504c602c948e81eb01b40078857077a0014456847f12c9) (ReplayFast.packedGroup 6 0x3ca47888421083e0aec753441f8ada15bc2d3859d07b2107cafe84ca8a373cc42b485a90b3a200c2138e868a3310840f18c848a27027c016450785460a9464a41ab876e06aa279ce771cea180a275c1e7143113561db81a089a353b41d08310897b17fc28e8162894714c412992830db912762a8854b1951124625793a488ff0cd40414479813a54040d041979e6a4e4c404411d832e047205dc8730175008e4408022822f218c08b420190e60802002c18900090be642d82f888eb153c251429990c20a62238d54b03411116b31844481fb1cf407e44558c1e228a226c0392a850e9e0c38454834706240d1429f853e0e9a207c18b0ef20aba150c349054106be0c381ae8483020c07c869f0482103c2264141869608dc0818140868f02440618306846708cc30d8347092111ae0e38fb884ab405c7dd8255205d0d1e1a38b9688cf323c65243f986be0fe43ad44539d4e3ab44138e9a847317e42fb845304723cf215bc2b70a4d118603b854488af50cc4834307820e040c01640798206041c03c42b78b424b420f9d2dd060e0adc15c800d0c9607ca22ac09100ce00b2229cf6d1ed6180a225ce191c2e180a224ceeb1dd1068e35481a2888f146cb534445888a1d343ac9258888b491c3a09248888745e439d917c83ab07547ef44398f2610e40ef90c08883002446a431986320a2a21cc1e50f2510d63768236885330a40b88dda881b2e340bd8ba0881756fc6e6431986320a221fdc5b7045e499a1d9c81507660cf2123c031031d034e8c8910b048e450a064c34b02bd01b6069806d0ea603221fac1cf22090fce34b87a905ed07f63ad81fd063d0fc604f823702061bb20f4c3b70c4a1e9c93e400b876e002a00bc1e9002d0fb62798016823b047400b43eb9656005a02cc059002d045608a8016864f0c9c00b43e9a9ba005a0ffc1ff002d0e561ca801687270e4c00b43c38786005a16ec2dd002d0f9eb45801687cb58fc00b43e3aa62005a1eed3ff002d0c86190801687b310a400b43c7a9de005a1dfd285002d0ace1598016877b1c1400b4217842e005a10fc21f002d089e1138016843b087400b40a38146005a10cc219002d084e109801683f707ec00b41f983f2005a0cdc19b002d07de0fb801683fb07f400b43bb8e1e005a0f4c811107207a2058c0b1002d0ee632791d083d31c2c0f443b5876e054a049c14f01250ebe09e9317076620541c794db0e020b7c2ee43ab8a6e1cac2ca8762874f185c42343a581061092004d2e300110e8e0a7906283471bc41574005800a068a076c00501d902c600280b0822b001408a4327800a0c9a0f4c00503d102fe00280be87430014a8841af800a06ba1cfc00507690e6e0028470846f001411b4167800a059a0ffc00503fd0e560028706872700143864141800a050216bc00505ad0dfe00285c686f700143df4375800a174a1b8c00528350d760028a8a86a300144aa434b800a4d521a1c0051c1d0d0600283aa866b00147b8432d800a43da190c00528250c7e00289b8862700144184311800a4a62185c005270d0bf6002929285e3001440b42ed800a269a164c00525350ace0029270855f0014337402d800a00b2156c94310110aae30787cc854f164415381dd03be400a153d36121b50a5e20b9668851b12343684279800a141a12dce811d06180a129c5410a9615446f9424b876e455a117c7c3080505761d9815c84231fb444641bb8b3e18e20dbc6670cb218e42808710834308bc00b415d902a19ea04fc09f002d02a61d780168107186414f94e280ff1ef42cd4079800a0624a31402b9f7e446c0ed90b68053193c8fd4023800a2104b4186170bae5a12002c19d000a3ad40d0401b826e02ba002c005003621d400d8005005606dc43d8b0c803701e404180290036008c30c92b500fe195c32f81b70d9a00ac0dd824b02ba01d4108903901522c320aec02900f2020c30c92b5005606dc0ae8ae0842306ec125854f00ea0842125c02b036e0dd45094211837601e404180290036008c30c92b500fe0a7c01586650cae40cc8098555104e1c4481e41bb80f2020c014801b0046186495a807f0cae197c0db86cd000a19a401587b508a6495c820923b093234d2014c02b000a10340db888a800b00ac0dd8ad5000a00a4041802b0cca195c3898aaa805306ec015802915a906ee0dd821100522b02108c083005601e433286570c2a2aac2aa8713000a1b1a0ddc65709c6020c0db8079005206ec956924e837706dc5688ac91a0a2af2041c02b033a020c56a81b715a22b243c580a703762b02100c2110bc5020e0bd8083014f029c00b408395da06dc583802b01062c240ce81bb90ee19a432b87b50cca1c444499262815300ac35f815c805700ac0ce8ae702de00ae0ce802b154228b2015c017014e005c0028201005602a40dd824b13de208429881b713fe29ac69a424b80f2115c22a80c70d7506ee32b865f036e1b341258ac0815308040158017000a0c2c0db825313de208457e853101522b445578ae9157902a600b80050402094c57e86650cbe1cc44f780a903761c948d841bb8402005c1298625078e58c41858665106a39cc12988210a6227bc32b865f005606dc36681370c4a0f1c0a9801b004601fc17381bb0e52297c5358a4e84a7195c32f802b036e01e436681370c4a0f1c0a996310616))))) (q (q (q (ReplayFast.packedGroup 6 0x462413991f90082088411f81a101b23d047a181c92cb6147404c814f25920df418a895280830edc8c4823f033a03440d080d90a623d047a180e1201a0174842965b0a3a026427f80411a8a1864312861f029e48043278d4b1a9e352485185770ae64f84a8a4273876e0f24070900d039253b48424121876e07b40d091890576036406890e50e3609cc13b81f7225247e4070900d039253b409088e311ae05f49008c870a7504861db9189083a06740908bcd02d20f6c5be415b81c2403204cc09902b60e0c42641ed83da118e0ce82b083db0edc87281ed201a0364068823104ce44a4ade814391c6235c0a141ed876e067406c80d121ca5a7c85180350562099c130912922b200240f688d5259e4832111c545240d063e8c4920d19ae44a206cc3b701a20364b5c900c81b303641db895881b30edc06c918901a2439466b9129031e084c8ac418f838a00c400488d5031d03661db80d881af035c8064143876e118c0be920d190e4802040c0812399037e06f920681a30edc0688181231103461db906d21ca3d047a185a9201a00ec1099159121a23cc96192d301a2481c0a1912904465494040920d096a473433c920103ba00e492e4143876e56840e381ed241903461db85a9201a084c8ac906d121a1d1490688f325a64b0c0ce803b21ca0ac43a4921701a2549425d844d240103461db906d0e363d047a19129051e56840e191cd01a2595c0a190df273516a603883b720da0354806440f8d12103a2d1c3b70441168638085f0837705240dd459d9bbe05dc5cb459b876e06745474159876e05648bf4597876e4bf22c5c3b702b111b61db830b25f90c3e4d0846d02da0c3caab448b83ae1bbc85641e783ce162a21cc439091516468679115038e475a2c5d53d0b1631ec7d1458b83be23422c4c34b1dfd072601d8091039115f6a76957e8af3067432044f789ee111a2b3c6590cce1c4415d4565a452104c9054433886616e2189c689062508ae1159017243e1264911422b8456405424d9220845712541154555a37e3dbc778873b1df1154e3ce87ad055d15262a487591095152690287532309151607391888a7746249068747242914de29b956b189114de0b895b88a4b019c8a94521a46633d4461412b80e604aa244d19309121d4c3a0922c89131224915451b8c52355228cc17702f62cc226fc105136d079ea9e81dd03cd122e7fd8f3f1f4512263a3923088d70e8411b4453838a3ffa222c68b264110ce03494af0a42122a0a1c7f70da900161db814307fa10cc002838e885b22e4074437186960dc21efcd4d07be36ba1a1c343027d108622291af23621cfc8d1440b88163092181c4090605005e42080171085107e373881a855321841548861083e05d40538dce883f05d4b23886110ae2d1c33a88572a36377422d861926ea16942718b47283e5b440b480750ab630b4041860119f603e42918f550e86409220ac4410acd0fd67a98f5b0e763d5a15dc1850312068215cc2bb05710e3600f8489266a156a1bac0bf2b1a00b21b4c0ab13bd081e10383a086ab02fc26f40a5826e0dd2050c0a5014206ba199c83310350cc620a864e86070b7c0a4838c8603074c85442cd82ea2cea15ec2bd21fe07147e842bd83be071c7d842bb857644c40e290188577077c23542b9a1d642c40e98fa685270214233800684ff43e485c81d31f5d09661db8fa483cf07440f38f9c848b4834166920084734304991910284373f641fa917084331bc437281a080230edc0084153826e189419a815283e7027c051837e83c3027c11b41c980ba00b20d5c5fb095e0bf205bc3b7108d01260248569014e48ca024c5fb0bf20edc0d582e705e60b6c0ce821f0432012412c80b71dc63b6c77e821700020e441b38db1191a0e7419d81f3122d02de1db81ab05ce0bcc16d821f0432012412c86f9033606142fd856d0bd2091414981e303c2072411c84530d5e0abc05b9605043607ec15e40b7816e38f210dc6af0436581413f83308527091410c8049033a029c14986ff19210a4e1db81ab05ce0bcc16d821f043201242168258848b029c1db81ab05ce0bcc16d821f0432012412c819d042e0004122842d193509160ce81e303c210b46e88293048a3c247868e1b09ce130478542939e720c0471284e709823cea12ccf191dbe3cc47818827048a085c0004245833a17ec2fc81eb06ce0e446d88c8d073a0a4c44e8916843306ac17983b70bf217a42d788468093087c15c800104323bd40d582e71e520edc7a0842105e63df42d485ab05b60124199819d0ad225ac7bc8245134a078c12c8f6a848b087c15c800104323bd40d582e71e520edc7a0842105b6012419885a90b560ccc138819d05e6167440186c92cf2581472b8e35048a078463642b983560b9c16d804905fe087c0ce82f3076e06142fd85f903d60e4418182bb1e323cc47948f030ee20d9c28d82b906aa4aec79688f506d10c0e2d78ef4857706ac16d83b700920aec2d78f4086033d1c2b485a90b3a200c1808f3c85770bfc15d85af1e210c060f189a4857710841b381f325ed012610f819b033a06ac16d82f305ce0edc0c285fb0bf215a40248001072216bc7a08f7d1dea3ca4788842106ce0c0428c8e871b6235e47ab8f6b0d920c0c15e96e908a5012610f819b033a06ac16d82e700920edc10c8f411dea) (q (ReplayFast.packedGroup 6 0xfcc09e83b50206010c04f8359057e1f0c09e829703fa0e7c0da82c8848306741a482d71116546c1b881e1174605bc120438590d207821afc35f065d0dc60ba81e086df191c0f0432f83c205bc197435f869207840ba819d05ae18643638b7f13fa029c5cd855b05f202c45ae434983c205d45d242d786560b820fec1fd057e0d641c28533072607fa0fec1fd11e102861ac927f01420b5a011c7a70fa2008a049c1e10126191a195c17b03c1024e0f0809306560d0e0f0864d06dd024e0f0809302ea27f2049c1e10656054c1e483430ad2024a1a1c1e10656020c07c87b90f023c940ba8b9f0686510463e91ec868707841a48b328127020c02181370c56546c184810510663564049846b0ab507860ce81e105c205dc5c641e1833a0784611816917190786053819d03c219342478dc725b62aec6df855b068602c46a141e1833a2aec23f83c90106010c6e28103014e36fc0f0829581560e844ef82948687067417c84d91b4a1c646c0433187fa17841fe813d07d20b14051809f06e10cae0bd82e1833a370c0ba8ba0852f028c2894241973e090458d4295833a2e740ba8dc084eb0c4412284950a89076602b833d03b2170212ac19d06bd09461a1843482cf06742434147826e059a095c27509a9047609e82c881a715b432e829712f102c604f80c7014608da00bc0a70b16005a02cc043046d005e433819d01a60164b238acb076e215c09b8625076a010c31585d9002e027c3d187a50f2e4e5c1a5823701621c845aa86c927f9034e0ce8645172901660ce964710ae0edcb04819d2c8e0edc42b860f023a1b742b080d31f221abc0ce964710ae0b843d3860f02560d649bf8059262a0b6c2ba412b833a0b840428f9902560cac201829504aa4644198846681a706742b086dd023a0edc42b96470f4e3914408860f028e1ff4170889b02560cac201829501a606742018085078e1ac4b1388cb02ca2c0c128412b833a0214095429387b2261208ec19d076e215cb2387a7023904ae149800710fe04aa30ac19d1c850ede0ce8e40837b0edc0de4549876e15222b2c3b70ac9159e1db856687730edc1dc4331876e0cc2307c3b71dc10aee1db82ba869f0edc1a7421b876e086a00bc3b7002d054e1db815284330edc10c4303876e0c0a11ec3b7047911e61db84788c170edca6d4059876e0162286c3b70a1905561db815480470edc0114029876e00a21f5c3b707d502c61db80b08c0b0edc35343e9876e0fa205cc3b7017101461db80508c030edc8c64393876e0e4a2fbc3b718d10de61db83788be70edc84745ed876e1f6a1f2c3b707c9178e1db960c8bc30edcae945df876e45322e9c3b726a511c61db84708b8f0edc2f642c9876e0b222e0c3b7215d16a61db8e9a8afb0edc79e4577876e449a2b9c3b721c515ae1db91208abf0edc8034545876e460a29dc3b7241114961db918a8a1f0edc80744ff876e41ba27cc3b71cf1135e1db90ba887f0edc849441d876e3b8a208c3b723010f6e1db8e2487230edc78c438f876e0e3a1c4c3b720150e0e1db918686fb0edc8e5433d876e441218ac3b721850c461db918485630edc804427b876e4442139c3b72225093e1db8fb6848b0edc7ec423f876e41aa11ac3b72085088e1db839084430edc1c44217876e43f20f6c3b7227907961db8fc883970edc8b841a5876e3fca0d0c3b7238d063e1db920a83030edc909415b876e463a0a1d3a52d72008411b41218106140427c81ba81bf0edc19e40dda9da061c1d3831081b335444b440d784da1cd2068d3ed0615020609f826b29d901ee06a905a80b70c2c4464057876e54ac8c381c121c5014e1db805280830674445403f876e01048c48181076e00fc90a808101a2010429194e10abe138c246805b21ca068456c827b0ad613f41a7805680b70edc01f921500f60edc040803f242a0344a70804109fa2b648948091231206fc8fc9159046a148c27182bb00b60914806857d0391016e1db8081007e4854020918900b6056a068c3b7008246240c083b7010201048c482bb007e485429180d101060cd407082832cb64032068c3b7010200fc90a852300824624048957f02b502061db8223008306740204057930e4802020c3b7008244a401f921500ae4034040920701ba41b413782b081030edc10f90e5007e48540a29159010241b404283b7098212d4906824f2401020602e826f0a4653f202bc3b7007e485407180d5240e59f48364041876e00fc90a897d201a010456c80d080830edc01f921512fa135c806403f81020edc8c481a5076e00fc806808101c2462201fc3b7007e0174040871b087e14ea01fc3b701ae010401f8057225100fe1db906d22b21b7c01f86a30c85035e10b804081a303548364081843e010201fc041043e0edc01f906d2312035c1db8041231200fc8368057010a44a40e6920d0982037a01fc3b7008200fc80683b70102087c8c44081876e01140f281cb241a44a40338e6901ee0e9a01fc03f00830edc87280d101b20104090900d00ba0edc7a08f43087e48340e381dd010244a2090c3b703be075c0e2818e80830edc0f681a101b203447a08f4302420104894814301460e9a0a1c50f0a3a1494a7692ff0132053c9644041876e04840688143201a01048424143876e07b48c480d921ca050c2084041876e07b409080d10576) (ReplayFast.packedGroup 6 0x189441d8835006605241d1851d034100ce2a28033087e18041724121844e048400284c90d0e029c0908005099206f426384830d9e4b6c09141bd8baa048e24e851909de0c42090c27501ce038415840ed880e48a205fc4c9037a001204ec53b08464782032c09f017e193430c862d168e10ec42b806501060e941da832f0272028c04e83a72afe09541198ff521364454070812322e6085410f95dd021d0276041832f074a193404e825504660b6a04ec619076a04e42ea86390c9a12d4260809d0e3e0a5c0308233222a474c83080db22e6084c10f91510b22082c86740658c9a02741198064813b193412a4065813a02fc40e80ed043e089c10382df0ffe01940008f031cea0e447908367268e1132032cb47017e03b410f8227040e20cc04e8149008618642ea843b013e1934313926b0cb6199c3e4830702420194257832f084a0b6e83080d51fe9081e3b98811053d03b604e814908762d1c04f80bf0c32189c07684d5034220ecab382f681db0bcc07641a189aa11e410340ed8086040c04f87d1266a4fdc04e85d5168e02fc32682db033616bc29081a102860a7c1a580ed09950ace332853313be123a0d0c8570c5a0cbc21291510ba606848da821506ce0a4e0b483848243027c0a98237080209ac09084d5040f20d4301409d817e4e9c109889b0292010c5a3864d02060274409881106660e1c0ddc25505ed027621d809d0c9a207430c830d0b2e1ebc9ee856d04660a4c79484f307223b7c74b867f084e0704a5240bf8c9a1864313813d02ba205498b8043017e10ec04f81bb07ba17dc3058349043a084c1868589075a596c9ee8233095906ee04f9317102a04f440e82df0bba0ef42d7950124d6271445782d104661cf427983911e623c84341803905b102fe04f93170c32081c05f81bb058e0f7416f85dd2a020dfc1598088858f0d241d742b3902a05740fb80a907ba1cb413682dd058e0aca1bfc09f262e010c09e84470606177410e82270bee0ecc078834905120b1c74883c68377186498b8207017e20540ae813d0c4e0e8c0dd85a70ada156c181852f0bba0acc39685a0817f010c40a815d027a18642f180f105be177410e82270b5e0ecc1a480bf0ab604840dd4207813e4c5c021881502ba189c2c4837f0ab61474103437f8c32027c98b8815027a06ec1bf9501013a1cc41d6437f813e057439793168607027c09e8625076a010c40a815d05be0f741bf83028e7b20541de821d044e49ac2fb82d1292e0e42398c2df0bed1cbe021837e8e530d649bc472187fa11fa240c48100091c5e3d88ea31a4a1414ae747159f0215e2233c08508ce0e22389d6a500091c462ea80048e1f01d4310470d863a1f9c12a424981ee0a5a0c1c24903050c3e8ef81c3226506760ce830e8b3b06742ce4429833a10a202dc19d00b516860ce85a08a33067428c470b833a20aa283c19d0a0d102e0ce840a855306741544303833a0c0a108c19d04210fe60ce83f8846706741194709833a46ea233c19d08cd0e960ce83a487f706741fd422f833a08ba1f0c19d07c1055e0ce8156826306740984599833a1662212c19d0849133e0ce84ce88a306742284509833a1422383c19d1cbd16b60ce85ac842b067410a4705833a3052277c19d09dd07d60ce81f4871706741c54701833a3afa363c19d0d8d1bce0ce96c68ddf06744d246e3833a52522f1c19d0bc517c60ce85f08dc3067449a46df833a2b4a36dc19d14551b5e0ce8a268d9b067456146cb833a325a362c19d15091aee0ce8a288d63067452546ad833a2b3a355c19d15951a9e0ce89f88d4b067454e469f833a324234bc19d1b911a4e0ce8c248cfb06746e7467b833a360a33cc19d1b9919de0ce8abe8ceb06746eb4671833a374a337c19d1a8d19b60ce8b908cd306746494665833a36a232fc19d184d195e0ce8dd48c9f06746d5464b833a2e4a324c19d1b09191e0ce8dda8c8b06746ee4643833a2b1a320c19d1bc118f60ce8de28c7706746e84631833a2f32317c19d1929188e0ce8c9a8c4306745c7461b833a2e5a307c19d1731162e0ce8b948aeb06745b64561833a2cc2299c19d1b5d144e0ce8c84892b06746bc448f833a369a243c19d16f910f60ce8dac881b06745564409833a2232203c19d111d10160ce8890880706742034401833a100a1f9c19d1a890fa60ce8d4887bf06746a543d3833a2d6a1e8c19d1a990ede0ce8c2c873f06746154393833a301a1c6c19d18510e160ce8c1286e306745fb436f833a30ba1afc19d16310d260ce840886870674200432f833a1012195c19d1bbd0b860ce8db085af06746c342c98bb210f214ac19d07a20f7a120c5bd26ed07f6264800483c3067400b8735103106d680c838906ca3f42090c09f08f1024e37f803e800b024c00281e102420cac170832f0106040c19781e1079e0dc419582e113fa020c021809f014e08dc14a8b9a8277030411b412182ea2dfa049c1b506560d0c1704005833a07840da837110d24c5c0218625102a0dbc38c800516de10341528b5d01261c9479b85dd13a61be4090899902762e6a0dac1e102ea06741a481e105ae0e141af813d0c321b1c12085d7014e2e6c37f8611054a156c04f89fd0a620ed40218103060e0e340da8b6f0f7a0f4c71384d927e2273c5ae8767128602fc38d8e2f09e106d63e182bf06b2))) (q (ReplayFast.packedGroup 6 0x28c04f82190c4e0e8c2b7843501e104e604380610cce028c04f8219051608dc19740a58cce196c33184d5072a1ba410c80a50c3204e461d84a3000e142c07090568273029409c865b0cce198c26a86190bde028c04f83950696031c0b082530aba09f40184139814a18642bc411d803e15bcac78629134502961da8139026e028c043806104320294078c3a7065e0a1a062c03b1cba0bf2052c08700c20864197828a810f029c26a86530cb6199c08e83bd0dd2086404f80870c32101c162801701460a5c1ba8e5d0aba094c81980170aba094c07091a2810f028c04f865b0cce135409e80a70ca604741b086e70dd2086436c82312552167c16f80f1052e0dd46ec96ab1cba0e8c45785a7000207bc47988f52586246c043855d0ab62d1c0098399018a02940708e70818b109c22540a5848e11340eb8448810f167c9a880051bca001c12d8077048d01860538219013e028c0a1866700c203dc0e4406189aa028c04383bd0cce1b9c37482191f02018414b8355074e01a40188de504a617540de403189aa1b9c3748219000e03847778eed2342450c863910b074600c40e28353001214f484a800d117d018600f81392b1e18a415b9421152e005c2038061000a1b74a4c91a32066109c0ce870e810f135428083bd043223e405281570512059c062855d0ab617545a380870f8601020b3c6670491055e051809f035d029633380a302ae15bc052810e82af0a8c26a82190cce23e404f80a3064e06bc0ab8e5d2749055e32d865312f2054436887c3295e3a4c5368e16828706bc144413b887213ac3c981d51f55048e3f584088243122c11c40d1845607f2065c3e102ad026e5178004812f025c27b406588ae5162024c4cb00090086024802104490186203800a809301245d5405f84aa1dca019c1a1134500562d2831f2cd5004e0538013002a010200cc6210dfe183a00ac0150026006437980330c4a018436a80cb02ea05bc15280d10baa40dc31c853100be026c0878ec1163e134c150405f8106010c36a85d504ae027c032805f06963e0438c841d2bda11c2068c0130809032e00980610daa005400c80cb0146027c20285610546189442b862d206e019410a866d27c65a1c02f87232cf61492065c013002a006403086d502ee032c03981690d72189415182450146027c02f83b70af20d342e690371c3a197a065c625021e127c34f86cb010611fc81b80430792027c3348369046d018600a8013003200cc01f8061019605dc068810f093e1a7c365808308fe010c1e4809f046e02ac4ef866908761b8c23340d1806600fc00a8120819704842b04061802a004c00c8033007e05ec0ba8121054a043c59d808308fe010c04f823700be048a00cc187030a48e41a789e102ea1ac2009c015006600fc00986590032161c05392f100ae19343d387d10fee1fe4b2780be80af014c0ba8a010dfe2852029c6770dfe1b7a009c015006600fc009888100a6015c0ba816900e6029c01f80a3013e1c1402f82a30489017e23180810869015e019803f0026220402987cb002a0a8c09087f702fa1abc053805f00ae0d7c38086ff0b59017e0b78057164e1bfc7604057813e028c23f8c99046d014e0298175167e1bfc0538b3480a7188c37f804f814e1a7a009c013003b146416686ca802715e400a8033007e0a8c09087f702fa1abc0278e690372004c00e813a809f15e438a8cfd02cd01260b58678804318b40bc840a802b032c01d96b9274a0054042805700c2050c2bc86270baa0084027821f0092073448781cb0fce06fa027c23d0fce243c2be85a9038e13e2010c085007600540a185790baa186431c84b50c4e4e94030805f009e008402b96b90066032c01f819b00a608f4231821304aa08c417f80d105d60b4c9ee85f30bf606ac02093ed0e1a0d4436c81d3047e15dc12595190ae5074e33981d9038e074c11a41d98b8209ec10b822d0ad5074e35081c7035a135c47182d512fd03462ea86190c7212d4313805f00421a6c020829f0bf203420cdd3a500c2015cb5c80330196087c0cd8149039a072c0df82e9282e01020e6c38301b608fa0e5c1e303a20cf20dfc37d03960734139419b807600540a185790c4e02142ea804919ea18649d2805f004200cc1da82f30336010414f80d100c9032e0658084837b33d4184940282fb086c973860482cf01449d88462824715241c181bf0e761492090c2a3024601441c1873b02420a04292412388c6087c1a7826704d2048c39d850f01aa13fa091c38901aa08fa090c753048a074c19e40338066089c02882270b5e4e94042806100ae014c065c4c1098602e600a803b02864b442bc4057802a00ec0a1810e80a7015c0ec8576806700cc11380910b5e5ae405c805300ce39a49b786af1efe1c547c88f8123e64b6a019d6b9006622bc00d810e8067089c04885af024223e428080a3043a00cc07083db04b2157c0f2817d11aa032c3128835021e04dc87a81a0819703842b38f9b019609e4087c10f02cd032e64c81bf049e002428740338242140410e80a311f2089c04885af062a09142a281ed02fa235446d88c10246159c7cd803301960d2c9338c99037e0cf4004852480673e6c20e86870d9e57043f586e70dd20e8c01940cb8a8a09141c18499000a06f4a1d863521aa032a0ded6510811048e20e85010122) (q (ReplayFast.packedGroup 6 0x58c14195ad08fe043a06fc1a51f463f1c354814503f6103c06f81b503e23e2c118826d1fea0d94b0b88f3258611346438ff683fb069446f88a7044e3ff44138ad683f73f1c0a281a51fce0d9c127822104da07c62318144836b59f40a2cfd7028a06d410c80db1f16148c9a041b59fae16bc7fe875720061a340c280a70d520a8c1528f450d3e1bfc236862282c7036c7c541459fae3fe43ac8ffd0b5e3e8c0a284e30a0a0a8c2a789871fed05167eb8ff90eb23ff434387612006554441d853101bf3fe406f8fd702c616bc0a241639fae40040d28fa30d06058c343821d05460a942a7854b130e52947fb881d051255420b1cfd7028b1d647fe40df9ff24b9c2a59001044e3ff40d288271f4605147e38ad70f1a02fe118846280f33e2c7e3890d1ffd015e06f8280804f01e401392670232046c2d585a5026e18ac07c8341049e02fca1681f108fe010c0b194b901da147429186590cce031cb6283a30216015c41a8ea480af11fc0c586610cb2215c12785df00ae193441995330fa20ce40da80751412280451f8a10836b093c0da873b0d7e0a5480d40bf804e04dc19a8163018e02fc1234057814e015a05fc335017e199c32c8ea4817f042c4578335031604dc0b1801703f6009c93385ab0c5620d441d83a30fa2101425e87f72d7202fa0fdc2f70669053e0b58378804f009c03c80a724ce046408d85b50b56169409b862b00860cd40a7816303160614333866b0bc253f4085926b049e089c2ef96b900ae07ec326942d1066017a0fdc55d0622007403b81fa804f01e493381190b5604dc3158043066a053c0b180dd004e03341438661253901e6933811900f258820b5c2fd04b10346353817b141902fe0fe80d1017e0d941b1816b22950c4e3e887eb03cd0c46129855d000d0c363fa87e5295a10ca08ac11503f90bf617e886e85ef062c0c485e1049e0de417b82fd86ca0d8c8a742f7831606242f0824f10de0de210dc7110b9e086a179d07b20ee1cec83c42e58686530c39b848885c30b7c0ce42dd8e2226aa16ac78b10da1bfc0c6946c859b08cc12a8425065e4752162c03d2d890b060fb824e857f1c6412742b78bd617f405b42b387c6093a158c3e7049d0aae23b804885270a9414e866e84ef19b439383d2827306f400241158a9e04e204cc2770c3a02dc3ce8553022a1bd404c84028513141426a428186ca093a13ec29d07e509e630c82758e2218e212cc221049f09640ba8259050209f496d827d0bae09642898073049e12543e1827501da05fc151829327c63e0408d851b08c6385a13ac27d014e123c289866505462bd432682e08353029c0d4424f84ea09e417f840d070a0aac127847f0106100402183f082f317ac0bc427d84fa0a22155c17704b109f613e827505c2103413c838508fe029c04f80a3079208dc05581f305650a2e0ff808500090a2612c828182ee093a13fc1c12d5509f613c82750a660e14053848f19a61bfc3328137081a028c05784d10c9e09ee1e482aa84f305a412c427582ea0962139c63f0c72185c020425993ea121c0538b8104b209cc5c588750dfe09d458b80830146040c04f8297086a08dc5ac80c3143d09d60b7848684e709cc0538b8084e709cc3268b8884e709cc243862d13ea34e458b80a3013e08dc05589df03e62e0a139c9f5090e0f241eb847f162d096612c848684b7029c072425982f6093e1e0843c8497120429641fb800a4d240fd42498bae193430c81b7048f118c15d42458e420ff42f042418c5600b49af8236847f215c388942c831b184447540f181e2063204cc277013108f621b815a8473027c19642358c0e090208ec047023908b63bb831284570a9438542258f861ca2111c48d0bb5086e2468472842f12342374207891a1b52002c4cd000907fe262800483f7131c00241ef896600120f6c4b50009079625b800483c712a400241db894e00120ecc4a50009075e234800483ab1b2400241d3895600120e7c4bb000907362588004839712fc00241c3897200120e0c5d1000906fe2428004837b120c00241b98bb200120aac57102a906be42d84d883572a0c15f83c303fd06760fb8222827304e4819411384fe044c0ef82c0805700ac0ce8fad039e435a0cec1c308a5066e3c08e4a82fb156400241798bfe0ed20b6c16f02d2085205cd40708861d043a991e6810b021425a84b9017105ae7e7849309363f320b3d23306e62b120b0c4fb2bd5050e0ba8169076e0e14a3983928273490424c9236823b13f497840f181e242cc87981cf0fee4342078c1db038a44d43fb911681db155c00240e183f600c2062c017080a03d2052c5c30d3a15ea03dc0e100f5021e1db816d0c35018604f839a8063196c0188061033208640308087050e0cbc07681390cb6199c33184d5043200c406286e71cba0a5c2b786e900c20ef40438395014a180c30c80170146194c4c580c704a615748b491a3249248dc8799135089a070422040ed8cce086401880c509aa1b9c72e82970ade1ba403083bd010e196c3318395014a180c30c8406814b18ac31388f90dc24ecc00b84a3065e03b2018c6670cb6198c26a8395077a194c0528149029e04e4018856f023a18ac4d1403181e204e4333865b0cc613541ca80a3013e1ba410c8375074e094c2ae803081e304e426a86e90dce0294333808700c2) (ReplayFast.packedGroup 6 0x89c0194051827a22bc2b481271bcd00ce348824f23ca022c2b48033026e0524067892700a220ec1cb80388173015c0e680730c324dd404f80ed02fa189c0f781d90046118c26a80130e6a155421184130172122418d8c7905ca04dc4264093872e024a06bc3c907d6032a069c17506ed01ce039801c815b1b9426e408fa98a0bea045c8af09a901ce00b805703de07b4011808b12f2044c1a7846300e6098c13680a505720d9412783b3080d01ce02b81ef03da008c045897908c60d3c039808f04c209ac15c80a506ca093c2e392a8814b0af47cf8301217d023e02b807303b2023a045c08b00ae0764231826904ce01cc047c0a70aba05e4297408b8046015c0f681ef00e6005c0ec81cd05460294047808b2195023e0118057039a07640f681ef054602940398017011e022c7f2408f8046015c0e681ed03b207bc03982a3014a005c0ef91a90117105c09d8205011609543f687e705f616e406980f3059601ac198811e80e7015c0f781d903da073401180730546023c231813b082e0294045408f80e6005c02b81ef03b207b4011808f04ce09a412e8265014e1ffc2ae852f0bfa02a41138597049e101c15382d1029d023e039804b002e015c0f781ed004613f409d8417013e1ffc05681870096015c0e696ab02ae0c1c0b0825500d6023a056c04d02060e9a052cef11ce2077c70b408f8fce023a039c0a700ae07bc011801703da044c2fa897903ce089c085804b05d610143f3808f021a0ce407c853108b252f404f86590696008429b82350c1a01cc04bcb2302de162a039c0730149023e02b81d9039a16e441685e9016e101a045c20521d901ee09e81370805015e02b8079814e1452033c047014e085a02bc4fd008e085c07286951f09013603d83568073082438440359ed23c043a68f828047029c25080a724661a6402680e50382059c4c5802300824dd2011c0a724661a640268579026e042c4c583b4803f200c0ed85b880130dec20440038012087c00480db012e3ff400f8fff0e7e3fe439d8ffb000640040d288271f4600241488e1f190e3fdc22688d511b607f496e891b09d21394486839d01d20db41b588bd0bc9007e004801f1fea09b4231401f812e3ff40048463000640040d288270012098c1378fc71f160d944c095b48007000c0338fc68007025c7fe802303d6035c7d180390d2a000c47992c312d23e542c0811d1ff21cfc3aa87511ffe400c7fd87eb050a037a001c05701ae025c7fe81eb006a236c00180ab0116060cada80792cda3ed47fa822906c20c8c00f82df0b0500d604b8ffd01ae3e8c4b480e68007035c7c580910ef2062c01c80471f4606947118e211182000c1b0836505be3fd47ca8035011a15c42bf80ff01d60b2c0168069064902360238695001b029c9784003812e3ff4b368003001a246c46081a5073205d407d80e680af00e404b8ffd01ae3e8c33f81a51fce0d9cb368003269e236c460891b073205d4b2a8f95014e1ffa01cc09701ae3e8c7fe81a500120a4470f8ff70072139c27484e500ae3f9c1b3844d11aa236c96e891b032a59b41ce808d015a207c490842c80af025c7fe8ff701ae048c0c58097004600240478655045a07c41368056811f1fac0a18eb1081100e67fb809701ae3ff406c8fa3007219fc0d2800905223f9c1b3844d1aae235446d88dd0a9e4b7448d935b032a59b41ce8465011a02b4047881f078a22ec07440d981ae3e8c7fb8039012e3ff433f81a500460b7c2268f9511ba03649ad882508ca400c2b8812302871fac49e41239ff63e8c00484630e763ffc134826f1f6a079c1058f8a81af087c0044097844e002202bc1eb034a015c7fa40238012089c7fe80231ff6019c7e381230e761d447ff8ff9012e050c3d380d68287388c7108127049d035e0048e23034a38841b0836506ce3fd47f380d7080a09b4200851f0c6a0c92091c0231ff63ff43a7900280cf084c00440238046005c80187eb002e1014801402380ce008a073c2df1f29019e07380670c2e18b43c08e231c42215c3f588330c6a081c12b9239029a03b40be94ad013e13843018127064e04dc0a1821481cf039c09187eb040d048e0d2842b2005039e0738023a006008c15440e78012118c03381ef1fee06943f5883b029a3ff435784131f6a3fd412f826b0ede3f1c7c585631f45036e1098fc680cf185c7fc854f04e900267eb8163028a3ffc00487411ff901960b4865e8013039c7fc8163028a3ffc7eb8e23034a388434382a3054a1d2c801800900ca18cc64385010b5e3fdc7d186850292268c40e94a480cb3f5c0b181451ffe1d2c80180651076048a032cfd702c605147ff80e71ff21d2c80182a5054606943e8900100ca102440e83bb0a2a07bc7fb8681294a019a032c0091fae058c0a28fff01ce3fe43a590030546388c71087f50fca1404021851503a616e411580ef013e10d4abc400981ce3fe428080091f2a3f5c0b181451ffe039c7fc874b20060a94151851503de3fdc03280678b5e3e8a032c037034a1a1416c8065103a048c80040098e3e3f5c0b181451ffe039c7fc874b20060a8c31980db190e16bc10e8f8b1fee3e8c7e394a711aa00247da80670641039e0738fd682c7058c7eb80e71ff1058e0b185af0369058e7fd813b02c606d67eb8ffb0ea63ff20b1cfd704560a943a386b11ffe)))) (q (q (ReplayFast.packedGroup 6 0x89c12e82650002002412780150d161abc14680010006099412e82270012093c00a81e504ce011c0068012802b17b4912836522ca458c39d9166802700040238003030e099412e82270012093c0288013002a101c053953506164bc43d280b6802b005c3f4800a8027005c36784050fd217b2006c187036606c402585a503720bb41664009814e000c0008007001209940c38047001a4bc40e0804b0065003600182670002089c345850b05e50026001825d04ca099c148800100ee01d405380a9076617f42958b35166e2bd459f4003808e021400080130012000c036800d0046038409d8979030e22bc10e894b0d6a00bc15783190f32137c1d340098002000c036800d0012005435a894b001a000c00480151bb206cc00f96c50385007e000800300260034004865d004600540d8801f0d6606cc35a86610b720a5c07780f304aa0bd200fc0230ade15a41ec808a802b008c36980150f8e095200ac00100da004c35b81bd0a0a0392004c003001a008c00486d304aa008c001800d001225e4000801301c200542b680230006003436989792bce000403680130a0a22bc10e80e5050e07040f1831a802b0abcb5c8cd080130004001806d0026008c0708187055e00242d987c50332252a004c023000200340018dd9002603840c382af0ada01b4062821b2cd20aa407a8041061620ec042877f062e04ea001c00d0002004c01180e10056011c00f80a72a924bc40728569006a000c0c382af0012015c2d8801503f24dbc26a40578ad237640a5400986ba1dec3ba81ba8007076c0f2801700460384afb83ef02a20aec26a82af00b607e400185b900121dd4a9a80b680070c7c11982550242000a01ac0a72a92007c0158017001a008c357840507dd007e05380470002004c164802b002e003401180e12a924bc4072856903aa015c0c3837b055e1e6400f87f70e6600d4222401f830e008c726801f013e005202bc0470002004c07292f10ad25524164802b002e003401195f707de064c3f287eb06264c5400f89b701de0d54129402b808e0004009825b0002004c015830925e100ae0ed805f0bae008c07080010026003402b837b0c4e0754157856d0b72073c144863703f207dc3fb839b002a0c7c0159315065e10943a6931c80bf000410381e504e50146028863880af062c33081890576022c4dd83a90ef90146281861325e10036087801b0002004c023800c80971abc09c403385e202a2009c6910d1601b2000c02300660264000809f00260aec26a804704a2043a009c03300e6000404f805702fa008c009810f01063e04040804b0ffe10d432c866b023a161c02f4013806601cc0008245021d000604c803300ae07bc0f680230002004c127806112f209b4028406184d204aa028c979069e0ae413183650149004e000805700e602e43198099006607bc0f6802303ee1354134826d00a2079a000c05700e60a8c05c8033046203b40be81ef03da008c000897903ce0d3c72c80130572097c052806106c20ff41fc842f110223d401c891b073205d40b7835b01a50186011809900ae07bc0f6800112f200cc00982b9008e09ac03980b9069e05f40ec81cd049e01ac1cb817500c216ac2b485f90bf6057c9cb829f007101861a7824f072e079c386862706360954440832f142a0182035c02300ae07bc0f6800100260ae402380b903ce1c3472c807301da189c0ec81cd00d60c6c0988061065d01ae011805703da07bc00089790066004c15c826b03b216ac2b7856900de047432c82968027015c0f681ef00e602e401180010792079c3198033002607dc028c22105a24aa2009c34f12f2093c1b282130149000603980990066015c31381ef03b207b40e68023000213542aa813b03ee09c427a8205084a1222000c0b9013200cc02b81ef04ca097402885f90bf60fd4000838f049e0d94009405180e602e401982650046011c06e826700ae189c0f781d903da0734065956305b6081412a87ed0fce16e40358051011d032e01980470196099406e815707d61092065c073017200cc132802304ba011c06e8057054603b40be862703de07640f681cd007201040658425044201442dc87e701ae133c0b4865f15ea1a4a06bc4130a19032e0c3805700e6189c0ec81cd0f860c9c2dc40b980ae01cc0e6942c8133015c039817d0c321a4401980ed0c4e073401188af043a089c04f951b006202e44748149124d0146035832918cd00ce02b80730c3200cc0e69700806701cc30c805701da05f40f68023013e00cc02880d90e6a1c1c06d809901ae020c95480cf0196037a06bc6190ffe009c1f280cf01ae037e83980d52035036e30c85690bf21c0a04cc05700e603b439a81cd0c324dd404f817d0c4e07b4011846304560aec23c84d51fc60f94093820d01aa1a54419808d0cb6026482c40d980a2015c0e680730c324dd404f80ed02fa189c0f781d900460364041802700961cd402082490696036c2dc83fb18f2118c26a40db88c6155206cc0510066015c03980ed02fa033c39a803901b205a44a2801904ee421a028c03300ae0734039861926ea027c076817d0c4e18b4011950100a24794113808b01720524493883b026e00e406c858702d903661b886931462197a05cc5690342379a019c057039a01cc30c9375013e03b40be862703da008c05c950100a2) (q (ReplayFast.packedGroup 6 0x19142e286c10dde5102046c08d101602ea046c78b0e4a02cc1e84037826e02bc19c82a5054600dc40686cb0dde02ec3174037854a0a7437f80b307a211541f44011802a102409b854b015e004406d91a3072e000403c803705a2087411e4037a33646cc84c8765120e00dc323892d118205dc0804021821600840ae924680f71bfc00a833900f60f7c195858b011a0b5c22a8dbd0c8e1afc13f407b8a96184404a896d120601ec06e40958f9e167203dc07b011b04dc20480f7275e0ffc06082f7052d01ee0bb806e80db0f7c036937d05ad01b61ac8f8101c9018619c806100d720341cb80931de605ec4de89c912062494036806b054a10c2036c40706720d640bc8181079e21443a3843080c305ec0ba8b65016603aa026c9430dfe063439c838080771bfc73e401d823e05a40a140098076002200ac0150d12023400e82072746227c0e0887d0006118a00ec0150d1202346ec82eb05d20b4c0308017081201b43d0861f00f605f410e801d01c2013203dc01709aa00840d1842080db005404693a280c3005404693a3002a14fc6438308809b01ec0b5402180f2000407f401d8d1e056c2b48182802b0234020808d003a0bac00a861901064dd438882a92c16043a00ec2d305d2005404680170812095400e846302ae3e04089810e803b102400b804d00423acc00b8fe52352432c0ef801c80433e0415f8137045608f4057828500c1005604682d30082023412a808d002a026c154831d02d61f1c3ba85b3285a05fc15482f700da03ec0ff853105ee00ecb5c8095028e0074a478021083614dc15186c105a901b63d9887d0c3e0abc0b181a10de21bac036401585d202340c880f1022a169411181cb002e00ec73796b9003a005467d854b00410646108811582fe1c4204dcdd900760644487408d8fda06cc3d587ed0fe2045404688a9013505ae0b5837904b104560c88dd90fc61fcc248409b822a01e404d41b39152005a0d8c8a9055106b643a82a50e4a38b49958202800f001c2318fdc813706ac00084810135034e24081aa814f029c069416d814e05b20d5c0a70ab90696053827c8343029cac94053814e014a010c0a7004100660538018833b029c9354199814e159a0cac0a70b31064e0538214830f029c3824183814e268a0bec0a72b8105e6053964282cf029c24b4163814e08ea02bc0a700ad058605395ba82bb029c472415b814e4c6a0a8c0a718e1053e05395c4829b029c2944025814e00920a5c0a7175505260538696828b029c1714143814e1a4a09ec0a7175904ee0538a008273029c33e4131814e19ea095c0a70cf1049e05386768247029c5d34121814e18ea08fc0a70c4104760538bae821b029c58e4109814e2d7a082c0a707e503fe0e0858481fb041423540fb814e514207ac01b01c903ce07c87ef004d03c60bf81c081df397414b40eb82de2c8a04bc09702f605c41af40e581ca0e7a073c3d707aa2c4a072c0a7002e19e4084832a81c705a41cf40df82e205dc1af40dd82ee0f4a06dd1b302b6209c8d740d9837e012206bc1ab049d0356170824e8197067412740a18142093a062c303049d02e6163824e816f091412740b38662093a054c361109902961b0841e81330d841fd408f83d2093a045d2a9049d02261f6824e810b1af4127407d86c208ba03bc15d049d01ce1b0845080df0d84284406b86c236ca031c5dd049d01861b0963a80bf54fc127405b8be2093a02bce33049d01561b0916a80a30f74127404ba116093a023cfb3049d00d6054824e80674c5c127402fa67e093a015d261049d007e1df824e80272054127400f827a093a006c3610805002e1b08400801312bcb624003814e000c023800100120c2410b40098026000e00780090a9e152c2a8800303ae094c33c80c702de30f2001c0010012153c0238003014e094c978848103820a2a001c00d000600242a781cf001e09841358047131602a4127800b044e166a005c0170016038c7ea8365203d0036004854f03b600042fe85270019002600b801f001200040118405010a001c078801c803f000c007826104d600040c7924924521fa48b4925f11ea246c2b28398801f02140074015a1e644d40e39240801f00240008023002a003c003801f01aa4124822907b20f2413c0e28414803f084c001400f801e00042a7854b0a82154412580a71be500561138002801f00040448001034e0024001800f04260a3a007c10f002a189c00480470002008c00f802b005e00540008023001e411401990ef0d820edc0598674805f000c12f8015001208c40008023021e00bc00790f1208a42cc85e86a300aa243447992d3035a0bfc19d825521a100ce10381cf0a15003e00a80090002003c10381cf000e07142859048801f008c00080030012005412f8627001e00cc36181dd038e1c440f18ea1222e0c6c12a40338012000400a8231247e44cc83b830f22c61a8c02a890d11e64b4c0d682ff04a900be0118001008e002400a801f0c4e00ae2eb80f1000e00ac017807d0066012c1878f630069012e0ee81c71d42445c01ac7e7095d00ce8778e8121660744257870d21a100be0e7954f0fca018cb62402b937643cc89a92490c6e553c0e380fd060a48f200fc8572c520aa2004c00304ce0004004854f0496003400ac54f0027000413c400d814e094a004d4530006) (ReplayFast.packedGroup 6 0x7c02d4065803a007c02387cb0022016e0bb8640805f0074023801f005e1f2c020805b0022185202dc01d0c3205a4a8d937506de0e346828710808f215c0d88016805f00bc02380650097263c00e4047803e00e201bc1a90d8d00be0b483b7003a007c01b80710b96061c2c3838d08b60ab449c84750c61008600e80110c79007e00e804b0c5a008415487170c4a152c036807b0c1a021c2e18071011a05a43dc86db0dae197c269801f101e164c51e87911d1a04bc09a813308fa11ec4a089510df61bf41da84ed01f2117c45094b0803f01b401082a9009618b40438071011a1ee40b4865f0e461aec3888627001e004c11c81bf005e011c00f80cb07260f2415a8111068a49dc429402f8066040c009800f0cbe1aec0518371019e1cd405c805b016a396c01783270636035a046c2a90119021e00e871700420aa4025806d00f6152c3168075010e02360b683b6810f007422d860d25be508c3ef8a4080f705a41c6406d803a012c0108717010603e401383c900da01c403a807b112a4b7c1f48643016101ee35681f280e303b413c406d803a012c0418027079203e409b854b014600841548717013e01b435686450cea032430685c309a61c8c4f280ab29be25044a8894d09e252c44e986f90f025534031406d803a012c0418027079204dc051802105521c5c04f87b900da190c33880c901564a8a036c5cd0096020c01383c900420aa4036801d0c1a0aa403b86cd101e0eac4f286c512a23e0412a819e80db007404181030c1a1ee401383c9026e152c051809f01920c1c21a80ab03921c1c4ef88530cde0a4c4e7889513624a3c38886b902aa0362025c01d0042027c0bb80e50d560cac09b815301460f2406480ab03e6277c32b40218042193401bc17701c50086010801d013e028c09b807701920ac40098625076a009c2a5862b0c9a023c0f9967b077a06ac3838f650339008600e8625026e0ed401380a30a96193404f8103004203240f98435039206ac00587070e6a0d64817812923c100860bb86aa803b00dc0258121024e007409b80210c9a11fc04f80a302720f24064806d02623e0408281a5112a1c4413c8531000203b44d880cd2cb61ae406c406d803a012c01b81210042027c093813701460324055864d02721ee408f85cd08fe0f24154808301f204441a2844f0e2209e4298800101da0524b208723135a231442988a5025a01b44e940218096008200ec01d0097012c0bd81750295012e02580a7054a05d409d8071150214e408480b1024501c60258175014e1ee409b809f0106010c09d80c90156009c1e482a510f61c4413c8531000203b409183370e462ad445c899313a603a43b4806d929a01c435c82ab0a2d012e01b817500960472030c80f0531012e326813c806f012c0ba8036809700dc053803700c2052c02592db000214c42eb809f027621d40418137014603240558103060e0e8437681c900d2048c0d48109066e01244c986b928c9012e030814b103a04f4025806d028a0104a8d406d81e6020a030c17b006d012e01b816f021900de40e80210c32047c42d803702861b1c298804b057e3e049f181050156024414e94050002274c45e899901d2519403880750d721c44076804f81b20332025c0210c32207401b81430d8e14c4041804301f2049c23f83c910b6047c0988111281a27444e988c9129a012c03080ed02921c8c04f82370156145c2c686f7009d01862e594748097065408f403782d2047a010c12b02ee047a00dc0ad2d063a92008c0210022207420486ff006e0394195854b009647bc00d86470b1604944cd404b81ca0cac355881d0812006c323815b0f16492c0d580a304f6134201bc0110dfe20742048159029e47bc211803e804305c402580210c22151c3e7896f109225b448185c512e2258462b402180c201b42a3804b006e207420486ff0f021e2c0bd80b300420fa2036c6110a8e012c3e7896f1092207437f880d1de620a43c5878108121f3c4b98999004218bc283908880c318442a3804b0f9e25bc42480110dfe2074030880d1de620a43c0838b0c3e042c0a640618c22151c02587cf12e225844b7884912da240c2e2817b0c221b5c36d82cf0e3a4cb201bc037009705ec2ce40378a8e18443e7897313320fda008c03702f6012c01b881d00c20a6c008808d001e005420486ff116202bc22e80948097207401b8011011a49a401b881d00c20a6c008808d009605cc62585bd0e4a080201bc81d00220234072804b006e523c2a3861100da0e341f4807b0566192203dc7cf1fe225b201bc81d0022023407285470096184401b87cf12da240c03695ff071901b630885470f9e25bc37f8ece806f2074008808d010e0392008c81d00d600440728087103a01ac008803701ca005404d8171071900de072880d006e1e2c05d40378ae2203440e832b01ba02ea008c06d103a00dc05f801080db2074035801500da036c3c5807b291d03760b8838a81b7207400a806b0b3a026c03d84288137184419c96ab0c3e042c0e0854301ea1f3c2a6897080db203430886ff105226f44e3890312ea01b42a395131c6e1f3c2dd96ab0c8901ae19c806a811b02340d68060812b496c0a791b2811b1bfc09b80af0672023419584550c8d023601b86ff026e152c0578611067202544b8897312c226643b3876b011a))) (q (ReplayFast.packedGroup 6 0x22039c2a1001101be00e82c3001101b61d8800880d729ac004406793be0072032d2a30039017e51a801c80b7289400e40579e360022029c4d300390146304801c8007000c50a404d854a0022024c3cb001100fe29a801c8077152c00e403980062eda018c003164d00b60018b68805705d40044029879e002200dc33f0011005e00380ed0029001e003807100190056004800302f6136a003c0150046005c004801d0a960a940bf800708c201d45874017802a031c0d3800c802b0024011800d002a3c8c00b817500122c4c5408b24802f002400680151e4605d40f98a11150227b200ac009000600340088083034e05d40838103018602f450a802c8023000c01c400d8012000c0bd81750af228340f98bc08007002400e881d0dfe005c3138003053600542a58619001a003c0088001233e3bb402b4011803a002443a80031462004400d805a804705bc004401b803a00340298016801b00240018015053608c40088397079a00342084015803a002400b861910ea000c51886ff044e024c00a801102de05d40458b1f00763ac45904015802e0004184806704f1000e00e854b003600740048029002a0a440018093002e186437f803f002221d4045841302de05d47588bc5009a00ec58f40038012007443a86ff08b2000c1c0871b128626547164015803a002404982c100221bfc40e84d500460a942d1801505ce059c328804c8053207401480170c321b1a014c01b0092005c30c87110052000440e809f00be0b040458151029e06dc018817d0056005c30c808b0206014202fc01d0012005c07680110c223bcc4e3894729f6134c02dc16f0499014600b8619103a053c10e81b701dd01260d48009003a0004152804900a2116c02d8397044e151202dc01d002e0004029c04900a21bfc01d805f002d0146008804d801205bc12140499d62005a014c71b003a002443a82a51c5a265442489931206580c20982ce80370024008817502de2c4a00bc009002205ec0b781751645004600e8009009605d40248011016606b45b24011803a002443a804900222074203804d00f206e40d580170a960a941cb809300d60bbc1dc801b0d721064063880500fa00a2024c01d0012028c04f808302ea1bfc0d680510092014c05b89ed01fa2d8a029c01d0012014440e86190d8e028c0418027013e0a9409b8397012605840a780a50332107466780c880a3007400481ad054a21d437f8083004e0f245e281750c222d847c080b716e60e5c2f3404d8012007443a854b054a468c37f8227248d012e0bd80088093020c01dc01d01f2065c038402b81b20c1a00cc7110009005e03c80d28013007400b8009008e152c024864b0032162c0b88e3706be25b409b8903280a01bc4ab83d28033007400480490c961a9c02380170032020c01380f90792010c01583d31f0201bc4e7928f1e6a012c038809f0c9a19b411b83690c3500ae00e80190106009c1e480f9001201243258047002e203ca0283ab139e19b49478f3500e1006600e862d001201243258047002e203c03981930056175c3078019009600ec15687811272273c037884f06b231942ca86b90b7d0126085861f00120ed409b835f02e2162c18480011c51010662c801c805718b43268192802f007400b8009008e00ac3078019009a202c020835f009215d446989cf13aa161c4ba864b055a012c2c585471c6d012e004860f00e2012c336402b80a20ac401982df01be00ac2c588810325013600b8085016e0132024c6a70141010600e80110c5a02dc0c9402f80f21c4c0d54017803a0024020858b0a8e18241e98725005e01dc00b809f0066028c0b8835f057e054c2ba83c90f7a01fca5b866d0b7a03f43254041803a00bc004862d07a6011c32680330326186c01387b907921cac44a80710cd900be00e802f0a86002430783d303ea00644058725053a1d9c02089930f7a240c2ba92e1057e0d7a017c02f0091013600e80090c1e162c288866c80930074004860f07a607d4518866c805f01c40174041803a38b49959680805f0074004860f07a6162c392829d07ee08044c9858f12065a02002c00500020122010c6f90335007e00e85d70e220aa49fa4009803e00bc31581370042186436380830086002405b82bf009a50b4020805b00a601c43838735013e0004064834b2cb6033406c846304563be41864053803e00bc0108009016e0afc02d804d00a633ec09f8119052d016e00e86df0d8a06bc35240538c321b1ca168041016e020c124834703510136010802f001202dc30c801f0d8e04dc2d28635009a057a004c021005e007c02d806500e2031c03a8cfb0b4a031c67d81190b6e16ac09f80710c3218ac0048297031606240db80531fda00fc1b38fd280cb016c01780210106010c00f8103013e10d436f804b0d99016e01780210106010c0138619003e1b1c005811b27c64c44048804d008218d404c822506b203dc235824103921c1c79681291c71013600e80210c32007c363802f00024c440418047285a546c38881a900ea030c162903f20521c9422d83e880430074017805b00420afc7c082f902ee0f7a010c01d00b6202c30886ff003e011c0328021005e152c03680b302ee0b5c9be89cf13a2161c42488c90c8e20a42e182ad0f0e1b2c02686f680db016c0238177003a0b5c26c83de80b7) (q (ReplayFast.packedGroup 5 0x14c4023804d00962c8c03886bf0b924da437c80c500c5002e000802300060014592804713ba002c20287b900ae00a44e889d312c22664006800700e214c435f806b0b920184026809f0ed61f5c58980750ed21be43c080f701461c6c15b8374801b008c0018005164a2c7c01f805300e62c3a005c0290002008c0018005164a002c58f804100be0b74591400b800e14c40118003000a2c943dc805713a2274c4b0899900162c8c02881168017000400385310046000c0028b25008e01c435f85c9009a1f5c010876a800b000432680970007011c0008005001a193404180270792002c1588011016201c4508800313e10046000800d0146027c326803b002208dc5088a0500a601cc4f040118002002c06080ab001a020c01383c90c9a001409b94bb00ca281411c400b8002003404180270792027c32680050c4a002c03b805901560044ad380cd00d2005435c801903521afc31c8b79003e2ed200ac015297601945da40118002027c041807700b2004c05180270c4a001c235856f199d0036002801100962d945bb807b001a2eca008c00d0096000404f80a303560ac40028137141a2ecc5bb834b009200445df815f0156019a008c001056200145bb804900a6013401d806f101e1c8c4f287bd03724fa44c984770ed21ae414540059f020004002864d0f86046c0088007005e15bc11281370146027c1d080c88023001400087350c9a06ac01d804b06b2083c03e4005800a3e0415f93e32d0e027c05583c90022596c0668069002e1ae400d86bf0031006e5b38bb5101e007200bc80f002a2d9c00e8bb4802b013401d89b100ce2d82008c001000a4f8c7c0803b026e01c4061823913da01ac50840058002001406881f2800b101415f811b007606ac00283ff03c2012c1074005800200ec0c78f67009a468c09b862b0c4a05943f4809104c202a2001c01b00c1000600080150c3200dc008802b000600540418043013e0502000c011004a000400a801700aa0012012c001002a004409b8083016e01fc04f803d0332032402e804500490016041809f2cb60162000c005000200ac0164001805600140408015009a1c4400b8039000600c405a87270106016c13c809f00b21ae4000804e810308fc00a4005800a01fc0084031804600c203fc081013e028c21a80558056000a002c045002a1c440cc80e1013e0154002817d09aa028c03f4055808a06fc00a8025016e0042012c017002a189c30c80e103320a5c01280a3013e015475284d500ff09440084045830a00540088045013e10d408180828013039c004407d813a002200ec3ab003901ee03f801c80f31cac00e40759bf2) (ReplayFast.packedGroup 2 0x56000402680230006001c58f800b001e004c0238005006a0f245e280330df2035403140058046000c0028b250f72001c58f80471626002403c4007800e14c40118003000a2c94023800d162601ac036807113aa2c8c4ba80510f9d0036000800b0026008c0018005164a022403a87b9000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41477 : (runProg 6 (evenMask 217) (s41477,get4 s41477 0) p41477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [18] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h56 h63 h70 h76 h78 h84 h90 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3101,Z6846,(R u1 Z3 1)⟩,⟨Z1082,(R Z4090 u76 76),Z7778,Z1082⟩,⟨Z1619,Z5232,Z1619,Z1619⟩,⟨(R u109 Z2327 109),Z5844,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3302,Z7164,(R (R Z190 u72 72) u84 84)⟩,⟨Z1193,(R Z4362 u22 22),Z1193,Z1193⟩,⟨(R u107 Z1815 107),(R Z5360 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z6326,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3557,Z7501,(R (R Z485 u14 14) u26 26)⟩,⟨Z1361,Z4684,Z1361,Z1361⟩,⟨(R u70 Z1985 70),(R Z5478 u22 22),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2759 u22 22),Z6492,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3794,Z7652,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1505,(R Z5004 u76 76),Z1505,Z1505⟩,⟨Z2201,Z5663,Z2201,Z2201⟩,⟨Z2946,Z6700,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3169,Z6863,(R u65 Z26 65)⟩,⟨Z1134,Z4206,Z7798,Z1134⟩,⟨Z1636,Z5266,Z1636,Z1636⟩,⟨(R u109 Z2363 109),Z5990,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3325,Z7260,(R u78 (R u70 Z282 70) 78)⟩,⟨(R u56 Z1219 56),Z4488,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1862,(R Z5385 u84 84),Z1862,Z1862⟩,⟨(R u49 Z2579 49),Z6378,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z571 16),Z3613,Z7531,(R u16 Z571 16)⟩,⟨Z1395,(R Z4931 u76 76),Z1395,Z1395⟩,⟨Z2029,Z5521,Z2029,Z2029⟩,⟨(R u63 (R u56 Z2792 56) 63),Z6542,(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z936,Z3842,Z7675,Z936⟩,⟨(R u90 Z1546 90),(R Z5024 u76 76),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u107 Z2228 107),Z5700,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2982 90),Z6781,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3206,Z6883,(R u65 Z65 65)⟩,⟨Z1156,(R (R Z4254 u22 22) u84 84),Z7836,Z1156⟩,⟨Z1669,Z5290,Z1669,Z1669⟩,⟨(R u49 Z2490 49),Z6028,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z343,Z3417,Z7424,Z343⟩,⟨(R u90 Z1283 90),Z4560,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1882,(R Z5415 u84 84),Z1882,Z1882⟩,⟨(R u56 Z2646 56),Z6418,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u109 Z659 109),Z3671,Z7571,(R u109 Z659 109)⟩,⟨Z1421,(R (R Z4952 u22 22) u76 76),Z1421,Z1421⟩,⟨(R u56 (R u8 Z2059 8) 56),Z5540,(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u56 Z2844 56),Z6586,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z990,Z3875,Z7711,Z990⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5049 u76 76),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u43 Z2245 43),Z5754,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3033 107),Z6804,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 (R u56 Z3269 56) 63),Z7129,(R u65 Z117 65)⟩,⟨Z1177,(R Z4306 u84 84),Z1177,Z1177⟩,⟨Z1754,(R (R Z5321 u22 22) u84 84),Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z6168,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3498,Z7455,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u90 Z1344 90),Z4612,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z1939,(R Z5449 u22 22),Z1939,Z1939⟩,⟨(R u49 Z2700 49),Z6456,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z773 u80 80),Z3721,Z7612,(R Z773 u80 80)⟩,⟨Z1466,(R Z4972 u76 76),Z1466,Z1466⟩,⟨(R (R Z2101 u72 72) u120 120),Z5563,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u56 Z2860 56),Z6628,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z1006,(R (R Z4058 u76 76) u84 84),Z7756,Z1006⟩,⟨(R u63 Z1588 63),(R Z5211 u22 22),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u45 Z2306 45),Z5781,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3080,Z6825,Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3105,Z6850,(R u1 Z8 1)⟩,⟨Z1091,(R Z4098 u76 76),Z7784,Z1091⟩,⟨(R Z1623 u127 127),Z5250,(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u45 Z2331 45),Z5866,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z194,(R (R Z3311 u120 120) u127 127),Z7168,Z194⟩,⟨Z1197,Z4388,Z1197,Z1197⟩,⟨(R u107 Z1828 107),(R Z5368 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),Z6340,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3575,Z7505,(R u78 Z503 78)⟩,⟨Z1369,Z4704,Z1369,Z1369⟩,⟨Z1990,(R Z5483 u22 22),Z1990,Z1990⟩,⟨Z2777,Z6506,Z2777,Z2777⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3811,Z7656,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1513,(R Z5009 u76 76),Z1513,Z1513⟩,⟨Z2205,Z5669,Z2205,Z2205⟩,⟨Z2957,Z6736,Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3179,Z6868,(R u65 Z30 65)⟩,⟨(R u70 Z1138 70),Z4214,Z7807,(R u70 Z1138 70)⟩,⟨Z1640,Z5271,Z1640,Z1640⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6000,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3333,Z7398,(R (R u70 Z296 70) u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4504,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1867,(R Z5392 u84 84),Z1867,Z1867⟩,⟨(R u113 Z2602 113),Z6388,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3632,Z7535,(R u16 Z582 16)⟩,⟨Z1400,(R (R (R Z4937 u22 22) u76 76) u84 84),Z1400,Z1400⟩,⟨Z2044,Z5525,Z2044,Z2044⟩,⟨(R u63 Z2801 63),Z6554,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z959,Z3848,Z7681,Z959⟩,⟨(R u90 Z1550 90),(R Z5030 u76 76),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u107 Z2233 107),Z5710,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2987 90),Z6787,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3210,Z7089,(R u65 Z69 65)⟩,⟨Z1160,(R Z4272 u84 84),Z7841,Z1160⟩,⟨(R Z1675 u80 80),Z5298,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u49 Z2496 49),Z6120,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3434,Z7429,(R Z347 u72 72)⟩,⟨Z1293,Z4568,Z1293,Z1293⟩,⟨Z1886,(R Z5423 u22 22),Z1886,Z1886⟩,⟨Z2662,Z6430,Z2662,Z2662⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3680,Z7577,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1431,(R (R Z4957 u22 22) u76 76),Z1431,Z1431⟩,⟨(R u8 Z2064 8),Z5545,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u56 Z2848 56),Z6596,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z994,Z3879,Z7735,Z994⟩,⟨Z1572,(R Z5196 u84 84),Z1572,Z1572⟩,⟨(R u43 Z2250 43),Z5761,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3047 u127 127),Z6809,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 (R u56 Z3273 56) 63),Z7139,(R u65 Z127 65)⟩,⟨Z1181,(R Z4332 u22 22),Z1181,Z1181⟩,⟨Z1769,(R Z5328 u84 84),Z1769,Z1769⟩,⟨(R u113 Z2518 113),Z6204,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3505,Z7460,(R u8 (R Z376 u6 6) 8)⟩,⟨(R u90 Z1348 90),Z4626,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z1960,(R Z5457 u22 22),Z1960,Z1960⟩,⟨(R u113 Z2713 113),Z6466,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z3738,Z7622,(R u16 (R u8 Z782 8) 16)⟩,⟨Z1472,(R Z4977 u76 76),Z1472,Z1472⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5569,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u56 Z2865 56),Z6672,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z1014,(R (R Z4063 u22 22) u76 76),Z7762,Z1014⟩,⟨(R u63 Z1592 63),(R Z5215 u22 22),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u109 Z2314 109),Z5791,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3087,Z6830,Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3137 109),Z6854,(R u1 Z18 1)⟩,⟨Z1123,(R Z4110 u76 76),Z7789,Z1123⟩,⟨Z1627,Z5256,Z1627,Z1627⟩,⟨(R u45 Z2337 45),Z5976,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z3315 u120 120) u127 127),Z7206,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1201,Z4402,Z1201,Z1201⟩,⟨Z1843,(R Z5374 u84 84),Z1843,Z1843⟩,⟨(R u113 Z2554 113),Z6352,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3585,Z7513,(R u43 Z522 43)⟩,⟨Z1383,(R (R Z4922 u22 22) u76 76),Z1383,Z1383⟩,⟨(R Z2017 u47 47),(R Z5491 u22 22),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2781 u120 120),Z6518,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z3823,Z7661,(R (R Z905 u22 22) u26 26)⟩,⟨Z1517,(R Z5014 u76 76),Z1517,Z1517⟩,⟨(R u43 Z2214 43),Z5682,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2970 u26 26),Z6742,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3184,Z6872,(R u1 Z38 1)⟩,⟨Z1148,Z4224,Z7812,Z1148⟩,⟨Z1647,Z5277,Z1647,Z1647⟩,⟨(R Z2456 u47 47),Z6010,(R Z2456 u47 47),(R Z2456 u47 47)⟩⟩,⟨⟨(R u8 Z308 8),Z3341,Z7403,(R u8 Z308 8)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z4520,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1874,(R Z5398 u84 84),Z1874,Z1874⟩,⟨(R u113 Z2614 113),Z6400,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u45 Z634 45),Z3641,Z7541,(R u45 Z634 45)⟩,⟨Z1409,(R (R Z4942 u76 76) u84 84),Z1409,Z1409⟩,⟨Z2049,Z5530,Z2049,Z2049⟩,⟨(R (R Z2835 u120 120) u127 127),Z6562,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z980,Z3860,Z7686,Z980⟩,⟨Z1554,(R Z5036 u76 76),Z1554,Z1554⟩,⟨(R u107 Z2237 107),Z5715,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2991 90),Z6793,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 (R Z3235 u47 47) 63),Z7108,(R u1 Z89 1)⟩,⟨Z1164,(R Z4284 u84 84),Z7845,Z1164⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5305,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2506 113),Z6136,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3464,Z7447,(R Z351 u72 72)⟩,⟨(R u90 Z1336 90),Z4580,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z1890,(R Z5428 u22 22),Z1890,Z1890⟩,⟨(R (R Z2677 u84 84) u120 120),Z6438,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z3707,Z7589,(R u78 (R u70 Z717 70) 78)⟩,⟨(R Z1435 u26 26),(R (R Z4961 u22 22) u76 76),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u56 (R u8 Z2069 8) 56),Z5551,(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨(R u56 Z2852 56),Z6604,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z998,Z3883,Z7740,Z998⟩,⟨Z1577,(R Z5200 u84 84),Z1577,Z1577⟩,⟨(R u107 Z2270 107),Z5766,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3065,Z6813,Z3065,Z3065⟩⟩⟩,⟨⟨⟨Z141,Z3277,Z7144,Z141⟩,⟨Z1185,(R Z4342 u22 22),Z1185,Z1185⟩,⟨Z1780,(R Z5333 u84 84),Z1780,Z1780⟩,⟨Z2522,Z6302,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3519,Z7476,(R u65 Z440 65)⟩,⟨(R u90 Z1352 90),Z4640,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R Z1967 u6 6),(R Z5462 u22 22),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2720 113),Z6474,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3760,Z7643,(R u16 (R u8 Z786 8) 16)⟩,⟨Z1480,(R Z4994 u76 76),Z1480,Z1480⟩,⟨Z2155,Z5575,Z2155,Z2155⟩,⟨(R u49 Z2902 49),Z6680,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z1065 u22 22),(R Z4074 u76 76),Z7767,(R Z1065 u22 22)⟩,⟨Z1601,(R Z5220 u22 22),Z1601,Z1601⟩,⟨(R u109 Z2319 109),Z5800,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3093,Z6838,Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3151 109),Z6858,(R u65 Z22 65)⟩,⟨Z1128,(R Z4192 u84 84),Z7794,Z1128⟩,⟨(R u16 Z1631 16),Z5261,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5984,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3319,Z7237,(R u65 Z232 65)⟩,⟨(R u8 Z1209 8),Z4414,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1853,(R Z5379 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z6364,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3601,Z7526,(R u107 Z556 107)⟩,⟨Z1391,(R Z4927 u76 76),Z1391,Z1391⟩,⟨(R Z2022 u47 47),(R Z5497 u22 22),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2786 u120 120),Z6534,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u90 Z926 90),Z3829,Z7669,(R u90 Z926 90)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5019 u76 76),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2224 43),Z5691,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2975,Z6758,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3189,Z6877,(R u1 Z45 1)⟩,⟨Z1152,Z4236,Z7826,Z1152⟩,⟨Z1660,Z5285,Z1660,Z1660⟩,⟨(R Z2483 u80 80),Z6018,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z326,Z3392,Z7410,Z326⟩,⟨(R Z1276 u26 26),Z4544,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1878,(R Z5405 u84 84),Z1878,Z1878⟩,⟨Z2628,Z6410,Z2628,Z2628⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3653,Z7558,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1413,(R (R Z4946 u76 76) u84 84),Z1413,Z1413⟩,⟨(R u56 Z2055 56),Z5535,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z2839 u127 127),Z6574,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R Z984 u84 84),Z3866,Z7700,(R Z984 u84 84)⟩,⟨(R u90 Z1558 90),(R Z5042 u76 76),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u107 Z2241 107),Z5744,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z6798,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z3265 63),Z7115,(R u1 Z102 1)⟩,⟨Z1168,(R Z4294 u84 84),Z7850,Z1168⟩,⟨Z1731,(R (R Z5316 u22 22) u84 84),Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z6156,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3491,Z7451,(R u8 Z360 8)⟩,⟨(R u90 Z1340 90),Z4596,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u45 Z1904 45),(R Z5445 u22 22),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2681,Z6448,Z2681,Z2681⟩⟩,⟨⟨(R Z750 u47 47),Z3715,Z7601,(R Z750 u47 47)⟩,⟨(R u90 Z1443 90),(R Z4968 u76 76),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2086,Z5556,Z2086,Z2086⟩,⟨(R u56 Z2856 56),Z6616,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z1002,Z3934,Z7744,Z1002⟩,⟨Z1583,(R Z5205 u84 84),Z1583,Z1583⟩,⟨(R u107 Z2276 107),Z5772,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3074,Z6820,Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z161,(R u56 Z3281 56),Z7159,Z161⟩,⟨Z1189,(R Z4350 u22 22),Z1189,Z1189⟩,⟨(R u43 Z1789 43),(R Z5352 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),Z6314,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z459,Z3525,Z7482,Z459⟩,⟨(R u90 Z1356 90),Z4656,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u70 Z1979 70),(R Z5468 u22 22),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2734,Z6482,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z796 16),Z3765,Z7647,(R u16 Z796 16)⟩,⟨Z1493,(R Z4999 u76 76),Z1493,Z1493⟩,⟨Z2176,Z5653,Z2176,Z2176⟩,⟨(R u113 Z2928 113),Z6690,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1071,(R Z4082 u76 76),Z7772,Z1071⟩,⟨Z1609,Z5227,Z1609,Z1609⟩,⟨(R u109 Z2323 109),Z5826,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3097,Z6842,Z3097,Z3097⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3102,Z6847,(R u1 Z4 1)⟩,⟨Z1083,(R Z4092 u76 76),Z7781,Z1083⟩,⟨(R Z1620 u127 127),Z5233,(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u109 Z2328 109),Z5850,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3303,Z7165,(R (R Z191 u76 76) u84 84)⟩,⟨Z1194,(R Z4364 u22 22),Z1194,Z1194⟩,⟨(R u107 Z1818 107),(R Z5361 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),Z6328,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3559,Z7502,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1362,Z4688,Z1362,Z1362⟩,⟨(R u70 Z1987 70),(R Z5479 u22 22),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2768,Z6494,Z2768,Z2768⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3800,Z7653,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1506,(R Z5005 u76 76),Z1506,Z1506⟩,⟨Z2202,Z5664,Z2202,Z2202⟩,⟨Z2947,Z6708,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3171,Z6864,(R u65 Z27 65)⟩,⟨(R u70 Z1135 70),Z4208,Z7803,(R u70 Z1135 70)⟩,⟨(R u16 Z1637 16),Z5268,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5992,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3326,Z7261,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z4492,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z1863,(R Z5387 u84 84),Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z6380,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z576 16),Z3614,Z7532,(R u16 Z576 16)⟩,⟨Z1397,(R Z4932 u76 76),Z1397,Z1397⟩,⟨Z2032,Z5522,Z2032,Z2032⟩,⟨(R u63 (R u56 Z2795 56) 63),Z6544,(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨Z941,Z3843,Z7677,Z941⟩,⟨Z1547,(R Z5026 u76 76),Z1547,Z1547⟩,⟨(R u107 Z2229 107),Z5705,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2983,Z6783,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3207,Z7073,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1157,(R Z4260 u84 84),Z7837,Z1157⟩,⟨(R Z1672 u80 80),Z5292,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2491 49),Z6112,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z344,Z3418,Z7425,Z344⟩,⟨(R u90 Z1284 90),Z4562,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1883,(R Z5419 u22 22),Z1883,Z1883⟩,⟨(R u56 Z2647 56),Z6420,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u109 Z660 109),Z3672,Z7572,(R u109 Z660 109)⟩,⟨Z1422,(R (R Z4954 u22 22) u76 76),Z1422,Z1422⟩,⟨(R u56 Z2061 56),Z5542,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2845 56),Z6588,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z991,Z3876,Z7722,Z991⟩,⟨(R u90 Z1563 90),(R Z5054 u76 76),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u43 Z2246 43),Z5756,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3035 107),Z6805,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z3270 63),Z7133,(R u65 Z118 65)⟩,⟨Z1178,(R Z4308 u84 84),Z1178,Z1178⟩,⟨Z1755,(R (R Z5322 u22 22) u84 84),Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6180,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3500,Z7456,(R u16 (R u8 Z371 8) 16)⟩,⟨(R u90 Z1345 90),Z4614,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z1943,(R Z5451 u22 22),Z1943,Z1943⟩,⟨Z2705,Z6458,Z2705,Z2705⟩⟩,⟨⟨(R Z774 u80 80),Z3722,Z7618,(R Z774 u80 80)⟩,⟨Z1467,(R Z4973 u76 76),Z1467,Z1467⟩,⟨Z2102,Z5564,Z2102,Z2102⟩,⟨(R u56 Z2861 56),Z6654,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z1007,(R (R Z4060 u76 76) u84 84),Z7758,Z1007⟩,⟨Z1589,(R Z5212 u22 22),Z1589,Z1589⟩,⟨(R u45 Z2309 45),Z5786,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3082,Z6826,Z3082,Z3082⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 (R u45 Z3108 45) 63),Z6851,(R u1 Z9 1)⟩,⟨Z1093,(R Z4100 u76 76),Z7786,Z1093⟩,⟨(R Z1624 u127 127),Z5252,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u45 Z2332 45),Z5898,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3312 u120 120) u127 127),Z7170,(R u1 Z206 1)⟩,⟨Z1198,Z4392,Z1198,Z1198⟩,⟨Z1833,(R Z5370 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2551 113),Z6344,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3579,Z7506,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1371,Z4722,Z1371,Z1371⟩,⟨Z1996,(R Z5485 u22 22),Z1996,Z1996⟩,⟨Z2778,Z6510,Z2778,Z2778⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3813,Z7657,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1514,(R Z5010 u76 76),Z1514,Z1514⟩,⟨Z2206,Z5674,Z2206,Z2206⟩,⟨Z2958,Z6738,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3180,Z6869,(R u65 Z32 65)⟩,⟨(R u70 Z1140 70),Z4215,Z7808,(R u70 Z1140 70)⟩,⟨(R u16 Z1641 16),Z5272,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6005,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z300,Z3335,Z7399,Z300⟩,⟨(R (R Z1249 u84 84) u120 120),Z4508,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1869,(R Z5394 u84 84),Z1869,Z1869⟩,⟨(R u113 Z2603 113),Z6392,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z584 16),Z3633,Z7536,(R u16 Z584 16)⟩,⟨Z1401,(R (R Z4938 u76 76) u84 84),Z1401,Z1401⟩,⟨Z2046,Z5526,Z2046,Z2046⟩,⟨(R u63 Z2807 63),Z6556,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z960,Z3854,Z7682,Z960⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z5031 u76 76),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u107 Z2234 107),Z5711,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2988 90),Z6788,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3220 63),Z7092,(R u65 Z70 65)⟩,⟨Z1161,(R Z4274 u84 84),Z7842,Z1161⟩,⟨(R Z1677 u80 80),Z5300,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2499 49),Z6124,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3437,Z7433,(R Z348 u72 72)⟩,⟨Z1306,Z4570,Z1306,Z1306⟩,⟨Z1887,(R Z5424 u22 22),Z1887,Z1887⟩,⟨Z2668,Z6432,Z2668,Z2668⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z3683,Z7583,(R u78 (R u70 Z705 70) 78)⟩,⟨Z1432,(R (R Z4958 u22 22) u76 76),Z1432,Z1432⟩,⟨(R u56 (R u8 Z2065 8) 56),Z5546,(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨(R u56 Z2849 56),Z6597,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z995,Z3880,Z7736,Z995⟩,⟨Z1573,(R Z5197 u84 84),Z1573,Z1573⟩,⟨(R u43 Z2251 43),Z5762,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3052,Z6810,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 Z3274 63),Z7140,(R u65 Z128 65)⟩,⟨Z1182,(R Z4334 u22 22),Z1182,Z1182⟩,⟨Z1772,(R Z5329 u84 84),Z1772,Z1772⟩,⟨(R u113 Z2519 113),Z6296,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z406,Z3506,Z7463,Z406⟩,⟨(R u90 Z1349 90),Z4628,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z1964,(R Z5458 u22 22),Z1964,Z1964⟩,⟨(R u113 Z2714 113),Z6468,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z783 16),Z3756,Z7623,(R u16 Z783 16)⟩,⟨Z1474,(R Z4991 u76 76),Z1474,Z1474⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5570,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u56 Z2866 56),Z6674,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z1042,(R (R Z4064 u22 22) u76 76),Z7763,Z1042⟩,⟨Z1593,(R Z5216 u22 22),Z1593,Z1593⟩,⟨(R u109 Z2315 109),Z5793,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3089,Z6833,Z3089,Z3089⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3139 109),Z6855,(R u65 Z19 65)⟩,⟨(R u70 Z1124 70),(R Z4112 u76 76),Z7790,(R u70 Z1124 70)⟩,⟨(R u16 Z1628 16),Z5258,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 Z2356 109),Z5978,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z3316 u120 120),Z7229,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1206,Z4404,Z1206,Z1206⟩,⟨Z1849,(R Z5375 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2555 113),Z6354,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3586,Z7522,(R u43 Z531 43)⟩,⟨Z1385,(R Z4923 u76 76),Z1385,Z1385⟩,⟨(R Z2018 u47 47),(R Z5492 u22 22),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2782 u120 120),Z6520,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z906 u22 22),Z3826,Z7662,(R Z906 u22 22)⟩,⟨Z1518,(R Z5015 u76 76),Z1518,Z1518⟩,⟨(R u43 Z2216 43),Z5684,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2971 u26 26),Z6747,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3185,Z6873,(R u1 Z39 1)⟩,⟨Z1149,Z4228,Z7813,Z1149⟩,⟨Z1653,Z5280,Z1653,Z1653⟩,⟨Z2475,Z6012,Z2475,Z2475⟩⟩,⟨⟨(R u8 Z309 8),Z3351,Z7405,(R u8 Z309 8)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z4524,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1875,(R Z5400 u84 84),Z1875,Z1875⟩,⟨(R u113 Z2616 113),Z6402,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u45 Z637 45),Z3649,Z7552,(R u45 Z637 45)⟩,⟨Z1410,(R (R Z4943 u76 76) u84 84),Z1410,Z1410⟩,⟨Z2051,Z5532,Z2051,Z2051⟩,⟨(R Z2836 u120 120),Z6564,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z981,Z3861,Z7687,Z981⟩,⟨(R u78 Z1555 78),(R Z5037 u76 76),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u107 Z2238 107),Z5726,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2992 90),Z6794,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 (R Z3236 u47 47) 63),Z7109,(R u1 Z91 1)⟩,⟨Z1165,(R Z4288 u84 84),Z7846,Z1165⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5310,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),Z6140,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z352,Z3465,Z7448,Z352⟩,⟨(R u90 Z1337 90),Z4582,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 Z1892 45),(R Z5429 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2678 u84 84),Z6440,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3708,Z7593,(R (R u78 Z720 78) u80 80)⟩,⟨(R Z1436 u26 26),(R (R Z4963 u22 22) u76 76),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨Z2076,Z5552,Z2076,Z2076⟩,⟨(R u56 Z2853 56),Z6610,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z999,Z3884,Z7741,Z999⟩,⟨(R u63 Z1579 63),(R Z5201 u84 84),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u107 Z2271 107),Z5768,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3067,Z6814,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R u56 Z3278 56),Z7149,(R u8 Z158 8)⟩,⟨Z1186,(R Z4344 u22 22),Z1186,Z1186⟩,⟨Z1781,(R Z5335 u84 84),Z1781,Z1781⟩,⟨(R u49 Z2523 49),Z6304,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3521,Z7478,(R u65 Z446 65)⟩,⟨(R u90 Z1353 90),Z4644,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z1969 u6 6),(R Z5464 u22 22),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2725 113),Z6476,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z787 16),Z3761,Z7644,(R u16 Z787 16)⟩,⟨Z1481,(R Z4995 u76 76),Z1481,Z1481⟩,⟨Z2170,Z5578,Z2170,Z2170⟩,⟨Z2916,Z6682,Z2916,Z2916⟩⟩,⟨⟨(R Z1067 u22 22),(R Z4076 u76 76),Z7768,(R Z1067 u22 22)⟩,⟨Z1603,Z5223,Z1603,Z1603⟩,⟨(R u109 Z2320 109),Z5818,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3094,Z6839,Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3153 u127 127),Z6860,(R u65 Z23 65)⟩,⟨(R u70 Z1129 70),(R Z4194 u22 22),Z7795,(R u70 Z1129 70)⟩,⟨Z1632,Z5262,Z1632,Z1632⟩,⟨(R u109 Z2360 109),Z5986,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3320,Z7249,(R u65 Z233 65)⟩,⟨(R u56 Z1210 56),Z4472,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1856,(R Z5380 u84 84),Z1856,Z1856⟩,⟨Z2574,Z6366,Z2574,Z2574⟩⟩,⟨⟨(R u107 Z557 107),Z3602,Z7528,(R u107 Z557 107)⟩,⟨Z1392,(R Z4928 u76 76),Z1392,Z1392⟩,⟨Z2025,(R Z5500 u22 22),Z2025,Z2025⟩,⟨Z2787,Z6536,Z2787,Z2787⟩⟩,⟨⟨(R u90 Z927 90),Z3830,Z7672,(R u90 Z927 90)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5021 u76 76),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R (R u43 Z2225 43) u47 47),Z5693,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u90 Z2976 90),Z6760,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3195,Z6879,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1153,Z4242,Z7832,Z1153⟩,⟨Z1662,Z5286,Z1662,Z1662⟩,⟨(R Z2484 u80 80),Z6020,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z340,Z3393,Z7414,Z340⟩,⟨(R Z1278 u26 26),Z4554,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1879,(R Z5406 u84 84),Z1879,Z1879⟩,⟨(R u56 Z2633 56),Z6412,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3654,Z7560,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1418,(R (R Z4947 u76 76) u84 84),Z1418,Z1418⟩,⟨(R u8 Z2056 8),Z5536,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u56 Z2841 56),Z6578,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z985 u84 84),Z3868,Z7701,(R Z985 u84 84)⟩,⟨(R u78 Z1559 78),(R Z5044 u76 76),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨Z2242,Z5745,Z2242,Z2242⟩,⟨(R u43 Z3009 43),Z6800,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 (R u56 Z3266 56) 63),Z7117,(R u1 Z104 1)⟩,⟨Z1173,(R Z4296 u84 84),Z7851,Z1173⟩,⟨Z1742,(R (R Z5317 u22 22) u84 84),Z1742,Z1742⟩,⟨(R u113 Z2511 113),Z6158,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3493,Z7452,(R u16 (R u8 Z361 8) 16)⟩,⟨(R u90 Z1341 90),Z4598,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 Z1918 109),(R Z5446 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),Z6450,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z764,Z3716,Z7604,Z764⟩,⟨Z1446,(R Z4969 u76 76),Z1446,Z1446⟩,⟨(R (R Z2098 u72 72) u120 120),Z5557,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u56 Z2857 56),Z6618,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z1003,Z3954,Z7750,Z1003⟩,⟨Z1584,(R Z5206 u84 84),Z1584,Z1584⟩,⟨(R Z2294 u76 76),Z5774,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3075,Z6821,Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z165,(R u56 Z3282 56),Z7160,Z165⟩,⟨Z1190,(R Z4352 u22 22),Z1190,Z1190⟩,⟨(R u43 Z1801 43),(R Z5353 u84 84),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2527 49),Z6316,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3540,Z7489,(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1358 90),Z4664,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z1981,(R Z5470 u22 22),Z1981,Z1981⟩,⟨(R u56 Z2737 56),Z6484,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z3767,Z7648,(R u16 (R u8 Z797 8) 16)⟩,⟨Z1497,(R Z5000 u76 76),Z1497,Z1497⟩,⟨Z2177,Z5658,Z2177,Z2177⟩,⟨(R u113 Z2934 113),Z6692,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1072,(R Z4084 u76 76),Z7775,Z1072⟩,⟨Z1610,Z5228,Z1610,Z1610⟩,⟨(R u109 Z2324 109),Z5829,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3098,Z6843,Z3098,Z3098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3103,Z6848,(R u1 Z5 1)⟩,⟨Z1089,(R Z4094 u76 76),Z7782,Z1089⟩,⟨(R Z1621 u127 127),Z5247,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨Z2329,Z5854,Z2329,Z2329⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3306,Z7166,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1195,Z4382,Z1195,Z1195⟩,⟨(R u107 Z1819 107),(R Z5363 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z6332,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3572,Z7503,(R u78 Z492 78)⟩,⟨Z1365,Z4698,Z1365,Z1365⟩,⟨(R u70 Z1988 70),(R Z5481 u22 22),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2769,Z6496,Z2769,Z2769⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3806,Z7654,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1507,(R Z5006 u76 76),Z1507,Z1507⟩,⟨Z2203,Z5666,Z2203,Z2203⟩,⟨Z2949,Z6712,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3173,Z6866,(R u65 Z28 65)⟩,⟨Z1136,Z4212,Z7804,Z1136⟩,⟨Z1638,Z5269,Z1638,Z1638⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5994,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3327,Z7264,(R u78 (R u70 Z291 70) 78)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z4496,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z1864,(R Z5388 u84 84),Z1864,Z1864⟩,⟨(R u49 Z2590 49),Z6384,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z577 16),Z3619,Z7533,(R u16 Z577 16)⟩,⟨Z1398,(R Z4934 u76 76),Z1398,Z1398⟩,⟨Z2038,Z5523,Z2038,Z2038⟩,⟨(R u63 (R u56 Z2796 56) 63),Z6548,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z957,Z3845,Z7678,Z957⟩,⟨(R u78 Z1548 78),(R Z5027 u76 76),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2230 107),Z5708,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2984,Z6784,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3208,Z7076,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1158,(R Z4268 u84 84),Z7838,Z1158⟩,⟨Z1673,Z5295,Z1673,Z1673⟩,⟨(R u49 Z2492 49),Z6116,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z345,Z3432,Z7426,Z345⟩,⟨(R u90 Z1286 90),Z4564,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z1884,(R Z5420 u22 22),Z1884,Z1884⟩,⟨Z2648,Z6422,Z2648,Z2648⟩⟩,⟨⟨(R u109 Z663 109),Z3675,Z7573,(R u109 Z663 109)⟩,⟨Z1423,(R (R Z4955 u22 22) u76 76),Z1423,Z1423⟩,⟨(R u8 Z2062 8),Z5543,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u56 Z2846 56),Z6592,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z992,Z3877,Z7723,Z992⟩,⟨(R u90 (R u78 Z1564 78) 90),(R (R Z5193 u22 22) u84 84),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u43 Z2248 43),Z5758,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3041 107),Z6806,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 Z3271 63),Z7134,(R u65 Z125 65)⟩,⟨Z1179,(R Z4326 u22 22),Z1179,Z1179⟩,⟨Z1756,(R (R Z5324 u22 22) u84 84),Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6182,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3501,Z7457,(R u8 Z372 8)⟩,⟨(R u90 Z1346 90),Z4616,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z1949,(R Z5452 u22 22),Z1949,Z1949⟩,⟨(R u113 Z2708 113),Z6460,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z775 u80 80),Z3733,Z7619,(R Z775 u80 80)⟩,⟨Z1468,(R Z4974 u76 76),Z1468,Z1468⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5566,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u56 Z2862 56),Z6662,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z1008,(R (R Z4061 u22 22) u76 76),Z7759,Z1008⟩,⟨(R u63 Z1590 63),(R Z5213 u22 22),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R (R u45 Z2312 45) u47 47),Z5789,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3083,Z6828,Z3083,Z3083⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u45 Z3115 45),Z6852,(R u1 Z12 1)⟩,⟨Z1094,(R Z4102 u76 76),Z7787,Z1094⟩,⟨Z1625,Z5253,Z1625,Z1625⟩,⟨(R u45 Z2334 45),Z5960,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z211 1),(R Z3313 u127 127),Z7172,(R u1 Z211 1)⟩,⟨Z1199,Z4396,Z1199,Z1199⟩,⟨Z1837,(R Z5371 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z6348,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z512,Z3581,Z7507,Z512⟩,⟨Z1374,Z4724,Z1374,Z1374⟩,⟨Z2006,(R Z5486 u22 22),Z2006,Z2006⟩,⟨Z2779,Z6514,Z2779,Z2779⟩⟩,⟨⟨Z883,Z3814,Z7658,Z883⟩,⟨Z1515,(R Z5012 u76 76),Z1515,Z1515⟩,⟨(R u43 Z2212 43),Z5678,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2960,Z6739,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3181,Z6870,(R u65 Z34 65)⟩,⟨(R u70 Z1141 70),Z4216,Z7809,(R u70 Z1141 70)⟩,⟨(R u16 Z1642 16),Z5274,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2435,Z6006,Z2435,Z2435⟩⟩,⟨⟨(R u8 Z303 8),Z3337,Z7401,(R u8 Z303 8)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z4514,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1870,(R Z5395 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2604 113),Z6394,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z589,Z3637,Z7537,Z589⟩,⟨Z1407,(R (R Z4940 u76 76) u84 84),Z1407,Z1407⟩,⟨Z2047,Z5527,Z2047,Z2047⟩,⟨Z2832,Z6558,Z2832,Z2832⟩⟩,⟨⟨Z962,Z3858,Z7683,Z962⟩,⟨(R u90 Z1552 90),(R Z5033 u76 76),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u107 Z2235 107),Z5712,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2989,Z6790,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 (R Z3232 u47 47) 63),Z7098,(R u65 Z71 65)⟩,⟨Z1162,(R Z4278 u84 84),Z7843,Z1162⟩,⟨Z1678,Z5301,Z1678,Z1678⟩,⟨(R u49 Z2500 49),Z6132,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3439,Z7444,(R Z349 u72 72)⟩,⟨(R u90 Z1334 90),Z4572,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z1888,(R Z5425 u22 22),Z1888,Z1888⟩,⟨(R Z2675 u120 120),Z6434,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3684,Z7584,(R u78 (R u70 Z714 70) 78)⟩,⟨Z1433,(R (R Z4959 u22 22) u76 76),Z1433,Z1433⟩,⟨(R u56 Z2066 56),Z5548,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2850 56),Z6598,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z996,Z3881,Z7737,Z996⟩,⟨Z1574,(R Z5198 u84 84),Z1574,Z1574⟩,⟨(R u43 Z2252 43),Z5763,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3061,Z6811,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u56 Z3275 56),Z7141,(R u65 Z130 65)⟩,⟨Z1183,(R Z4336 u22 22),Z1183,Z1183⟩,⟨Z1778,(R Z5330 u84 84),Z1778,Z1778⟩,⟨(R u113 Z2520 113),Z6298,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3512,Z7464,(R u1 Z414 1)⟩,⟨(R u90 Z1350 90),Z4632,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R Z1965 u6 6),(R Z5459 u22 22),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2718 113),Z6470,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z784 16),Z3758,Z7640,(R u16 Z784 16)⟩,⟨Z1475,(R Z4992 u76 76),Z1475,Z1475⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5572,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2893,Z6676,Z2893,Z2893⟩⟩,⟨⟨(R Z1063 u22 22),(R Z4066 u76 76),Z7764,(R Z1063 u22 22)⟩,⟨Z1599,(R Z5217 u22 22),Z1599,Z1599⟩,⟨(R u109 Z2316 109),Z5794,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3091,Z6835,Z3091,Z3091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3141 109),Z6856,(R u65 Z20 65)⟩,⟨Z1125,(R Z4114 u76 76),Z7791,Z1125⟩,⟨Z1629,Z5259,Z1629,Z1629⟩,⟨(R u109 Z2357 109),Z5980,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3317,Z7232,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u8 Z1207 8),Z4410,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1850,(R Z5376 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2556 113),Z6356,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3591,Z7523,(R u107 Z551 107)⟩,⟨Z1387,(R Z4925 u76 76),Z1387,Z1387⟩,⟨(R Z2020 u47 47),(R Z5494 u22 22),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2783 u120 120),Z6524,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z907 u26 26),Z3827,Z7663,(R Z907 u26 26)⟩,⟨Z1519,(R Z5016 u76 76),Z1519,Z1519⟩,⟨(R u43 Z2222 43),Z5685,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2972 u26 26),Z6754,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3186,Z6874,(R u1 Z43 1)⟩,⟨Z1150,Z4232,Z7816,Z1150⟩,⟨Z1656,Z5282,Z1656,Z1656⟩,⟨Z2478,Z6014,Z2478,Z2478⟩⟩,⟨⟨(R u8 Z310 8),Z3357,Z7406,(R u8 Z310 8)⟩,⟨Z1254,Z4528,Z1254,Z1254⟩,⟨Z1876,(R Z5401 u84 84),Z1876,Z1876⟩,⟨(R u113 Z2617 113),Z6404,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u45 Z638 45),Z3651,Z7556,(R u45 Z638 45)⟩,⟨Z1411,(R (R Z4944 u76 76) u84 84),Z1411,Z1411⟩,⟨(R u56 Z2052 56),Z5533,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R Z2837 u120 120) u127 127),Z6568,(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨Z982,Z3862,Z7689,Z982⟩,⟨(R u90 Z1556 90),(R Z5039 u76 76),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u107 Z2239 107),Z5727,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2993,Z6796,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u63 (R Z3237 u47 47) 63),Z7110,(R u1 Z100 1)⟩,⟨Z1166,(R Z4290 u84 84),Z7847,Z1166⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5313 u22 22) u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),Z6152,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3488,Z7449,(R u16 (R u8 Z358 8) 16)⟩,⟨(R u90 Z1338 90),Z4584,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u45 Z1898 45),(R Z5443 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2679 u84 84) u120 120),Z6442,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z724,Z3712,Z7597,Z724⟩,⟨(R Z1439 u26 26),(R (R Z4964 u22 22) u76 76),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2077,Z5553,Z2077,Z2077⟩,⟨(R u56 Z2854 56),Z6612,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z1000,Z3885,Z7742,Z1000⟩,⟨(R u63 Z1581 63),(R Z5202 u84 84),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u107 Z2273 107),Z5769,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3070,Z6817,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R u56 Z3279 56),Z7151,(R u8 Z159 8)⟩,⟨Z1187,(R Z4346 u22 22),Z1187,Z1187⟩,⟨Z1782,(R Z5337 u84 84),Z1782,Z1782⟩,⟨(R u49 Z2524 49),Z6310,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3522,Z7479,(R u65 Z449 65)⟩,⟨(R u90 Z1354 90),Z4652,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z1972,(R Z5465 u22 22),Z1972,Z1972⟩,⟨(R u113 Z2726 113),Z6478,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z3762,Z7645,(R u16 (R u8 Z794 8) 16)⟩,⟨Z1483,(R Z4996 u76 76),Z1483,Z1483⟩,⟨Z2174,Z5579,Z2174,Z2174⟩,⟨(R u113 Z2921 113),Z6684,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1068,(R Z4078 u76 76),Z7770,Z1068⟩,⟨Z1604,Z5224,Z1604,Z1604⟩,⟨(R u109 Z2321 109),Z5823,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3095,Z6840,Z3095,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3158,Z6861,(R u65 Z24 65)⟩,⟨(R u70 Z1131 70),(R Z4196 u22 22),Z7796,(R u70 Z1131 70)⟩,⟨(R u16 Z1633 16),Z5263,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u109 Z2361 109),Z5988,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3322,Z7253,(R u65 Z239 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z4474,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1858,(R Z5382 u84 84),Z1858,Z1858⟩,⟨Z2575,Z6368,Z2575,Z2575⟩⟩,⟨⟨(R u107 Z558 107),Z3606,Z7529,(R u107 Z558 107)⟩,⟨Z1393,(R Z4929 u76 76),Z1393,Z1393⟩,⟨Z2026,(R Z5501 u22 22),Z2026,Z2026⟩,⟨(R u63 (R u56 Z2789 56) 63),Z6538,(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R u90 Z929 90),Z3831,Z7673,(R u90 Z929 90)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5022 u76 76),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2226 107),Z5696,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2978,Z6779,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3199,Z6880,(R u65 Z63 65)⟩,⟨Z1154,Z4244,Z7833,Z1154⟩,⟨Z1664,Z5287,Z1664,Z1664⟩,⟨(R Z2485 u80 80),Z6022,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z341,Z3395,Z7417,Z341⟩,⟨(R Z1279 u26 26),Z4556,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z1880,(R Z5409 u84 84),Z1880,Z1880⟩,⟨(R u56 Z2639 56),Z6414,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3656,Z7569,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1419,(R (R Z4949 u76 76) u84 84),Z1419,Z1419⟩,⟨(R u56 Z2057 56),Z5537,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2842 56),Z6582,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R Z986 u84 84),Z3873,Z7704,(R Z986 u84 84)⟩,⟨Z1560,(R Z5045 u76 76),Z1560,Z1560⟩,⟨(R u43 Z2243 43),Z5750,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z6801,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z3267 63),Z7125,(R u65 Z115 65)⟩,⟨Z1175,(R Z4302 u84 84),Z1175,Z1175⟩,⟨Z1748,(R (R Z5318 u22 22) u84 84),Z1748,Z1748⟩,⟨(R u113 Z2512 113),Z6160,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3495,Z7453,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u90 Z1342 90),Z4600,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 Z1930 109),(R Z5447 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),Z6452,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z767,Z3718,Z7608,Z767⟩,⟨(R u90 Z1452 90),(R Z4970 u76 76),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R (R Z2099 u72 72) u120 120),Z5560,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u56 Z2858 56),Z6620,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z1004,(R Z4054 u76 76),Z7753,Z1004⟩,⟨(R u63 Z1585 63),(R Z5208 u22 22),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u45 Z2299 45),Z5776,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3077,Z6823,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3283,Z7161,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1191,(R Z4358 u22 22),Z1191,Z1191⟩,⟨(R u43 Z1802 43),(R Z5357 u84 84),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2528 49),Z6320,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3553,Z7492,(R Z483 u26 26)⟩,⟨(R u90 Z1359 90),Z4668,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u70 Z1982 70),(R Z5471 u22 22),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u56 Z2746 56),Z6486,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3769,Z7649,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1503,(R Z5002 u76 76),Z1503,Z1503⟩,⟨Z2178,Z5660,Z2178,Z2178⟩,⟨(R u113 Z2937 113),Z6694,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1076,(R Z4086 u76 76),Z7776,Z1076⟩,⟨Z1612,Z5229,Z1612,Z1612⟩,⟨(R u109 Z2325 109),Z5830,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3099,Z6844,Z3099,Z3099⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3104,Z6849,(R u1 Z7 1)⟩,⟨Z1090,(R Z4096 u76 76),Z7783,Z1090⟩,⟨(R Z1622 u127 127),Z5248,(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u45 Z2330 45),Z5860,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3309,Z7167,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1196,Z4384,Z1196,Z1196⟩,⟨(R u107 Z1827 107),(R Z5367 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),Z6336,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3574,Z7504,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1368,Z4700,Z1368,Z1368⟩,⟨(R u70 Z1989 70),(R Z5482 u22 22),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2770,Z6504,Z2770,Z2770⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3810,Z7655,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1510,(R Z5007 u76 76),Z1510,Z1510⟩,⟨Z2204,Z5667,Z2204,Z2204⟩,⟨Z2952,Z6735,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3176,Z6867,(R u65 Z29 65)⟩,⟨(R u70 Z1137 70),Z4213,Z7805,(R u70 Z1137 70)⟩,⟨(R u16 Z1639 16),Z5270,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5996,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3328,Z7289,(R u78 (R u70 Z293 70) 78)⟩,⟨Z1229,Z4502,Z1229,Z1229⟩,⟨Z1866,(R Z5391 u84 84),Z1866,Z1866⟩,⟨(R u49 Z2591 49),Z6386,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z579,Z3620,Z7534,Z579⟩,⟨Z1399,(R Z4935 u76 76),Z1399,Z1399⟩,⟨Z2043,Z5524,Z2043,Z2043⟩,⟨(R u56 Z2797 56),Z6552,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z958,Z3847,Z7679,Z958⟩,⟨Z1549,(R Z5029 u76 76),Z1549,Z1549⟩,⟨(R u107 Z2232 107),Z5709,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2985 90),Z6785,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3209,Z7086,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1159,(R Z4270 u84 84),Z7839,Z1159⟩,⟨(R Z1674 u80 80),Z5296,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2495 49),Z6118,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z346,Z3433,Z7428,Z346⟩,⟨(R u90 Z1287 90),Z4566,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z1885,(R Z5422 u22 22),Z1885,Z1885⟩,⟨Z2652,Z6426,Z2652,Z2652⟩⟩,⟨⟨(R u109 Z664 109),Z3677,Z7576,(R u109 Z664 109)⟩,⟨Z1430,(R (R Z4956 u22 22) u76 76),Z1430,Z1430⟩,⟨(R u56 Z2063 56),Z5544,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2847 56),Z6594,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z993,Z3878,Z7733,Z993⟩,⟨(R u78 Z1565 78),(R Z5194 u84 84),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u43 Z2249 43),Z5759,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3045 107),Z6808,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 (R u56 Z3272 56) 63),Z7137,(R u65 Z126 65)⟩,⟨Z1180,(R Z4328 u22 22),Z1180,Z1180⟩,⟨Z1768,(R (R Z5325 u22 22) u84 84),Z1768,Z1768⟩,⟨(R u113 Z2517 113),Z6188,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3503,Z7458,(R u16 (R u8 Z373 8) 16)⟩,⟨(R u90 Z1347 90),Z4624,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z1955,(R Z5455 u22 22),Z1955,Z1955⟩,⟨(R u113 Z2712 113),Z6464,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z776,Z3735,Z7620,Z776⟩,⟨Z1471,(R Z4976 u76 76),Z1471,Z1471⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5567,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u56 Z2864 56),Z6670,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z1009,(R (R Z4062 u22 22) u76 76),Z7760,Z1009⟩,⟨(R u63 Z1591 63),(R Z5214 u22 22),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 Z2313 109),Z5790,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3085,Z6829,Z3085,Z3085⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u63 (R u45 Z3121 45) 63),Z6853,(R u1 Z14 1)⟩,⟨Z1122,(R Z4104 u76 76),Z7788,Z1122⟩,⟨Z1626,Z5255,Z1626,Z1626⟩,⟨(R u45 Z2335 45),Z5972,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z3314 u120 120) u127 127),Z7193,(R u1 Z213 1)⟩,⟨Z1200,Z4400,Z1200,Z1200⟩,⟨Z1840,(R Z5373 u84 84),Z1840,Z1840⟩,⟨(R u113 Z2553 113),Z6350,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3582,Z7511,(R u43 Z519 43)⟩,⟨Z1377,(R (R Z4921 u76 76) u84 84),Z1377,Z1377⟩,⟨Z2015,(R Z5488 u22 22),Z2015,Z2015⟩,⟨Z2780,Z6516,Z2780,Z2780⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z3817,Z7659,(R (R Z904 u22 22) u26 26)⟩,⟨Z1516,(R Z5013 u76 76),Z1516,Z1516⟩,⟨(R u43 Z2213 43),Z5681,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2968 u26 26),Z6740,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨Z35,Z3182,Z6871,Z35⟩,⟨Z1143,Z4220,Z7811,Z1143⟩,⟨(R u16 Z1644 16),Z5275,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u16 Z2455 16),Z6008,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u8 Z307 8),Z3339,Z7402,(R u8 Z307 8)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4516,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1873,(R Z5397 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z6396,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z618,Z3639,Z7538,Z618⟩,⟨Z1408,(R (R Z4941 u76 76) u84 84),Z1408,Z1408⟩,⟨Z2048,Z5529,Z2048,Z2048⟩,⟨(R (R Z2834 u120 120) u127 127),Z6560,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z979,Z3859,Z7684,Z979⟩,⟨(R u78 Z1553 78),(R Z5034 u76 76),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2236 107),Z5714,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2990 90),Z6792,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨Z88,(R u63 (R Z3234 u47 47) 63),Z7101,Z88⟩,⟨Z1163,(R Z4280 u84 84),Z7844,Z1163⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5304,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),Z6134,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z350 u72 72),Z3463,Z7445,(R Z350 u72 72)⟩,⟨(R u90 Z1335 90),Z4578,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z1889,(R Z5426 u22 22),Z1889,Z1889⟩,⟨(R (R Z2676 u84 84) u120 120),Z6436,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3686,Z7587,(R u78 (R u70 Z715 70) 78)⟩,⟨(R Z1434 u26 26),(R (R Z4960 u22 22) u76 76),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u56 (R u8 Z2068 8) 56),Z5549,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u56 Z2851 56),Z6600,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z997,Z3882,Z7739,Z997⟩,⟨(R u63 Z1576 63),(R Z5199 u84 84),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u107 Z2269 107),Z5765,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3063,Z6812,Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z139,Z3276,Z7142,Z139⟩,⟨Z1184,(R Z4340 u22 22),Z1184,Z1184⟩,⟨Z1779,(R Z5331 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2521 113),Z6300,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3517,Z7474,(R u65 Z434 65)⟩,⟨(R u90 Z1351 90),Z4638,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R Z1966 u6 6),(R Z5461 u22 22),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2719 113),Z6472,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z3759,Z7642,(R u16 (R u8 Z785 8) 16)⟩,⟨Z1477,(R Z4993 u76 76),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5574,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2898 49),Z6678,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z1064 u22 22),(R Z4068 u76 76),Z7765,(R Z1064 u22 22)⟩,⟨Z1600,(R Z5219 u22 22),Z1600,Z1600⟩,⟨(R u109 Z2317 109),Z5796,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3092,Z6837,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3150 109),Z6857,(R u65 Z21 65)⟩,⟨(R u70 Z1127 70),(R Z4116 u76 76),Z7793,(R u70 Z1127 70)⟩,⟨Z1630,Z5260,Z1630,Z1630⟩,⟨(R u109 Z2358 109),Z5982,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3318,Z7234,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u56 Z1208 56),Z4412,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1851,(R Z5377 u84 84),Z1851,Z1851⟩,⟨(R u113 Z2557 113),Z6362,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3598,Z7525,(R u107 Z554 107)⟩,⟨Z1388,(R Z4926 u76 76),Z1388,Z1388⟩,⟨(R Z2021 u47 47),(R Z5496 u22 22),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2784 u120 120),Z6532,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z3828,Z7664,(R (R Z908 u22 22) u26 26)⟩,⟨Z1523,(R Z5018 u76 76),Z1523,Z1523⟩,⟨(R u43 Z2223 43),Z5687,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2973,Z6755,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3188,Z6875,(R u1 Z44 1)⟩,⟨Z1151,Z4234,Z7822,Z1151⟩,⟨Z1658,Z5283,Z1658,Z1658⟩,⟨Z2482,Z6016,Z2482,Z2482⟩⟩,⟨⟨Z320,Z3388,Z7408,Z320⟩,⟨(R Z1275 u26 26),Z4536,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1877,(R Z5403 u84 84),Z1877,Z1877⟩,⟨Z2626,Z6406,Z2626,Z2626⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3652,Z7557,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1412,(R (R Z4945 u76 76) u84 84),Z1412,Z1412⟩,⟨(R u8 Z2053 8),Z5534,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R Z2838 u120 120) u127 127),Z6572,(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨(R Z983 u84 84),Z3863,Z7693,(R Z983 u84 84)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5040 u76 76),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u107 Z2240 107),Z5735,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2999,Z6797,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3264,Z7112,(R u1 Z101 1)⟩,⟨Z1167,(R Z4292 u84 84),Z7848,Z1167⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5315 u22 22) u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),Z6154,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3489,Z7450,(R u8 Z359 8)⟩,⟨(R u90 Z1339 90),Z4592,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u45 Z1899 45),(R Z5444 u22 22),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2680 u84 84) u120 120),Z6446,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u16 Z732 16),Z3713,Z7600,(R u16 Z732 16)⟩,⟨(R u90 Z1440 90),(R Z4967 u76 76),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2080,Z5554,Z2080,Z2080⟩,⟨(R u56 Z2855 56),Z6614,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z1001,Z3886,Z7743,Z1001⟩,⟨(R u63 Z1582 63),(R Z5203 u84 84),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u107 Z2274 107),Z5771,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3073,Z6819,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3280,Z7158,(R u8 Z160 8)⟩,⟨Z1188,(R Z4348 u22 22),Z1188,Z1188⟩,⟨Z1784,(R Z5338 u84 84),Z1784,Z1784⟩,⟨(R u49 Z2525 49),Z6312,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z455,Z3524,Z7480,Z455⟩,⟨(R u90 Z1355 90),Z4654,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u70 Z1973 70),(R Z5466 u22 22),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2731,Z6480,Z2731,Z2731⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z3763,Z7646,(R u16 (R u8 Z795 8) 16)⟩,⟨Z1490,(R Z4997 u76 76),Z1490,Z1490⟩,⟨Z2175,Z5584,Z2175,Z2175⟩,⟨(R u113 Z2924 113),Z6688,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1070,(R Z4080 u76 76),Z7771,Z1070⟩,⟨Z1606,Z5225,Z1606,Z1606⟩,⟨(R u109 Z2322 109),Z5825,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3096,Z6841,Z3096,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3167,Z6862,(R u65 Z25 65)⟩,⟨(R u70 Z1133 70),Z4200,Z7797,(R u70 Z1133 70)⟩,⟨Z1634,Z5265,Z1634,Z1634⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5989,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3324,Z7258,(R u78 (R u70 Z281 70) 78)⟩,⟨(R u8 Z1218 8),Z4476,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1859,(R Z5384 u84 84),Z1859,Z1859⟩,⟨(R u49 Z2576 49),Z6372,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z559 u76 76),Z3608,Z7530,(R Z559 u76 76)⟩,⟨Z1394,(R Z4930 u76 76),Z1394,Z1394⟩,⟨Z2028,(R Z5506 u22 22),Z2028,Z2028⟩,⟨(R u56 Z2790 56),Z6540,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z932 u84 84),Z3833,Z7674,(R Z932 u84 84)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5023 u76 76),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2227 107),Z5699,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u90 Z2979 90),Z6780,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3202,Z6882,(R u65 Z64 65)⟩,⟨Z1155,Z4248,Z7834,Z1155⟩,⟨Z1666,Z5289,Z1666,Z1666⟩,⟨(R Z2486 u80 80),Z6024,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z342,Z3412,Z7418,Z342⟩,⟨(R u90 Z1281 90),Z4558,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1881,(R Z5410 u84 84),Z1881,Z1881⟩,⟨(R u56 Z2645 56),Z6416,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u109 Z657 109),Z3658,Z7570,(R u109 Z657 109)⟩,⟨Z1420,(R (R Z4950 u76 76) u84 84),Z1420,Z1420⟩,⟨(R u8 Z2058 8),Z5539,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u56 Z2843 56),Z6584,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z988,Z3874,Z7708,Z988⟩,⟨(R u78 Z1561 78),(R Z5048 u76 76),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u43 Z2244 43),Z5753,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3028 107),Z6803,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u63 Z3268 63),Z7128,(R u65 Z116 65)⟩,⟨Z1176,(R Z4304 u84 84),Z1176,Z1176⟩,⟨Z1749,(R (R Z5320 u22 22) u84 84),Z1749,Z1749⟩,⟨(R u113 Z2513 113),Z6164,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3496,Z7454,(R u8 Z363 8)⟩,⟨(R u90 Z1343 90),Z4604,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 Z1931 109),(R Z5448 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),Z6454,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z772 u80 80),Z3719,Z7611,(R Z772 u80 80)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z4971 u76 76),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R (R Z2100 u72 72) u120 120),Z5561,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u56 Z2859 56),Z6624,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z1005,(R Z4056 u76 76),Z7754,Z1005⟩,⟨(R u63 Z1587 63),(R Z5210 u22 22),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u45 Z2300 45),Z5780,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3078,Z6824,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R u56 Z3284 56),Z7163,(R (R Z189 u72 72) u76 76)⟩,⟨Z1192,(R Z4360 u22 22),Z1192,Z1192⟩,⟨Z1807,(R Z5358 u84 84),Z1807,Z1807⟩,⟨(R u49 Z2529 49),Z6324,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3555,Z7496,(R (R Z484 u14 14) u26 26)⟩,⟨Z1360,Z4676,Z1360,Z1360⟩,⟨(R u70 Z1984 70),(R Z5475 u22 22),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u56 Z2748 56),Z6488,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3773,Z7651,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1504,(R Z5003 u76 76),Z1504,Z1504⟩,⟨Z2195,Z5661,Z2195,Z2195⟩,⟨Z2942,Z6696,Z2942,Z2942⟩⟩,⟨⟨Z1077,(R Z4088 u76 76),Z7777,Z1077⟩,⟨Z1615,Z5230,Z1615,Z1615⟩,⟨(R u109 Z2326 109),Z5835,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3100,Z6845,Z3100,Z3100⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41477 ok41477)
