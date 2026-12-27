import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s22382 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 79167924404240) (lf 90119) (lf 90119)) (node (lf 26941055082509) (lf 8855446056262632734764) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 6567806579146423091212) (lf 53331750363153) (lf 53331750363153)) (lf 132507057856721)) (node (node (lf 2885804043) (lf 9371954874934276915216) (lf 2885804043) (lf 2885804043)) (node (lf 16174686353) (lf 7600977402648716738632) (lf 16174686353) (lf 16174686353)) (node (lf 6510288921) (lf 7674728321559367811092) (lf 6510288921) (lf 6510288921)) (lf 3244301)) (node (node (lf 97316511015053) (lf 109955994992668) (lf 97316511015053) (lf 97316511015053)) (node (lf 17114325179) (lf 1004407180038225934) (lf 17114325179) (lf 17114325179)) (node (lf 1892515) (lf 7231916400593078714404) (lf 1892515) (lf 1892515)) (lf 3547567)) (node (node (lf 999903581552459918) (lf 112160789856286) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13893214411) (lf 6125057697579801018376) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 8781695110963702595632) (lf 15772246187) (lf 15772246187)) (lf 3506559))) (node (node (node (lf 1089541) (lf 711647908646338576) (lf 1089541) (lf 1089541)) (node (lf 130304812884139) (lf 13422362670) (lf 130304812884139) (lf 130304812884139)) (node (lf 132506252353741) (lf 8781496932788888633356) (lf 132506252353741) (lf 132506252353741)) (lf 1675405039932047444)) (node (node (lf 95117487743109) (lf 116553870016536) (lf 95117487743109) (lf 95117487743109)) (node (lf 2007205) (lf 8265069198701746569292) (lf 2007205) (lf 2007205)) (node (lf 2056413) (lf 96768432144426) (lf 2056413) (lf 2056413)) (lf 3522841)) (node (node (lf 3422724115) (lf 13422362652) (lf 3422724115) (lf 3422724115)) (node (lf 42336097181701) (lf 1062972118612672548) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443580645) (lf 6936741474914936373286) (lf 16443580645) (lf 16443580645)) (lf 3457359)) (node (node (lf 11611185285) (lf 113254932529192) (lf 11611185285) (lf 11611185285)) (node (lf 130306155323595) (lf 7231916385199915925512) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855504637150434525356) (lf 8781587031169715273788) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 113262784528408))) (node (node (node (lf 13221666949) (lf 7527046280379342618640) (lf 13221666949) (lf 13221666949)) (node (lf 26941189316623) (lf 131949449314350) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762089264516544363790356) (lf 130851414065166) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816755)) (node (node (lf 43433863667727) (lf 12482723864) (lf 43433863667727) (lf 43433863667727)) (node (lf 94902964506261946789871642) (lf 139651802185806) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101305045) (lf 130853695766576) (lf 15101305045) (lf 15101305045)) (lf 3309861)) (node (node (lf 10671546503) (lf 900806791724859422) (lf 10671546503) (lf 10671546503)) (node (lf 5302198343) (lf 1062972120223285308) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 8781695105466144456742) (lf 15638257831) (lf 15638257831)) (lf 3318163)) (node (node (lf 26940786663433) (lf 1144026463994478632) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523106831) (lf 8707800026287440527368) (lf 44535523106831) (lf 44535523106831)) (lf 140203773485263) (lf 1597480))) (node (node (node (lf 7305658333200028598407) (lf 102264245534736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189365801) (lf 15033172022) (lf 26941189365801) (lf 26941189365801)) (node (lf 2023641) (lf 96766955749396) (lf 2023641) (lf 2023641)) (lf 8523817057)) (node (node (lf 9346855575561) (lf 17046683672) (lf 9346855575561) (lf 9346855575561)) (node (lf 173726931189788) (lf 936823495659749384) (lf 173726931189788) (lf 173726931189788)) (node (lf 1013431976714764496) (lf 129757942218856) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162419)) (node (node (lf 33537050976269) (lf 10603577374) (lf 33537050976269) (lf 33537050976269)) (node (lf 128107132035271) (lf 8559928836122088685576) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110461640) (lf 8560145027595900534826) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342703)) (node (node (lf 1053944578930204834) (lf 837764092583591980) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 53331750412365) (lf 97865930522636) (lf 53331750412365) (lf 53331750412365)) (lf 7584211025) (lf 954876383787122766)))) (node (node (node (node (lf 1204357) (lf 79172890460176) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 11543707692) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085573325) (lf 8707628891700623392780) (lf 123709085573325) (lf 123709085573325)) (lf 1085498367919587536)) (node (node (lf 13624254603) (lf 2684583960) (lf 13624254603) (lf 13624254603)) (node (lf 16308986035) (lf 8265069196502723313736) (lf 16308986035) (lf 16308986035)) (node (lf 15101272277) (lf 107763145932836) (lf 15101272277) (lf 15101272277)) (lf 3440913)) (node (node (lf 114910844559503) (lf 131948911902748) (lf 114910844559503) (lf 114910844559503)) (node (lf 1564861) (lf 14966636582) (lf 1564861) (lf 1564861)) (node (lf 1597603) (lf 7010609514903689986084) (lf 1597603) (lf 1597603)) (lf 3293509)) (node (node (lf 319523) (lf 116558836432926) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 8707601867903835865096) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148749317144652) (lf 8560145031993947045938) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 107212047613968))) (node (node (node (lf 1409392645) (lf 86871082516496) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 1008919572671741998) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085524113) (lf 8560172032700990390284) (lf 123709085524113) (lf 123709085524113)) (lf 2023543)) (node (node (lf 774698310208405636) (lf 918828887084204056) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16443023509) (lf 8855446073854818779212) (lf 16443023509) (lf 16443023509)) (node (lf 2056403) (lf 107763548586026) (lf 2056403) (lf 2056403)) (lf 3473693)) (node (node (lf 15944596496403) (lf 13690830876) (lf 15944596496403) (lf 15944596496403)) (node (lf 117111747322053) (lf 1004407181648838694) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 8560081975002093977638) (lf 15906676933) (lf 15906676933)) (lf 3424597)) (node (node (lf 30239724199943) (lf 376872) (lf 30239724199943) (lf 30239724199943)) (node (lf 130306960662733) (lf 6936777487219280986120) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 9003074060844199149628) (lf 1957999) (lf 1957999)) (lf 139651063988248))) (node (node (node (lf 2617319431) (lf 900799095143514128) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060943) (lf 139646433427502) (lf 61026184060943) (lf 61026184060943)) (node (lf 9003002018649834406036) (lf 6936768483318561112078) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846250171)) (node (node (lf 87420906365063) (lf 1144024264971190296) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015911276699) (lf 14228062292) (lf 105015911276699) (lf 105015911276699)) (node (lf 794719) (lf 104466221613116) (lf 794719) (lf 794719)) (lf 3227943)) (node (node (lf 1261056275853262868) (lf 86869471985694) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 15503843527) (lf 1044957721847988286) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 7674638261661448142890) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490145)) (node (node (lf 57727649128485) (lf 1144030862041055272) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465358) (lf 8781695088973470040072) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1080995317913796814) (lf 1597486))) (node (node (node (lf 40134926016521) (lf 9371846788543219826704) (lf 40134926016521) (lf 40134926016521)) (node (lf 62125695688721) (lf 139646433427510) (lf 62125695688721) (lf 62125695688721)) (node (lf 2023647) (lf 129752305074196) (lf 2023647) (lf 2023647)) (lf 211114689167456)) (node (node (lf 44531361898505) (lf 927828389891653660) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564735) (lf 950349690724188172) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 6494001601647080685604) (lf 843877) (lf 843877)) (lf 3424567)) (node (node (lf 10478164998020038606860) (lf 10603642910) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 114912455598217) (lf 6936642379230459625480) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 6936777509209513541680) (lf 1925227) (lf 1925227)) (lf 3277173)) (node (node (lf 1417261) (lf 1144008871808188460) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 114358605185036) (lf 62127843434569) (lf 62127843434569)) (lf 62129722695729) (lf 14227767363)))) (node (node (node (node (lf 1204359) (lf 837748699420655632) (lf 1204359) (lf 1204359)) (node (lf 59927477723149) (lf 139646432886830) (lf 59927477723149) (lf 59927477723149)) (node (lf 132505178595529) (lf 7231916387398939181068) (lf 132505178595529) (lf 132505178595529)) (lf 1085497268139327664)) (node (node (lf 13624500363) (lf 229400) (lf 13624500363) (lf 13624500363)) (node (lf 1466517) (lf 116561655005256) (lf 1466517) (lf 1466517)) (node (lf 1007709) (lf 134151425392676) (lf 1007709) (lf 1007709)) (lf 3227925)) (node (node (lf 114910844559497) (lf 102258474139676) (lf 114910844559497) (lf 114910844559497)) (node (lf 12752224432) (lf 14966833214) (lf 12752224432) (lf 12752224432)) (node (lf 7047258181) (lf 8707709969688055742500) (lf 7047258181) (lf 7047258181)) (lf 3408201)) (node (node (lf 1368227) (lf 10604183582) (lf 1368227) (lf 1368227)) (node (lf 59928820162629) (lf 7010510420318724866056) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429734148748914294828) (lf 8781505966376422457404) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 954870333050617872))) (node (node (node (lf 9463472261) (lf 900799095143464976) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 1144027563506122798) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8265082710607389065360) (lf 8781713105571002810380) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17114783987)) (node (node (lf 918828891447050372) (lf 109955994992664) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11437512784544503480342) (lf 1144026463994839116) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224371956932425629850) (lf 130853293113386) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440927)) (node (node (lf 10182981046451145187332) (lf 14227767324) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 125908377247941) (lf 950362887279837232) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 7231970444888118886438) (lf 15369543845) (lf 15369543845)) (lf 3408215)) (node (node (lf 11208507526) (lf 900822184887795752) (lf 11208507526) (lf 11208507526)) (node (lf 130306960629901) (lf 7674692286165279014920) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438094895) (lf 8707908152260916215888) (lf 69826438094895) (lf 69826438094895)) (lf 116561319460892))) (node (node (node (lf 10134560903) (lf 1080943082922688528) (lf 10134560903) (lf 10134560903)) (node (lf 34637770743823) (lf 109959216431158) (lf 34637770743823) (lf 34637770743823)) (node (lf 974937) (lf 7674692289463813898254) (lf 974937) (lf 974937)) (lf 140204578824383)) (node (node (lf 113810124955783) (lf 1008922871206674456) (lf 113810124955783) (lf 113810124955783)) (node (lf 7010609527555859234970) (lf 139653010145376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 129754989428796) (lf 1843423) (lf 1843423)) (lf 3162411)) (node (node (lf 2080612379) (lf 774706000950558750) (lf 2080612379) (lf 2080612379)) (node (lf 40136939708425) (lf 5239505895649074839560) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 8560090984400371990570) (lf 62129453998121) (lf 62129453998121)) (lf 3342697)) (node (node (lf 10920940892388331929608) (lf 1144037459110920232) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 131405532717199) (lf 6272559594774731063308) (lf 131405532717199) (lf 131405532717199)) (lf 1974385) (lf 13087752250))) (node (node (node (lf 79174032212100) (lf 112159850332176) (lf 79174032212100) (lf 79174032212100)) (node (lf 11216124826914795126824) (lf 112162668904506) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9076798002143725928598) (lf 6936723450620822208532) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3252619)) (node (node (lf 44533509398541) (lf 109955994943516) (lf 44533509398541) (lf 44533509398541)) (node (lf 34638576082975) (lf 950362884863918092) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892581) (lf 6494019616045590200356) (lf 1892581) (lf 1892581)) (lf 3391803)) (node (node (lf 10551960965571011592206) (lf 837756400163045406) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107132035209) (lf 93467615510536) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 8560136023695180660784) (lf 16040960235) (lf 16040960235)) (lf 3449251)) (node (node (lf 59926672416811) (lf 102266124582956) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843434513) (lf 134149814779916) (lf 62127843434513) (lf 62127843434513)) (lf 7584161841) (lf 15033983072)))) (node (node (node (node (lf 1335435) (lf 1080943082922541072) (lf 1335435) (lf 1335435)) (node (lf 130304007577771) (lf 102262634922030) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178595473) (lf 7231970430594467725324) (lf 132505178595473) (lf 132505178595473)) (lf 2007157)) (node (node (lf 42334217707533) (lf 10603446296) (lf 42334217707533) (lf 42334217707533)) (node (lf 1548453) (lf 131954818023496) (lf 1548453) (lf 1548453)) (node (lf 1007643) (lf 104464745218086) (lf 1007643) (lf 1007643)) (lf 3408153)) (node (node (lf 936845489248256136) (lf 12482723868) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1630403) (lf 1004399484933111844) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 8707908128071660404772) (lf 7315693605) (lf 7315693605)) (lf 3391821)) (node (node (lf 10773348923201055662114) (lf 3624255528) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 59928551661581) (lf 6936741458422261956616) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 8781532987974186729532) (lf 132507057823917) (lf 132507057823917)) (lf 107212987154456))) (node (node (node (lf 10000375941) (lf 9664004112) (lf 10000375941) (lf 10000375941)) (node (lf 34637904994347) (lf 1080987063388209198) (lf 34637904994347) (lf 34637904994347)) (node (lf 1728659) (lf 96766553096206) (lf 1728659) (lf 1728659)) (lf 8121131113)) (node (node (lf 43431850270727) (lf 442392) (lf 43431850270727) (lf 43431850270727)) (node (lf 33539064487979) (lf 123159127523406) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321693) (lf 107763951239216) (lf 6510321693) (lf 6510321693)) (lf 3178789)) (node (node (lf 2080579607) (lf 983068) (lf 2080579607) (lf 2080579607)) (node (lf 8412634141899923931268) (lf 1004407183125233724) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 8781496947082539794470) (lf 7449927719) (lf 7449927719)) (lf 3359067)) (node (node (lf 126455045701766) (lf 109959216431144) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854109071898132620) (lf 9002857859474782650376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507192090831) (lf 10940039198))) (node (node (node (lf 11208351879) (lf 9664118800) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585063) (lf 1144026463994478646) (lf 61027123585063) (lf 61027123585063)) (node (lf 974871) (lf 8707908115977032499214) (lf 974871) (lf 974871)) (lf 1148555359906676926)) (node (node (lf 927828394321764490) (lf 15033171992) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9224218816401005428890) (lf 9127485448) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 129755123646526) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 10671579275) (lf 86865042849822) (lf 10671579275) (lf 10671579275)) (node (lf 99135754527527676485877828) (lf 8559919828922833928200) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404873) (lf 8560136020396645777450) (lf 132506789404873) (lf 132506789404873)) (lf 3309933)) (node (node (lf 90068884478223274941366282) (lf 983080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125265038) (lf 90169349013516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856946225) (lf 13423370312))) (node (node (node (lf 109960827576454) (lf 9371873810140984098832) (lf 109960827576454) (lf 109960827576454)) (node (lf 11216124826914660876304) (lf 9371954898024021098554) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8120901717) (lf 8707655917696434176020) (lf 8120901717) (lf 8120901717)) (lf 3178761)) (node (node (lf 10035389090457605750796) (lf 837764092583575580) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 69823216672815) (lf 14966439950) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876131) (lf 8560054952304818077732) (lf 1876131) (lf 1876131)) (lf 3244349)) (node (node (lf 86441664369572064459407374) (lf 900806794946347038) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560226109437932765320) (lf 107761266884616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846282987) (lf 8781505959779352690736) (lf 16846282987) (lf 16846282987)) (lf 3383707)) (node (node (lf 33538124898317) (lf 7600977387255553949740) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192781) (lf 7010501415318493364236) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107185) (lf 17046986878))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837748699420622864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 123156845821996) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843385361) (lf 6936741460621285212172) (lf 62127843385361) (lf 62127843385361)) (lf 132507057856689)) (node (node (lf 9597722763) (lf 131951059927056) (lf 9597722763) (lf 9597722763)) (node (lf 131953275011216) (lf 8265060189303468556360) (lf 131953275011216) (lf 131953275011216)) (node (lf 8120901705) (lf 93469494558756) (lf 8120901705) (lf 8120901705)) (lf 3211535)) (node (node (lf 114908697059469) (lf 112155286683676) (lf 114908697059469) (lf 114908697059469)) (node (lf 17114325151) (lf 1062972117136277518) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 7674638258362913259556) (lf 1990891) (lf 1990891)) (lf 3195205)) (node (node (lf 999903581552427150) (lf 927828392710619166) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15772262603) (lf 6493992579054663139336) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 8781713125362212110384) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244417))) (node (node (node (lf 872488965) (lf 711647909048991760) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 1080976068271767598) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556881) (lf 9002857861673805905932) (lf 123709085556881) (lf 123709085556881)) (lf 16443662549)) (node (node (lf 112709673787525) (lf 8053391384) (lf 112709673787525) (lf 112709673787525)) (node (lf 2007189) (lf 8855365009061525962828) (lf 2007189) (lf 2007189)) (node (lf 1810587) (lf 97867943788586) (lf 1810587) (lf 1810587)) (lf 3375389)) (node (node (lf 10134659219) (lf 954875276826345500) (lf 10134659219) (lf 10134659219)) (node (lf 97926681079912863791333380) (lf 1071979317867429924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 7010528451209908797478) (lf 15638241477) (lf 15638241477)) (lf 3539279)) (node (node (lf 15369347237) (lf 123151745138728) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082829) (lf 7674638242969750470664) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218401956012) (lf 8707908141265799938108) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 116561319460888))) (node (node (node (lf 13221798021) (lf 94567664025616) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060967) (lf 16107044910) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400632852) (lf 6936714440123032567822) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816747)) (node (node (lf 81605370723237347941498886) (lf 954873077803057176) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 94905178124558541550665770) (lf 1008922872817385556) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305037) (lf 103366038880306) (lf 15101305037) (lf 15101305037)) (lf 3326245)) (node (node (lf 86871553228934) (lf 927828389891735582) (lf 86871553228934) (lf 86871553228934)) (node (lf 98531217785703672605851654) (lf 1071972722408276028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 6936768498711723900970) (lf 16040911015) (lf 16040911015)) (lf 3375457)) (node (node (lf 57727649128487) (lf 954876376337989672) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028331806735) (lf 8781587002582412951560) (lf 61028331806735) (lf 61028331806735)) (lf 140203773452495) (lf 11544059948))) (node (node (node (lf 1122313) (lf 7822320286348798918672) (lf 1122313) (lf 1122313)) (node (lf 26941189365777) (lf 1144037459110920246) (lf 26941189365777) (lf 26941189365777)) (node (lf 1777815) (lf 103364025614356) (lf 1777815) (lf 1777815)) (lf 8523751521)) (node (node (lf 26939175854093) (lf 86864103194652) (lf 26939175854093) (lf 26939175854093)) (node (lf 1548475) (lf 1044957718224109576) (lf 1548475) (lf 1548475)) (node (lf 123709958095064) (lf 130857453863016) (lf 123709958095064) (lf 123709958095064)) (lf 3227955)) (node (node (lf 10478020865789331144716) (lf 1144001175226794014) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 114912455614601) (lf 8707502788712033533960) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541542600) (lf 8707718980185845383210) (lf 128108541542600) (lf 128108541542600)) (lf 3482023)) (node (node (lf 1053936882281627786) (lf 927836086473179180) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843434573) (lf 103363488743436) (lf 62127843434573) (lf 62127843434573)) (lf 7584210993) (lf 13826023502)))) (node (node (node (node (lf 1335429) (lf 9663873040) (lf 1335429) (lf 1335429)) (node (lf 33538124849165) (lf 139649520484396) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178595533) (lf 9002776796880513089548) (lf 132505178595533) (lf 132505178595533)) (lf 1085498367919587504)) (node (node (lf 11476787339) (lf 112155286536216) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376418857106) (lf 8855365006862502707272) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14564368585) (lf 114360215797796) (lf 14564368585) (lf 14564368585)) (lf 3457297)) (node (node (lf 97316510998665) (lf 8053440540) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819341489) (lf 14966718512) (lf 12819341489) (lf 12819341489)) (node (lf 8929278100447367282850) (lf 7231970443788607258660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661)) (node (node (lf 352291) (lf 123155906297886) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 8781388844198808289288) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429734148749317144620) (lf 7674701321951836094524) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 107212047761424))) (node (node (node (lf 4630618117) (lf 9371657637358869921808) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 1080977167783411758) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178546321) (lf 8707745985290935238668) (lf 132505178546321) (lf 132505178546321)) (lf 8523817079)) (node (node (lf 918813498284261508) (lf 11543085080) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098981675118133396) (lf 123158993305676) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 2056395) (lf 114360618450986) (lf 2056395) (lf 2056395)) (lf 3490077)) (node (node (lf 46731190542357) (lf 1144026463994478620) (lf 46731190542357) (lf 46731190542357)) (node (lf 125907840344261) (lf 1062972118746890278) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 6936777503711955402790) (lf 15906676901) (lf 15906676901)) (lf 3473749)) (node (node (lf 56628540203047) (lf 139646432821288) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301325) (lf 7674647250169005228040) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826572574799) (lf 9003083068043453907004) (lf 69826572574799) (lf 69826572574799)) (lf 109964249595932))) (node (node (node (lf 2617368583) (lf 918813493921431568) (lf 2617368583) (lf 2617368583)) (node (lf 34637770743847) (lf 17046683694) (lf 34637770743847) (lf 34637770743847)) (node (lf 9002984002601856041108) (lf 7010555459613533536270) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2089087)) (node (node (lf 113809185431687) (lf 13690830872) (lf 113809185431687) (lf 113809185431687)) (node (lf 138001528610995) (lf 139652204838996) (lf 138001528610995) (lf 138001528610995)) (node (lf 778319) (lf 107764756545596) (lf 778319) (lf 778319)) (lf 3326247)) (node (node (lf 10330573011789929414664) (lf 10603528222) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13893165191) (lf 1062972120357503038) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 8560081977201117233194) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 57727112224777) (lf 1080987063388209192) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 78074720927756) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1144046262788374734) (lf 1335350))) (node (node (node (lf 40134926082057) (lf 8265060158517142978576) (lf 40134926082057) (lf 40134926082057)) (node (lf 62125695672361) (lf 17046683702) (lf 62125695672361) (lf 62125695672361)) (node (lf 2023623) (lf 130851816718356) (lf 2023623) (lf 2023623)) (lf 211114286514272)) (node (node (lf 44533509398543) (lf 86869471903772) (lf 44533509398543) (lf 44533509398543)) (node (lf 34638576148527) (lf 1004392886252634124) (lf 34638576148527) (lf 34638576148527)) (node (lf 876645) (lf 6936723459416915230756) (lf 876645) (lf 876645)) (lf 3473719)) (node (node (lf 85837127663780156267462668) (lf 1144001175226859550) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128106595131529) (lf 7674512142180183867400) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 7010609521500759752752) (lf 7449976939) (lf 7449976939)) (lf 3309941)) (node (node (lf 26941055131685) (lf 11543167020) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523123217) (lf 127552744914956) (lf 44535523123217) (lf 44535523123217)) (lf 7584194641) (lf 14228676692)))) (node (node (node (node (lf 1335431) (lf 900799095143366672) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 900822184887795758) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858284177) (lf 8707655913298387664908) (lf 114912858284177) (lf 114912858284177)) (lf 8255348851)) (node (node (lf 1155085) (lf 86864103194648) (lf 1155085) (lf 1155085)) (node (lf 2007219) (lf 8855446071655795523656) (lf 2007219) (lf 2007219)) (node (lf 761883) (lf 93469628776486) (lf 761883) (lf 761883)) (lf 3277077)) (node (node (lf 792713258540826760) (lf 442396) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 565315) (lf 13959323728) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 8781496945983028166692) (lf 7047258149) (lf 7047258149)) (lf 3424585)) (node (node (lf 1400995) (lf 139648580960286) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 7674593206973476683784) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 7674728343549600366652) (lf 132507057873101) (lf 132507057873101)) (lf 10939924496))) (node (node (node (lf 10000343173) (lf 954842291477217296) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 1080980466318344238) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 696403) (lf 9003074034455920082956) (lf 696403) (lf 696403)) (lf 17114783975)) (node (node (lf 918828891648401540) (lf 8053440536) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1531963) (lf 139651667968076) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 134151828045866) (lf 1810525) (lf 1810525)) (lf 3473695)) (node (node (lf 14295408773) (lf 15033171996) (lf 14295408773) (lf 14295408773)) (node (lf 117111747289221) (lf 1004406082808283184) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 7674692302657953431590) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424599)) (node (node (lf 15436406946) (lf 12482723880) (lf 15436406946) (lf 15436406946)) (node (lf 8707854109071898132676) (lf 8560136001704948105224) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110621361578709332567834670) (lf 8781713142954398154832) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 1335324))) (node (node (node (lf 11208302727) (lf 79172890640400) (lf 11208302727) (lf 11208302727)) (node (lf 61027123585067) (lf 13422362678) (lf 61027123585067) (lf 61027123585067)) (node (lf 729111) (lf 8560136005003482988558) (lf 729111) (lf 729111)) (lf 140204310388927)) (node (node (lf 711647915559436422) (lf 116556286296088) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9224227824150620029098) (lf 16107110512) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 130854501072956) (lf 1827023) (lf 1827023)) (lf 3195179)) (node (node (lf 3959660571) (lf 7527046288075924013086) (lf 3959660571) (lf 3959660571)) (node (lf 57729796874309) (lf 76974940848136) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 7010609518202224869418) (lf 66527500509225) (lf 66527500509225)) (lf 3178861)) (node (node (lf 32438747504683) (lf 131949449314344) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125297862) (lf 6493920523659648335884) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856946281) (lf 918844288233209928))) (node (node (node (lf 900799099506311300) (lf 9371864802941729341456) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91882494582086001678942224) (lf 113262180548666) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777753) (lf 6494019607249497178132) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 44533509398537) (lf 113254932480028) (lf 44533509398537) (lf 44533509398537)) (node (lf 69823216705583) (lf 1004406080392364044) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925349) (lf 6936741473815424745508) (lf 1925349) (lf 1925349)) (lf 3440955)) (node (node (lf 10551960982613777399830) (lf 102265185058846) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107668906121) (lf 96766150443016) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846266603) (lf 8707709976285125509168) (lf 16846266603) (lf 16846266603)) (lf 3187075)) (node (node (lf 33538124898341) (lf 8855337969871575646252) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750395977) (lf 6272631652368769122316) (lf 53331750395977) (lf 53331750395977)) (lf 7583965233) (lf 16107724912)))) (node (node (node (node (lf 1597579) (lf 79172890492944) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 12482723886) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 7674692288364302270476) (lf 123709085556937) (lf 123709085556937)) (lf 66528306045013)) (node (node (lf 42334217805837) (lf 3087335448) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548437) (lf 13422755912) (lf 1548437) (lf 1548437)) (node (lf 104576584825608356753915930) (lf 127554489745446) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424537)) (node (node (lf 936845489248239752) (lf 1144016568389681180) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1663171) (lf 950362886474530852) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 8781695104366632828964) (lf 7852564549) (lf 7852564549)) (lf 3457357)) (node (node (lf 88255274378863047984037892) (lf 102258474074152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947140) (lf 7674611221371986198536) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 9002893916859104002108) (lf 132507057627309) (lf 132507057627309)) (lf 13086556184))) (node (node (node (lf 11074117765) (lf 1143993478645350416) (lf 11074117765) (lf 11074117765)) (node (lf 26941189349391) (lf 123153356161070) (lf 26941189349391) (lf 26941189349391)) (node (lf 1744981) (lf 103363622961166) (lf 1744981) (lf 1744981)) (lf 13872496543863466164312)) (node (node (lf 25840603766799) (lf 139646432886808) (lf 25840603766799) (lf 25840603766799)) (node (lf 33539064487963) (lf 1080977168320561230) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241820749) (lf 114361021104176) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 3691192343) (lf 17046683676) (lf 3691192343) (lf 3691192343)) (node (lf 8412670170696942895236) (lf 1044951124644003900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 9002857875967457067046) (lf 16040927463) (lf 16040927463)) (lf 3391835)) (node (node (lf 26940786663461) (lf 13422362664) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854107422429315212) (lf 7674728314962298044424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203907735783) (lf 13087522846))) (node (node (node (lf 13355835527) (lf 1143993478645465104) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 113257751363638) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038938879508502) (lf 90169885884436) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1148553160883421374)) (node (node (lf 927828394321764486) (lf 16107044888) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1548349) (lf 9127583752) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 114362363281476) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211569)) (node (node (lf 12550660251) (lf 837756396002197534) (lf 12550660251) (lf 12550660251)) (node (lf 99135164195684672269221896) (lf 78074452492296) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388489) (lf 8707709972986590625834) (lf 132506789388489) (lf 132506789388489)) (lf 3342701)) (node (node (lf 90068884532266470469812234) (lf 139646433427496) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 91268860657676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584211049) (lf 954875284275494988))) (node (node (node (lf 109960827576452) (lf 116557896908816) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879686289) (lf 131953878499386) (lf 11879686289) (lf 11879686289)) (node (lf 5973385241) (lf 7231970434992514236436) (lf 5973385241) (lf 5973385241)) (lf 3227913)) (node (node (lf 10035389090457605750792) (lf 11543085084) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 69823216672799) (lf 1004392886386851854) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925351) (lf 8707628904894762926116) (lf 1925351) (lf 1925351)) (lf 3309885)) (node (node (lf 105014032031887) (lf 109961766567966) (lf 105014032031887) (lf 105014032031887)) (node (lf 8560262142083443769480) (lf 114358336749576) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 8560172052492199690288) (lf 16040943819) (lf 16040943819)) (lf 3408255)) (node (node (lf 59927477723179) (lf 112161729380396) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750395921) (lf 8707601870102859120652) (lf 53331750395921) (lf 53331750395921)) (lf 132507192074449) (lf 17047249022))))) (node (node (node (node (node (lf 1106053) (lf 918813493921251344) (lf 1106053) (lf 1106053)) (node (lf 33538393350157) (lf 1080958476622889004) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192721) (lf 7010528436916257636364) (lf 62128917192721) (lf 62128917192721)) (lf 132507057660081)) (node (node (lf 10403029131) (lf 9664659472) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 8855355999663247949896) (lf 1466419) (lf 1466419)) (node (lf 5973286937) (lf 96768029491236) (lf 5973286937) (lf 5973286937)) (lf 3375377)) (node (node (lf 97316511015049) (lf 113254932529180) (lf 97316511015049) (lf 97316511015049)) (node (lf 140200551866527) (lf 1071979316391034894) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925315) (lf 8560081973902582349860) (lf 1925315) (lf 1925315)) (lf 3227973)) (node (node (lf 8191210140077751713934) (lf 113260301500446) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13758980235) (lf 6936714436824497684488) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 9003074054247129382960) (lf 1941613) (lf 1941613)) (lf 3342721))) (node (node (node (lf 2483101701) (lf 711647909585862672) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511141) (lf 13690830894) (lf 103915728511141) (lf 103915728511141)) (node (lf 132505178579089) (lf 8707718963693170966540) (lf 132505178579089) (lf 132505178579089)) (lf 16443547861)) (node (node (lf 112711552868493) (lf 327704) (lf 112711552868493) (lf 112711552868493)) (node (lf 12684927125) (lf 113263388508236) (lf 12684927125) (lf 12684927125)) (node (lf 2056415) (lf 103365502009386) (lf 2056415) (lf 2056415)) (lf 3391773)) (node (node (lf 7748434236364146507923) (lf 1080976068271767580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681115941660810297348) (lf 1004399485067329574) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 6936768496512700645414) (lf 15638241445) (lf 15638241445)) (lf 3375445)) (node (node (lf 1026915284114751620) (lf 131948911902760) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323589) (lf 8560081958509419560968) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 8781695117560772362300) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1335320))) (node (node (node (lf 7231862348606289805445) (lf 79168461455376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34637904994319) (lf 1144046255204073518) (lf 34637904994319) (lf 34637904994319)) (node (lf 9003002018649834406084) (lf 6936723447322287325198) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114816699)) (node (node (lf 87420906365067) (lf 109959216431128) (lf 87420906365067) (lf 87420906365067)) (node (lf 94905178124558541550600218) (lf 123159530176596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832804045) (lf 104465550524466) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 1261021641035644936) (lf 954849988058611742) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 13893181639) (lf 1071979319478042684) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 7010555475006696325162) (lf 16577781927) (lf 16577781927)) (lf 3408225)) (node (node (lf 57727112241161) (lf 13825065000) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465414) (lf 9002947931467330224136) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9372026984762366017742) (lf 13087637548))) (node (node (node (lf 22541666230281) (lf 900799098364952592) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941189333009) (lf 16107044918) (lf 26941189333009) (lf 26941189333009)) (node (lf 2023635) (lf 107762072190996) (lf 2023635) (lf 2023635)) (lf 8121098337)) (node (node (lf 44531361898509) (lf 86864505847836) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685107373) (lf 1004380791624548364) (lf 12685107373) (lf 12685107373)) (node (lf 123709958095056) (lf 134155988795496) (lf 123709958095056) (lf 123709958095056)) (lf 3359031)) (node (node (lf 10478164980977407000588) (lf 837756396002263070) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128106595147913) (lf 9002650693891923230728) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033582792) (lf 8707800044979138199594) (lf 131957033582792) (lf 131957033582792)) (lf 3178869)) (node (node (lf 8633913990596238000266) (lf 1080958476085477420) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523155985) (lf 104463000387596) (lf 44535523155985) (lf 44535523155985)) (lf 7584194665) (lf 14227767331)))) (node (node (node (node (lf 1597573) (lf 79167521783824) (lf 1597573) (lf 1597573)) (node (lf 59927477723173) (lf 102258474139694) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858316945) (lf 6936768482219049484300) (lf 114912858316945) (lf 114912858316945)) (lf 1085498367919390896)) (node (node (lf 13624270987) (lf 116553869918232) (lf 13624270987) (lf 13624270987)) (node (lf 1548467) (lf 927851482454802504) (lf 1548467) (lf 1548467)) (node (lf 15101272265) (lf 127554355527716) (lf 15101272265) (lf 15101272265)) (lf 3522833)) (node (node (lf 114908697043081) (lf 376860) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564849) (lf 14966816828) (lf 1564849) (lf 1564849)) (node (lf 1876069) (lf 7674692301558441803812) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 417827) (lf 1080950780041494558) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 6494001586253917896712) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 8560145037491505184828) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 900827137522073616))) (node (node (node (lf 4630683653) (lf 79167924535312) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 113257751363630) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353681) (lf 9002893890470824935436) (lf 132506252353681) (lf 132506252353681)) (lf 8121147447)) (node (node (lf 7527046280383705464964) (lf 3624255512) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638307680295) (lf 131955086458956) (lf 34638307680295) (lf 34638307680295)) (node (lf 1663131) (lf 127554758180906) (lf 1663131) (lf 1663131)) (lf 3359007)) (node (node (lf 46730922074117) (lf 1080977167783411740) (lf 46730922074117) (lf 46730922074117)) (node (lf 125908377215173) (lf 1071979318001647654) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 8560090982201348735014) (lf 16443547845) (lf 16443547845)) (lf 3539285)) (node (node (lf 88859811084653856798556166) (lf 442408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 7010609499510527197192) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574767) (lf 8560226106682844512324) (lf 69826572574767) (lf 69826572574767)) (lf 112163272884252))) (node (node (node (lf 4764852231) (lf 927820693310390288) (lf 4764852231) (lf 4764852231)) (node (lf 25841409253391) (lf 12482723894) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002017000365523092) (lf 7010609502809062080526) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523735103)) (node (node (lf 113810124972175) (lf 954876376337989656) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015911211163) (lf 131956428636256) (lf 105015911211163) (lf 105015911211163)) (node (lf 1040479) (lf 114361826410556) (lf 1040479) (lf 1040479)) (lf 3424553)) (node (node (lf 1261056275853262856) (lf 1144001175226744862) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1646665) (lf 1071979319612260414) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 8707655929791062081578) (lf 66528037642313) (lf 66528037642313)) (lf 3539297)) (node (node (lf 57727649128457) (lf 123153356161064) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858267791) (lf 6936615359831718608908) (lf 114912858267791) (lf 114912858267791)) (lf 1144046262788341966) (lf 1597494))) (node (node (node (lf 79791760605864921497911300) (lf 8855355968876922372112) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695672337) (lf 109963645616186) (lf 62125695672337) (lf 62125695672337)) (node (lf 1630359) (lf 134150351650836) (lf 1630359) (lf 1630359)) (lf 3187075)) (node (node (lf 26939175837705) (lf 10603446300) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638576148511) (lf 1004393985764278284) (lf 34638576148511) (lf 34638576148511)) (node (lf 876647) (lf 8560036937906308562980) (lf 876647) (lf 876647)) (lf 3506487)) (node (node (lf 10478164998020038557708) (lf 7822257243650597011486) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 128107668971721) (lf 90169080578056) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742763) (lf 7231970450385677025328) (lf 7315742763) (lf 7315742763)) (lf 3252619)) (node (node (lf 33538393350187) (lf 1144008871808253996) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192783) (lf 129751768203276) (lf 62128917192783) (lf 62128917192783)) (lf 7584194609) (lf 1080987068958376032)))) (node (node (node (node (lf 1597575) (lf 918813493921284112) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 918836583665713198) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353743) (lf 9002803818478277361676) (lf 132506252353743) (lf 132506252353743)) (lf 7852679219)) (node (node (lf 24740957921293) (lf 900806791724777496) (lf 24740957921293) (lf 24740957921293)) (node (lf 12013838485) (lf 123158724870216) (lf 12013838485) (lf 12013838485)) (node (lf 680011) (lf 96768163708966) (lf 680011) (lf 680011)) (lf 3293461)) (node (node (lf 7674638247921714299016) (lf 139646432886812) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 581699) (lf 15973736558) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 8560226089090658467876) (lf 7852630117) (lf 7852630117)) (lf 3457353)) (node (node (lf 1466531) (lf 94566053412904) (lf 1466531) (lf 1466531)) (node (lf 59928820162573) (lf 8560036922513145774088) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 8560172059089269456956) (lf 132507057873069) (lf 132507057873069)) (lf 13087408144))) (node (node (node (lf 11074084997) (lf 1008885487810969616) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 116556286296110) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745107) (lf 90169483231246) (lf 1745107) (lf 1745107)) (lf 139654554599654)) (node (node (lf 1171471) (lf 376856) (lf 1171471) (lf 1171471)) (node (lf 34638710399027) (lf 116562057658446) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510321749) (lf 103365904662576) (lf 6510321749) (lf 6510321749)) (lf 3490079)) (node (node (lf 116558232961156) (lf 131949449314332) (lf 116558232961156) (lf 116558232961156)) (node (lf 8412670172896167502018) (lf 1062972119417978928) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 8560136018197622521894) (lf 7449944167) (lf 7449944167)) (lf 3473751)) (node (node (lf 126455045701766) (lf 927851479636181032) (lf 126455045701766) (lf 126455045701766)) (node (lf 8117504253868195217548) (lf 8707709954294892953608) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110620845065368920025317422) (lf 8781713156148537688168) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1597468))) (node (node (node (lf 13355786375) (lf 9664053264) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810447) (lf 1144024264971190326) (lf 61026049810447) (lf 61026049810447)) (node (lf 680007) (lf 8707709957593427836942) (lf 680007) (lf 680007)) (lf 1148555360443678942)) (node (node (lf 7600770206283894702214) (lf 14227767320) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9224227824150620029082) (lf 139654083887216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2089183) (lf 134153036005436) (lf 2089183) (lf 2089183)) (lf 3244331)) (node (node (lf 3959676955) (lf 94568603549726) (lf 3959676955) (lf 3959676955)) (node (lf 44535120437257) (lf 6936606350433440595976) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820840) (lf 7231970447087142141994) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195245)) (node (node (lf 90067113590792198824411146) (lf 16107044904) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8191291231262545068174) (lf 6936642381429482881036) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7584211053) (lf 954873085252239432))) (node (node (node (lf 900799099506311300) (lf 927820696129224720) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11216124826914795126800) (lf 116560715481146) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510288981) (lf 6936741465019331723284) (lf 6510288981) (lf 6510288981)) (lf 3350935)) (node (node (lf 10035244958226898321416) (lf 131948911853596) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 69823216705567) (lf 1004407179904008204) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990885) (lf 7010528450110397169700) (lf 1990885) (lf 1990885)) (lf 3473723)) (node (node (lf 10551960982613777399822) (lf 9371783745845017919518) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560262142083443769540) (lf 97865662087176) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 8781496952580097933360) (lf 15906726091) (lf 15906726091)) (lf 3219847)) (node (node (lf 24741897609229) (lf 900814491527741484) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 6493992581253686394892) (lf 62127843418185) (lf 62127843418185)) (lf 132507192107241) (lf 1335416)))) (node (node (node (node (lf 1597587) (lf 9663905808) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 1144016568389681198) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178579145) (lf 8560136003903971360780) (lf 132505178579145) (lf 132505178579145)) (lf 13724918087124272316500)) (node (node (lf 81000834017453136196747268) (lf 102258474024984) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 2007229) (lf 1144024264971583560) (lf 2007229) (lf 2007229)) (node (lf 1810643) (lf 129753513033766) (lf 1810643) (lf 1810643)) (lf 3473689)) (node (node (lf 1543675923) (lf 1080973869248479260) (lf 1543675923) (lf 1543675923)) (node (lf 1613893) (lf 1004406082002976804) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 8781713118765142343716) (lf 6778560549) (lf 6778560549)) (lf 3359055)) (node (node (lf 10773348921001831055364) (lf 109955994992680) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100344237589254090412032012) (lf 8560054936911655288840) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080994218402152652) (lf 8560226102284798001212) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 109964249595928))) (node (node (node (lf 13221601413) (lf 6862963493724590800912) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060971) (lf 15033172014) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327135043605) (lf 104463134605326) (lf 64327135043605) (lf 64327135043605)) (lf 2056315)) (node (node (lf 43432789811215) (lf 900822184887795736) (lf 43432789811215) (lf 43432789811215)) (node (lf 67624059232307) (lf 131955220676686) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241820701) (lf 127555160834096) (lf 6241820701) (lf 6241820701)) (lf 3227941)) (node (node (lf 3691241495) (lf 86864505929758) (lf 3691241495) (lf 3691241495)) (node (lf 8412670172895966150788) (lf 1044957721713770556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 9002866883166711824422) (lf 16577798375) (lf 16577798375)) (lf 3440987)) (node (node (lf 22542605918217) (lf 1144024264971190312) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898083468) (lf 8560172030501967134728) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507192058063) (lf 116561319460904))) (node (node (node (lf 11208417415) (lf 7379535378184181071888) (lf 11208417415) (lf 11208417415)) (node (lf 61027123585039) (lf 13825065014) (lf 61027123585039) (lf 61027123585039)) (node (lf 1777875) (lf 91269397528596) (lf 1777875) (lf 1777875)) (lf 9408965512754617893054)) (node (node (lf 927828394254614662) (lf 983064) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 33539064438813) (lf 1004407179635572744) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890961617) (lf 127556503011396) (lf 123709890961617) (lf 123709890961617)) (lf 3244337)) (node (node (lf 12550627475) (lf 1080950779504082974) (lf 12550627475) (lf 12550627475)) (node (lf 99135754527527676485877768) (lf 6936615357632695353352) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080992019110461640) (lf 8781496949281563050026) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211631)) (node (node (lf 129205167038635) (lf 17046683688) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 93467883945996) (lf 1712209) (lf 1712209)) (lf 62129856913489) (lf 13691543628))) (node (node (node (lf 1006739467) (lf 8855446040869469945872) (lf 1006739467) (lf 1006739467)) (node (lf 16174686381) (lf 12483231802) (lf 16174686381) (lf 16174686381)) (node (lf 6510288969) (lf 8707709960891962720276) (lf 6510288969) (lf 6510288969)) (lf 3293449)) (node (node (lf 10035389090457605734408) (lf 3624255516) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 69823216607263) (lf 1004393985898496014) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990887) (lf 6936768495413189017636) (lf 1990887) (lf 1990887)) (lf 3326269)) (node (node (lf 999886538786652302) (lf 9371846796239801221150) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560262142083443753096) (lf 127552476479496) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 8707746005082144538672) (lf 16040943787) (lf 16040943787)) (lf 3441023)) (node (node (lf 59926403964941) (lf 113261241024556) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843418129) (lf 6936723446222775697420) (lf 62127843418129) (lf 62127843418129)) (lf 132507192074417) (lf 79166716444688))))) (node (node (node (node (node (lf 1138821) (lf 954842291477086224) (lf 1138821) (lf 1138821)) (node (lf 59927477755949) (lf 131952938975276) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912858317001) (lf 7231889365801174908940) (lf 114912858317001) (lf 114912858317001)) (lf 132506789224625)) (node (node (lf 11476770955) (lf 139647641436176) (lf 11476770955) (lf 11476770955)) (node (lf 11289920815357025861650) (lf 112163608428616) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901657) (lf 103365099356196) (lf 8120901657) (lf 8120901657)) (lf 3408145)) (node (node (lf 114908697059465) (lf 116553870065692) (lf 114908697059465) (lf 114908697059465)) (node (lf 139650796044446) (lf 14966620196) (lf 139650796044446) (lf 139650796044446)) (node (lf 1990851) (lf 8707655926492527198244) (lf 1990851) (lf 1990851)) (lf 3260741)) (node (node (lf 303139) (lf 8855392005370522796062) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 8560027915313891016712) (lf 15772278987) (lf 15772278987)) (node (lf 62129722466349) (lf 8560136024794692288562) (lf 62129722466349) (lf 62129722466349)) (lf 107212047581200))) (node (node (node (lf 4630585349) (lf 711647914015047696) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 1144026463994478638) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353737) (lf 7674728317161321299980) (lf 132506252353737) (lf 132506252353737)) (lf 134706416615636)) (node (node (lf 112711552835717) (lf 139646432772120) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443220117) (lf 116561923440716) (lf 16443220117) (lf 16443220117)) (node (lf 1826971) (lf 104465013653546) (lf 1826971) (lf 1826971)) (lf 3440925)) (node (node (lf 1220629) (lf 112158239719452) (lf 1220629) (lf 1220629)) (node (lf 97926681115943859833552900) (lf 1004406082137194534) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 7010555472807673069606) (lf 16443613413) (lf 16443613413)) (lf 3391829)) (node (node (lf 30239724216359) (lf 8053440552) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724033677) (lf 8707655911099364409352) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994217999302828) (lf 8781713131959281877052) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1597464))) (node (node (node (lf 1006706695) (lf 837748699420803088) (lf 1006706695) (lf 1006706695)) (node (lf 61027123601455) (lf 983086) (lf 61027123601455) (lf 61027123601455)) (node (lf 8117540287063797563540) (lf 6936741461720796839950) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846315707)) (node (node (lf 113809185431691) (lf 13422362648) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015911276715) (lf 131955623329876) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160135106764) (lf 129754318340146) (lf 123160135106764) (lf 123160135106764)) (lf 3211559)) (node (node (lf 10330573011789929414664) (lf 1080950779504033822) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15503794375) (lf 1004417078864248894) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 7231916403891613597738) (lf 15503777959) (lf 15503777959)) (lf 3440993)) (node (node (lf 26940786647049) (lf 14227767336) (lf 26940786647049) (lf 26940786647049)) (node (lf 100948774286038799349235726) (lf 8707908112678497615880) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1144046262788374758) (lf 1335342))) (node (node (node (lf 40133852274697) (lf 109960827043856) (lf 40133852274697) (lf 40133852274697)) (node (lf 62125695688745) (lf 983094) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728663) (lf 127553281785876) (lf 1728663) (lf 1728663)) (lf 211114689232992)) (node (node (lf 26939175854089) (lf 86865042718748) (lf 26939175854089) (lf 26939175854089)) (node (lf 1548461) (lf 14966423564) (lf 1548461) (lf 1548461)) (node (lf 123709958062288) (lf 130857722298476) (lf 123709958062288) (lf 123709958062288)) (lf 3408183)) (node (node (lf 10478164998020038606868) (lf 86869472100382) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 128107132035269) (lf 81372987424776) (lf 128107132035269) (lf 128107132035269)) (node (lf 131957033566408) (lf 8781695107665167712298) (lf 131957033566408) (lf 131957033566408)) (lf 3228021)) (node (node (lf 1053944578863022218) (lf 11543101484) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412361) (lf 107761535320076) (lf 53331750412361) (lf 53331750412361)) (lf 62129722695761) (lf 14228414548)))) (node (node (node (node (lf 1138823) (lf 79167924437008) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 442414) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573321) (lf 7010555458514021908492) (lf 123709085573321) (lf 123709085573321)) (lf 1085498367650955440)) (node (node (lf 11476885643) (lf 8053293080) (lf 11476885643) (lf 11476885643)) (node (lf 1466533) (lf 113263120072776) (lf 1466533) (lf 1466533)) (node (lf 761931) (lf 129753378816036) (lf 761931) (lf 761931)) (lf 3178773)) (node (node (lf 114910844559501) (lf 139646432821276) (lf 114910844559501) (lf 114910844559501)) (node (lf 1548465) (lf 12751364158) (lf 1548465) (lf 1548465)) (node (lf 7315726437) (lf 8560136017098110894116) (lf 7315726437) (lf 7315726437)) (lf 3375433)) (node (node (lf 1351843) (lf 131951999451166) (lf 1351843) (lf 1351843)) (node (lf 42336231399437) (lf 6936723444023752441864) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429720636300764741676) (lf 8707718990081450033212) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 918841536031588368))) (node (node (node (lf 4630814725) (lf 837748699420753936) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 13825065006) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8855446076609906966728) (lf 8707908114877520871436) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8523800631)) (node (node (lf 918828891648401546) (lf 102258474074136) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11437512784544503578646) (lf 13691191372) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056347) (lf 129753781469226) (lf 2056347) (lf 2056347)) (lf 3408159)) (node (node (lf 10182981046450943836164) (lf 13825064988) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 117111478853765) (lf 1071979318270083114) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 7010609516003201613862) (lf 16443547813) (lf 16443547813)) (lf 3359063)) (node (node (lf 88859811120682653817520134) (lf 139646432886824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886822541) (lf 7231970428395444469768) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856700463) (lf 8707800059272789360708) (lf 62129856700463) (lf 62129856700463)) (lf 116559171977244))) (node (node (node (lf 9597689991) (lf 1008885487811018768) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810471) (lf 1144016568389681206) (lf 61026049810471) (lf 61026049810471)) (node (lf 729159) (lf 7231970431693979353102) (lf 729159) (lf 729159)) (lf 115457101795695841518534718)) (node (node (lf 113810124955787) (lf 13825064984) (lf 113810124955787) (lf 113810124955787)) (node (lf 138001528610987) (lf 15033368672) (lf 138001528610987) (lf 138001528610987)) (node (lf 778271) (lf 127555966140476) (lf 778271) (lf 778271)) (lf 3457321)) (node (node (lf 1261056275853246472) (lf 774706000413687838) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 44535120453701) (lf 1071986468652433516) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642281) (lf 9002803834970951778346) (lf 66528037642281) (lf 66528037642281)) (lf 3309929)) (node (node (lf 10920940888539839889416) (lf 15033172008) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 131405666967695) (lf 81373255860236) (lf 131405666967695) (lf 131405666967695)) (lf 1144045712696983758) (lf 12483584058))) (node (node (node (lf 110510650499205) (lf 918813496874467344) (lf 110510650499205) (lf 110510650499205)) (node (lf 62125695639569) (lf 9371846811632964010042) (lf 62125695639569) (lf 62125695639569)) (node (lf 2023575) (lf 6494001592850987663380) (lf 2023575) (lf 2023575)) (lf 3227907)) (node (node (lf 44531361882121) (lf 3087335452) (lf 44531361882121) (lf 44531361882121)) (node (lf 69823216705591) (lf 950356287794053132) (lf 69823216705591) (lf 69823216705591)) (node (lf 942187) (lf 8781397866791225835556) (lf 942187) (lf 942187)) (lf 3359035)) (node (node (lf 1302559) (lf 8855274911780210950174) (lf 1302559) (lf 1302559)) (node (lf 119311039013001) (lf 91268592222216) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960491) (lf 7674692308155511570480) (lf 7449960491) (lf 7449960491)) (lf 3424633)) (node (node (lf 26941055131661) (lf 7527109346167288709164) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412305) (lf 130851279847436) (lf 53331750412305) (lf 53331750412305)) (lf 7584161873) (lf 15033720928)))) (node (node (node (node (lf 1204363) (lf 927820693310242832) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 954865381221548078) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573265) (lf 7010609501709550452748) (lf 123709085573265) (lf 123709085573265)) (lf 9224480056519836713138)) (node (node (lf 42333143965709) (lf 954849988058529816) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443138213) (lf 1080973869785677896) (lf 16443138213) (lf 16443138213)) (node (lf 614427) (lf 103365233573926) (lf 614427) (lf 614427)) (lf 3375385)) (node (node (lf 936845489248256140) (lf 918836583665713180) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1614019) (lf 950356289404665892) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 8707800041680603316260) (lf 7315693637) (lf 7315693637)) (lf 3375437)) (node (node (lf 1351717) (lf 11543085096) (lf 1351717) (lf 1351717)) (node (lf 51132458639373) (lf 8781397851398063046664) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057823949) (lf 8707746011679214305340) (lf 132507057823949) (lf 132507057823949)) (lf 13086457880))) (node (node (node (lf 13221568645) (lf 79172890591248) (lf 13221568645) (lf 13221568645)) (node (lf 26941189349415) (lf 14227767342) (lf 26941189349415) (lf 26941189349415)) (node (lf 1990867) (lf 91268994875406) (lf 1990867) (lf 1990867)) (lf 8121147497)) (node (node (lf 43431850270731) (lf 8053506072) (lf 43431850270731) (lf 43431850270731)) (node (lf 34638710399019) (lf 8855446074954330406990) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321741) (lf 104465416306736) (lf 6510321741) (lf 6510321741)) (lf 3522847)) (node (node (lf 1237015) (lf 16107044892) (lf 1237015) (lf 1237015)) (node (lf 7822338331541218279556) (lf 1071979318672736304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 8707709970787567370278) (lf 7047274535) (lf 7047274535)) (lf 3490135)) (node (node (lf 126455045701766) (lf 954873077803057192) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707800064226900869260) (lf 8781496930589865377800) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140203907735787) (lf 954870333990141982))) (node (node (node (lf 10134610055) (lf 1143993478645399568) (lf 10134610055) (lf 10134610055)) (node (lf 34637770711055) (lf 13690830902) (lf 34637770711055) (lf 34637770711055)) (node (lf 581655) (lf 8781496933888400261134) (lf 581655) (lf 581655)) (lf 1148555360443547838)) (node (node (lf 927820697673220230) (lf 123153356161048) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9224227824150619963546) (lf 17046683768) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826975) (lf 127556100358206) (lf 1826975) (lf 1826975)) (lf 3457325)) (node (node (lf 10671579283) (lf 9371720695450234617886) (lf 10671579283) (lf 10671579283)) (node (lf 57729259970569) (lf 7674476113383164837896) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 7674692304856976687146) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244397)) (node (node (lf 90068884532267570048622626) (lf 1144046255204073512) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8781650092566125297806) (lf 8707529812508821061644) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856946257) (lf 13423108168))) (node (node (node (lf 109960357789828) (lf 113259361976336) (lf 109960357789828) (lf 109960357789828)) (node (lf 11216124826914795094032) (lf 123157785346106) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973385289) (lf 6936768486617095995412) (lf 5973385289) (lf 5973385289)) (lf 3547567)) (node (node (lf 10035389073414974177288) (lf 327708) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 34638307647519) (lf 1062972117002059788) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876163) (lf 7674611236765148987428) (lf 1876163) (lf 1876163)) (lf 3506491)) (node (node (lf 10551960982613777367054) (lf 8855337962174994251806) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7969930299079227113608) (lf 103363220307976) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 9002857881465015205936) (lf 15906726059) (lf 15906726059)) (lf 3416479)) (node (node (lf 59926403964965) (lf 109962706092076) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388905489) (lf 6936714439023520940044) (lf 44535388905489) (lf 44535388905489)) (lf 132507192107217) (lf 1597560)))) (node (node (node (node (lf 7158066364012550996100) (lf 1143993478645252112) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 918844280247222318) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724066449) (lf 8707709956493916209164) (lf 114912724066449) (lf 114912724066449)) (lf 1675403390463279188)) (node (node (lf 112709673787531) (lf 109955994943512) (lf 112709673787531) (lf 112709673787531)) (node (lf 1351829) (lf 139651399532616) (lf 1351829) (lf 1351829)) (node (lf 1810635) (lf 130853024677926) (lf 1810635) (lf 1810635)) (lf 3490073)) (node (node (lf 1812111379) (lf 109959216431132) (lf 1812111379) (lf 1812111379)) (node (lf 46734412161093) (lf 1004407181514620964) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 6494019617145101828134) (lf 15906709733) (lf 15906709733)) (lf 3440975)) (node (node (lf 10773348923200854310916) (lf 112155286683688) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344827939109294114947084) (lf 6936768480020026228744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080994218402152620) (lf 8707800054874742849596) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 112163272884248))) (node (node (node (lf 11074183301) (lf 7379472327789397770256) (lf 11074183301) (lf 11074183301)) (node (lf 34637904994343) (lf 1144037459110920238) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762974726248130400632900) (lf 114358739402766) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523833403)) (node (node (lf 43433863553039) (lf 102262634922008) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638576115755) (lf 13825409102) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241755165) (lf 129754184122416) (lf 6241755165) (lf 6241755165)) (lf 3260709)) (node (node (lf 10671546515) (lf 86865042800670) (lf 10671546515) (lf 10671546515)) (node (lf 1630279) (lf 1062965523153518652) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 8560226090190170095654) (lf 15638257863) (lf 15638257863)) (lf 3539291)) (node (node (lf 57727112241189) (lf 13690830888) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 8560226073697495678984) (lf 1695823) (lf 1695823)) (lf 140203907735759) (lf 1335336))) (node (node (node (lf 13356032135) (lf 7527109330774125920272) (lf 13356032135) (lf 13356032135)) (node (lf 1450033) (lf 14227767350) (lf 1450033) (lf 1450033)) (node (lf 1777863) (lf 93468420816916) (lf 1777863) (lf 1777863)) (lf 8523817073)) (node (node (lf 1187857) (lf 139646433427480) (lf 1187857) (lf 1187857)) (node (lf 173726931304492) (lf 936823494854443016) (lf 173726931304492) (lf 173726931304492)) (node (lf 1013431976714764496) (lf 127557308317776) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326257)) (node (node (lf 12550627467) (lf 86869472034846) (lf 12550627467) (lf 12550627467)) (node (lf 99135754527527676485861384) (lf 7674485120582419595272) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131957033582820) (lf 9002857878166480322602) (lf 131957033582820) (lf 131957033582820)) (lf 3285391)) (node (node (lf 837764100167843978) (lf 94561624244268) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535523156041) (lf 96766418878476) (lf 44535523156041) (lf 44535523156041)) (lf 62129856913457) (lf 13691805772))) (node (node (node (lf 2885787659) (lf 123154966773776) (lf 2885787659) (lf 2885787659)) (node (lf 132503030833297) (lf 139650460008506) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120967257) (lf 8781496937186935144468) (lf 8120967257) (lf 8120967257)) (lf 3178765)) (node (node (lf 79724190736521) (lf 102258474074140) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819325087) (lf 1004406080526581774) (lf 12819325087) (lf 12819325087)) (node (lf 1892547) (lf 7010555471708161441828) (lf 1892547) (lf 1892547)) (lf 3350935)) (node (node (lf 999903581552459926) (lf 918821193455861790) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5302231115) (lf 129751499767816) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 8707908134668730171440) (lf 16846250155) (lf 16846250155)) (lf 3473791)) (node (node (lf 33538393350181) (lf 116559775957036) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192777) (lf 6494019602851450667020) (lf 62128917192777) (lf 62128917192777)) (lf 132507191877809) (lf 79167521751056))))))
set_option maxRecDepth 524288 in
private def p22382 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x130c21084de9c23019c0a34e0d89ae3832707c47d0802136a234c46908de383617f8dbe8dab10d436a46b78e021ada374c7710dd1382e3a38e098ee21a6a3b3c76d0ecd381e2df83d2978b1354181817f095e195a5e0c4c902aa136c3a1877902720bc45e046ad978a1ab2702c6430c82142a701c0170161380621b86410c2d37fe12a8d749bfb135432283050cb9112621a84c5089137ee21a8448888b0ca42224df9886a11123a4c74b0e9137de0b38df58d4a1a626f8c15102721d5c0b9407b8f02052203cc079000a01ea6ddc5b70b76142a5e2c7790e852f06356817295c311ec2198ae0975715dc0f14ba3868a0dea5cdc09716d7019c5a9435f86be1c9c388c7770e211ca63b8872896bf1ddc3bd4ae18886052456fc7270eee1a623b9c4d50602195a3b5c7290ee21a9c0b347658a76195235ac74b0d691a963bb86a48eaf059c35687790d45138626884e08e7f120426d470982b205fa0cdc02f03351b162628329088d19e603686c50ee619e22a3c5470a8a11c237cc57d0b8d017e0c8854700bd1b8e01c80b08d3f1d2c34f46e1810e02a2369c51f0abd087e0c98087043e0792364c1e90b3d1af608080a88d2b15dc043822303c91a4634a86ba89db023c25844eb8aee07820dbc08703bd02ce0ca81b6815f02bc00380b2826304c435e44e98a821b22040c04b049a061c27581ad09d213b40cc8691010113ae0c386c50d8e1dcc3ba86b90da606642758081810209340ec46d589821122350c08b03c51a4614b86b88d031d0438446778a3e1672338c6730d7119b627a85030b490c96189843d064906e60ca84fb0a0606e4008828a8c271aec34a8270836f003c00b81b909fa0a2a02fc05f036d0e5e2b8859e867b057c0ae801e850f091c138418d8a56167a098c76d0df1047e2bf84b0823b1db43ab409d862e0ebc19e4029813a2e8c0c7802903d2047c0d2803b16ae081408e411f805202745d1852b1782081c08ec299176100a614c8bb105422f14014802100762d5c0218bbb007e2dac0b08ae115be0b8421e851b06261be433886910e0a1d9c0978131064a0c9c30f811d023e12141cb838f0c26126c39f814d00ff19dc350402985322ec41508bc5013a2e8c0c7829f16d601fc5e085150bda0a3c5d5818d0c2a048436a866d0dc20a1c15c8b9b0dc6069410d8b5702c200a417083b70dfa19d434046e38a4a068c3088a06876f187c09783b70ed51a0603f829f16d60a845e2843b087a2eec18b86808dab0a845e2807f1782145414f8b6b0ea61d9430f843b087a2eec18b85310d030cf41c68b5e80ff0a7c5b5829917620a845e2818f0a56069410e828f17361a045d5818b05721854090828700fe1b8c3b686d497870c5c19e4b5f85422f145e08515013a2e8c2c885d10bd236ec5df89498a76157a3b4c313064e187c3adc7070da31d7c3b446c980b206d234ac7750db51a3e0d881b3001e13ec0f34681973602745d1894904761a0402c8b5e8d032e6c04e8ba3031e252411e81b50a862f0a33fc5910ceb19d43ad46738ee61b122b9c6710d91075e2b98575096101fe0f4809d00fe2e8a0eac2710d8a1dcc36c407f80fe075c5ab856d04562f0203fc07f03de075204ec09d1be108960c78673034a13c427982248ce7001400381b509f6078a2c7c317008614c419c43bd862e010c298833a876f19cc34a42978ee61b42112c1b5001e078a0edc3bd093e0eda04ec297177614c41148bc1044a2ec41138b57042a2e6c0d0856d03d20a7c5b5809d051e2eaa04ec02902c20c5c03f818b057204840ed86d10cda19fc347809d025e0e3421d833c852f089c5ab8215173601fc1148bc10ada062c1128bb103d2145c1cc829717560ae40ed86d10cda1d4c2c7429780560c4c14a829716d62f140b0843d013a0c9c3408df38eda1c126f8c18f1bde2eec6f88007004200ec01f8b5716d60a3c150829917562f145d8818d0242185421e8161025e1a3c33686e1050e0acc15c81df173537c66f78bbb031e069414f828f05420a64279850d16d62eac5e28bb1024210f40c686150c3e1d9433686e1050e0acc15c81e1173537be0c780430a6206926f6c7570b4f1db435e44e18982122427045a38b4613cc2d34deb8d0a37a63bc86ac81b7148c2ae40d981b2003c06d4de787ea15346d84bbd977a2f1c1cc8b589bcb18e46f249f5809214dc0d64995932a15444fa4de58bca2b4a5c9c091096125de045857703cd159e2b3894112f2153c4bb494997262e8c11b8b9a928f1344246842909c1159e2b389490a9a251a2b3c5510aa626322b2c56709e215926f1c4d1086a12242384b87838606ec5c34dcb89a6372a6f0c087042e02a26efc57d0b9137762bf81e28c931924323850a86fb056400f437986fa117c1bc4ddb8af615e42584dd98eee1c9a6ebc4bd088205946eac7291ba71dc43534dd18d4a1ddc3a24dcf86fe0e726e4c48d09a2103c6e4849f09bd373626983450702101c1ea4dcb868a0f626e4c34509a2103c1ea4dc78c8a196220dc4d10836130c26f4dc587020eca6e1cb9f171e08fc5d645cd8afa079a2e5c5cd09f6172a6e0c14d0f031ab43bc869685a71ad43a5878085a30b4c25782d09b7f056c0bf45dd8bba175c6d14dbd827a05ca6ddcbc3178217645d14089810a02242584db9830e066a6dbc0390155347628b851d1a39) (q (ReplayFast.packedGroup 6 0x15f40f14ed98aee063275fcebf14053b5e74083ca9dab021c0f14ed38dca1a5a768c40b07ad39860298e609d9f00dc5e14ecb9d96280a766c52f0c4d3b2e505866114113b2625a84da9d8f16fc1e94ec588de06120bbc2f7017605da761ce050ca93b062a7826f00ca074275fc66514113af60aa82f102e93aee6f48e069d73191416a4e9b817a3a6c1e44eb7817a03da75ac0bd02e13a5e0aa8e969d670194705470b8e161b0a2e0c5c30b82142a758c529067118ee316863a9b7b05446de417382a205ca74fc7350e2d38e674f8170873f38e42ec839e8a5b14b419a4eaf810602a2756c34507a53aae1bf87349d5300f419b4ea786822e5a752c33b0a520ee26e2c40b1b891ab635684da8a6314c45e14ea387f6136a750c74509b53a7e22b83c69d3b0bb40aa8ddc9d37125c0b8477189121dc274cc48d084e139a1afc31f09760d7c2204e9785ea394274ac03d06713a4e09c80bd028e1db6704876c9d2311bc0bf435d868202f43b6871306b93a3e24684de9d1b12ac1dd4e8b809e01ca744c3051d0f191432b4e858efa04ec3984e838cae195417485a902ee0f24740c7210d6539fe1d9803d067539f6041803d015139ee01c80a89cf30e1c2dc83d29cef056c0c24e7589fa189a3b6c6b10e3e1db2739ce250ca9376e18e81da87a3376c1e8838a9ce304ec0a64e6f806e0cda736c5270b3d39ae04180b09cd304e40a88170878b1dfc1e2471186b21c441cd4e33868238ca732c52d067138ee1c083d29c2b36e434882789c1f169c6dc42bd857a1cd203fc4bf025601fa6f8c5230671375e56f81469783021c0584b9786fe0f125c3c4b91b8d1cb6020833880ff0c7c220872d00fe387a4fac3a109611e1609d8e1e8ef312f46e387470eef382470f47758a460cd23b8c4c109bd1dbe0198037088d1db62658e648d130fac3444769899e37c23b1c51b0ed11d862198dd68ebf18bc71d475589022f023a8c411172d1d2e2698e148e831324707419b8a3a066a347c1930d1d06de10b81b689d7064c275432383822e1a0ecc1c513e905d62678174835b06240d6418b83160762189c31306450c9e18983268333061c0cc419f830e067a1e3c4cb078d110e2198442887f10cc21f4179899e05e20b8c4cf02e105de26781768c9f133432743cb89960f2a1e2c4cb07890f2626583c8833b061c0ce470d8e961c32355c74b0d55000e3b680028cf71db433d47038eea1c0a35dc7750d751cf63ba87548e371d8c38d46d78ec61b5a345c7630d151b3e3b186ce8e631dc439846cd8ee21b3239dc7710edd1cce3bb87328e331ddc38c47358ef21cd2377c7790ddd1bfe37f87848e731bfc3b047378dfe1d42385c6ff0e150d0e3a083428cfb1d0433e46938ebe1a4a24dc73d09351cd639c849a8e671cec24d445b8e6a116a398c73308b51c3639b845a8cdf1cc422d43438e1a0d0a001c66f000506be0c481ae9bbb04f40b9c4cf02e5371e24084db8992136a222c48b098a11123b2c4d50ec91c2626b87088d43064c3504977832625da30bc1931bb9173626a8dc689cb064c2e64335862e0cd219dc317067510e621b8616824b10e409241a5831e06920efc19303bd138e26884e489bf1344271444d89a2137a0dac191036906ce0c881b2836306440d84435886a1132223c435088d112e21a844a87170c6c1c54337862e0cda733c0851b6d0ce618b833887ab134c1ea44e789a2139a0f3c19303cd07860c981e083cb064c0f241e38326078a1ebc4d307ad0f4e26983d287b3134c1ec43db89a60f6a32ec4d50cb9195626a86548cb3135432c428b832a0a2a0c1c4d7030505f626b817c9b7f135c6df417f89ae05fa0c0c4d70301195e26a86568cb7135432d4e018c62380234ac1930d2913a60c884e8844b0854112441b891a106a0c2c4d7030939960b88497078d382e09d873f890213240a68e0b0e7d398e1c083b89cc300c40384e5f8a42189c27e855e9cbb04ec15847658c661d9272dc53d0ac539665aa8bfd038a307272bce290d5d2b8609d8ae08e0b163408ec11d0e091c5638a87630d3a0512393c7270eee1a640a24e1389a2384a72ac3411b9e0d6c388c7110e311586292856081930314064801e9bef37dc0a24e53898610241d94e51899e04e40b94e4f86c601e2389c7710e253936242814c907f01ac41f4b5f9c120512378cb5f0de1392e04b8be88d1301a43444e498146007a220c4330881391e04b81689c8b04ac57046899c6e03ec38987710d1127ce2a7855313e5390e1a0835c9c6312fc7184e418d621ba41584e3f8272052271ec065029936f626782fb1b79381e26782f71b792e5e1a28e068e031a94343468d8e021a325c5cbc9171606fc5cb471d8ef21c725d5c0310151053e0c98baa828b053c22981449c770be471a4445886a111271cc09707ca03e2362c4350d8938de2a9848300d20d041f5835c9c3f11ec70f4e35834e0ac26e9c12b02cd1a6e25f80970d36374c0b24e338a9a0d72718c09702c938be25e812b02722b82716c4a109460b52715c3cf01b138762688e1c9c531ddc37846e58ef21b92713c3410e5f1de4397845a9c4b18c4319850a9c471344213848d09bd1dfe3bf87218ec61c82710c0670299387e09581489c3b10b42724e1b860611a626b864508d2195a70cc4d7060a36fa70bc4370961385620c83d89c27) (ReplayFast.packedGroup 6 0x2cdc7c18b2515ba069c7c04f838a8606ca7c0c4d509a22d265258a3d15f319845234add89aa13445338a610cc229aa524c4d509ae292c4b08a3185f6283a428c851161528a65248a450cca28fa428c4d309ae09ec13e830d01b22be4428825d1621214626984d110a228c42d58a290cc228b2515c28f05a9287602c81b092bb2b740e68b4890a3134c26b885112ba02f45154a118ad616324b1c4d509ae25944b18a1d14213dfe02981b495c72c1c0dd81c9038e2c240d981b10a82014c5714f7d80a606c27bdc5410369250e2688943129b276433089ce927f24fc4a682f7135d24fe17e82f9127d250e26a89dc857b02fc05d894285770aec15e4f7380923dca7bcc543036906be02481ae8aaf177c29ac5350aad3dde025825b1ee52c562e58b14943b0bb450e4f75820203627b9c539035928c626984d509ae258c51880bd10ad259626a84d712c93d1e3308acc9d6f134c26a8d898afa150c2e74d878116139233dc67b0db92cbe1f089be8473134c26b8239048a2cbc582808b00b203726a8c0251b71352e2bb82190d412a8e1b4858e951700c407f8f46950b2a2c54283e715452a061fc8a8095070f8c1f48a8295030fb41ff8a8095170f841f98a8a9a5b16f41a483d28fc313141c0840b0b2e0cc41d947bd87ca3ada3dbcc0d19fa083c6b947a183c2079c0438234806f00dc291836b067117a66738cc10bd2338a3c8c21b007602c2344c7bd0f6e1e443ea86890fc11e6e3cd87990f421e743c38689817a1a22674c00b003202a248ec91d0a9e23c25c6c8f50a9a23c25c0cb8d0392070c0e68b80971b33a40e581bf171933a66748b8299f333e46ac8d0f03d635c267ccd2d03da07fc67c4d2d9a0a07cc6a54a238afa3b52502c851012e288a4f0cd511a5a361c6c482b7049627824f9cb7d193606f46464995932e27cc4ca8a04806700cc03b4f718c7232427aecf711eba300c0fb8bf69ebb07f47ae4f71983e34440fa8d5a9edf3dbc0fc820b19f53dbe60481f317f53db617b807a9ed7040408783d49ed3001c00b81349ecf001400881349ac706fc0e18cfc93df17d436948f980360034058483d907a23e404b89ee984b3d9c7b48d6303f230927b4c1fb042230127b3cd8f1aa607f460b4f658a5606927b1c27b062135866b082bf056a35626b0cd8d057235827b0c68d0e993d7e04b80fc90bf102422648119022026c04a885e922f2f740f98bd89023204404c89169ebb083c679421f8afa087a7adc6ad02e13d661048d629eaf1a6435281629eab37440b44ea18d4a3a82749c57d03c133a60e28ce882db0bac0d38c9882d712fc04d816a82c7058c249816c9177192c45d8e929ea70f2424784da9ea30bac6534f4f824e1b127a6c6590cb618cc7024f4b9c4a381478c40c9860603227a4c03d1e8f020c0554f458c220f3c3054f43807e10d27a0c03f0086111a79fc4f30b91125635987210d62133c05e83410e6212541e34f3d8942128c16b46c589161b1279dc48b06f53ce61208c9e9d930c0c1884773807200f422343c58b620d041bf83c50c9d03260ab80c906fb055c0c1818102820df239fce250cb51c0e04180d68d07100439f44b5882216fc30743c18c8a1dca1a5c7370d85030e17f831080fb056c0c0404d827618b425a843309021324095878502a201ec34b86991c120bdc6f4872f0d4a37643a3817102ca110476483c1009a01f401580e5069e0e4c06183130e061a0a065c34b01960f520abc157027e05fa79bc2e906211c2e38583129e6b0bfc0c04f3388ea12e43578de90d4a37643a1816508820e4c26d4f318aae01b43a7c67d0e9d383e13c85191c1e1b72797c03101553cb633288da92cf04ec4b34f2b85fe3ca617283109e27130c7894f27812e2f3a03dc12b08f6054403d4f25882e138a791c4790906230a473c13b0272239a790c62d0c56245278fce9109be3c76230846317893c6e78d88869d23128c25083031d223c6278dc65f11053c66181865690f3133426588789c4f132c71343598e2618e41ac4eed89863bb278bc48d0852139a722c4bd0276391278ac1511ca13c4e21184e29e231ad43764f0f81823b5e76b81789e1b030451b407b827a01ec6ee48d186822342785c4a10cad3c26316862b14d53c1e23184de9e0b29fc3308a768287050c7838f051a86082c5ff4f0783d608040ff8c029e0b07cc0fa8c0c8287050c67e8bf503f233c20a1c14317e608146794f0383d6080c0ff8d5a9e0307cc0fb8d72828707bc0f68bf68247048c0a14d4f9aee30540fc8d4e92cb256c4acc95905fa0bcc4b2495992b20bd4506495b92ea0bbc17d895a92eb0bdc17582f912e925be4ba865f12dd0db623f836c9dff04e403d8e508e7f019c39f4e938c5e22da468c0671d250db623c848711a10d861b6836108e114f629f853d08e12b0e1fa835e91a7234c2408ac2826304c41704efd89ae135418341498276052277dcad705f6264277cc31f088122ee315862d11753bde05e8ee89deb198451e82f914c13bce443866110fd185e16a861705a1259e09c89669de310542714eef8446053a776c42109c53bae231817e9dd32f2c5ad80ed18713b3e76783749dc704e47718e9693bf0bec17e89de9dcf1aac37b4ee580ca051241fc065107d3b8e3bb86b09dc3109408a4dbd8f0236f276fc03b01513b7613480fa9db7))) (q (ReplayFast.packedGroup 6 0x123c0b44cdd8aca33946678c6702c210f45f58cdd074e3aa27bac4bf013605a27b2ca2f017a2152616cc2d02e93d6621281da9e47100407e4f018c4a0cc421a4ef98c4610e2777c381081a0ee276ec09502d12e5e02c80d28ee70c7c5cb8e3a808b0cbc3b787731e820112753cef10b7e105424f84a107a611ac32a4e3b87be3a9a226c4c30812113471d4ecf8106046a75bc42b0c213ad621684e6972f2e5c21fc479097610fa6f8cdf1096139ce10d8b269b5b36b4738c5290669394e20a84e09c8f161c5f64df18c8a2c1416b838b8b020e2a6cdc3e51b9d364e6c9839918351c461a087109a83119432a4d0189e2172236ac4890da933e62468345081e0dda677c3f701f92c062078345091a3b3c5804ced863e29d2616cdeb01f1032e20b80ca8e67147c2ae467986fe1cca0c4c189009219e232ec6330cb92e5e390872a88ab0dfc38e873508aa2e5a614c06b0299151e2a381b4982b13dc27f855e968f13c45a3450189ee13fc2ae44f989f214042af4bd3800a02b25e4c21b05b12f0e10c85a29143013c0694807914201a44034ba585fa30f2298c0430a612e8e1bf834109371cc424d42b18dca0ac25cac3710ac92e4e04180d2971b06c40d9805d0a8d2e2e04881e69703063c0c9822c961b0c0458684de969f0b1c1174b4d86ce37c25a5c2c704592d1e27d859c967301ac0a54b35809e01c24d7c62d0c5626ba281c4f30a06189a599c52f044e3c12596c4f516452cae09c8eb49653149c294843489eb13d4281859c964f021c0564b238a4e189a58fc5bf163d2bfe1fb834115fd2c861808310963f066c25a84ab070e156c7394b1986021732584c2f116112c462ca850a961b11847434b0b80a601d2582c4d50c8a2e4c16b4b0383a60b12580c48d081e2e8a57fc37f017a05c474083c695fb341c4ad8d4c923b24742a98b8c95f7305421e8bd295ef13cc27d856295eb35b4680820d1af92bb60f78f5895cf35b46bb843d18ed2b961bd83770a462f0a3d8c04f006201d2399c43309761cca3d7c7af0f62007a561c1810306128c783444d88be1132542c417089a117c23183d5095a05f244fc4bb1df120f62a7854d113d2046408883c950712fc7234a4f890e38f2524c47715850d7e23b835e8c77121c31d4a3b95022a12515c3ed1505256e0f58f0091a70db44694177827a05da4acc9590c96256a1a1c4871ce10c5618a834293df14ec4f7485f8986217a091c05102451e4604387908ea3121c791419b89aa1d420c3c187033506de0c981b68587122416143d18c6618c47028dbb0cb10236258808d07a128a60338edc93db10941da49e99b3636a41cc8c2293cb0c5c18d8e5293c712242608df893bf0c5c18d84c308460eca4bac317063213fc27b848d0852157c1ba44a7894e2e2c0e281cb19dd129e5e48d41037a346a191cb81094e0c8c67681c7172925ae300810d170233e20cbc1971eba08347b74965859a12c24b1c7a1045d257620c85788b5730b431c8c288af30c6c18c8ec6894f2e045d28d05037a34a224cc50b05aa1fda1c4cb67037a316a16ac6650fe1031e063838907a90b0e260844685830b0c24c82c0847314ec2bc850a83b30b540ec823909aa134476544a5966612940ff820d1669129658c82071641027601e852901390b5625384a50b56257417482d709aa135c4b2896305aa25d41788a4e92bb0c3458849579452255c51d865f1471255e33086631481253e3e387c90a1516ae11c830d12ae352c2bb8b0d03c6003c00380871eca253c58f8b3916022d3457a820b0b56096c0d88b288b572c345a684d309aa278c4f483c30b562d1c30289e4929f253c11c89570aee078c0038f65010e2b9a4abc95712ba25ac57f8a4904ba095c5a28eb7164d25ae4ae895712d62c0c524825d04ae2d3c75b8b2a92d725744ab894f04720844106896b149125764ab894f0472134c26b808b0d42037458584f3000a06944ae496b92d62bec572822514462bf412c8b0492d7097412b896b14463adc576496b964608945964957894a0c3411c84a716722d2c4b58957041a021c58f8a2b03bd25ae26984d509ae279c50589fd12aa16c40608b4d160225462be86a0929f08e426a84d712a2253c4ef89e892a308e44a8823909aa0bf417b89ec92af2bd457b8b3885ab135426b896312ea25944b54295852a0b524a8c4d509ae255c4a782f912a12c3626984d50bf2172a57bc21116952bce0ef81e1000e3e2a575c0bf130925764ae8af315d6083457b494d929a2772585c4d309ae3dd2583c0871ddd07665858b0d03fe2c1a0c4c18903b139860858e609f27014c038455589f6078a1a5c34b0aa93e460c981e50a0a007a7c7c00b01612cce5a08b3304062c727c6c03b1ec93e2e27981a49f13021c0ef4f818a4a3c1601d81a495cf2b9c583820b16193bf62a081b2961305547284ae38a4a2b7601a81a492bb2574107820b1681257658e82111641250e1b8807490a33c1453e42478ff619843f8423985ce250c25384a510a2097c5718f8104ca099c14782471f0606cc0d882390a820164029895d1dfa0b6410d821d0226182c44142479f02250c56e81a7161108e61238f8304713e1e49c893b0cc224ca7c2cef311092cde0718161101d2b8e4a18ae310a12c962d58a2e962b16c455e485189a613544288b2504fa2c52592c8511286) (q (ReplayFast.packedGroup 6 0x58421e901112452016805853103f20a84402829919952016805829f03f2201414c8c62900b07e4801829919a91ff6402809901361ff2402c805012a222a808c09910f5402e1509011124f402c04a8099124d40561879004a0230a7c8088095013224a2808d0051f5612848085013a02632bc0fc8cd0a02708440fe8ca4a0231b540f48ef31bde112c230830d0cad403e04d8870a01721bc04d881aa00b4004802900d0532402a806d00d17ba07ac5ec500d840207bc641500ba00e0814804c1ef1949401e5f181ed17b940168008ca117be07d464281f9053232d2801c43d10f6025404c8922a00307a40574fff887a00b41dbc1210c2a0eda3b1c43d005a18543b14e399c7208240fe8ca09c7332bc0f78cbe8d0f2f7c5f681f117b9123e34286871c721a9424747278e4e227a7a1c0431e853ff603383eb01ed3fee29087650ac53e9e1a0837f1f4e373a1e5c34107d60f2a7fcc12b08813ed61798b028e4f1c9438e8e3a80ff04e403f44438e4e110a3dec0971f6a1a143de4ff7806201cc7fac00f0155059625e812b02c93cd60ad8f349b3712fc04b8d9a9fe70d3418f83f717d23aa466d417585fa05d27f8c20917693c8e0338f228eef1ddc3534fef85e616c431f864e9fdb0e046e68345076a03fc1bb4f49874e3d227f5c3cf0b953ec62928fb09f7f14447df4fe982b6191418282d6800314e42b7824f000119760d98f830cb93f9e26283290765021604280aa8027004c00c80d6892b18b409e82ed090602f40aa849502f13f965ef80e116e53f8e7f18c849f3713c47cd4fe3994207d45ef4e6d8a0639b215fc2bf04960ab450645e7884a2d322eec5e70bba36742e98d9e8bcf36846d285e71b4d256e7f18f0312b6350a7f1ccfd1a2207c46794fe180d629222dcc5b91d5906be01281af0ce236e22dac2430b693c3e1a08f0e96530bc45848e571607054c16e8b029187165c285486384e21b742b98f7690672ca421a8dfb075e122c74a46218a361882403c807106601ac0328862900f201c461433b8a460cea3adc39106aa0c4a310c43d064a1d6c310461d887a0c943ad861c86c3181c1b085649fbf329c66482b5057e3292653c2b50572329a7eec59b03b53f6e0a88e409e730dac7e94c37986e330479c8c40986f30dc124825b192930de61c8243186d3f66007800700e93f5e10e8ae297b72f6c6308c5b037631725edcbdb190e05845ec4bdb9ede05845ef81bb17b53dbe65a81bb192d28a651488dc9ebb003c003807097e73d747b7821103f62fca7eac5d91421062e1b98078800306b4000818a9fa7148c2b14e21890a38827e8c4b707f6371a7dac71d1bd205447da4a85882e2a127e7c01b001a02b2008c011002e035a3f6cfcd04690b5616a87ec9f9b2d1c3694fcb93b219944ea4f5b9272275e332893693a7054423f84b91eb52746332898e939b27444e989cd0cc6276a4e8c9d713a2197c4e549d78cc219944eb4ec59ec203e20c2c30502b63a1c2e6846f12a20612691c2eb1a45324604581de97f7028c08d4bf58116079a4dbc04f00e61ede00380d6854b1edc4db408d811a3b1214ac2a50529011624580448097012c12081ac8f6f2fd43db81ff0402307a3dbcbf51826082c3db4bf5841a083c1018c0c936f2fec4db8bf504221eda4dbc207136d2fee6838bfb040a3442644cc9118b610f46444fc98afe078271cc71d1bd238e27e3c3fb0d5a05da7e2c62d1c692a160668a85093e128c1ea8fc388da05f21e4c51f0ac50e7e1bf83e5017a12fc04b815102e20f2435786b30e321a2c1cf4fc18c8a19527dfc357062516062c081e29f3f04ac77f4f5382561da222bc71d1bd2115a5c5c00f03cd113e3598f530e42113c1e5489f88ee227a3d8c0ff0f6106e62c08b8a81670b1c05981b903cd25ae087896a93c30b444f0449587d612521e2c3df078901fe23d807e9cab0f7c72a4a2d9f3e0ed22c1c3830b0526c603289b08d6f02f405d8a2c879302f435b83c89f7b165c3084fbb817628da4dbc20917ed20ce4198067136d26e641b806713713ee6569866315ad382e0358e0a8ab3156c2ac850a9d4716fc7514fb787020f5a768c38108160ee2751c3811da10cce19984469d37030443b4a298cc2238222bc0bd1d36115c1e54649817628a2203c381080e3ab2269c4d31a5a192270bc4b71d45192628586491c2d3ed61bf8e39817a38e2249c1711d36124c38e87431b8d3d4e3598de90e421d0c7a94ec78702102c76343758ab60dd27d9c381033534fe20c8ec69a2b26b42a78a64977f2efc68a81bd1a7d0b4e16981789f6314f42af4faf9c0236ea221c12b08853e9e0498fa69f5b0b747ba4fab9bf610d4245858e87a30f4432b4fa983ee329239cc20f197d1b2e39c86ca9ccb111c7328dfa8ebb1cf43ae4fa78226046c05a83dd078d3dce0e08f729f4b02d46e64195832a064c1684fa38b3609fc11a435b86820f7c1ad471186fe1c4271ac13d05ee38d2720c13d05ee381c0d38e408e4700e409a46b78e461adc0b84ed787d20d040608ed69f430a6c14e8dfa9f3f14a42cf4f9d8d8a0a8c2224f9b89f6167a1a7c34f0e5d3b5e17885af1dad370609c8dc102e1107e20f832907693e6672b82c49f2f109408d4f95827204f445c4f8b9262248418f892899db29b46768a709d4b21ec433831f10e1339675283b4891f) (ReplayFast.packedGroup 6 0x49400f87190f15021611785f50645010614f8db7045900463378e9908b601e4184830d0ee23bb42e883030022128c0ac817b09be2134239876100822dcc5ad8e670103038c5a94041909a01e445a887916e60214002803b03622db43db8b6f037604ec4cc40118cde3a6422d807906120c343b88eed0ba20c0c26b801102fa118c09b8467027e137c5c6884d096601043db8007066e01e45b98b6f11622d6c057808703d20ae45b8828f16da06ec0404041824e010409a8291007222d45128b5315b22b6c5bb814516f22dd434b838f05751ede42680790f6e2d4c5b98b7716ce2cdc5ad47b7815e02ac0f4803b0f6e1d4445a847b14691ede4268079116a2dcc5b78b5b029a2db434b81bb0e3a267c4ce89a110c638ea008c66f1d32116c03c83090ee23bb4181884d00221edc0038083066e22c23dbc90101ad00460088f670f6e04d2480c771000a0cdc03c8f6701562134458cb7916a62ddc5b381611202240c18f890690f32d4c5bb8b6702c2243215ccb7116ea0ae45bb484d8e32201c400847b0ec1212e0418bd30e051d864228857101e200443d8849109621e4426813b0c7e18bc0a98433097a2e8a390c153090a0c7c04b812b0ec11c6638c889b00ce267238cc06500d222c2337c30316910d6e265835a88b70c0c52589fb13fe28f21adc3df068210cc25d831f0cde1cbc22d87190e1e1c841ad49ff899a22d454287711e2e3c4c5078a2f146e2884512813b0c5e10cc23d84bb06820c7c3378dd91ff224324fec6610cca29124fdc30315f2292a4fbcb85038233aa4f8c63f07891ef61f287bc8e2b00e4701813489071054273435b86b6018c7d34443825612f424187151c8618e422149eb96ae39bc61349e18c5e0be41e24995890a38423b6c0bd07d60d0409c876d1c412556230865486bb019c1ae48fb897a374a455c2e9085d1af60a880bb0d791bc6378864e828f37d40a3475f82761d7a41fcded030d204625b8fc68f8712e40a886ad1c0d0d661ac871e8edf009c7df46bd84d2025c61644538ab63ef20b8c1710e86114c26d465d80d6393231bcd25189209346a145c1863e3952236c281062101060208336885f054423d8f9e86f712041a7c13b1c7908e671a8f1102ed01164ca8ecb132e27ac3e1823913e201144aa830313ce210c0b64045941227ac11c89f113ce0554022899713d618dc7204239932e191470d83010cba279c4aa81a705ee32620abc1b31f06151432d404591f626544f58ecb008a0c0c4f38955132e0544720862d141101164f5804513ce265c0d3895505ee326477e8cd6808b26543e187c5069e27fc75f8ecb1d22055c78e88ab1f420c4442181831c363a444cb8239178a05fc230846b0c6212b4257828b0cb20dec09980451e821dbc6fd8ffb13e50dee648899701921af459a837a84730c444218e1b03063244748899708c611b42378f190cb612ac320828b0472032435e805106f70a0c2fc85ff0bfa0ee44f0837b1ac220fc4088b588473190409980451e821dbc6fd83330c4a36ec2e08239140228ec2178bbe8307060c0c0846f095e3c62421c1b3143a06c427f800506f90d3e4ca89eb1d7e3b2c1a78997140628243e287c3140e27dc455813b202a1de4722884307ba186c140804d163e25544fe80c907c201bc5fd89fa869f0d3c45544c98c5a3f6a1a7c99700d604ac23b899513d604ec0a586970d32376450484bd08ee3fe409d84330c5a280c264834f0ef10d7e035812b06bd265647d8771132e28244ca8e991dda27ac4fb89ff13f6120c18f84bd203222aa505c5210c4e13f42b14995941223ec4f58b7d132a3c5c24684e7081e27ec503884313fa197c50588ab1e3e04ec1cf8954932b27dc4ca8b7d0ee227fc47d899713f622ac035812b1492281a5bec99708363c4c2b2899500f22df280cc13b00d604ac6eb8ff896fb22ac41f8b7ca02f0fec7595015897204ec2408e3d1c121d1c7e889fb170e1d041f789f71f6627f2805c06502aa37027a9c4bd1ea53a5609c8f0e969b12dc26d4b338a3e17d42cf46d1874e2d32310c5231d29187630e86d103e207ec805858503d218847d48def1995188614c86208e0f00c47ae80a88c430c3c642461d8c3a1b440f8900b0c420a646424621861e18762c2900b1f52400c36881fb03e232d428b81e91f022ccc6678cd5053e318c016828f19861854310834d0c721872310c6390c420d5c5bb810b00f1188601686208da3402c2c281e919061c1c1a690151952405c8018ca5040e3284368829f18bd405e805829919051b4601686d0864b00b41925015a016320c7ecc1e91bdd1c1e8058c830b0a07a43838cad1f024052383d00b19060a7c7ec8b712016320c0f48def19520d5c01390170b0a317c80a86d19bde32a428b8b33196610f419287070da2187c30a828f1945405e805901719053f668058c831fb2405e6508207053232927ecd00b190607a401a85851fb2405614c90029fb3042c7ec405180a201c2809c00f01513f667ec80a8811302240545011823a1622805c5851246080c0fb830f19411af604186bca007404c5f18bdd03f62fb27d4cc83191e07ec6434923924608347d44923995e07cc668486d90da026c40c4805900a4054445c88b1906082c652488b83f207d46434805900a222c1508cb2911720148058299194a14c4654829f18be)))) (q (q (ReplayFast.packedGroup 6 0x281e117895b0089280e51685a294032e7c0e28d7093ff072c67549ed88120e0473f8e62935726ac17d893c86d30da473749e7849209ca4f2c60b11e917662ec856b073216324efcb1b03922cea025c1c3009512a62548d40809714dc025497584863dca4b2c5f912bb15c42e4494f808e039c03648f9898a0ee2468c1ed183d22c645888d117fe07ec60648d1842207f46a148b1982635340fc8d728b8f13c427985c68d7b005400d80d28ca711ac32983d287fb0ff435e478d830e1e346cb4879859e2592431ccbb197232f46428bdf07260d4c38547e395f630423edd00d1fc51d463a88d810bca360a3eac15b1d71111e7b280bb1d35067e1368446826304c40cf470b805e1c2a0a4c48702911f4e28d8ffe8d13121434447c5896e405a0c1c30303051ebe23d8ff88eb7145c3ad47ad843a3b623d5c571166516e60818f48870f0e1c2dc43258a360c921c5c22b1f190246048838a8b0302442c045798af201c23d4c95d00e11e8e4f2807088ab132c22a415f82be2c123cfc0a51f451e762408e3e883f131420f477f8efe0f2a337c4b90cdd1e6e0e9826119411e661528235008916460188087021a02a208ec11d0b211c2e28e870b030d1e5e00883068f1f00f404e83af1e763ac23c6c5191b711e26101820917b10cce262833286fb128c77541818326001c00d808b06f9056664881df02b206022f4c5191aa10c9e28b9011064d177e2f487510bb2177c6704751997e174c65e45018896131a22bc457193e08f46494457848608dc658444394ca069c4ea43e9992e32d41218cd2857f33646638caf057e32721aece1908de37f2038c35d00e21ed40a884570fee091c1e086290a0a141c27f84f70f9a253c72087c08253186c02640038252000a1aec50709ee0d7418b87890c4d0d763da80710fc60d7474c89750f2a3a643f9841b0f9a1f7c09e839e86bb1ed43f187f700e21f6418b89e30f1a0d7422787de86bb1d44006801d026a1fcc280854d07d21e3c3ed87a30272110c1ae887a8887141427b84428f1f1e9c0958c668f1b0c5c4f1800d003a04d418b87eb063e280c3d3478985460b0a344c3eb11a1111e04a80f880e3115c22380710fe1111e22387bb1e3e1fdc3fd865f0fe5111e22384631d6a1a243dd47618c0a139a223ce0d0f7501c603887ba855337e4154844680e301c43e887f70cc2386c3fd444f8986387443c444393be110c227471d8c3a32fa344c01b002a035c79a449388fa38ec38e876088af01c43e84175818205d2227c3170636108c26183b485ab04e405e83ef089e124a0b8c4b902a20fbc05e844f08ae05c2038c7f700e21a2416a47878972374a344c4d910c50b5603882d50f6a1dc4006801d026a141c27b87a70c4e1fac0958c6d0c72305463342d580e20b52221c0a50b3d01c603887f10fc61ed422187a70972054c23f831706321e1c6e384670cc20f741f387df0ff61f644cf86890f12059c6fb86a700c638241bb8e3f08c2118c5e287ba8f13049c09586c50fd51e1e25c8153062e0c6c3a187451bd21a9433087fb0f0e0b6c173816702d2011409580931eea1fac3ef84c513d91e1e14087cd1d3a3b243dd468985ba1f12221c7950f6a1f8c25c83ef0f4e1f0475987cc81ab074c4ff40718fc6003400e80711e2e10b43b881350f4e279c06a87ea82df0ba41e240d58fb20c5c1ef831f190204ac3da407181aa1f8c265807110f205bc3cb87990f3e1e743c38153097e3c7c1bf87a90ee218fc3d18433063e22c20b7c071001a21e400d80ab0fc605bc006801500e60c5c00e801b0ee204d422187ab0f5e1e2418f806716f1110e221887b17361f52221c317025631945e7831f012e1e320b7c7ad0fa61e3c03383eb0ee2110c3ed40d582aa05bc15987e3001a141400e801b1dda3a643b8813511f2035412f828104fa0794344879b0272280409587ab0f5a2bfc3c44a01979e201402240d591f2003400e8771026a3a64776816f0fc60c5c00d8015140203540398ef70f121e1c3c7878d10f60c7c501c12b18c9280647c8e99001a00542168077023523e60068e991dda05bc00d88f9015610b413e800d0036005403b80dd023127fe0d382611a3d27f66ab8d4903fe33da4fdc38f008901c618b800d06320054246842700e1279e78987de933f10940528fdc80e301c41bb4923883a166c7f34907890e402a481c2c30552278a480c1551dad22c674f8d9a90f30c5c006831b0036130c709841b0842122467283b30b3602a2431c5050a0e142427f84f709321fca426c15309722e1c04a82dd1ea9211e3d380670fb11ede6648ca719891e2e0aa8b2a8ec31d0c23346ad808a065e0cb8bf283eb07d467f8cf503de2fe2337c6ad02e5119e1f08b4c88b702545f1438f92463ea2037c06f02350aee2b585190b1637b46a841f5857608040fa8d448577303c0f58c04857317542ed8c5882fb3b1426d414585ba3b7209fc2e70089049604d809510e503462cc8b10819f072c4d5401f93fa28e2008c30314960044521865f148d004600882ff133622bc22d82ff0022211c3378e99142601a43b88a171dda2854506813b003e010623b8dd7113d007e09588fe802319bc7768e9908b60bfc186830900f200447788415093e128c2738d2d08be118c0d983d507a6033c06884e5200a279c02089a9010a063c14781a10572) (q (ReplayFast.packedGroup 6 0x38dc4e3449b94be3c7c5658a851e2e2ad454889e1146d0f96266837f07ca1cd432685b100222c3a16ace4b1fee2dea07ccc9f154e023416a88d514ea262407c8139097e2b24243849b10f61edc55a8ea715963a5c3588e09149e271a3dbcac9017a241c4e3449b9c3a10b478b849f0942139c548845f08c2126c55a8ea7159618ac169449b899e0dfc1a083df16261edc56586830c56126a3dbcf0d1d0503e656389890272327c55387b701f221ea3dbcac9158e327c5538f1715220fd42a687b7156a105c2b28cde8f6f26244808a3687cb0f9422a44c785e60f121fec5a3015e391c022436d87be3c3a16ac15102a625b207cc3fd146d023649888d506da327c2638ac501f202343db40f9958a0b5464f8aa70fce097c140887b012e0fec7e8874d0d1a03e47dd89888fcf2b1416a8c9f154e12043db8989027222343f3866e85ab0b54562436d926229d45628c9f154e12fc46a8a5f118621ec1fd836c91870b543db82810fce2e1c3a187451bd21a9456c8ca30606230a3f3c7e70fd60fcc1f08a91163e2ad2658c34f1da61d7a651c1531f59327e46a8c9f1dda328c6584cb980222b0a658c989195f3c7c6534ca3993e3c4c43d84c309c6102420d8ca31521329e5648ac70cbe2b2a651c76d15690b4e0aa863f05ea0b4a3bfcfef0b6202fc3bf4c9f871a327c562470783b61c1c1bc4bbf8c9228da1dcc6291c810cee30883b306760ee259dc1d3177d0f4659d83d08e031c0407e4c9f822a24c25d1c4a109560ed2592c1d317f12b6652f8e9d131105160a98144919b04ec52748c3808a0b9c18846838c7e2b2a08ac11505a905c61758b02822b05c455381150f6e297c46a887b097204ec3418a911f662ad41f7836d9d66271a08ac4d906da0acc46a87b7022a01143f388cd1312230c52f48cd8f520a0418180c90622056405182990fb5230e09d804505ba054c25c8e9d0d5e1ac43528e0902d2024c1408425029a018c08d4115850210942cd899f014a0b9c1188ba30229225e2c988c287b70f6c038488d94be0bdc51b4453883a114a3dbc7b71595027e04f8e48830b06147f4417182e21edc53a8e1b159505c63db8acb14ea05c416acac70cca2b220b8c5d105c62c6418083110b5216fc140887b02e216a44c482d515b105c6446889702e223323dbc6611591135e1f7884c811b191404643059b7a0d0a046c15b09ae0c14744808d0b99192620180bb0c9237ac73445af8f6e2762048c09110f116b62d68ac10b5e292a2d6c5ad1649265e16183a709c1050e0a1822d132d1d2e7c1805f0e953196066841907ae1d2c2568fc293fb128c16c41eb93fa31940f981ea98cb31946864c9d943a3df40894c99800a003c0584c93809214dc7984c899aba09246234c83973235744ba8d2099032d54610897517f931964fe81ed1a0507ae6ab81eb1add318661e8c5998b207cc0ff8ca098b332140f68c82987b321c65281eb196930b618c831b07a601c257ec04512b7256c57e8c2d03da081c67d4c2d9a0e07ec6784afd92b63c0c1068afc83e307c40224bfb810e2fea0f2c08703c9309e1e989510b020f5210fc60d12a2087c08b47398e720112609c60d0a761842605c15102721ddc0b24c0980323e3a33cc4cb0cf123461f9866e9163353c4588c2303de357a458c20503da302a08ac1151b0e18320f8c8b103e230240f788d0981307c46ad8205181107c6103820903e2300a004c017001202c2608c2411a41303e3ed8044980b10641ea4bff8256322463081eb18bd2fce30e8bf917e632fa5fdc03101612fe630e8cae97e707ac64747899f121ce639c8789191e08045f64739990a1ce45ef4be9825637da5e9c017001202a25e2cf751ba2119a5dfc1551f323a7219dc03d06752d362788e7496030b9402249cb885e252a03dc8b5141e258451b807b121925564aa8b8c935704e4240866e9283019c4a04999809e3d7406b493f8b8e252447cc5cb0b8e2c023dbc9d50a9a26ea398c66314c90ade3db8fdf169a0adc65146fb93aa197c4ec43159f96273a170c93f135626620d5cfcb139506a613e81e904f62754186830f13b2197c33289dd03521efc3e081b31f0613c427d873e8353229441c89cf135226b409d84870ee23c7c31689c7129610cc26782f7017605dc2178cc9193230f435882e1035206ac06c8e090e621bec1df8e21062910e6255865107b50a2614484388f3f166c4cf80a5084a1e7c11883bd037223e25d1c60d0c2216ec79c42d387a60f542d480b505a6193a34dc12b0d36387a5cdc2811f2d278e06681168d0f38e4343408d88ca0232396c9e30e5a1b523eac3050fa92df628b802b06252dd604580d696b72d5c0148c3f01ce32ea5abcb5701d603cc5ad4b5796e603a461c48d799762dec0768be88313144c0e58db88047071412780230311234e08087028abf14942af436d91a60db423a847b11ad2d367ef8cc2967719043218dbb0e7d2cde75780050e052cce1768f52962302ec48349ff93fe2e3a582c31900e21ea435e85bf07b52bfe1f38e0a8a473d6c49945218a4614846fc4afb88fa0ffc3e14af9949a18b450d8e4113652b6e175896095b32ad42df8ac6949327444c84a458cca29f251ac46b0cb50ff617883fc945b12e43a049ff93fe34d250bc4a109bd285612682551a71284e692825b1ae9282611681430089) (ReplayFast.packedGroup 6 0x1442023c04703d202c467e8d731aea1d4415d40b18bc62794023ca070f32021c348860d008e09cc5b78d6f1ae635d42eb80b080db367c68880f3004a01b41a683550c42365a139c79903d209cc6b78cfd1ae635d42eb82ba84e701242f182731b4e368468980f3004a17a436086810cfa1b440368d99069a1882139c97504861b1c33986bb0db209cc0798d0d0bd2367a023c7990d221834503808716de35bc67e8d731aea34942eb804703d202c60588925007a0e446b64047804a35bc2f486c10d0219f43688d6d0c420d342748c49008e03a40364b7b8c1a178c47a4b7981e6039c6284b6f8bc61e64348860d11e92c4e2088afd16252c166d382031a251a463488b05162b32d4589ccd1008a080c64346cb808a281c5898da70d9615a40f14b138406344c587c56b0d952c162088cb515fb07a458285ed15f92c166d38d1112ea0094338878c95fb07a457e8d1312ea090c0ea4afd83d200943c686b90ce625d46694adf847e09c2348c69115be35cc6ba85d511e92b7e2f1869111e92a865508cea8bc717b42f18da68d23321c3488cb515b301141018cd0959731241018c54954334941018d368d2317440f48aa11dfa1a42508c0250f1a1b0c33a8ac901ce35b46b98d750a3a2842564cc4f1892315c62a851d1fa91a466928ceb1a6e34e462285e90d22174a550c4e9192d2a2610a8282933304441e7899894c7042c0188b3493cf15f44a7c2171da9250e2a08f7e8e9f013c531454786e2151a2b0c0531285155e1b3858e8a8f17ec2b04511804e14444a7874f0aad0dbe028807506de151a4a1c031021a250a365c9750d9616d22e9c0e713cd14d62e9853494f314ac1148adc94c7041c03a45618a76158251fc099124928ae3228df086b711dc1ad4941879e377a39ac5bf0e69126e246849a91e3139c1be84e28aff15fc5fa489594562a241fa8aa090bb29e453182eb147d20be42e806b105d224e478889500d2224a424c84900d620b2479c0bb0e3123c603289409113203444488f30eda23c240bc905102e03044074905817602f4482492b813224aa563c97b063e262255ac937008a161c4944aa7845e258c0dc811e811b2b340468aaa857f187415f4a91812a403a53acbcf17ce10f45f8472397a61c8a52fc61d19a10e0e1c181e2946f0804643488d99a222346434a3391b6161c46547578eae39a2509c27b1e5527b60498dda8e97334c1278ca48b67302c001456f943a1d2a29ccb9f01c231220d6c56f009214e412781ad0d9616ca3b9c55300d207421acc77306b238ea4f0c27f014a3e5a4e4c3810b9d271e25e84bf154d1dae095876a914f019c03488a68f5f019c034889c8b6b14e42da41af837a06ba0c4c0250311191e1cc8b7c8513191c144475b897a1eba368c0270eb5104601e86d0870f10441c349838b7616dc2df80710a15257e21d8cdc908710ec7f946d58322210a209c4131fd902067748fe501ce0202153c6c5054e111235bc6b712be02fc4c140fd80ce0fac07e455d85361b52290c5210ab90cce09983328dab0a7436a43218b620c824e1c3fb10990f6e18c831b07b526de7208854930f01c420c8c2c92e32c54521432f865e112a4b6ca2514ae069c4df4945851a0a3c335490787aa01c2196c32d0895075e0eb859e91ab2c0c7738ca28ed712f43b544cb89963aaa461c15102a625c2446c20f17c5201e6ce8d0d037e34ca3f4c419019a3eda380c70102891f9e26189ec8ed71dac44f47e5897a387c56f87ae8f7b078c00381a48f6f013c5ba4221844213aa3bbcc63199610f466a43259996318c1928cd48e6b10e432a470f989237fc6a1470394263122359c22f15f91a1618d8b048d0717ac6b7466b8f42281a1feca7314da1c9c53843cb8272054409584bd0eee059a190c0bf07950b561288212829b121c0338e3281f3069c69e40b99d9e0462046c5870089000e49888d5011a0c840018c9f154e02e40ad82ff1e6a05fc74c84630282139c216841510f6025c38189b7100e2d4a05cc0b90642023474c8c9f10f62a9c54883f700ce0b5420a83fc817305340468321085a139c22f8e1d093e03e460280b507a6032c7bc847305023a6464f8aa7146e02e43358a8b006601dc01a8bdb128a05446e0466b82362dcc5bd8b6f1d5208dc5bc8b7107222c1c5bf414d8642023474c8a9100d6271a05cc309017103e600180b905d20234190842d09ce11cc14080f91d32262409c8f150d6238240a68c9f154e28dc548806b1392270c4a285b107be054474a40b98642000c14080b887fb2ad43de898887cb37a4734439f800a3fd2190cac7193e2a9c190887b012e0e7c001808d05fe36fc2318f351e3e0f9417284df09ce0c4479e8feb1786085c5f685d517dd0f9643d8aa7012e0ff21cfc8d5158e327c553832110f60f940468989152204e4246839f156a126e20784e687cb327c553832110f6025c1fb806707ca261c51980bb016e39a21f2cbbf13110c860468003193e329c55383c101f2118413d84e7008a168c087809b17da161c56340f9860202e61718310816f1acc34580f68007327c55384bf011a136407c8f1f0fca1fa446a8a751596054c3418caf0ba23a645488485093621ec04b83f700ce0b5420a8ab507ca395438786850d460c843358ffd1c621e0c05b80b900051c3e78f868302a62b2c25f83e50e1e))) (q (ReplayFast.packedGroup 6 0x1dc023442780421e645038f8711ee021c2be84270c22304c2e785490156106c2618fd31b8915260028031036a011a213c421084e10547fb8d89008e23da0e4c1c90376070c68741c999d6072469a45419a660e44698453f8602361a29ac5ed0be6367a27ec525129113a62f685f11b45129652f804487b3086c51143c381b23a246c343bf999e070c64b43678476311c11b8c44847708ec608432781e603b460d42738a7614942b1402b96f22ec40758b5c804300ac6b98d750baa008449b402d806a3e4a010c0210c161494306802b1aea063c01684210816107421280710ac615046928f8707a20c0c06c8c4904b6071e4728905101d00b6305860d005635cc01085571ada00b46068399125100b62088d6d053e31dc016851705420a3c6bb81c71ad100ae13980210c161494015860d084a10742058421031e158c2a080711f0e0f447c3830301b208c448642c38ac61d947c242878cc2264a015c02b050d09c622f846102431524761402b8bc624dc010802b006a04840f8860d06e209c42168f8700ee2bdc58c8b8a84e30dc403c402b84e600ac010812103e21834215842d0b1e14942b18af71f0e150458c8bf5046209c214bc297087a27a214bcc7d17aa0e6463d423189d234e41208c568057178c015823106ce183449b423180560d3409085e3094a0f6477e8231101900ae0108525053e163c09081f1031e15942b18e5b0c1a13f427f853f0a8200ac14b8431058621ec76685610a6a07044064297882a0f0c2bf823116aa2ed45d7839910d621bc3308872846307045fe8d371a620e6440a402b8b1e178c11883bf08620b0c76683d916aa2ed45db8baf16d22ee42b58399005610f4193423184622d545da8bb7052e2ebc5c7856b0a2e16d43ae85d88aff20dc41d86611069158669d8d31087a31c229acea5175d12965aa8bb5176e0a5c5d786470ad60e6428b870487b303b45f143c387a2195439a8fc10afd0ede5aa8bb507322eba1b7cb5501e200a2118c0ed1842307c5878bfc81cf039c5aa80e316b907c611881f0852f3fc45aa40e781ce03b45e641218bc6048414b401f803e2902090c1210bc60084571821b06de043407f860d00a624221b7c12100422b8c10d85e315163fdc02983710c1a2422090c5e302420a5e3058936850f182c139c5e3126d048609080210bc61e4449b8021007618342f3810300a609c4306842b004214942a085628243008401d85e31ce60484055808300a62424306860b082209c613888ee839b07340e08d3484e309c45d782a1053e0a3c5dc8b690fa62ea2138c1c11a6e34c4013851705420a7c1478d3b18e234ac0e3c43d076d061e5698f4715a905ee0798ccc80032e645db8b8f046e09c436e86d90ae60a5c0004121804200ec2f181210156003c0418f7b0c16061c0bd8818830f2d740e68c5282f7039c5bb412f989a039c5d64121804200ec73980ab010623bc029cc89047a08ec62b4021996a00840298121190e06ec0978943154104be0e480a78406368a029c0210f32011402980a5014e04847c980b19ede321a029c121190e178c0108a070f32021c0e481bb00a634d469b80371a6202c43068d3307222492029c7990042178c54581c90062014c4a1860b1b4a314c4ef8b3d1b4604bc6ce83c3124a24b41c883d907ae372c6ca845f093e3aa40198e64825f014c018810d06dd048601080471dfa02ce0598b85039a343a059c1c9038e2eca023c9f7038e06ec5c74021996a2dec2f1879900420e341d380471b4e344c5828d990a32061c33f86c2808f1e640238a07016607a40908591170904860f48799140e080c2c88bb481671e6401083ab07460e9c1c685e3008e281c0438045014a02cc58e8b1b1a222e14685856b0a2e163433a86df050e342443c812118860924138412182f62282059c0210bc6011c47a838d0f320e9c05985e30c1610742b087b109d2325c25282730c261d4c0c386731eee313a059cbb5175e20fc1394021808e281c3cc808700422edc058c031021a02aa010c0470f3200840868b768043178c0238a070f32021c2e981e90156008401c8031007a2e145da8b69175e1e3428c86bf0d861aec34986750e6e1b6c1398287175a02c45c780b317520484097831f0a6a3bf45d945d3808a2c9c0188569970a080c5da44e98486092462244a598aa365c08fcf770ce2061a058c24304e1011e65a8b7b196a011c3cc83ab07460e9c25284e9008a047c58285691a1e342c0588c428ad3080c5658da30162365a274c79907560e8c1d3838d03d2029415d8da51a2636641ab870a894b178c023879907560e8c274811f15b2310c073880d084a23d208fc045094a178c5038799010e040c2e98b1b023e15a467545d3808a12942f18a070f32021c1018b3f023e34dc2b4c6cb077e2cda08fcc910d422e5c0ad811e89d3178c023879907560e8c1d3838d140e021c0f480a50576369c68985190bd21b0c35d86750db616342b485111a7213a4508880c8a232d0c5a28adf1b2221e40f342bb83d2178c5038799010e144458e8b1b1a22342c2b585170b1a1d4c33a86730dbe25d42e9828719d6310c15d8d088a2307a42f18a070f32021c012878d0d721b0c35d86730cea1b6c4ba85d3050e2b241398b3f168234dc6c782bb972e21e40bdc17b154d09ce28c8fd4808f011c58a40b186ae) (q (ReplayFast.packedGroup 6 0x1634609860d1e723d641c88aaf15561f7c3308faf1565071608981bd037600a465a82a10a4a2b8c14f81e901be174408680ff043602946098367006e158c13a834d0dba37cc19241bb992e06f401481bb196a0efc150818b053e01e41b58674837b00a465a81c116ed06ee01481131ede33aa089c029190e06ec65a4111808e176467e402984ae0c5412b825b037a096413d8def0052044457181db07220d2c5564029837a17ac1868257041e06f412c827b1bde01142f5830d04ae096c52180290dbe13f415081c50bc900a60fe81130d72042427e81db005109660de85eb061a095c12c845b04961a441a58a891332044c1d3445b84ae096c441893708b600d41868a43166a044a12cc1bd0bd60c3412b8259041f083c3484259837a095c12d8883126e096422dc21508b6011212cc30d14861ae4107c4fd0d5906f62f5825704b608cc0de827b008a19fc107867c837b06f412d82570da209445ca856504b20dac0ed85008da306f412d8257110624dc1288be3172a159404b836b0da1092e5ca84fd04951b460ed8aac8d870c0c06c46ad838a325a2a3c0350a8e0dc43a786708ceb112c3bb80028bd7095c0c34501872225b212ccd370bd634ca12bc27d008a095c2ff830d04b21b7c52f4259861a095c2ff827d008a0a0412d8f8516923e1c04a8bfd182e09646104295808a3e145a48f87012a0eda12bc27d0cea37bc0c7825b03b60c3435684d50af20f44279852f0a4a18242df825715e6078c32283c1011e0a5423084650a0228aa356c25b04fa19d46f7839103b6011414086ad1251095e12d827d04ad1ab622d8f848ceb09f4022825b111919ce2508e8c838b333c0e28b7684b719d410b825b036e1ab4085894f09e63c1433946ad8cea06dc12d89cd0cea37840188087042e3b7c0de44a584f6129233ac67514c6096c18681130cfb0e9c5214675894a089c0de81a88ce706f44e645e59a6e34d46f28d3a830f17940c3425b850219f4043821713ce02bc76f80a90062096c30486cb08163e2459b883913520c3403e86d084b719f410b8087015e02a4018803d000a39ec4f38607036e253c2c084f309f60ecc262800304b62dd41c3856284b73e145a485030cea1ab412d8673087a31fa33ec67d044e129233ec27d13f5083e33e8e9312a2083a348c5db0cb618cc2af4257a0060112107c30104ae083a33ecb19192219f20dbc9e7163206da2f2c5e51f722b3a2f2c65f0cca2b422edc5db1b4617546d245db8bb617946d34681948616244ea45e1861a1afa2c4c30d06a515b60858031161506f664b8b77037a321a289c8850cca21fa1d3ca470cca28f21a5c34b1b3e17946ce434b8bd617bc6d1424b849636842ea8d9e849717842f58da680b31b0c289838d0ba2182420583a700b2092c1a5876f06ae1a043ac8589039615b22c4c99d136a02fc418456d9a2233cc2b6858884b73664698825b189d191e19b8335000a0e5627881b486ab2ec45aa80e516b90d4e3858da518a609746c6424d8e322124400405980b2234a0fbc1f71709092e3238d968227092c126402986f2044c5438353005236721a9c35306aa2eca014c029038a34ca12bc2570d2106fe1ca86d901ca314c0df8c428db32fdc0df8c1c8a27143c2898d108d871b646d14251990e325c0df8cce84970944622824b188d094612b82511a4107de0fb8b98849b3134697824d1aa518863108d9e8d2706cc0d884f1000a06921dbcc2117fa093c60141138d860edc0898d3687230e446cf8693183d07f66cb8c1903fa35521dbc6c3076e07146d1839918391c2e38581cb176e2d7412e8bac8e17344c621825d1a111b2e36589fe841f31545e6820f18851a466848d8f041e305a2aac1b10366003c2aa467d8cfa1a441078da704b63152382c6551f823f2236fc5cd1f92196233fc67f1a6d1b6668781f71ab11b2e36581bf038a2e1221cc44712c10d2e62a8c4303ee311a0c4c51303960d2c0c44055886201d402a84388da30af461d46cb9a1e2ecc0de8d348d8736545d781c51a611b063a58c968d731b0435c8d3904963572360cd531b22093c69746bf8952135432d846117191ae612c82531a411ab66d586731a751a4e1c98d968d23344c12d8c428cff2ff41078cea8cfb308412d8bcc846708cc356439597fa039462243919b260e541c88c188ceb34cc5c780e9188919ce12d8c3a8ce319c469c8d2104aa3112338c671142a093c62b46719aba096c62346479a1607dc6aa46219aae07dc6864613926e17a649c865f127500860108cb48b8b23dc2e2890c8bb306f45cf45d78bca35c229cc5391819174e2df80710b7616dc7128e051e323e0c06c86368b8b069c48945b58c7227622c8c0e9189116360c78193140d155e6c383d901cd1526503857d0cd5044e1cc8bfc82070a3c7d740cb9112238a010c0210196040c27e84e9126d040e06580210a92040c21686111d3209ca081c549019600847c385b7121a040c0f883110602361c0f38113022e003c003842b00ed040e3d485b7031e0f6415083111f060c041b381030c2214944a28fae8a9323dc486826510390dbe193836e8197032c0108427940e15f4590866a81970084503857d1f0e032c49b84e90a6a14ec4a085c51b921592065c0211f0e23dc503857d0f32288c2138e1d085a028424f861118263a642e78efd0196) (ReplayFast.packedGroup 6 0x10f4611420f8c02046a02cc05904ee1b742b98c8103de320a0fec22b1f0106ee0dd802d01520714107894d1f0a07f410dc1c11cb22e3c0768d24841f007c054802d038a06ec3008f85039207f601a8b3483930dbc5cf8c0d01de35ba0ddc02d003e02a4115803b1d5e07120d6cc2117fa300c0d68b54835f06ec69241098a56063c2cd85951c4a048432a83cd1c0a0d1c218405980b20edc0f781c8805b007c054852b031e08a4016828103fa042461681a5000a001c0d78f4d060603740fb8575070216820fec02d050219c433e41f787a6194c1a48ec2805b00b400f80a904520a0a016c01f0152181461682290a56063c0d28005000e00b406981f706063d320fbc01f01520e2c1148294805b007c054838b0c0a29e4338802d10a9075608e867c839334841218d5c838b04745a441bd987a0112090ce25024106ee6a18d75035a2e7a0d7c6c112ad044e22b8058822304744d440a981521b044d440a9815202c2070c88b17c502a612880a9003e147c27c8c15030e0c347a640a98162007c301825080b334946a1824f1ae901260e48d251ac635c2023c111008e3492010c1af16ed007e010801f00b2044c07080490152150c2af40e1804203840ce801f00b200847c18a1d00a6290a089c059003e008450381bb0092109c08941bb8042016400f89d51dfa3df4059419d9f062c6434741138a861be2029c0530e1d038602c8186816702cc67e8b9f039635c202cc0211f06007c0ce860a809735b41ab8d70805700ac0898b9e805f012c5bb402d805e0d5200fc0211f0600b40ce8021143a176c010801f044a3df4340402d84fa00842aa801f80423e0c00f827b00b1007e010819d005a06ec50e801f0bb60382016c021003e08cc0168b76837709f402c40e18096220a02cc01f00421a4c119401f99a2007c7c18020803f1294010801f044e038200fc0211cc200840ce80590bb6275418686bf143a0d4c00f4059850209f405780e100b2150c0cc81b481c30384782800f07290166304841d0ada09f4022828100b207da0d7cc3b01d233320cecefd0041066600290128317004441140e781ce14e20c4c08704363b7a0bdc47d11a1023e2588879011e139209bc6550b063892089c5911add03861138ede80972f8c0708c3a805f00bc60d80e118a100be07780e9179900a612081d5009500960c580510a7900860108025005e00a409b80a9022504de5ca81ab0a6a1a0c6b9411d86ce18da013c2310e050086012802f00521634010811d0c22182c1ee80270b7e01c44d48427006a04dc0648311025e252c06089c4826f00a408e86110c16009c010802f0b7e26a41ee883906220c0c15e812e823b009401780290b1a008408e853b0bf63ce401384d50b7e16dc2bc89a9084e00d42928ae304e6260c1e88e2506ca0dcc21b830308e2252c09b805113b2273c4e280c113a6267c597411d804a00bc014860d06e22bdc01389a9163219ac01a854703ce003c03b4027805e2532012c02f0052009401389d5015313a42eb8d72804f00940148611015200bc4a689a9023a3adc21284270b1e009c6988b8f1a6a0d5c4dd402781be18441ee85d10042009c1208311025f0c0c4a589d9139e26b409e89d2804f35cc5cf8d711ada143c1ab802719250476054802f129a00944d480291072325c308811d025e08dc11f817b1aa6370c1ec80ed182d05ee18183011c56155c1b3412f8b1a35c4097852f0b6a35da097c5bf00e216dc1e88e250ba60c0c1e182bd189104762df80710c2217442c68799140e1524511830103d20f446e1850d023a08fc09785b901b214cc14987d4823b35c467e8d6b0a6e06240d78639055a35dc1498d688153009401780290c1602a2089c02f035500960128c96815301244ea406d846226a2012c02f004a0c52024c5e3038a35ca012c02f00521634012806d0a4a0a84147804880db00bc01483e9135101263e08faf1299009601780290f32281c65a80250152012408985fb0afa047406f80870ba2078c4f081e900da19ec13c411d8ba204740bd8d09047e26a208eca070afa1e84180894c82271e64589860c8153037c2e88bb5170a15a428c82790dba169c0cc4025805200bc65a879916ee02a401285fb03fa367a012cd11004a18346d3841112ea365c363851d0d760672054c5d10152044c2fd811d041e05ee10181bc823b281c2be817b0f420c042bf40a98f32281c04380ab015207a40dd85fb0239083e68681fd81e620e20dec0250a32354470a86bb01e61b6c56f8d8a823b1744643817b023906ee0f4838d0f32281c04385d10c1a104420e83a307562bdc15d8d131b3234746a886bb0db6144208ec0251c1d044e3cc8a07010e183408980af03c6107457b41138f3200f457e402f8052044c69283bf022634dc0de81bb005215945ca836b0a8234c401782a1053e0a3c69d8c710ec634aa017cd370a2e15941a68d250bda2a84675802f023a0c4a089c0290226076e1df8cb4822706f40dd8113049629940d38a42837b06f464b41c19402070c0e08bb2838b17546ba41bb992e00a465a81c3199e044c0de828f15c607a4292829f054200d401481bb196a071466880df0ba200a401081db07ba041c21285fb0bce0c4411882e904ea004436e86db0ece1cf40fe8981119626ac55541fd93d214542c584ef0ad6187c14b8d9883b7))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec2e0401f803e019403488c4803f21940358808802726e4451400f914e26f2000c001143a00047be801f00260094000800f0bc23e140c3860500410096007801f0092009400f8013001e00d40158000806b2d2401a8f848093003c000867d030e0674029402789e2009a015c19d00a62152012c0e700562c1c3008053004a26a201ac0e7160e014a016c52b04561692014c12b1e4d0096073838b0165004e0148281003e0004009802902163bf41c58f83004a27342c489568053007c009838b0052003c5838053005a183c08680b3135100b677e80008053007c0098b07001e014c33e402789f61692009c0270502004a013c00f0002007c0098187004b12a426a827b12aa06cc25084af09e2075a009cc9d0001003e7c18001803e000402580270b7e01640078025002616642cb884a8027012c00080270b7e009400f85f700b2036400985790b7615c47a540258002007c01385f50bf20094024804b001e2c1c02c85bf0bee174408e882d134626841f78d6f18a236740f580291a6500960258001004e007c00780590bee15e42dd84d50ae2063c295803b0456260c70285a5086e0ec4044400f80b2012c00080270b7e007c2fc8025005a28243db801f0002009c2fc802d0bea01242fb800f00b500b602c80270096007c00085f70af216fc0c7852b07a21b0c0008027003e14ac2fb8025006a01642fc800f034a087408e8854804b009c00f80010bee17d42fc802d004a016e41c80598002009c00f85f50bf2016c02c838b160e03fc024811080b3009c025801f000217dc2bc85f900b2063c29582a10205016e03a808f0106012c0008027003e2c1c1c585f90bea00942df85f70b520c4418180dd00b61e3c1bc81bd0b36273c4df89c5092626ea047c001004e007c03a8b070bf217d4012811080eb007c00080270bf217dc08d406d94762a4c55483df156d009e03680270002007c1418229062a27bc128406d804e007c000857104f601b403a85a30f56167c27889650702023c501810b0d960c52047c02704f6007c2d180010ae2167c278896507021eac03a804b00da128418683150cae1b2c235810507a901d6013827b003e00042b885a30b3e1034680406d84f615c40c6405980da2822013c027003e00044f7805903b606aa036c3110a7e045a013c04b003e0004036802706220e841d483ad00ea0c0c71580a90092050c071808f004606ac1348b30811f1354328808e81531eb40ea406d803e000403a806d00920c52036c001003e009c1d483a500ea0a7c3d682a10cfa10d408e8003020e2b9c01281ab0be234d411b8d58804f007c000857100da007c000804b0b86009c00f80a90001038e4d389a50cca268a054c5710a56167203ac5710a761ccc2e483cf1b9a19da036cb470b91016602c85f30bde35c202ccd6f0be2367202aca811129012e0258186801f003c02c80ea8097007c00085f50bf2076c4a6404786320c6c483400f80aa2f32000c01f0002012c58c8977001d009e18a86d30091003e07180270cfa000400f85770096038c58c81e1043a166400780ed185a180402487c0801f007c000857700962c640c980e303c216641ed81e7000e003c71286551c0a19042cd821d03d21a54023804902420d1c19c806d0151011e1ed86010ab2045c03a804701ce20e2076c577032638947e0897681d731240728d6e81c7012c00f80010aee086458c81e080ab30340758c1a8097000400f805500961eb412889cc80ab007c00080550163087429585770f790156058804b00a902c61408001003e352c302804b0aee25347c28807129e06fa054cd2519fa35d4624811f1ad90156024894c8097007c00080550152012c3d6801f1fae08742bb8601071600b47c286a11dc1012e000801f00aa087428f804a8153000400f80550c061eb202ac055030d016607880e318a1015600f860301622532025c5770b4900de58d8b3104022bc2016c02d006e35bc1938bb0806f03bc0788b9e805b30341938b54804b07040128d24800300b400081130cf900960e0804a8047144c4414001805a007c054852b031e00dc0008987004600943078271020e109408e8aa305420a7c4d4844b0006333c65a81c30ac100960548023006a063c01b801f0a5600044c3802d0c022b8c1c585951c4a1954320855900ee013c08b4023800200b4012860f085602a4212858f07ba00dc0c7801f0a56261c1e880df0c9617441c58023135206bc47b823b025d008e72c81c10046012e0e68b8e804b007c30080a9003e0004016838b0235000600f80a9006e00b400080250c1e00d4295818f034a166c2ca804b0e9e042425a807080970f6c1e88e25024219541b18054804b00d425484d50a56063c3008ae3185a16547128655004a3812000c04b006e00b432585d1037607240d681af00b203b45cc81ef0001016601685d1006e192c00f80a9009606ec0e481af038a183c42a80590d7201141818685021107260e0821b1a723484692823d10a9071608e80e710a906ee025802d006e007c054852b031e180461681c907a22154181811d01b22c7c0fb84ab0585012e00f838b015100de01681bb038a00dc307810703f9008e6928d431aea2e7c6b8804b004507f6356894c806f00b40dd81c5003e02a40fe820f006a2b8c027859b006e01dc14f82a106e619d2112cbd51832) (q (ReplayFast.packedGroup 6 0x2aac55786651559012e0848771000601d402c82e701de012c02280ed008a168c04d805311b9012e07782e705c604240758059009601d416d85a30ee2000c78b8f1f008a036c46d898f025e2a6206dc77100063c5c78f80db12e62264563811081b71dc478b800301b603f453640db9f2a054426785870ee2000c23c8433138e3c5c18f811d01b6233c45c862d020903f64638b3314a503b62c38ad281d71dc407680eb00b2042417380af00ea168c0258f1f131e011404d8e4681db0424075805905ce02bc03a80ed0b46011404d8a3317d903b6084800305b60f2a075c109000601640258f1f05b626040a888cb01da23ec03186a70e521d6c18e80eb19f204fa075c1090006016417382db00ea012c78f8aad1302232c0a888fb0d4637a407689c70256048407580fd01d221c209fc151138e04ac09088fb0d4e3824394875b1d4a04e405d8995143d03f643880fd154901d603a813e81d7254c4fc8841165622a203ac0eb00ea2372075c1090ee2000c16d83cb00ea04243b8800305c6012c78f80ef05b6230c74c811d12f101d6084877100060b8c077804b00b20b6c74c807502de054478f8ea701d6387421684a109ce118432b865505d216a446388cf1f2a0db445a40eb81d6202a0b7c00300ea3c7c44c407587963c7c753812b00ea387421684a109ce118432a85a9029b2614393897a80eb10ec03a414382761a6a077c05900963c7c4c0810905b6232c2ae80ee823f0c7c23b834106b101d644c882912f626440338074821304243b88003097601640a182e7156a168c08f8f17009624e449b89211f1611e41fa854d01b61c4449740db87ea3c9420b84a102de36bc3b280da8287047c025842d1d6a138c23084a10612195a08fc05902860b9c08f81088287050c0258ea71d3205320b7c54d07ea36b46f3416b9d261b7a0a6c92f103a24843b688908287050c4764147863e0f7c66d41439e3e012a097c1510ed5047e05785a3156a047c022412182a21d5a08fcbed0227026440e41078eea39c4308410586fe0d041ef872f0e2e0e6a010c4770041012e0828113020e1dc40018f1700960b6c17182e7008a237454d811d02a629f2089c05900962aba082c04b020a2212088c1530225012e0258059020e047c3b880031e2e2acc54f88e105b60b8c1738a7f008a054c08e404b820e047c088865f0c561dc4001843300b2271c78b82db05c60b9c022809b0242230446d88c702a618fc2168e1d063e139c24f84a308be04bc0258143119e0f4c45a85a90de22c0a0a1c3df09961c5c6e7412f885a139c2318a8502fe233c0b788b48243026c0958121063e047444f849702a2054c39589730e362a141ce83df14e50486095843314da054c31f8ee302d625ec3518a8509962a3a088c0591196044478b8a870c5613343b8800308f210cc7718981150a2a945128a5706823a147f7411f820a047c3b8887a823f041c0828f1b00b23a64433887105b60b8c1738861008a054c405811d863e044e095875b1baa05aa083c939020a016408382e3103a23b449d8929123222443b889311e2e248431581390cbe24dc2168e1d0502139c24f835b08be0b4c4974107820a0164171893b103a24a448c8f170c562a1431f8921125e131c48641058ee2041449c800300b2271c219805905c60b9c46e8ad7155e29f40228ca30c7e054c39086a31536132c24d8abe820b041408e88e0820b016408982e3000610cc0828097138e047404788c10c7e054c74c88c7063e041c467841510850476173805901be044c0578105012e000c095829b179d044e49d8003020a11e432f80df00b20b9c4488937015e011404c8e9912423e2c03383f7004227ac20a892e820b0164559805902120b6c08688cb1d322a1c033810502a604461718a70821b197c556410980b224a2083c4cb0e2e366a082c003138e2fa2081c06719dd03fe1908e8102e903f605e8151012a123c0cf40599e260162054c08f11b9016602c84c30812138a02cc05911ba02a402c880a815302a478f805908360b8c075c8c7119e22644608495117102a602c8eed011f238432f88da80b3023c16d80a91e3e016407588270ee203be1e5800281d71dc40478003025601640548f1f08362a6c55f8689132101663b8808f015201640018f1f05b60f2c41440598006106c0758eed097a0b8c1738a8f157a100c02c40eb800604ac78f84c308360b6c7768b0d05ce011404a81630d461a9c3548de90e261a2c07583f1029a067c05e897a81d729ec3c5898e815302a40758abe81db054409c805a81d71dc40548885011e02a420d8eed000604ac16d82e7008a02540b186a90d162a6c569826d01f902a604780a91dda037655e865f1581016655e8045151e29cc136806700b102a60548eed1e3502a677680dd0152039e3b8800281c7197c4c940a987d6019c1a082db025602a4353871f11f6058c24b8153012a0f1c05a80bf19722c043b6896e81bb3bb420d80b39532197c54f40a982562d7a047c891011e02a440e892f1e3e1db447640a99dda184a047c41b12410226315877e810718fc1624075905226244bd8981130a11e404c802080b711ec47d812b028d016604a870080a704ac634871517d9010603580408097230417a88988093254403e403582563d5c70f402b81360f8c6d9810f186100963168e5c8043) (ReplayFast.packedGroup 6 0xf2c3b483dd0c7a1abc00181270d4a38a4651816905822acc0498285054e131454f83e715820e047688d2d112e3be4311810880a7020c01a82db05c60b9c53f8045127612e40298887012a051435486a50dae1d143a08a9f15ae11fc26d8e1707ba0fbc5598ac107020d145258c2700b1014e01a808312760b9c02282e314fe036c1408a4b11c202343528745170e0f74029879b13b9023601a808311c20b8c53f82e7008a036c52581d3050224ec25c815305b60234651816900062acc0498425054e028408b8a9f158232441f38caa82231dec7f740ed8cc2299a041c2e30106198453e408385b60b8c173804501da04444ac863f0cc2020c5238b291321020e48688ed03a6020a088c9591182226445c88b50c7e2cea076c2e7008a0b8c06d8035009603b4428804b0c7e04443308b4914ce3ed437986e9022b1d7c4ec411180963e1a076c8c11172224445a80ed0c7e18bc0b884b90dee38a4355877b1fde193c46785a91946051446587e9101504262308448820b198446e408382aa394472b8082820723b4095889881fb121c61440a18832278a037c27f014201ba077c1e9194213ac3c4406f885601ba076c2ef05e622b206dc0350096061a06ac55100d60742064cc791afa10f46c2408d82a61e1a01ac2e7008a00d417382e3011a1ecc3da88ed1272246418180ed07a213c406d8281019200144868159122606d406a88f681b723b418182e312320b9c40e890d02b2036c48940ed809603ae4eb893281b7074c13180ee813b04cc245832e811b00d417189391232055448689130c5a390447b403585ce011401a82e705c6023446e88c1013a0a0406d88990606060c0b588b51172287406a88a481b7230445a88b91d3a1ac43748fc511490276046804b11b23cb446e408d806a0c24076810505c6023414082e702d6027414e829b01b625844b9894b12d2074c081408d86120b9c17182db02d603ac04687bf0f9606443e7816d0f8d03ae0a882810f52120407e8a71143603ac5e2858514e610642df860c81fb054425c80fd0d5e1a947ba8169144a1f7404981d305e20f446a281f50a562bb2082c10905ce0b8c0828a7d1322291c181815903a63d445334105821203b4082830313a1041617382e3020a05ac187809d853a0a6c14c809c82130b6c1e580030612041617382e302d60c3c173829d05360a645f987db0b460ec441940fd9d3a2c2450740ed85ce0b8c0258acf14ee03b451e81d301fa262c181815914c2273c081c26101dd03f6171804b147a29dc0a982db16522c2424886af0d621a947048f7502d22aac0498b9b00c60d0c53040ef85d60c3c6a240ed80960b8c53b8a3d03a60b9c076898b060605647a88a6081db012c1718a77147a074c5668153159e0b9c16d813916522c2417884910d5e3d4c35280031eea05a45558093054e131454a854d12022ae47778f9b04421ccc656409d97e61f6c001809d17fd03ae04d81511eea1a8c3548de90dae3c54734824505a9036e7488f1d1bf502363d482e705c605ac1e8828d09e2165c0d982be80a713ac10f403585ce011402988dd00a600d425f82e30096236440588c108fe0fec7508ca280a700d4171804b00a6221456789c314f9014e01a84bf05c6012c16d8487011a036c43f879510c21e4c0a98ca3178a1a9c35288771c121d142df8dc707e62164433878502922c7c1c38003024e0c2c39f862500a5036e04d82e305b6036c1fd8fd1109a1d143a687d10f9e1a943468a8302c60544093812b12e6000c18183d1143618940298263020629b206dc5d101360b9c1c680af05c6192c0258a770fde1fc465186a71c1219a43c1876701b6143407580030c4a2fc430f8615051a2f82075c04b01d50236025802305ce00d41c6809b015e0b8c04683fb109a199453d408d871a168c025808d17d900d617380350089014e245832c806b014c4058053006a232c46e82e301da12e423f88c1028a1a943a284db145a0fbc4638fb3119d03b602588d880a700d4029887101da03ba07bc597083a0cac2ad870681db0c2417187930f2a0b6c1e880ed061e114a077c04b10fd03b64308481097203b403881530f2621dc43383d107ce136c3a286a502ce1e1c093800300b713147804053806a014c02d84b9012a0b9c17182db01fa03bc2008a2d00ce21343a2874d0d4a1a340b480f702a202d40c1897281df03bc53687d90fae0e042df8ea3081603b40fb8c910b2e2c9451040fd8972025416d82a71f66045409581630d4e1a9470487451dca371c1f789c481df29b426b8a8e81db16fc51a8ec680b7014c01a82e3061e29c43ee87df109a0fbc5528401163e2a1a029c03500a60b8c0258a770fde1fc40a980ed152a019c02d80db098a1f843128331157237e43b68f1d1315016e02582db0006016c09d8a6081db012c1718a7702a60b6c153800311f61a9c70480eb8f0a298206dc30907a1014e0258aaa806b0b9c0228053006a236c025802300960b9c17182db012a29ec566884d02a612e41f7840102d22af454c86a9080e1b5c5218e9300b3074c131861d042500d602980350096036a01ac04b00460b8c02c809505ce012c16d80eb13163c740c18a61027600d400182a706662a547578e8b16d503ae02582db0796000c1538a950c9228f206dc8d900eb199446e4059880a213452240538096))) (q (ReplayFast.packedGroup 6 0x16e02c80fd09b201340668053008a039423f859b04fa054401a831105d205a44d58eff07ba049c3088c130d8a016c2b140e584fa00d406f88dd062204e417481730f0203d2066c05901fa012402684b902ca05144c887b90f7609f423f80e512d2258406684db12f61d1c3668103129503f602c813701da013425c80a11d3a37a43a187411f3a2a643328a9a80b301640a880fd02fa20e442c88850c5a26da0bec151009a1364140817d008a014c57c8a7c82fb10942cd899f0c22304c1948fd281fb016426c80ed004601347ca80a11d3a0bb43588e0902fa199446d8149024e1b1454c80fd1f9505f62628ad311ba26ac1f683ff157e05f454d4059809220a4026803502ca016409b417d89160ca420941758e6229aa081c265034e1dca072c7b90f7610041f7897b163e2612026c103009a000c23a8169025604e471f8c0b0ef21a5c07283e482d30544094c8dd117218b40b741038092000c0818035028a0c041e08b1914920654230846b0c6216fc0948982820701240268003006a040c0b2813704fa0c444a582e902c7264444c816312d201ec09d86970c5a069c158416580921364022805312e5058e772889880eb264c331898e809b01d402484d9009a20a40a88f850782216442a83b9107101360b18075000600d40b283010f522c641e081950b7616dc2df846108d618a43188e250a1a04a40a881691f2a05bc60587e5009a1de40498393063a295c44b8f5882df22d445c8e41114905a60a8816902561e7434b8a471d76299a0b4c8b31146390445b4129809212e409488991296261409d87e515fe1de418e897b07ba0dd20b2c0491452051409c8e2f01b610bc3f28efb0a3601320b1c003009212e40b1898f14ca236c09e812b15c21f9428d804d15a5058e0248a490cca299c46e8f6d148d04a6024896880eb000c03a816314fa230452681291c5d0516143899080eb059401a81450006136403a8053008a09f440588ab062101d6001804909b2014c022807502d23a74176862d0d6210bc37488a51c6a01ea0b4cf9511721de460587e5063a0e4c0b4407582a62374533812b1d3a0bb43578f33135601d45574165828a000c024882902a6012426c8053008a22644b4878502761f9434c8779063a1a944cf8165072626020b4c99f14ad059e529817b14ad058e0248972828b03b4001813701423a7417686b11c1205143c288da828b199421788dc826f012452441339a2a299a07bc25f02f902860508a6481db291453d4053806a014a06dc0ed14d503362cd84451246188c31284ab0372260c09b407587ba166c0994059933e0ca406d40498092016403a827d02c501d607b804900b209f4097816700ea0ba4008830313ba29ac0d380cd110e0dec34b86e5004a2b5a066c13b09722b5c01286ed0e921a7c6e387850686052407e83dd0006018c0938a9f0d8a046455980cd07c22b0203ac27d025e05140b4816f02ea01d44ee87c10f7e0f4203ac4b900ca099403a81a706f63acc34e83dd0d9e07442a586110b362acc3ee87df07a105d63e587cd07a229aa0b7c7c90f8e0f445254169910e1e543c983d0828b00d40a286d514d6292c4ee816d14fd059e47087a50f4e0c0c1e8412f806a13cc0d1859912c504164d98a4d1962218207bc0f7020a1204330817081ef012402c827d006a030c02480f705d20044082866114fa299c4ec863f0c5e1d7c374877d0c9e3fbc2d48c65157d03de36a8661025e29f207aca6713b20dec4424059808a05bc024803500b20bfc0c2808d097223844ee8a4b14d6120413081a701ee221c04a816900ca0d3c75987c5153e1a741f78ab30d162b047d280f481ef0a0464a405989b205d4181814500b2059c3e787d1143626cc526886107a2098404a816901ed05d626c805314fd05be0228049006a05bc17f8105090219840b88a67148e2764140826105f232da0b7c66109b205ba0b8ca67148e221465889d881ef29b407b87c514e1016602c804482df014c53e405980b2000203acfd11ec201d20b4ca2d1ec23c8a0b3c4d900a5058e01a80c2828b0c0c236413f9432266c4668a0c82673764352816513da1d6a03ac3fb1ebd01260908e1b0242012453d89d514860c0c36a816d14c90126024840500ea2e1c3a38e0901420dec7e5404982420c0c01a84d90cca01247b18022809300d40008303008a0b740248a7c825f2764533816d148d01261ae80491fd1048626c8186823f0f7c08f411d870a0e0a036c63f1f69015602a806c821300d415540ef806a076206dc27f0f3d02863328a66811b28740d881411ced02264b88ad480b30b74460405385ba000201ac04b006a014c56882e314ee18fc49982e7008a036c16d8a3d05e6074c7da86f50dee38a436b86ab0ef6016443f809504c6084c2c288d5028a2aac25984bd00060a9c5678a950c5602243278ab90b523b442058dc51cfa3eda02cc04b006a014c56882e314ee18fc1738045126628f47da8e290ef61bdc35a81d305e6036c140808d13163af40b9845900b20924327408d809600d40298ad105c629dc31f82e7008a24cc51e8fb51c521dec06d80830c562b3a041c2f30c7e193c7f785a918ca2ae2029c0350106014c470405999422bcc0774053806a020c1718a7f00a6264c52582f105ce01140e9893b0972054c3fd87f901b60b6c3aa8b291612) (q (ReplayFast.packedGroup 6 0x229202dc41b0842166c261833b0c1a304c2bd89c880a3008c02f82e906020c343b8800300b60a7c150828f034601440488e99010a028402e846105120334095842f11262d9a066c89902a2226474c818f061a033406980d90d7a10547a2860f0b7a0342069cb5b082a03b2066ce990ee20c341748efd04e6158c09980d9082a3bc424f8d2c80bb0b9426f848300b90286405842f105102463b8800306020ba40b98085912203e447b405d81b212842518bc90101014602d81a1051e0a8414f802300be1dc4001830d0602134417280791eba3df459a80511d32106c24d8e8f091a3cbc29885cb093a12842518fb105b208740b2849b0b96106c0b485df1211016e011805f0ee2000c186830105d20b94066805b024e01747b38f6901a6021474c8eed1b6e024411a880b014205ec2178323031627bc61b40a191ee204c40a88e7008102163b88f691ece02140b38091064605ec47b409181a636dc04040858836130c2b284e30646102447b816101b2172c61b405b8ee2000c18082e909a20b9402d8e991dda039422e845f08e6048c050808502c205dc16381090a5a282c0bd80f109ba105404840f183d21844111886311ae03c40798b5282f71ffc217882082ef08b41178093073e2e4c61b85f709c6127c1ea817716ae0af461f41778ffe302c410408582460ba41918bdb14160e7c0848b93058e0214099cc3700f5028605088f6824706cc0d88b4d073e2d2c08440e580b63a643b8800306020ba426882e509ce137c241849d01b22e34072832311ee058461b85f7045e077416385cf169a0422072c6011416048a02dc77100060c0417482e501ca04cc0bb81b3036213c41cf805a82ef0c8c47b817381c610bc05441698ee2126c47c80d9186d058649e842f113504ce72f8fcd02472d3c08440e58ee2000c18084d105ca106c261856509be138c22e840901b2172c07281090c322d340d98323019630dc49e8e2f1135039616582c9058e12c41d1822c819b008c3b8830d0602134417280791eba3a6420d8e8f091a3cbc24e84e7045a08d472782c709ea2d1c59681090c6a048c238405f80460b94794827d03521dc400180e500be0a44151805d1c5a3a3c58680790aca033407180a9085e38bc4f986391df604ca072c28f042a0b4202fc05f00463ca43b88003035209f40728f831dfa2c640b080a902562d9c62d81cb18cd039602f80231e521dc400181a904fa03940b080a902560e2462e4161815203e623d80a081cb017c0118f290ee2000c0d4827d09b20b9415981e90c9619145868e870cb238b479e84610c660a4c10b84e71282377c6e48565019a039401782df0dfa1bfc33486670a9e27ca072c95f01ca18e444240cd8aca23b448985c5121a24e407c86391935017e0118f290ee2000c13e82e5032a01e47ae88a10836126c747848d00e238b479e84e705260a3c0ee8bc3172a0da4299805f0b96038c054813902c21f940958c0b085e31a463583990c9a03320b0c5cb102e05a40b08c4082d33c6c40d405f9c4a3a1a02ec1b30362017c2a28f6700ba378a0b3c565083636dc3f64165986e177c5028a7482c324dc48282b8828b0994133887c826f06a418840fd9eba228207cc2f701f1036e42282fd1049008e01180fd01b6273c5678a3d11b229843af813b0dda1a7c5278a1310fd008e07e802315a103f606d804901f9036e01180db026e273c09ecb49159e262c568862b02a2390453041379266036e011894d01fa008c06d4115890205dc3c0834e81fb008c7c340db9692051406d81511c823c243178ad681d7121c65840a19226207449d890d19622242011c30108d20c041728f6306020b9407e8315060203ac5678e870c5219f401180a10472292207fc81d11da08e448640eb9c360b9418080eb01fb09f418840eb862a03ac07a80fd099219f207eca49131503d60508a6081c7263c071899081db238445a880b118e03fc46740e598da33540b08bf0819b289c17b8a5880b708b411a81dd0b3901661d98b070769014e024805312d2264402c8981019a016c25c88990cc2264c4b082eb02ca09f423f87bb0f72039423384db130a0fcc58f897a81cb1d0c3728025034e252a029c0cd00b6016426c803501ca11fc7ca80ed00a6011413e831105d205a40b9866f0d62382407a817b07c20fec43388770f261e5458f8ef281eb295c438837b137d03b67ca805b01ca198423f80cd02a6016402684d90502014c02280ed022a1ea407a82ed1d3a18b433786b102de0f741f0873b1c121ba40a482af01fa049c14285bf0c1a183c2a5863b0c320424700818f1f560344250876481eb3e5425c88b9141e0bc43aa83e101e904560a984d901b63c244a681039c822d2207eca2f1f8a271207ac7cb0f9a29ac0b38b1f14b903b602d80e500b2295c74e86b1144a1ba47e289be81cb033402d805909b21fdc3fa8aaf11ba120409c8a6700a60bb474e804502f619bc358827d15360f843748abf163e291c08a8ad6819b0124524805b00b2136405082ed1d3a1ac46f486e90e86033433288db004a110c33e40cd955e2b4c46e83f9170d016e02c804912e61f443e78a7114fa11fc0768a4d0cc204f453f8a1b05ee20443e1817b10c20f845368281163e29ca02cc059019a016c0268a1b017629f423f8151118204e452689d305ee100477f8f4f14d9) (ReplayFast.packedGroup 6 0x2b5c317809080f704ac0258f1f06220ba4217897912fe159c7f0898c809f2374011c47902a61dc4025827b004604ac0278e1d1e2610b474c83110942041c27382e908c210bc03d8f090122294c52b8969028e2a1452e4091886604ec0488041153e25ec31f8a8500222a3c3af86790dcd0246543898100d62a140a58083954a389c34b407b82563c7c75386550b5205344c0404f804604ac13d807b1e2e00cc0278a650cbe29aa027c13b0106010405940338096108c05281170236013c0198077034228745ed4085885224fc7564083821a2aca03dc12b00963c7c78b8f1306220ba42178969130225ec037c13b0081008e3b8804b04f6008c0378e1d1e2610b474c83110942041c273846100f6232c4638147119e2a14183407b9d4e19542d488cb118e047c467406f8ee23c5c78985651172232c46d88c7116a0c7c2a781a704ce01bc694405b80b624e2037c6471af5016e00580250ee2000c025827b112201bc7898e9900f63c844898929124204ec1ad892f150a016a03dce991e261dc40018f1f1d4e239c4898929124224bc316835a80df09ec44886130ee2012c78f8f1706220ba4489893700f623b449085c50c5a38d413380d50d9e1baa014c00b004a1dc40018023123229f4011802900de3c4c74c88c10256293409d8a6d008229c2037ca7b0cbe29fa014c04b04f6008c78f831105d223042178972804b008c0128053139e00a4011802500a6002c53b8ad100de23645308acf147a18bc32f875f159a1ba43be808280df008c029813c80bf01ac1ef848505e616c41e2845508b21a5c0a540298046009402989cf001609ec01a8ec9004600940298a7714c22b3c4c581530c5a390451e40259f0e002c13d80351d9223dc0378913127223b431681551c822432005c025001626b2012c0250052002c02f808501ce054c452813b13ba20e434d89bf1dda1bea042c02900163c7c4a58029010a017c1768025085e039a042c00b1149017e005805d804626ca014c00b00460062012c00b11ed006647b8053139d002e011802900ba002c12f830d04fa1dc400180191e3e2b0c04880b5015204ac0328ee50d3a1a2c07d83dd11e1006600c80970256009402f816315b625a202fc15300be0212012c15310b221540128828812f054c45c88b511320096175808480433c6c442400b801601740148023012202840a9802114ce237409d802515a61dc477680030d362aba012c8dd00ca04ec0a9826f11ba1dc45b9800300f21a6c20d8aae8043009405d8021012e1dc47768e990006295c3908a52812f121c032815302760c14658804b06221dc4776801100061a6c4c040218ee23bb474c8003119601e4463809700d20fdc010831f119e10540838bba8177197c0548a65090e32c4521402580962b5c53588e10276293c34b86e50622292c17481a7004902864608a7d14fe121c0828a1a81232164442880b02763c6c3b88eed1d32000c438886702560102005c0291e3e017402580230032054c0488685025e002c1e882e90ee23bb4001808512d2226441481431301024678f8091131e25a44b088991052264409d81a7149e3b04367869c8123054c02f877100060216217812880bf0bc41768a0e803321844b98a4d1436054417b805e80170064005818f03262e04055859b045d017e6ee86b11c121ba402f813f069e1144720405f917e3f14457405d8052008c02e827d0c263c7c48c805f1271017602e881d0bd224dc014804b004604bc776877106223a643cb8079066a224413280651f162e8202ec0291e3e0214485881b111e0174475408580de00a478f805e80df008c48c405f921a20744488b1111d9014603188fd05e62452014c02300520c3413e805f030e055c028405f805209f4011805e805301bc0148a3d010a0c0c7c28ad114c22b3c07588d8810b21fc46c805d131500a6011806f005204bc0508f851692099453081a701220212050c7ef0fe20f42048c2f910b90216693868f1f0628746a28d7904aa312a037c03500460c440298f870606244c037862d01fd01be485881b111e0454475406380c60bac17c891a80c723fc177890e8053008c02f80290cfa03d40d38c950d1e3e0c50e8ca11982095461c405f80a6148a028ca77147a05b45304029828a213c1378a388047014417282ff026e01440118e0d0282118c79a82ff011a3c7c172805f04fa09ec3b884df09ce000c2618e2d1e7a3fac10b821516ea103c03c85650522129c054847b005219340b8865f1e36290c2218065172100a6443893b00522aca02fcf2b00a10176032805e80a3008c172805104f6018c3b880031e6e0172031c02300a21dc4001808508f60b9413d8b210866016c0958091099a02844b4899112c204ec317875f0dce1bb46ec869f0e1a1d6c0a5833f06a2197c18e806312f6263c4cf842900de123457240a1885e0bf4518409194d6292c7b6899280b71dc4001847b04f607a447388ed1226171449d893905f618bc01286e70dd63764367865f126e016c74c8e1d085a24a47c589210966041c220843f0aa601ac1ad812d0c36073c49781310ade34c2042c89900460144172827b164222443b880030866133c0a888b511c222e446e8f9505ee3f1445d84790dda1ad43868179067e02d406088cf082e0f5424f84e280bf099405d8b7301fa30e202ec8f71396)))) (q (q (ReplayFast.packedGroup 6 0x2a449b800b008a008404a80ad02a216cc20d848909c2217c1ee80d3152e2aec033801a81a703743b68a98815b002c022893700420254261802b0096038c26f877108c6000c706812b015a318c3918be2804300ac01040d1853e0a8422540c9986618e461740c3959e014c49c404180160114092892b008102de5ef820717d9007e401889d00d222f2009c01f00250296001808f811e02941028207185630cc21e8bd681671ddc53a81f91952317c21e8cb2813f22c404f8ae7044a07bc63a843d1aa9029606482110fc5027e05280b30fc50046008894c813707ec10882b51801023e5738225041231f46cb843d1b51023651488d880b3002c58c85b703c501260158ace806700cc02c8048801b00341384089801a027a041c00d07a101be00684d280db003419e405d801a389202dc00d0a15012601588d9126600d4024800b008a061c000828105ba29dc061898b0272016c78a842f0d622b147048a610292049c3628a950cba253202dc2fb14c101663308049805624ec5688049132605445358f090056040c4ee4033956600ac3308aaa805700cc015805b00220a04044403380563c5c008828100b6172c140856513aa0314671402b80220a04005802b1e26168a015cf1700220a0402d85cb0096002c02285650056108c26185dd0b5a00cc6da820d03f60162019c0330b5d016668d8d671bde160402c402b80de0044140805b0b96002c02285ad0056339c2c3865f155d00ae5608ab30b5a161c015405b80220a043b8805d0836016a02ec41700de004414087710006002c022856500da168c0468ad500ba2a7c2a680831382153c0418ab280bb276c46f8ab100ba2a72046c00b00220a0420b877100da168c2b28a8500de000c022808d0cbe27640628a9b01062aba046cad3011a026c086408d81aa023a041c3f50b0e36c2037c0110502184a036c44d0b8e0e5c3f34011802223dc78b80110ee2012c005804500da3bb4216889100de0984486406f9242041c0378553127101be0358f8b001601146bd8ba101562b8c57a406d802202dc2b28cbd0022002c022826b126d00463b880030096002c022806f114a277409583111e2e3c4c17489bb137e10bc44f894b0e4a030c00886ef00da26ca037c08d1e2601bc4658771000622ec041889902a205ba041c8dd1e2e231c0258311150a004446785b1023d01be3b880030096002c022831105d210bc037826100222582037c7710006012c18882e9085e3c5c23d8f13011a10cc0378aaf150e260452b862b150a04ec04180d080df1dc4001804b06220ba42178f170256002c022809b01a60b740378a850186004453985b107f901be4bd806f12d10356605898e818b00cc5698553153100ce2a78032811b3c4c3b8800311c204ac025800b008a2acc04d8c0b1326292c13080d305ba29fc17f807d011a056c53580c5034e185c1488c6e81a731dc38a8c0c81a304ac09d8b38817b2f1c5d9821103f62d644a78b9c8177002c39c40a78176343c0538d70817702ec0ff820d1afd02ee68c82071a0902de48e89350aa2247a05ac00b1da902b616e8a7a8157009c1e440858016021402240998016303a039cbef17ba094c5f2407181762232023c00b0b4500764368095147d006e05e80b7165500562788f3e801b1fdc0238071062e0034282801b09fe13dc00a801d0912138426080ad10be105c20785210fe616743ef87950fb202ac03988470a9a2ef200ec5050a0e142427f84f709321fcc038800d06361414283801d0a120c6400d84f7002a091c3f8800b008a34fc763898308fe3f3c3ca80d10fbe16941ed8b19096e026405a8f9101ee0352056c0471ca601c2023c00b008a02b40258071001a141427b80d3082e3c940238c2d098639ac4a885a52005034e0058045015a012c038800d0636141418c84f701a610542278c270b4a3f3c0d2819681a7002c056804b001a141427b859f0f463f3c0d280d2815b002c022850709ee189c0388317001a0c6c282801d0a120c6400d84ff002a12643f887f70fe61fac123866101ca34fc0cd8983015a16943ef87950fb22c6404c831f1f2216ac06d80d481cb01c418c8ec70ff5038617f8f3c81b7181c2bc40d580161a1c02240a18142297a069c5050036078c11940d18fe20fec3ef40cd84462f0205fc04b164102ee05d820d04162fb205dcbd90422323a059c1ed17a210f460340a5840a07e4639843d1a8d028638e81ed17f1025e04b81ff041a32fa04bcc85040e323a048cbdf17c607fc5ec4085854a3e244ad407b854a1b844ad40639bde0aa202fc88b122e0382007c00f107501460288063122101761fa855106bd016e4a3849f0109013e47988928053071c48280bf11d1008e01180288083207c02688808067154454d40238046208c17c80da8053216c41582f710ad0096499893b0cc624da011c2fb01b5002e01189d900160094011802911ee09ec45287710006012c7898f1706220ba421789bf1376252c78f8a85002227744e289af13e100a602e8023801600943b88003009609ec014805b097a054c011804f025600cc7898e9906220ba421780411e3e2a140088aaf00f629a45288a5b0c7e017a020c96712f201044bf407b827601044bc8a9d151a004431f862f0cf20442019c04f08f604ac0118153009609ec78b803300f60c44174842f14ce) (q (ReplayFast.packedGroup 6 0x2c3422e846108c60d841c7841b00f23bb4005804b00460a3c15b8018806f13cc26180210016012c586802f825a0282013c4c309c500860028eed0016130c02584df161a138c22e8461075a008429580270cb6036c02f40278016135418680291411008e06280a880431b2409586430ca9007e1e0800b01b6045200dc10f2001006600c801e800f001c01b820504162c5a00cc82f0f5e26c200bc64b1f0a136444280118c96197c011801a800f001c01b4009805e2a44494400795de07fc5744005806a00142bb800b004214ac0048091000e00142bb800b0042149c28f852b00ce002414085f91a96181407380e5020a0f5c006800b0022002c03f80170002082c7b840178c722fc2008c92700ed003617f8180800f00142bb800b004214a429380670012008c3b88003001a0a040828007002e249c09a8a74801b14ac048800a800b00d4004800b002214ac0218fd900ae0a84002809d011d00160058027006a004400c852b008600140da82a11fb2063c01f8047001201ec039860501ee03ac00080d1001a02aa039c011001614ac088803f008e00240398281023501ce0059005100a2d4c18680730499004600580350021006600580350012017c0048035003101de0608bca803314ac021828f054204ec168830d0031010e057800a807f15c400480470bf2002c0a28098803328240058f43008600fc04f80028023017c004c00b00ce002c00480312002048c085803501f60e2c03b8e9918b20002004c00b0012149c010857701790026023800b004e400401a80fb0012041c01c80d305221dc407f80cd036a006400840ab9f0e0b74428401185020e2c005811912d6004200cc2810716002c02c801912d602e202cc30105a1002600580ab071600240998059017b002c800804705020e2c02dc03518c101660058047004e03ec0da9001050204f4055838b01fa15dc043805900b6147c191894c816b04e4223882881532f1c5d981fb1739026e801800a812b33641088be4811f02cc0014081995633340f98c8a80ff32345f5820b199d01a6310806903f6083467b40699aca07cc68b40578a5600fc057405189ce138c2308f0a809f196c32c8461142d00be5488112805b0494094865701aa11940af402981ce21e405440238ee23bb4005804b016a008c216802b1c3a0a0427380bf0942118432a80db0b6e03ac00481070052042414580ab0d6500a601680e30c21008e01480230ee23a647768003103a219c414887100fe202a014c0b51dda002c0258f1f00564004014830d005e013c23187612005013e78f802b016a3bb4005900100520c34017804b02fe128c27186052005008e05a8eed0016037c800802300520c340278ef106fa120a027c02301be02d4776800b200200a4186802f009e2b0c78f877100063a64025805708c60504273876101ae181c0a48c25051e3da4298805080af008c06f80b51dda002c8008029061a00bc0278ac31e3e1dc40018e9900961c240bf80d7094600147b384e3066e181c3028149184a0a3c028c051012a03242d58225013633b2027c04b01c23c1c706402f81f2015a014ceed00960c4407b82ff011e050a011ceed0016037c80080b50ee23a640258079005203e420a8ea71de2120c075849f0942128c22f830d1cf20f4c16b85f90bfa008c61240299d32037c03c8eed0016400403480d90102013c0178029012a2d4a017c0df01b23bb40059001016a2d9431c802e809f037c8008065009e1ff45e5408181be036403c80cb012a2d4c0278bca80d33a6406f80791dda002c80080d9010100be06f800b0096036401780690c0604e45b0406981be036409c8b6304222d42011c2e1004625640a380690aa602f20a3ca6f14aa0bb44be40b58ee23bb4150800b0096140c0a38149016a01c20a4c00b04661acc1409000828f02ac591408f8016012c03180030a620a7c0478577028b14ac010406380161224260806281ef3bb40258a0903e214ac15080eb0982388c39640eb9412002c0018531053e027a054c0e701d613b4054405780162b0c07b8e0d00ae2dd20a1c00b01ca021209fcb7103e62db2045c08b020900a606f8028818b03142d7410d821a002a09ec0bf0055030635b8875104e0304429413b894227f209cc0df0872111c57540f9882a002c07380f908be120a09bc139027604dc5c1413b8406081c5c24139974e2e240ff8bb480df0e042cb806e826f08345cf4091826e02441028a36826f024465a820b190904ce145810882630ea44fa412f85ba29da090c121003504b60f481e4825707a41cb40ab83d219b203dc1e90155018e0f48062808b07a403d400b80160112013c1e9004d04a60f4816a824f07a45d5412583d21b7a091c1e917f5047e0f48ce8823b07a40cc411583d21c12088c1e915b904360f4811c820f07a438a410583d2053a081c1e90f7903fe0f48e6a801307a400440fd83d2302207dc1e9193103e60f48c2681ef07a40ac40f583d23e22079c1e9140503c60f48b3681db07a473640eb83d23f22073c1e90b0103960f484ea81c707a47c040dd83d2288a06dc1e91d2503560f48eda81a707a437140af83d20692056c1e9050502a60f481de80cf07a42d1402183d2169200ec1e903c5006e566802b0016006c057804b008a00745f1802b0036002c0578045003a168c14180b68037) (ReplayFast.packedGroup 5 0x3c2004c003008e002a001c0090046002c7ec802f007e001402b800300020a3c03980ad0c0a0ed45d184ad00b9000e005803f000a240c776800301da01c2004c02300163f6405880270032240c14f82a10006002453a40198046000414780b1004e002c7ec829f054200c4032802d086a000c53a801900823bd4493403180160c3401040278046002c7ec829f05420a3c08683bb098613140008031061a0192011c1890096002c071838b061a0a3c02780010022009c20d8eed00f2008a025c00b0716012a01ac01506020002016c065009e1914016401b8c8a006a017c035005d008601a8020800f00d40034023806a008a00cc0350031016601a805880ff00d403f407b806a0242016c035005901de01a813680d300d40344073806a04ea038c035016501ae01a819480cf00d479e4065806a38b2031c0350465017e01a82d680bb00d416c404f806a0b42009c0350621000601a8001009e004c48c404f806a000400582dd11ee244c02e804f060623b44868e9d0d621ba47e280c280bb00d4000800b05ba3e1a029c0350101014601a805e809f00d400a80010026244c48c800b025224340e981570b8a348a009c00b00a604ba008c00b2002005426c841b001e0044013841b0025012e01a80a0808f00d41c7401f806a007c4a68f8500ca0232022c03500e1010e01a8000807f00d48014031806a00c201dcf5d024d00e62cb8082805300a40054031814a002a017c02f006208140fc8ca08063402465a402fa00e2f7a010c02119a232fc1028bec8043008410880b6804332d41048be28037173432b857100b9003e007801b10d20194464401f96da2ddc1068b7e8037003c453806b1015006604a8cc8802b002c00c802f0062006c005802f061a013c010804b003e00542be9002803f002c017830d009e00c42ff80ac802b007c0058031005e0c340278281082e005408180210096026a018c02f061a0142017c00b003e018c14f80190a620a84010804b014a007c00c8021006e13cc013804b001604f4017401f80320084025801f0f32009c09e8084804f4004005401f8042002c025830d009e00ec119801f08c218cc27385ff1bbe105c056401980423c7c0138019006e00fc0188038807f009c00c803700770084005804b036e0e3a01ccf13004e006401b80210016012c02240318126106c776800b0096028c0188039026e265c00185650026029c48e8567181620f446d40378076010a013c41b0986008402580270f3207c403183bd021a0eea013c4c30042002c025830d009e137c58680db08c208cc32b8fd90ce50066013842309860084005804b09aa00dc18681b709be))) (q (q (ReplayFast.packedGroup 4 0x24001800f001a002c0048011001e2d244a682610e3900461c58006801f00240008007051e0162003c0090002000c00580070502003c18086451d0e17340ab806b08c211bc2358633002206dc085810f0202017c03084ad02ba01b47b58089007a25741bb805500d10046001828100120004005801100c6017c03380050ae22594256840d01e500460018281001603546ef80c7081a0014022400f80060024003800d8502061a004c003002a00aa003c00b000e0024583805a8013002c04b8042800f000400980ef0006002c04c800701760b34167808b000a04c408b400380120064001800b015a01ea004c009001e002c00b8105001a022c00280190022039c0c98003008601ec18686050bf2180c01c83d700fe3d7400d80b51869006e1058bef16a62f2c5f2864d04ba033a00bc0170033004400780090006002c0438b0701ba049c58c801e80230024001800b00322c1c800803b00223bb405680768033134400480030016005c0028eed098602b400980070051005e00180450015003e00480030016039407a80448013002c0018009015a016a004c009000a3bb402180010b2e000c005805100b60eb41d7811f061a180c00d801900a204745c9805300760de409f800f049a005c0748ba51125006608f83ad0762164c0ad807d00de) (ReplayFast.packedGroup 2 0x1c0058fd90025003e008803500120034001838d0066000417f8121001e255c01280750cc605d457d804d083e2a7a009c009001a004401a8003071a00cc7ac800f0776131402680248023000c008828100250046003800b00120a3c000802d030d0036003800b001a021c00e84f3006d003e0248002801b)) (q (ReplayFast.packedGroup 1 0x2a003c009002200d40c340018012001c1478001001e12ac256810d00b9003e0078003084a004c0048001000e0034147800b1fb202c403983b48027) (ReplayFast.packedGroup 0 0x1800705020004002800d0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22382 : (runProg 6 (evenMask 217) (s22382,get4 s22382 0) p22382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h80 h84 h87 h90 h92 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u96 (R u92 (R u90 Z1440 90) 92) 96)
  have u76 := (R u96 (R u92 (R u90 Z1451 90) 92) 96)
  have u124 := (R u96 (R u92 (R u90 Z1452 90) 92) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22382 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4737 u76 76) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1107,Z5499,Z1107,Z1107⟩,⟨Z2067,Z6960,Z2067,Z2067⟩,Z2878⟩,⟨⟨(R u1 Z206 1),Z4897,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1247 96),Z5789,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u43 Z2249 43),Z7272,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3375⟩,⟨⟨Z382,(R (R Z5106 u78 78) u87 87),Z382,Z382⟩,⟨(R u96 Z1602 96),Z6140,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2514 113),Z7427,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3620⟩,⟨⟨(R Z774 u80 80),(R (R Z5290 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u109 Z1918 109),Z6779,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),Z7679,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3885⟩⟩,⟨⟨⟨Z35,(R Z4768 u84 84),Z35,Z35⟩,⟨Z1130,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1130,Z1130⟩,⟨Z2089,Z7006,Z2089,Z2089⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨Z285,(R (R Z4946 u76 76) u84 84),Z285,Z285⟩,⟨(R u92 (R u90 Z1348 90) 92),Z5818,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u109 Z2316 109),(R (R Z7320 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3439⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1744,Z6336,Z1744,Z1744⟩,⟨(R u113 Z2550 113),Z7492,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3684⟩,⟨⟨(R u90 Z926 90),(R (R Z5333 u84 84) u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1972,Z6822,Z1972,Z1972⟩,⟨Z2783,Z7784,Z2783,Z2783⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4805,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1154,(R (R Z5581 u87 87) u124 124),Z1154,Z1154⟩,⟨Z2177,(R (R Z7065 u16 16) u80 80),Z2177,Z2177⟩,(R u109 Z3143 109)⟩,⟨⟨Z320,(R (R (R Z5010 u62 62) u76 76) u126 126),Z320,Z320⟩,⟨Z1487,(R (R Z5852 u62 62) u126 126),Z1487,Z1487⟩,⟨(R u109 Z2356 109),(R (R Z7340 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3495⟩,⟨⟨(R u107 Z556 107),(R Z5199 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u43 Z1789 43),Z6588,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),Z7558,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3756⟩,⟨⟨Z995,(R Z5396 u84 84),Z995,Z995⟩,⟨Z2003,Z6870,Z2003,Z2003⟩,Z2827,(R (R (R Z4308 u62 62) u84 84) u126 126)⟩⟩,⟨⟨⟨Z139,(R (R Z4857 u62 62) u126 126),Z139,Z139⟩,⟨Z1202,(R (R (R Z5700 u62 62) u91 91) u126 126),Z1202,Z1202⟩,⟨(R u107 Z2229 107),(R (R Z7176 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 Z3270 64)⟩,⟨⟨Z354,(R (R (R Z5056 u62 62) u76 76) u126 126),Z354,Z354⟩,⟨(R (R (R Z1545 u26 26) u32 32) u62 62),Z6007,(R (R (R Z1545 u26 26) u32 32) u62 62),(R (R (R Z1545 u26 26) u32 32) u62 62)⟩,⟨(R Z2483 u80 80),(R (R Z7388 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3553⟩,⟨⟨Z688,(R (R (R Z5233 u62 62) u87 87) u126 126),Z688,Z688⟩,⟨Z1869,Z6743,Z1869,Z1869⟩,⟨(R Z2677 u84 84),Z7607,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3825⟩,⟨⟨(R Z1090 u87 87),(R Z5420 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2051,(R (R Z6921 u16 16) u80 80),Z2051,Z2051⟩,(R u64 Z2848 64),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4748 u76 76) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1111,(R (R (R Z5506 u62 62) u124 124) u126 126),Z1111,Z1111⟩,⟨Z2077,Z6967,Z2077,Z2077⟩,(R Z2887 u128 128)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4905 u76 76) u78 78) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1287 90),Z5797,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2269 107),(R (R Z7300 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3394⟩,⟨⟨Z389,(R (R Z5111 u78 78) u87 87),Z389,Z389⟩,⟨(R u96 (R u92 Z1652 92) 96),(R (R Z6240 u16 16) u80 80),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R u113 Z2520 113),Z7453,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5301 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1931 109),Z6789,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2755 u62 62),Z7707,(R Z2755 u62 62),(R Z2755 u62 62)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4782 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1134,(R Z5567 u87 87),Z1134,Z1134⟩,⟨Z2093,Z7017,Z2093,Z2093⟩,Z2999⟩,⟨⟨(R Z294 u78 78),(R Z4958 u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1353 90),Z5828,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2323 109),(R (R Z7325 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3455⟩,⟨⟨Z460,(R (R (R Z5170 u62 62) u78 78) u126 126),Z460,Z460⟩,⟨Z1768,Z6372,Z1768,Z1768⟩,⟨(R u113 Z2554 113),Z7507,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3710⟩,⟨⟨Z953,(R (R (R (R Z5338 u62 62) u84 84) u87 87) u126 126),Z953,Z953⟩,⟨Z1983,Z6830,Z1983,Z1983⟩,⟨Z2787,Z7792,Z2787,Z2787⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4817 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1158,(R (R Z5585 u87 87) u124 124),Z1158,Z1158⟩,⟨Z2204,Z7109,Z2204,Z2204⟩,(R u109 Z3151 109)⟩,⟨⟨Z331,(R Z5028 u76 76),Z331,Z331⟩,⟨Z1504,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1504,Z1504⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7362 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3501⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5205 u84 84) u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u107 Z1827 107),Z6612,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,Z7572,Z2626,Z2626⟩,Z3762⟩,⟨⟨Z1002,(R Z5407 u84 84),Z1002,Z1002⟩,⟨Z2020,Z6875,Z2020,Z2020⟩,(R Z2836 u87 87),(R (R (R Z4416 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨Z160,Z4875,Z160,Z160⟩,⟨Z1211,(R (R Z5706 u91 91) u124 124),Z1211,Z1211⟩,⟨(R u107 Z2236 107),(R (R Z7184 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u64 (R (R Z3288 u32 32) u62 62) 64)⟩,⟨⟨Z360,(R Z5066 u78 78),Z360,Z360⟩,⟨Z1572,Z6042,Z1572,Z1572⟩,⟨(R u49 Z2490 49),Z7399,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3575⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5256 u62 62) u91 91) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1876,Z6755,Z1876,Z1876⟩,⟨Z2681,Z7634,Z2681,Z2681⟩,Z3847⟩,⟨⟨Z1095,(R Z5430 u87 87),Z1095,Z1095⟩,⟨Z2055,(R (R Z6926 u16 16) u80 80),Z2055,Z2055⟩,Z2853,(R (R Z4687 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4757 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,(R (R Z5531 u87 87) u91 91),Z1115,Z1115⟩,⟨Z2081,Z6975,Z2081,Z2081⟩,(R Z2892 u128 128)⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z4919 u62 62) u76 76) u78 78) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (R Z5805 u62 62) u126 126),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u45 Z2300 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3415⟩,⟨⟨Z398,(R (R Z5127 u78 78) u91 91),Z398,Z398⟩,⟨(R (R u96 (R Z1675 u80 80) 96) u128 128),(R (R Z6264 u16 16) u80 80),(R (R u96 (R Z1675 u80 80) 96) u128 128),(R (R u96 (R Z1675 u80 80) 96) u128 128)⟩,⟨(R u49 Z2525 49),Z7457,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3653⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1955,Z6798,Z1955,Z1955⟩,⟨(R Z2760 u62 62),Z7773,(R Z2760 u62 62),(R Z2760 u62 62)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4790 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1145,(R Z5571 u87 87),Z1145,Z1145⟩,⟨Z2097,Z7031,Z2097,Z2097⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z298 u78 78),(R (R Z4970 u76 76) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1385 u28 28),(R Z5836 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2328 109),(R (R Z7329 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3463⟩,⟨⟨(R Z485 u26 26),(R (R (R Z5181 u62 62) u78 78) u126 126),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1774,Z6458,Z1774,Z1774⟩,⟨(R u113 Z2558 113),Z7532,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3718⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R Z5364 u84 84),(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨Z1989,Z6850,Z1989,Z1989⟩,⟨Z2807,Z7833,Z2807,Z2807⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4822 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1162,(R (R Z5677 u91 91) u124 124),Z1162,Z1162⟩,⟨(R u43 Z2213 43),Z7139,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3252⟩,⟨⟨Z344,(R Z5042 u76 76),Z344,Z344⟩,⟨Z1513,(R (R Z5868 u62 62) u126 126),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7366 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3517⟩,⟨⟨(R u45 Z622 45),(R Z5210 u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1841,Z6713,Z1841,Z1841⟩,⟨Z2647,Z7583,Z2647,Z2647⟩,Z3800⟩,⟨⟨(R Z1014 u28 28),(R Z5411 u84 84),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z2038,Z6904,Z2038,Z2038⟩,Z2840,(R (R Z4548 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4881 u62 62) u126 126),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1223 u32 32),(R (R Z5730 u62 62) u126 126),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u107 Z2241 107),Z7206,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3322⟩,⟨⟨Z369,(R (R Z5079 u78 78) u84 84),Z369,Z369⟩,⟨Z1586,Z6066,Z1586,Z1586⟩,⟨(R u113 Z2506 113),Z7411,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3591⟩,⟨⟨(R Z746 u16 16),(R Z5265 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1882,(R (R Z6766 u16 16) u80 80),Z1882,Z1882⟩,⟨(R u113 Z2708 113),Z7655,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3861⟩,⟨⟨Z1099,(R (R Z5462 u62 62) u126 126),Z1099,Z1099⟩,⟨Z2059,(R (R Z6930 u16 16) u80 80),Z2059,Z2059⟩,(R u64 Z2858 64),(R (R Z4704 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4764 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1125,(R (R Z5539 u87 87) u124 124),Z1125,Z1125⟩,⟨Z2085,Z7002,Z2085,Z2085⟩,Z2946⟩,⟨⟨Z263,(R (R (R Z4935 u62 62) u76 76) u126 126),Z263,Z263⟩,⟨(R u92 (R u90 Z1344 90) 92),(R (R Z5812 u62 62) u126 126),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u45 Z2311 45),(R (R Z7312 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3433⟩,⟨⟨(R Z404 u80 80),(R (R (R Z5146 u62 62) u78 78) u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6304,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),Z7479,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3672⟩,⟨⟨(R Z905 u26 26),(R (R (R Z5328 u84 84) u87 87) u91 91),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1962,Z6809,Z1962,Z1962⟩,⟨Z2773,Z7779,Z2773,Z2773⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4797 u62 62) u84 84) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1150,(R Z5577 u87 87),Z1150,Z1150⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7056 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u64 Z3063 64)⟩,⟨⟨Z307,(R (R (R (R Z5000 u62 62) u76 76) u91 91) u126 126),Z307,Z307⟩,⟨Z1471,(R (R Z5845 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u45 Z2333 45),(R (R Z7336 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3488⟩,⟨⟨(R u43 Z519 43),(R (R (R (R Z5190 u62 62) u78 78) u124 124) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1780,Z6572,Z1780,Z1780⟩,⟨(R u49 Z2588 49),Z7536,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3733⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z5387 u84 84) u124 124),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1993,Z6854,Z1993,Z1993⟩,Z2816,(R (R Z4246 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4847 u62 62) u91 91) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1166,(R Z5686 u91 91),Z1166,Z1166⟩,⟨(R u43 Z2224 43),Z7163,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z350 u87 87),(R (R (R Z5049 u62 62) u76 76) u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1517,(R (R Z5965 u16 16) u80 80),Z1517,Z1517⟩,⟨Z2435,(R (R Z7373 u16 16) u80 80),Z2435,Z2435⟩,Z3545⟩,⟨⟨(R u109 Z659 109),(R (R Z5223 u87 87) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1858,Z6726,Z1858,Z1858⟩,⟨Z2660,Z7600,Z2660,Z2660⟩,Z3816⟩,⟨⟨Z1065,(R (R (R (R Z5415 u62 62) u84 84) u124 124) u126 126),Z1065,Z1065⟩,⟨Z2047,(R (R Z6917 u16 16) u80 80),Z2047,Z2047⟩,Z2844,(R (R Z4616 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4888,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1227 u32 32),Z5746,(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u43 Z2245 43),Z7234,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3351⟩,⟨⟨(R Z377 u16 16),(R Z5091 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1590,(R (R Z6108 u16 16) u80 80),Z1590,Z1590⟩,⟨(R u113 Z2510 113),Z7418,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3601⟩,⟨⟨Z750,(R Z5282 u124 124),Z750,Z750⟩,⟨Z1886,(R (R Z6772 u16 16) u80 80),Z1886,Z1886⟩,⟨(R u113 Z2718 113),Z7664,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3881⟩,⟨⟨Z1103,Z5481,Z1103,Z1103⟩,⟨Z2063,Z6938,Z2063,Z2063⟩,Z2870,(R (R Z4730 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4740 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R (R Z5501 u62 62) u126 126),Z1108,Z1108⟩,⟨Z2068,Z6962,Z2068,Z2068⟩,Z2879⟩,⟨⟨(R u65 Z221 65),(R (R Z4899 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1250 u84 84) u87 87),Z5791,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u43 Z2250 43),(R (R Z7294 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3384⟩,⟨⟨Z383,(R (R Z5107 u78 78) u87 87),Z383,Z383⟩,⟨(R u96 Z1608 96),Z6156,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2515 113),Z7428,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3633⟩,⟨⟨(R Z775 u80 80),(R Z5295 u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u109 Z1924 109),Z6781,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2731,Z7682,Z2731,Z2731⟩,Z3889⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4770 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1131,(R Z5562 u87 87),Z1131,Z1131⟩,⟨Z2090,Z7007,Z2090,Z2090⟩,(R u90 Z2982 90)⟩,⟨⟨Z286,(R (R (R Z4949 u76 76) u84 84) u124 124),Z286,Z286⟩,⟨(R u92 (R u90 Z1349 90) 92),Z5819,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u109 Z2317 109),(R (R Z7321 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3451⟩,⟨⟨(R u65 Z434 65),(R Z5166 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1754,Z6340,Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z7493,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3688⟩,⟨⟨(R u90 Z927 90),(R (R Z5335 u84 84) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1973,Z6823,Z1973,Z1973⟩,⟨(R Z2784 u126 126),Z7787,(R Z2784 u126 126),(R Z2784 u126 126)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4811 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1155,(R (R (R Z5582 u62 62) u87 87) u126 126),Z1155,Z1155⟩,⟨Z2178,Z7073,Z2178,Z2178⟩,(R u109 Z3145 109)⟩,⟨⟨Z323,(R Z5023 u76 76),Z323,Z323⟩,⟨Z1488,(R Z5854 u124 124),Z1488,Z1488⟩,⟨(R u109 Z2357 109),(R (R Z7344 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3496⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z5201 u84 84),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1807,Z6590,Z1807,Z1807⟩,⟨(R u113 Z2614 113),Z7569,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3758⟩,⟨⟨Z996,(R Z5397 u84 84),Z996,Z996⟩,⟨Z2006,Z6871,Z2006,Z2006⟩,Z2830,(R (R Z4362 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,Z4870,Z141,Z141⟩,⟨Z1204,(R Z5701 u91 91),Z1204,Z1204⟩,⟨(R u107 Z2230 107),(R (R Z7179 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u64 Z3272 64)⟩,⟨⟨Z356,(R (R Z5057 u78 78) u84 84),Z356,Z356⟩,⟨(R u96 (R u90 Z1546 90) 96),Z6012,(R u96 (R u90 Z1546 90) 96),(R u96 (R u90 Z1546 90) 96)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z7389 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3557⟩,⟨⟨(R Z692 u16 16),(R Z5234 u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1870,Z6744,Z1870,Z1870⟩,⟨(R (R Z2678 u84 84) u124 124),Z7608,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3830⟩,⟨⟨(R Z1091 u87 87),(R Z5424 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2052,(R (R Z6923 u16 16) u80 80),Z2052,Z2052⟩,(R u64 Z2849 64),(R (R Z4668 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4749 u62 62) u76 76) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1112,(R (R Z5508 u62 62) u126 126),Z1112,Z1112⟩,⟨Z2078,Z6969,Z2078,Z2078⟩,(R Z2888 u128 128)⟩,⟨⟨(R u65 Z232 65),(R (R Z4913 u76 76) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1306 u91 91),Z5798,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2270 107),(R (R Z7301 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3395⟩,⟨⟨Z391,(R (R (R Z5112 u78 78) u87 87) u124 124),Z391,Z391⟩,⟨(R u96 Z1653 96),(R (R Z6248 u16 16) u80 80),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2521 113),Z7454,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5305 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1939,Z6790,Z1939,Z1939⟩,⟨(R Z2756 u62 62),Z7770,(R Z2756 u62 62),(R Z2756 u62 62)⟩,(R Z3996 u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,(R Z5568 u87 87),Z1140,Z1140⟩,⟨Z2094,Z7018,Z2094,Z2094⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4964 u62 62) u76 76) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1358 90),(R (R Z5830 u62 62) u126 126),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u109 Z2325 109),(R (R Z7326 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3456⟩,⟨⟨Z472,(R Z5171 u78 78),Z472,Z472⟩,⟨Z1769,Z6388,Z1769,Z1769⟩,⟨(R u113 Z2555 113),Z7513,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3712⟩,⟨⟨Z954,(R (R Z5339 u84 84) u87 87),Z954,Z954⟩,⟨Z1984,Z6833,Z1984,Z1984⟩,⟨Z2795,Z7794,Z2795,Z2795⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4818 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1159,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1159,Z1159⟩,⟨Z2205,Z7110,Z2205,Z2205⟩,Z3211⟩,⟨⟨Z333,(R (R (R Z5034 u62 62) u76 76) u126 126),Z333,Z333⟩,⟨Z1505,(R (R Z5862 u62 62) u126 126),Z1505,Z1505⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7363 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3506⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5206 u62 62) u84 84) u126 126),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u107 Z1828 107),Z6616,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,Z7573,Z2628,Z2628⟩,Z3763⟩,⟨⟨Z1005,(R Z5408 u84 84),Z1005,Z1005⟩,⟨Z2021,(R (R Z6885 u16 16) u80 80),Z2021,Z2021⟩,(R Z2837 u87 87),(R (R (R Z4506 u62 62) u91 91) u126 126)⟩⟩,⟨⟨⟨Z161,Z4878,Z161,Z161⟩,⟨Z1214,(R (R (R Z5707 u62 62) u91 91) u126 126),Z1214,Z1214⟩,⟨(R u107 Z2238 107),(R (R Z7185 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u64 (R (R Z3290 u32 32) u62 62) 64)⟩,⟨⟨Z363,(R (R Z5070 u78 78) u124 124),Z363,Z363⟩,⟨Z1583,Z6044,Z1583,Z1583⟩,⟨(R u49 Z2491 49),Z7402,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3577⟩,⟨⟨Z696,(R Z5257 u91 91),Z696,Z696⟩,⟨Z1879,Z6758,Z1879,Z1879⟩,⟨(R u49 Z2682 49),Z7652,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3848⟩,⟨⟨Z1096,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1096,Z1096⟩,⟨Z2056,(R (R Z6927 u16 16) u80 80),Z2056,Z2056⟩,(R u64 Z2854 64),(R (R Z4688 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4759 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1119,(R Z5533 u87 87),Z1119,Z1119⟩,⟨Z2082,Z6978,Z2082,Z2082⟩,(R u49 Z2898 49)⟩,⟨⟨Z247,(R (R Z4921 u76 76) u84 84),Z247,Z247⟩,⟨(R u92 (R u90 Z1337 90) 92),Z5807,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u45 Z2301 45),(R (R Z7307 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3417⟩,⟨⟨(R Z400 u80 80),(R (R (R (R Z5136 u62 62) u78 78) u91 91) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6269 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),Z7458,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3654⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5312 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1956,Z6800,Z1956,Z1956⟩,⟨Z2763,Z7776,Z2763,Z2763⟩,(R (R Z4042 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4793 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,(R Z5573 u87 87),Z1146,Z1146⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7032,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4976 u76 76) u87 87) u124 124),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1466,(R (R Z5837 u62 62) u126 126),Z1466,Z1466⟩,⟨Z2329,(R (R Z7330 u16 16) u80 80),Z2329,Z2329⟩,Z3464⟩,⟨⟨(R u90 Z505 90),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1775,Z6460,Z1775,Z1775⟩,⟨Z2574,Z7533,Z2574,Z2574⟩,Z3719⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z5371 u62 62) u84 84) u126 126),(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨Z1990,Z6851,Z1990,Z1990⟩,⟨Z2809,Z7837,Z2809,Z2809⟩,(R (R (R Z4182 u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4823 u87 87) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1163,(R (R (R Z5678 u62 62) u91 91) u126 126),Z1163,Z1163⟩,⟨(R u43 Z2214 43),Z7140,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3255⟩,⟨⟨(R Z347 u87 87),(R (R Z5044 u76 76) u124 124),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1514,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7367 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3519⟩,⟨⟨(R u45 Z628 45),Z5214,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1849,(R (R Z6715 u16 16) u80 80),Z1849,Z1849⟩,⟨Z2648,Z7597,Z2648,Z2648⟩,Z3810⟩,⟨⟨Z1044,(R (R Z5412 u84 84) u124 124),Z1044,Z1044⟩,⟨Z2043,Z6905,Z2043,Z2043⟩,Z2841,Z4592⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4882,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1224,(R (R Z5736 u62 62) u126 126),Z1224,Z1224⟩,⟨Z2242,Z7215,Z2242,Z2242⟩,Z3326⟩,⟨⟨Z372,(R (R Z5081 u78 78) u84 84),Z372,Z372⟩,⟨Z1587,Z6068,Z1587,Z1587⟩,⟨(R u113 Z2507 113),Z7414,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3593⟩,⟨⟨(R Z747 u16 16),(R (R Z5266 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1883,(R (R Z6767 u16 16) u80 80),Z1883,Z1883⟩,⟨(R u113 Z2712 113),Z7656,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3866⟩,⟨⟨Z1100,Z5477,Z1100,Z1100⟩,⟨Z2060,Z6933,Z2060,Z2060⟩,(R u64 Z2860 64),(R (R Z4716 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4765 u78 78) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1127,(R (R (R Z5540 u62 62) u87 87) u126 126),Z1127,Z1127⟩,⟨Z2086,Z7003,Z2086,Z2086⟩,Z2960⟩,⟨⟨Z267,(R (R (R Z4938 u76 76) u84 84) u87 87),Z267,Z267⟩,⟨(R u92 (R u90 Z1345 90) 92),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u45 Z2312 45),(R (R Z7315 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3434⟩,⟨⟨(R Z405 u80 80),(R Z5147 u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6314,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),Z7480,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3675⟩,⟨⟨Z906,(R (R Z5329 u84 84) u87 87),Z906,Z906⟩,⟨Z1964,Z6812,Z1964,Z1964⟩,⟨Z2776,Z7780,Z2776,Z2776⟩,(R (R Z4060 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4798 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1151,(R (R Z5578 u87 87) u124 124),Z1151,Z1151⟩,⟨Z2155,(R (R Z7059 u16 16) u80 80),Z2155,Z2155⟩,(R Z3076 u28 28)⟩,⟨⟨Z308,(R (R Z5001 u76 76) u91 91),Z308,Z308⟩,⟨Z1472,(R Z5847 u124 124),Z1472,Z1472⟩,⟨(R u45 Z2334 45),(R (R Z7337 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3489⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1781,Z6582,Z1781,Z1781⟩,⟨(R u113 Z2602 113),Z7537,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3735⟩,⟨⟨Z990,(R (R (R Z5388 u62 62) u84 84) u126 126),Z990,Z990⟩,⟨Z1994,Z6863,Z1994,Z1994⟩,Z2818,(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4848 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R (R Z5690 u91 91) u124 124),Z1167,Z1167⟩,⟨(R u43 Z2225 43),(R (R Z7173 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z351 u87 87),(R (R (R Z5052 u62 62) u76 76) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1519,(R (R Z5967 u16 16) u80 80),Z1519,Z1519⟩,⟨(R Z2457 u16 16),(R (R Z7377 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3546⟩,⟨⟨(R u109 Z660 109),(R Z5224 u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1859,(R (R Z6732 u16 16) u80 80),Z1859,Z1859⟩,⟨Z2666,Z7601,Z2666,Z2666⟩,Z3817⟩,⟨⟨Z1067,(R (R Z5416 u84 84) u124 124),Z1067,Z1067⟩,⟨Z2048,(R (R Z6918 u16 16) u80 80),Z2048,Z2048⟩,(R u64 Z2845 64),Z4628⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4892 u62 62) u126 126),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u96 Z1241 96),(R (R Z5748 u62 62) u126 126),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u43 Z2246 43),Z7258,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3353⟩,⟨⟨(R Z378 u16 16),(R (R (R Z5100 u62 62) u78 78) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1591,Z6112,Z1591,Z1591⟩,⟨(R u113 Z2511 113),Z7419,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3603⟩,⟨⟨Z764,(R (R Z5283 u62 62) u126 126),Z764,Z764⟩,⟨Z1888,(R (R Z6773 u16 16) u80 80),Z1888,Z1888⟩,⟨(R u113 Z2719 113),Z7668,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3882⟩,⟨⟨Z1104,(R (R Z5486 u62 62) u126 126),Z1104,Z1104⟩,⟨Z2064,Z6942,Z2064,Z2064⟩,Z2872,(R (R Z4732 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4743 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1109,(R Z5503 u124 124),Z1109,Z1109⟩,⟨Z2069,Z6963,Z2069,Z2069⟩,Z2882⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4901 u62 62) u124 124) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1254,Z5792,Z1254,Z1254⟩,⟨(R u43 Z2251 43),(R (R Z7295 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3392⟩,⟨⟨Z385,(R (R Z5108 u78 78) u87 87),Z385,Z385⟩,⟨Z1614,Z6160,Z1614,Z1614⟩,⟨(R u113 Z2516 113),Z7429,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3635⟩,⟨⟨Z776,(R (R Z5296 u62 62) u126 126),Z776,Z776⟩,⟨(R u109 Z1925 109),Z6784,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,Z7683,Z2734,Z2734⟩,Z3892⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4772 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1132,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1132,Z1132⟩,⟨Z2091,Z7012,Z2091,Z2091⟩,(R u90 Z2992 90)⟩,⟨⟨Z289,(R (R (R (R Z4950 u62 62) u76 76) u84 84) u126 126),Z289,Z289⟩,⟨(R u90 Z1350 90),(R (R Z5821 u62 62) u126 126),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 Z2320 109),(R (R Z7323 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3452⟩,⟨⟨Z455,(R Z5168 u78 78),Z455,Z455⟩,⟨Z1755,Z6356,Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z7503,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3707⟩,⟨⟨(R Z932 u84 84),(R (R Z5336 u84 84) u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1981,Z6824,Z1981,Z1981⟩,⟨(R Z2785 u126 126),Z7788,(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R (R (R Z4114 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨Z87,(R (R Z4814 u87 87) u91 91),Z87,Z87⟩,⟨Z1156,(R Z5583 u87 87),Z1156,Z1156⟩,⟨Z2202,Z7086,Z2202,Z2202⟩,(R u109 Z3147 109)⟩,⟨⟨Z328,(R (R Z5026 u76 76) u124 124),Z328,Z328⟩,⟨Z1490,(R (R Z5855 u62 62) u126 126),Z1490,Z1490⟩,⟨(R u109 Z2360 109),(R (R Z7345 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3498⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5202 u84 84),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u107 Z1815 107),Z6592,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),Z7570,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3759⟩,⟨⟨Z999,(R (R (R Z5401 u62 62) u84 84) u126 126),Z999,Z999⟩,⟨Z2017,Z6872,Z2017,Z2017⟩,Z2834,(R (R Z4364 u62 62) u126 126)⟩⟩,⟨⟨⟨Z158,(R Z4873 u124 124),Z158,Z158⟩,⟨Z1207,(R (R (R Z5703 u62 62) u91 91) u126 126),Z1207,Z1207⟩,⟨(R u107 Z2233 107),(R (R Z7181 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 Z3281 64)⟩,⟨⟨Z357,(R (R Z5059 u78 78) u87 87),Z357,Z357⟩,⟨(R u96 Z1547 96),Z6032,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7390 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3572⟩,⟨⟨(R Z693 u16 16),(R Z5247 u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1873,Z6746,Z1873,Z1873⟩,⟨(R (R Z2679 u84 84) u124 124),Z7619,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3842⟩,⟨⟨Z1093,(R Z5427 u87 87),Z1093,Z1093⟩,⟨Z2053,(R (R Z6924 u16 16) u80 80),Z2053,Z2053⟩,(R u64 Z2851 64),(R (R Z4685 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4752 u78 78) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1113,(R (R Z5521 u87 87) u91 91),Z1113,Z1113⟩,⟨Z2079,Z6973,Z2079,Z2079⟩,(R Z2890 u128 128)⟩,⟨⟨(R u65 Z233 65),(R (R Z4915 u76 76) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 (R u90 Z1334 90) 92),(R Z5799 u124 124),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u107 Z2273 107),(R (R Z7302 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3399⟩,⟨⟨Z392,(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),Z392,Z392⟩,⟨(R u96 (R u92 Z1656 92) 96),(R (R Z6260 u16 16) u80 80),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨Z2522,Z7455,Z2522,Z2522⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5307 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1943,Z6794,Z1943,Z1943⟩,⟨Z2757,Z7771,Z2757,Z2757⟩,Z4016⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4785 u84 84) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1142,(R (R Z5569 u87 87) u124 124),Z1142,Z1142⟩,⟨Z2095,Z7020,Z2095,Z2095⟩,(R u43 Z3009 43)⟩,⟨⟨Z296,(R (R (R Z4967 u76 76) u87 87) u91 91),Z296,Z296⟩,⟨Z1371,(R (R Z5833 u62 62) u126 126),Z1371,Z1371⟩,⟨(R u109 Z2326 109),(R (R Z7327 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3460⟩,⟨⟨Z474,(R Z5174 u78 78),Z474,Z474⟩,⟨Z1771,Z6392,Z1771,Z1771⟩,⟨(R u113 Z2556 113),Z7517,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3715⟩,⟨⟨Z959,(R (R (R (R Z5361 u62 62) u84 84) u91 91) u126 126),Z959,Z959⟩,⟨Z1985,Z6848,Z1985,Z1985⟩,⟨Z2796,Z7818,Z2796,Z2796⟩,(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4819 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1160,(R (R (R Z5661 u62 62) u91 91) u126 126),Z1160,Z1160⟩,⟨Z2206,Z7137,Z2206,Z2206⟩,(R u64 Z3220 64)⟩,⟨⟨Z335,(R Z5036 u76 76),Z335,Z335⟩,⟨Z1506,(R (R Z5864 u62 62) u126 126),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7364 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3510⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5207 u84 84),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1837,Z6620,Z1837,Z1837⟩,⟨Z2645,Z7574,Z2645,Z2645⟩,Z3764⟩,⟨⟨Z1008,(R (R Z5409 u84 84) u124 124),Z1008,Z1008⟩,⟨Z2029,Z6892,Z2029,Z2029⟩,(R Z2838 u87 87),(R (R (R Z4508 u62 62) u91 91) u126 126)⟩⟩,⟨⟨⟨Z164,Z4879,Z164,Z164⟩,⟨Z1217,(R (R Z5723 u62 62) u126 126),Z1217,Z1217⟩,⟨(R u107 Z2239 107),(R (R Z7186 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3318⟩,⟨⟨Z365,(R (R (R Z5071 u62 62) u78 78) u126 126),Z365,Z365⟩,⟨Z1584,Z6048,Z1584,Z1584⟩,⟨(R u49 Z2495 49),Z7406,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3578⟩,⟨⟨(R Z697 u16 16),Z5262,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1880,(R (R Z6764 u16 16) u80 80),Z1880,Z1880⟩,⟨(R u49 Z2688 49),Z7653,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3854⟩,⟨⟨Z1097,(R Z5453 u91 91),Z1097,Z1097⟩,⟨Z2057,(R (R Z6928 u16 16) u80 80),Z2057,Z2057⟩,(R u64 Z2855 64),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4760 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1122,(R Z5534 u87 87),Z1122,Z1122⟩,⟨Z2083,Z6980,Z2083,Z2083⟩,(R u49 Z2902 49)⟩,⟨⟨Z261,(R Z4928 u76 76),Z261,Z261⟩,⟨(R u90 Z1341 90),(R (R Z5809 u62 62) u126 126),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2306 45),(R (R Z7308 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3418⟩,⟨⟨Z402,(R (R Z5137 u78 78) u91 91),Z402,Z402⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6284 u16 16) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2527 49),Z7474,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5324 u84 84) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1959,Z6801,Z1959,Z1959⟩,⟨Z2764,Z7777,Z2764,Z2764⟩,(R (R Z4044 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4794 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1147,(R (R Z5574 u87 87) u124 124),Z1147,Z1147⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7053 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z300,(R (R (R (R Z4977 u62 62) u76 76) u87 87) u126 126),Z300,Z300⟩,⟨Z1467,(R (R Z5841 u62 62) u126 126),Z1467,Z1467⟩,⟨(R u45 Z2330 45),(R (R Z7334 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3465⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5187 u78 78) u124 124),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1778,Z6480,Z1778,Z1778⟩,⟨(R u49 Z2576 49),Z7534,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3721⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5383 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1991,Z6852,Z1991,Z1991⟩,⟨Z2810,Z7843,Z2810,Z2810⟩,(R (R (R Z4184 u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4824 u62 62) u87 87) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1164,(R Z5679 u91 91),Z1164,Z1164⟩,⟨(R u43 Z2216 43),Z7141,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3258 u128 128)⟩,⟨⟨Z348,(R (R (R Z5045 u62 62) u76 76) u126 126),Z348,Z348⟩,⟨Z1515,(R (R Z5871 u62 62) u126 126),Z1515,Z1515⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7368 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3521⟩,⟨⟨(R u45 Z634 45),(R (R Z5220 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1850,Z6722,Z1850,Z1850⟩,⟨Z2650,Z7598,Z2650,Z2650⟩,Z3811⟩,⟨⟨Z1063,(R (R (R Z5413 u62 62) u84 84) u126 126),Z1063,Z1063⟩,⟨Z2044,Z6908,Z2044,Z2044⟩,(R u64 Z2842 64),Z4600⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4886 u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1225 u32 32),(R (R Z5741 u62 62) u126 126),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R u43 Z2243 43),Z7218,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3328⟩,⟨⟨(R Z374 u16 16),(R (R Z5084 u78 78) u84 84),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1588,Z6072,Z1588,Z1588⟩,⟨(R u113 Z2508 113),Z7415,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3594⟩,⟨⟨(R Z748 u16 16),Z5267,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1884,(R (R Z6768 u16 16) u80 80),Z1884,Z1884⟩,⟨(R u113 Z2713 113),Z7657,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3868⟩,⟨⟨Z1101,(R Z5478 u124 124),Z1101,Z1101⟩,⟨Z2061,Z6934,Z2061,Z2061⟩,Z2867,(R (R (R Z4722 u62 62) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,(R Z5541 u87 87),Z1128,Z1128⟩,⟨Z2087,Z7004,Z2087,Z2087⟩,(R Z2970 u26 26)⟩,⟨⟨Z272,(R (R Z4941 u76 76) u84 84),Z272,Z272⟩,⟨(R u92 (R u90 Z1346 90) 92),(R Z5815 u124 124),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u109 Z2314 109),(R (R Z7316 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3436⟩,⟨⟨(R u1 Z408 1),(R Z5161 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1731,Z6316,Z1731,Z1731⟩,⟨(R u49 Z2532 49),Z7483,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3680⟩,⟨⟨(R Z907 u26 26),(R (R Z5331 u84 84) u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1965,Z6813,Z1965,Z1965⟩,⟨(R Z2781 u126 126),Z7782,(R Z2781 u126 126),(R Z2781 u126 126)⟩,(R Z4088 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4802,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1152,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1152,Z1152⟩,⟨Z2175,(R (R Z7060 u16 16) u80 80),Z2175,Z2175⟩,Z3105⟩,⟨⟨Z309,(R Z5003 u76 76),Z309,Z309⟩,⟨Z1473,(R (R Z5848 u62 62) u126 126),Z1473,Z1473⟩,⟨(R u45 Z2336 45),(R (R Z7338 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3491⟩,⟨⟨(R u43 Z531 43),(R (R Z5194 u84 84) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1782,Z6584,Z1782,Z1782⟩,⟨(R u113 Z2603 113),Z7544,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3737⟩,⟨⟨Z992,(R Z5389 u84 84),Z992,Z992⟩,⟨Z1995,Z6864,Z1995,Z1995⟩,Z2819,(R Z4292 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4850,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1168,(R (R (R Z5691 u62 62) u91 91) u126 126),Z1168,Z1168⟩,⟨(R u107 Z2226 107),(R (R Z7174 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3263⟩,⟨⟨(R Z352 u87 87),(R (R (R (R Z5054 u62 62) u76 76) u124 124) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1527,Z6000,Z1527,Z1527⟩,⟨Z2472,(R (R Z7378 u16 16) u80 80),Z2472,Z2472⟩,Z3547⟩,⟨⟨(R u109 Z663 109),(R Z5231 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1862,Z6739,Z1862,Z1862⟩,⟨(R Z2675 u124 124),Z7602,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3820⟩,⟨⟨Z1077,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1077,Z1077⟩,⟨Z2049,(R (R Z6919 u16 16) u80 80),Z2049,Z2049⟩,Z2846,(R (R Z4642 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4894,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1242 96),(R (R (R Z5750 u62 62) u124 124) u126 126),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u43 Z2247 43),Z7261,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3357⟩,⟨⟨(R Z379 u16 16),(R (R (R Z5103 u78 78) u87 87) u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1592,Z6116,Z1592,Z1592⟩,⟨(R u113 Z2512 113),Z7425,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3604⟩,⟨⟨(R Z772 u80 80),Z5284,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1889,(R (R Z6774 u16 16) u80 80),Z1889,Z1889⟩,⟨(R u113 Z2720 113),Z7669,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3883⟩,⟨⟨Z1105,(R (R Z5492 u62 62) u126 126),Z1105,Z1105⟩,⟨Z2065,Z6950,Z2065,Z2065⟩,Z2873,(R (R Z4733 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4745 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1110,(R (R Z5504 u62 62) u126 126),Z1110,Z1110⟩,⟨Z2076,Z6964,Z2076,Z2076⟩,Z2885⟩,⟨⟨(R u65 Z226 65),(R (R Z4903 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1279 u26 26),(R (R Z5794 u62 62) u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2252 43),(R (R Z7298 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3393⟩,⟨⟨Z386,(R (R Z5109 u78 78) u87 87),Z386,Z386⟩,⟨(R (R Z1624 u87 87) u91 91),(R (R Z6236 u16 16) u80 80),(R (R Z1624 u87 87) u91 91),(R (R Z1624 u87 87) u91 91)⟩,⟨(R u113 Z2518 113),Z7430,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5299,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1930 109),Z6788,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2750,Z7700,Z2750,Z2750⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4781 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1133,(R Z5565 u87 87),Z1133,Z1133⟩,⟨Z2092,Z7016,Z2092,Z2092⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z292,(R (R Z4951 u76 76) u84 84),Z292,Z292⟩,⟨(R u90 Z1352 90),(R (R Z5826 u62 62) u126 126),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 Z2321 109),(R (R Z7324 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3454⟩,⟨⟨Z459,(R (R Z5169 u78 78) u124 124),Z459,Z459⟩,⟨Z1756,Z6368,Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z7504,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3708⟩,⟨⟨Z941,(R (R (R Z5337 u84 84) u87 87) u124 124),Z941,Z941⟩,⟨Z1982,Z6825,Z1982,Z1982⟩,⟨(R Z2786 u126 126),Z7791,(R Z2786 u126 126),(R Z2786 u126 126)⟩,(R (R (R Z4116 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4815 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1157,(R (R (R (R Z5584 u62 62) u87 87) u124 124) u126 126),Z1157,Z1157⟩,⟨Z2203,Z7098,Z2203,Z2203⟩,(R u109 Z3150 109)⟩,⟨⟨Z330,(R (R (R Z5027 u62 62) u76 76) u126 126),Z330,Z330⟩,⟨Z1503,(R (R Z5858 u62 62) u126 126),Z1503,Z1503⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7349 u16 16) u80 80),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3500⟩,⟨⟨(R Z587 u16 16),(R Z5204 u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u107 Z1818 107),Z6608,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),Z7571,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3760⟩,⟨⟨Z1001,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1001,Z1001⟩,⟨Z2018,Z6874,Z2018,Z2018⟩,(R Z2835 u87 87),(R (R (R Z4414 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨Z159,(R (R Z4874 u62 62) u126 126),Z159,Z159⟩,⟨Z1208,(R (R (R (R Z5705 u62 62) u91 91) u124 124) u126 126),Z1208,Z1208⟩,⟨(R u107 Z2234 107),(R (R Z7183 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u64 (R (R Z3287 u32 32) u62 62) 64)⟩,⟨⟨Z359,(R (R Z5061 u78 78) u91 91),Z359,Z359⟩,⟨(R u96 (R u90 Z1556 90) 96),(R (R Z6040 u16 16) u80 80),(R u96 (R u90 Z1556 90) 96),(R u96 (R u90 Z1556 90) 96)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z7392 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3574⟩,⟨⟨(R Z694 u16 16),(R (R Z5255 u91 91) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1875,(R (R Z6748 u16 16) u80 80),Z1875,Z1875⟩,⟨(R (R Z2680 u84 84) u124 124),Z7624,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3845⟩,⟨⟨(R Z1094 u87 87),(R (R (R Z5429 u62 62) u87 87) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2054,(R (R Z6925 u16 16) u80 80),Z2054,Z2054⟩,Z2852,(R (R Z4686 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4754 u78 78) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,(R (R (R (R Z5530 u62 62) u87 87) u91 91) u126 126),Z1114,Z1114⟩,⟨Z2080,Z6974,Z2080,Z2080⟩,(R Z2891 u128 128)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4918 u76 76) u78 78) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 (R u90 Z1335 90) 92),(R (R Z5800 u62 62) u126 126),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u45 Z2299 45),(R (R Z7303 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3412⟩,⟨⟨Z395,(R (R Z5114 u78 78) u87 87),Z395,Z395⟩,⟨(R u96 (R u92 Z1662 92) 96),(R (R Z6261 u16 16) u80 80),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u49 Z2523 49),Z7456,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3652⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5308 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1950,Z6797,Z1950,Z1950⟩,⟨(R Z2759 u62 62),Z7772,(R Z2759 u62 62),(R Z2759 u62 62)⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4788 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1143,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1143,Z1143⟩,⟨Z2096,Z7027,Z2096,Z2096⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z297 u78 78),(R (R Z4968 u76 76) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1383 u28 28),(R (R (R Z5835 u62 62) u124 124) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2327 109),(R (R Z7328 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3462⟩,⟨⟨(R Z484 u26 26),(R (R (R Z5176 u62 62) u78 78) u126 126),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1772,Z6440,Z1772,Z1772⟩,⟨(R u113 Z2557 113),Z7531,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3716⟩,⟨⟨Z960,(R (R Z5362 u84 84) u91 91),Z960,Z960⟩,⟨Z1988,Z6849,Z1988,Z1988⟩,⟨Z2797,Z7819,Z2797,Z2797⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4821 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1161,(R Z5662 u91 91),Z1161,Z1161⟩,⟨(R u43 Z2212 43),Z7138,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3237⟩,⟨⟨Z341,(R (R (R Z5040 u62 62) u76 76) u126 126),Z341,Z341⟩,⟨Z1507,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7365 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3512⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5208 u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1838,Z6692,Z1838,Z1838⟩,⟨Z2646,Z7576,Z2646,Z2646⟩,Z3799⟩,⟨⟨(R Z1013 u28 28),(R (R (R Z5410 u62 62) u84 84) u126 126),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z2032,(R (R Z6901 u16 16) u80 80),Z2032,Z2032⟩,(R Z2839 u87 87),(R (R Z4546 u62 62) u126 126)⟩⟩,⟨⟨⟨Z180,(R Z4880 u124 124),Z180,Z180⟩,⟨Z1220,Z5724,Z1220,Z1220⟩,⟨(R u107 Z2240 107),Z7203,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3321⟩,⟨⟨Z366,(R (R (R Z5074 u78 78) u84 84) u87 87),Z366,Z366⟩,⟨Z1585,Z6054,Z1585,Z1585⟩,⟨(R u49 Z2499 49),Z7408,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3589⟩,⟨⟨Z724,Z5264,Z724,Z724⟩,⟨Z1881,(R (R Z6765 u16 16) u80 80),Z1881,Z1881⟩,⟨(R u49 Z2694 49),Z7654,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3860⟩,⟨⟨Z1098,Z5456,Z1098,Z1098⟩,⟨Z2058,(R (R Z6929 u16 16) u80 80),Z2058,Z2058⟩,(R u64 Z2857 64),(R (R Z4702 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4761 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,(R Z5536 u87 87),Z1124,Z1124⟩,⟨Z2084,Z7001,Z2084,Z2084⟩,Z2942⟩,⟨⟨Z262,(R Z4931 u76 76),Z262,Z262⟩,⟨(R u90 Z1342 90),(R Z5811 u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2310 45),(R (R Z7311 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3432⟩,⟨⟨(R Z403 u80 80),(R Z5140 u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6302,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),Z7475,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3671⟩,⟨⟨Z883,(R (R (R Z5325 u62 62) u84 84) u126 126),Z883,Z883⟩,⟨Z1961,Z6803,Z1961,Z1961⟩,⟨Z2772,Z7778,Z2772,Z2772⟩,(R (R Z4052 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4796 u84 84) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1149,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1149,Z1149⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7054 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u64 Z3057 64)⟩,⟨⟨Z304,(R (R (R Z4999 u76 76) u91 91) u124 124),Z304,Z304⟩,⟨Z1468,Z5843,Z1468,Z1468⟩,⟨(R u45 Z2331 45),(R (R Z7335 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3467⟩,⟨⟨Z512,(R (R (R Z5188 u62 62) u78 78) u126 126),Z512,Z512⟩,⟨Z1779,Z6484,Z1779,Z1779⟩,⟨(R u49 Z2579 49),Z7535,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3722⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z5384 u84 84),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1992,Z6853,Z1992,Z1992⟩,Z2815,Z4232⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4825 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1165,(R (R (R Z5685 u62 62) u91 91) u126 126),Z1165,Z1165⟩,⟨(R u43 Z2223 43),Z7142,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z349 u87 87),(R (R Z5048 u76 76) u124 124),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1516,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1516,Z1516⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7372 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3531⟩,⟨⟨(R u109 Z657 109),Z5221,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1853,Z6725,Z1853,Z1853⟩,⟨Z2651,Z7599,Z2651,Z2651⟩,Z3813⟩,⟨⟨Z1064,(R Z5414 u84 84),Z1064,Z1064⟩,⟨Z2046,Z6913,Z2046,Z2046⟩,Z2843,(R (R Z4614 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4887 u62 62) u126 126),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1226 u32 32),(R (R Z5745 u62 62) u126 126),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R u43 Z2244 43),Z7229,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3339⟩,⟨⟨(R Z375 u16 16),(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1589,Z6088,Z1589,Z1589⟩,⟨(R u113 Z2509 113),Z7417,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3595⟩,⟨⟨(R Z749 u16 16),Z5281,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1885,(R (R Z6770 u16 16) u80 80),Z1885,Z1885⟩,⟨(R u113 Z2714 113),Z7658,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3875⟩,⟨⟨Z1102,(R (R Z5479 u62 62) u126 126),Z1102,Z1102⟩,⟨Z2062,Z6937,Z2062,Z2062⟩,Z2869,(R (R (R Z4724 u62 62) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4767 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R Z5551 u87 87),Z1129,Z1129⟩,⟨Z2088,Z7005,Z2088,Z2088⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨Z277,(R (R Z4943 u76 76) u84 84),Z277,Z277⟩,⟨(R u92 (R u90 Z1347 90) 92),(R (R Z5816 u62 62) u126 126),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u109 Z2315 109),(R (R Z7317 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3437⟩,⟨⟨(R u1 Z411 1),(R (R Z5162 u78 78) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1742,Z6320,Z1742,Z1742⟩,⟨(R u113 Z2549 113),Z7489,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3683⟩,⟨⟨(R Z908 u26 26),(R (R Z5332 u84 84) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1967,Z6820,Z1967,Z1967⟩,⟨(R Z2782 u126 126),Z7783,(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4804,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1153,(R Z5580 u87 87),Z1153,Z1153⟩,⟨Z2176,(R (R Z7062 u16 16) u80 80),Z2176,Z2176⟩,(R u45 Z3121 45)⟩,⟨⟨Z310,(R (R Z5009 u76 76) u124 124),Z310,Z310⟩,⟨Z1477,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1477,Z1477⟩,⟨(R u45 Z2338 45),(R (R Z7339 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3493⟩,⟨⟨(R u107 Z551 107),(R (R Z5196 u84 84) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1784,Z6586,Z1784,Z1784⟩,⟨(R u113 Z2604 113),Z7552,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3741⟩,⟨⟨Z993,(R (R (R Z5395 u62 62) u84 84) u126 126),Z993,Z993⟩,⟨Z1996,Z6869,Z1996,Z1996⟩,Z2821,(R (R (R Z4306 u62 62) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4851,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1201,(R (R (R Z5696 u62 62) u91 91) u126 126),Z1201,Z1201⟩,⟨(R u107 Z2228 107),(R (R Z7175 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 Z3269 64)⟩,⟨⟨Z353,(R (R Z5055 u76 76) u124 124),Z353,Z353⟩,⟨(R (R (R Z1541 u26 26) u32 32) u62 62),Z6005,(R (R (R Z1541 u26 26) u32 32) u62 62),(R (R (R Z1541 u26 26) u32 32) u62 62)⟩,⟨(R Z2482 u128 128),(R (R Z7383 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3551⟩,⟨⟨(R u109 Z664 109),(R (R Z5232 u87 87) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1863,Z6742,Z1863,Z1863⟩,⟨(R (R Z2676 u84 84) u124 124),Z7603,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3823⟩,⟨⟨(R Z1089 u87 87),(R (R Z5419 u87 87) u91 91),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2050,(R (R Z6920 u16 16) u80 80),Z2050,Z2050⟩,Z2847,(R (R Z4644 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4896 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1243,(R (R Z5752 u62 62) u126 126),Z1243,Z1243⟩,⟨(R u43 Z2248 43),Z7262,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3372⟩,⟨⟨Z380,(R (R Z5104 u78 78) u87 87),Z380,Z380⟩,⟨(R u96 Z1601 96),Z6136,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2513 113),Z7426,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3613⟩,⟨⟨(R Z773 u80 80),(R Z5289 u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u45 Z1892 45),(R (R Z6775 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),Z7678,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3884⟩,⟨⟨Z1106,(R (R Z5497 u62 62) u126 126),Z1106,Z1106⟩,⟨Z2066,Z6959,Z2066,Z2066⟩,Z2876,(R (R Z4735 u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22382 ok22382)
