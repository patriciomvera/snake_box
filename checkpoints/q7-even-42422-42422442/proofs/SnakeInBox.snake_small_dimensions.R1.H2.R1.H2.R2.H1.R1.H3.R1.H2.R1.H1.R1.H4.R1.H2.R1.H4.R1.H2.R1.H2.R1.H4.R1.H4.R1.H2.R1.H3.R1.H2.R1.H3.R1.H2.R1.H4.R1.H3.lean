import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s18994 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7527046288075924013086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 140200551866527) (lf 9371864833728054919240) (lf 140200551866527) (lf 140200551866527)) (lf 1957999) (lf 89620399226904)) (node (node (lf 10035389090457605750796) (lf 1080958476085526572) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 100344827939109294114947084) (lf 720654014831771656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8121147449) (lf 954875284275494988)) (node (node (lf 303139) (lf 1080969471201902644) (lf 303139) (lf 303139)) (node (lf 581655) (lf 1044925284241702948) (lf 581655) (lf 581655)) (lf 3473689) (lf 9150404794865009737744)) (node (node (lf 64325255864357) (lf 9372026953419035902006) (lf 64325255864357) (lf 64325255864357)) (lf 8929278100447367282850) (lf 3490135) (lf 918817891967991832))) (node (node (node (lf 2483101701) (lf 1144001175226843166) (lf 2483101701) (lf 2483101701)) (node (lf 1614019) (lf 7822347340931912024140) (lf 1614019) (lf 1614019)) (lf 7584211049) (lf 1080971124496269356)) (node (node (lf 2080579607) (lf 7822284272944942678060) (lf 2080579607) (lf 2080579607)) (node (lf 1071971074416656582) (lf 9002866866674037407752) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 8523833403) (lf 1117024662070427760)) (node (node (lf 15637815433) (lf 1144026463994478644) (lf 15637815433) (lf 15637815433)) (node (lf 8120901657) (lf 1071953479075741744) (lf 8120901657) (lf 8120901657)) (lf 3375413) (lf 9371810759746200797200)) (node (node (lf 66524816023607) (lf 8855355991966666555450) (lf 66524816023607) (lf 66524816023607)) (lf 15369543845) (lf 3482023) (lf 7084387477402337886232))) (node (node (node (lf 1122313) (lf 7379562407478526738462) (lf 1122313) (lf 1122313)) (node (lf 6912811079) (lf 9371900865823608832078) (lf 6912811079) (lf 6912811079)) (lf 16846315699) (lf 1080971125167358006)) (node (node (lf 1269787) (lf 9371873825534146887724) (lf 1269787) (lf 1269787)) (node (lf 16174948559) (lf 6493992581253686394892) (lf 16174948559) (lf 16174948559)) (lf 140204243271870) (lf 9150269686876188377104)) (node (node (lf 59926672416805) (lf 7379535399074901999670) (lf 59926672416805) (lf 59926672416805)) (node (lf 614427) (lf 6494019616045590200356) (lf 614427) (lf 614427)) (lf 3506497) (lf 9150666003643397701648)) (node (node (lf 11585104751532957909034) (lf 1144016568390221882) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16175145191) (lf 3539325) (lf 9371810764144247308312))) (node (node (node (lf 1155085) (lf 9150503881753393463326) (lf 1155085) (lf 1155085)) (node (lf 128107132035269) (lf 1144050653250683000) (lf 128107132035269) (lf 128107132035269)) (lf 136355885383892) (lf 954870336271843392)) (node (node (lf 10551960982613777399830) (lf 1080963973643681844) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 102762974726248130400632900) (lf 765699907515662356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3318163) (lf 9150359758868735950864)) (node (node (lf 16174686381) (lf 900819989354315830) (lf 16174686381) (lf 16174686381)) (node (lf 1769680) (lf 8707691958588081111082) (lf 1769680) (lf 1769680)) (lf 3539277) (lf 9150296712871999160344)) (node (node (lf 69823350956063) (lf 9150512907644345892928) (lf 69823350956063) (lf 69823350956063)) (lf 16846282987) (lf 1116999919636250640) (lf 9150512885654113337368)))) (node (node (node (node (lf 1335429) (lf 774706005648179230) (lf 1335429) (lf 1335429)) (node (lf 17114325151) (lf 927851482723237960) (lf 17114325151) (lf 17114325151)) (lf 140203907735787) (lf 878304192522305566)) (node (node (lf 3422724115) (lf 7084369473998944649260) (lf 3422724115) (lf 3422724115)) (node (lf 1062963875027697804) (lf 765699906710355976) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8121131065) (lf 112163273277516)) (node (node (lf 1351843) (lf 918844280247222324) (lf 1351843) (lf 1351843)) (node (lf 1777863) (lf 792727003643379754) (lf 1777863) (lf 1777863)) (lf 3408159) (lf 7822257235954015617040)) (node (node (lf 11363716797751741530132) (lf 7379562422871689527354) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 7852630117) (lf 3490139) (lf 1116976278525083672))) (node (node (node (lf 10000343173) (lf 7527091324072197799966) (lf 10000343173) (lf 10000343173)) (node (lf 46734412161093) (lf 9150539935839179931724) (lf 46734412161093) (lf 46734412161093)) (lf 7584161841) (lf 107215269134388)) (node (node (lf 12282175639) (lf 9371810775139363586092) (lf 12282175639) (lf 12282175639)) (node (lf 44535523156041) (lf 738678309214519308) (lf 44535523156041) (lf 44535523156041)) (lf 17114816699) (lf 136352529088632)) (node (node (lf 58827831877675) (lf 113258019799092) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777865) (lf 1098976176351641650) (lf 1777865) (lf 1777865)) (lf 3359031) (lf 7822338300747308433424)) (node (node (lf 66524279119897) (lf 7822347331036307374138) (lf 66524279119897) (lf 66524279119897)) (lf 16040911047) (lf 3375481) (lf 7822257240352062128152))) (node (node (node (lf 40133852274697) (lf 8855301933377975222302) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486430125394151096454) (lf 1117005965608026190) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 68727597867061) (lf 1080966176089964602)) (node (node (lf 1269899) (lf 9371900847131911159852) (lf 1269899) (lf 1269899)) (node (lf 14027432081) (lf 6789167508031340363788) (lf 14027432081) (lf 14027432081)) (lf 8523849793) (lf 6715326490739862650896)) (node (node (lf 8707655931444491223180) (lf 8855274924974350483510) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2056403) (lf 6789194542823244169252) (lf 2056403) (lf 2056403)) (lf 3260741) (lf 9372062961325334003728)) (node (node (lf 16845856947) (lf 8855337980866691924032) (lf 16845856947) (lf 16845856947)) (lf 136904835899593) (lf 107212047810576) (lf 8855337958876459368472))) (node (node (node (lf 1171471) (lf 927828392979054622) (lf 1171471) (lf 1171471)) (node (lf 8560262142083443769480) (lf 116009886548010) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8121147447) (lf 105561438289955)) (node (node (lf 720663361889681550) (lf 864793387331960884) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 134704738771141) (lf 6567779561946705330196) (lf 134704738771141) (lf 134704738771141)) (lf 3375377) (lf 864770297587728400)) (node (node (lf 32439150206995) (lf 918834387863830582) (lf 32439150206995) (lf 32439150206995)) (node (lf 14497218720) (lf 9002893910262034235440) (lf 14497218720) (lf 14497218720)) (lf 3457359) (lf 7084324427007554584600)) (node (node (lf 69823216672799) (lf 9150539929242110165056) (lf 69823216672799) (lf 69823216672799)) (lf 68727060930637) (lf 89620398637080) (lf 9150539907251877609496)))) (node (node (node (node (lf 1335431) (lf 864777994169122846) (lf 1335431) (lf 1335431)) (node (lf 4362543153) (lf 954873080487510088) (lf 4362543153) (lf 4362543153)) (lf 16175194319) (lf 954852741804097566)) (node (node (lf 46732801122323) (lf 9371765739143089799212) (lf 46732801122323) (lf 46732801122323)) (node (lf 100949364644900102929465414) (lf 882793497022201864) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1121531563521933528) (lf 1080977173353726030)) (node (node (lf 1026915284114751620) (lf 1117002666804314164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 2023575) (lf 1062942981286101034) (lf 2023575) (lf 2023575)) (lf 3522847) (lf 9371783738148436525072)) (node (node (lf 93696104730989123407855638) (lf 9150449853951027707962) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906709733) (lf 3162467) (lf 7084369463003828371480))) (node (node (node (lf 13221601413) (lf 9150404802561591132190) (lf 13221601413) (lf 13221601413)) (node (lf 125908377247941) (lf 1080976069077368908) (lf 125908377247941) (lf 125908377247941)) (lf 132507192074449) (lf 131954482479156)) (node (node (lf 6715326495144419672198) (lf 9371846803936382615596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 44535523123217) (lf 855771899526365196) (lf 44535523123217) (lf 44535523123217)) (lf 14020088513050675347548) (lf 684626311687372816)) (node (node (lf 1417261) (lf 116556554731572) (lf 1417261) (lf 1417261)) (node (lf 16711884953) (lf 882809991307231294) (lf 16711884953) (lf 16711884953)) (lf 3359035) (lf 7822347307946563190800)) (node (node (lf 16711622839) (lf 9150539925943575281722) (lf 16711622839) (lf 16711622839)) (lf 1908841) (lf 3539321) (lf 9371783742546483036184))) (node (node (node (lf 2885804043) (lf 7527172388865490616350) (lf 2885804043) (lf 2885804043)) (node (lf 40136939708425) (lf 1080980467123880020) (lf 40136939708425) (lf 40136939708425)) (lf 112434676543674628493180980) (lf 107214866972730)) (node (node (lf 1319067) (lf 1116987273910353964) (lf 1319067) (lf 1319067)) (node (lf 8855378520966094717072) (lf 8707691942095406694412) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8389599345) (lf 7822131135164449013776)) (node (node (lf 1450033) (lf 7822284278442500816950) (lf 1450033) (lf 1450033)) (node (lf 137453047988378) (lf 9002812838871671652388) (lf 137453047988378) (lf 137453047988378)) (lf 3408201) (lf 6715326495137909162008)) (node (node (lf 1581229) (lf 7600977398250670227520) (lf 1581229) (lf 1581229)) (lf 16175145161) (lf 878307490117713936) (lf 7600977376260437671960))) (node (node (node (lf 1187857) (lf 9371900839435329765406) (lf 1187857) (lf 1187857)) (node (lf 7181295691) (lf 1098976173398679602) (lf 7181295691) (lf 7181295691)) (lf 17114800375) (lf 1144021520621748288)) (node (node (lf 12953329823) (lf 1080966172666970164) (lf 12953329823) (lf 12953329823)) (node (lf 1098995421161226388) (lf 9002812830075578630164) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522833) (lf 954842291477315600)) (node (node (lf 837769598262853778) (lf 927841587118587958) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1925349) (lf 9002866889763781591090) (lf 1925349) (lf 1925349)) (lf 3424597) (lf 8855211858086892765208)) (node (node (lf 140200686117047) (lf 1080969472007602240) (lf 140200686117047) (lf 140200686117047)) (lf 68726792233005) (lf 878307490654584856) (lf 1080947481775046680)))) (node (node (node (node (lf 1597587) (lf 954849988058710046) (lf 1597587) (lf 1597587)) (node (lf 106115691389089) (lf 9372026963314640552008) (lf 106115691389089) (lf 106115691389089)) (lf 17114718439) (lf 89620801880094)) (node (node (lf 10182981059645083369476) (lf 837764097012875308) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 131405666967755) (lf 9002803816279254106120) (lf 131405666967755) (lf 131405666967755)) (lf 1121530463204868280) (lf 1144027568137027662)) (node (node (lf 1892519) (lf 954875276826345524) (lf 1892519) (lf 1892519)) (node (lf 8120901717) (lf 882802294725836848) (lf 8120901717) (lf 8120901717)) (lf 3227943) (lf 7822284257551779889168)) (node (node (lf 35737953558581) (lf 8855337977568157040698) (lf 35737953558581) (lf 35737953558581)) (lf 15906676933) (lf 3309929) (lf 8855256894083166552088))) (node (node (node (lf 2617368583) (lf 7822257243650597011486) (lf 2617368583) (lf 2617368583)) (node (lf 8412670170696942895236) (lf 1144026463994871884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1085498367919587504) (lf 878304194132918326)) (node (node (lf 10330573028832560988180) (lf 9371864818334892130348) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 62127843418129) (lf 1062937482385784844) (lf 62127843418129) (lf 62127843418129)) (lf 115457101795695841518534718) (lf 7526956208386795044880)) (node (node (lf 24741897609229) (lf 1144046255204073524) (lf 24741897609229) (lf 24741897609229)) (node (lf 761883) (lf 1071971071261786192) (lf 761883) (lf 761883)) (lf 3522875) (lf 8855391997673941401616)) (node (node (lf 1116998273120780440) (lf 1080966173472718906) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 13282196222757368004680) (lf 3391869) (lf 7822284261949826400280))) (node (node (node (lf 13624254603) (lf 900806795214782494) (lf 13624254603) (lf 13624254603)) (node (lf 99135164195684672269221896) (lf 1144030862041382996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 136355885498596) (lf 918839888039215168)) (node (node (lf 1220749) (lf 900819985864507444) (lf 1220749) (lf 1220749)) (node (lf 1990867) (lf 1062937482520002574) (lf 1990867) (lf 1990867)) (lf 3162371) (lf 9371657637358869921808)) (node (node (lf 1581233) (lf 9371810780636921724982) (lf 1581233) (lf 1581233)) (node (lf 778319) (lf 6789194546121779052586) (lf 778319) (lf 778319)) (lf 3375437) (lf 7526983234382605828120)) (node (node (lf 35738356244511) (lf 918839885421969472) (lf 35738356244511) (lf 35738356244511)) (lf 7449960491) (lf 1080943082922598416) (lf 918817895189413912))) (node (node (node (lf 26939175837705) (lf 1116979577328959518) (lf 26939175837705) (lf 26939175837705)) (node (lf 1679437) (lf 6051162634893771505672) (lf 1679437) (lf 1679437)) (lf 17114783975) (lf 1117002671837872200)) (node (node (lf 12953329809) (lf 900825483422728244) (lf 12953329809) (lf 12953329809)) (node (lf 729111) (lf 792723705108496420) (lf 729111) (lf 729111)) (lf 3326229) (lf 1143993478645448720)) (node (node (lf 31339638579221) (lf 954863184882860086) (lf 31339638579221) (lf 31339638579221)) (node (lf 1892547) (lf 8707746012778725933118) (lf 1892547) (lf 1892547)) (lf 3359063) (lf 819738698689445912)) (node (node (lf 12819325111) (lf 1144019866925105216) (lf 12819325111) (lf 12819325111)) (lf 1080994218402152652) (lf 1116976278524944408) (lf 1143997876692549656))))) (node (node (node (node (node (lf 1106053) (lf 7822194193255813709854) (lf 1106053) (lf 1106053)) (node (lf 12819292319) (lf 7822347338732888768584) (lf 12819292319) (lf 12819292319)) (lf 69826572574799) (lf 107212585271320)) (node (node (lf 10035389090457605750792) (lf 1116987273641361452) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 100344827939109294114897932) (lf 7674485120582419595272) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 66528440295481) (lf 1080976071694614604)) (node (node (lf 319523) (lf 1116998268757737524) (lf 319523) (lf 319523)) (node (lf 974871) (lf 1062939682751217700) (lf 974871) (lf 974871)) (lf 3490073) (lf 819734305340571664)) (node (node (lf 64325255864341) (lf 1116992771468492854) (lf 64325255864341) (lf 64325255864341)) (lf 1876069) (lf 3539287) (lf 927825091356950552))) (node (node (node (lf 2483200005) (lf 6863008537417445982238) (lf 2483200005) (lf 2483200005)) (node (lf 1630403) (lf 927853681746493516) (lf 1630403) (lf 1630403)) (lf 7584210993) (lf 94568939749420)) (node (node (lf 3691192343) (lf 8855301941074556616748) (lf 3691192343) (lf 3691192343)) (node (lf 1071971074416656526) (lf 8707745983091911983112) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8255266875) (lf 131952335093872)) (node (node (lf 15637880969) (lf 954876376337989684) (lf 15637880969) (lf 15637880969)) (node (lf 1777877) (lf 1098975076840013872) (lf 1777877) (lf 1777877)) (lf 3424565) (lf 8855337954478412857360)) (node (node (lf 66524279136281) (lf 9150503897146556252218) (lf 66524279136281) (lf 66524279136281)) (lf 7449944167) (lf 3277173) (lf 7379535382582227583000))) (node (node (node (lf 40133315338247) (lf 7527136360068471586846) (lf 40133315338247) (lf 40133315338247)) (node (lf 4899528711) (lf 9150666037728258162766) (lf 4899528711) (lf 4899528711)) (lf 9224480056519836713138) (lf 1144021519950659638)) (node (node (lf 3959676955) (lf 8855392013067104190508) (lf 3959676955) (lf 3959676955)) (node (lf 14027448465) (lf 6789140486433576091660) (lf 14027448465) (lf 14027448465)) (lf 1148555360443678910) (lf 684626316519211024)) (node (node (lf 59926672416781) (lf 7527109351664846848054) (lf 59926672416781) (lf 59926672416781)) (node (lf 1007643) (lf 6789167521225479897124) (lf 1007643) (lf 1007643)) (lf 3547567) (lf 1080943083728535568)) (node (node (lf 11585104751532957909018) (lf 7527172407557188288576) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 136904835915977) (lf 3383707) (lf 7527172385566955733016))) (node (node (node (lf 42334217707533) (lf 918821193724297246) (lf 42334217707533) (lf 42334217707533)) (node (lf 114912455598217) (lf 1098953083654496264) (lf 114912455598217) (lf 114912455598217)) (lf 2023543) (lf 1080969474624847936)) (node (node (lf 10551960982613777399822) (lf 1116992771199516724) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 102762089264516544363790356) (lf 792721505279934484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3326211) (lf 774698309066784784)) (node (node (lf 12953460881) (lf 9371846809433940754486) (lf 12953460881) (lf 12953460881)) (node (lf 14497218720) (lf 8707746001783609655338) (lf 14497218720) (lf 14497218720)) (lf 3359055) (lf 711652312329994264)) (node (node (lf 34638576148511) (lf 927847084676726848) (lf 34638576148511) (lf 34638576148511)) (lf 16040943819) (lf 89619862355984) (lf 927825094444171288)))) (node (node (node (node (lf 1597573) (lf 9371720695450234617886) (lf 1597573) (lf 1597573)) (node (lf 1581121) (lf 9371873840927309676616) (lf 1581121) (lf 1581121)) (lf 140203907735783) (lf 864780749256523806)) (node (node (lf 12013707411) (lf 8855256905078282829868) (lf 12013707411) (lf 12013707411)) (node (lf 1062962225558880396) (lf 792721504474628104) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121032761) (lf 1144026468625399884)) (node (node (lf 1400995) (lf 927851479636181044) (lf 1400995) (lf 1400995)) (node (lf 2023641) (lf 801734202898137130) (lf 2023641) (lf 2023641)) (lf 3440927) (lf 8855274904083629555728)) (node (node (lf 11363716797751741415444) (lf 7600923351756606799930) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 7315693605) (lf 3539291) (lf 83571205636120))) (node (node (node (lf 11074084997) (lf 7600878300367170224158) (lf 11074084997) (lf 11074084997)) (node (lf 55531042054213) (lf 954875279510765644) (lf 55531042054213) (lf 55531042054213)) (lf 7583965233) (lf 113260637044788)) (node (node (lf 10671546515) (lf 8855337969871575646252) (lf 10671546515) (lf 10671546515)) (node (lf 62127843434573) (lf 765699906978791436) (lf 62127843434573) (lf 62127843434573)) (lf 16846315707) (lf 1144050657881211000)) (node (node (lf 10994736873683535806474) (lf 1144027563506122804) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 2040025) (lf 882806692772347960) (lf 2040025) (lf 2040025)) (lf 3408183) (lf 9150503874056812068880)) (node (node (lf 66524816023577) (lf 8855364999165921312826) (lf 66524816023577) (lf 66524816023577)) (lf 16577781927) (lf 3408249) (lf 8855274908481676066840))) (node (node (node (lf 13490069641) (lf 9150449838557864919070) (lf 13490069641) (lf 13490069641)) (node (lf 1646665) (lf 9372062995410194464846) (lf 1646665) (lf 1646665)) (lf 66528305913909) (lf 1080971125435793466)) (node (node (lf 1532059) (lf 9150666019036560490540) (lf 1532059) (lf 1532059)) (node (lf 16174948553) (lf 8707628891700623392780) (lf 16174948553) (lf 16174948553)) (lf 8523817073) (lf 6862900443329807499280)) (node (node (lf 12819243151) (lf 837769594571014198) (lf 12819243151) (lf 12819243151)) (node (lf 2056395) (lf 8707655926492527198244) (lf 2056395) (lf 2056395)) (lf 3293509) (lf 1143993478646038544)) (node (node (lf 16845856939) (lf 9150485886046581620800) (lf 16845856939) (lf 16845856939)) (lf 16712016101) (lf 878301992559493136) (lf 9150485864056349065240))) (node (node (node (lf 43432789811215) (lf 8855392005370522796062) (lf 43432789811215) (lf 43432789811215)) (node (lf 1663051) (lf 116010289201200) (lf 1663051) (lf 1663051)) (lf 7986896951) (lf 105564056027200)) (node (node (lf 855771900802187414) (lf 900822184887795764) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1098997070630109380) (lf 9002749779680795328532) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3408145) (lf 900799095143563280)) (node (node (lf 63225878454323) (lf 9371864823832450269238) (lf 63225878454323) (lf 63225878454323)) (node (lf 843877) (lf 9003074054247129382960) (lf 843877) (lf 843877)) (lf 3539279) (lf 7379472332187444281368)) (node (node (lf 106115691405471) (lf 954868682440998976) (lf 106115691405471) (lf 106115691405471)) (lf 68727060930605) (lf 878301993096364056) (lf 954846692208443416)))) (node (node (node (node (lf 1597575) (lf 900806791724957726) (lf 1597575) (lf 1597575)) (node (lf 1441187619047669808) (lf 9371900862525073948744) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 140203773485263) (lf 1080953531370700830)) (node (node (lf 46730922074117) (lf 7084387488397454164012) (lf 46730922074117) (lf 46730922074117)) (node (lf 100948774286038799349235726) (lf 1062937482117349384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1121531563521933496) (lf 1117005970372755534)) (node (node (lf 56628540137479) (lf 109959484866612) (lf 56628540137479) (lf 56628540137479)) (node (lf 1108004269683425430) (lf 1098971778305130538) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3260709) (lf 7379562399781945344016)) (node (node (lf 93696104730989123407757334) (lf 864793391358541882) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16443580645) (lf 3309923) (lf 7527091320773662916632))) (node (node (node (lf 11074183301) (lf 819742001921966110) (lf 11074183301) (lf 11074183301)) (node (lf 8412670172896167502018) (lf 9372026965513663807564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132507191877809) (lf 136352529055796)) (node (node (lf 1253401) (lf 8855355984270085161004) (lf 1253401) (lf 1253401)) (node (lf 62127843434513) (lf 882793497290637324) (lf 62127843434513) (lf 62127843434513)) (lf 2089087) (lf 6862873421732043227152)) (node (node (lf 26941055131685) (lf 1144030862041055284) (lf 26941055131685) (lf 26941055131685)) (node (lf 778333) (lf 1098982773421408318) (lf 778333) (lf 778333)) (lf 3391803) (lf 8855364976076177129488)) (node (node (lf 12953526425) (lf 954865383906115642) (lf 12953526425) (lf 12953526425)) (lf 66527500755017) (lf 3187075) (lf 7379562404179991855128))) (node (node (node (lf 5033287691) (lf 7822320294045380313118) (lf 5033287691) (lf 5033287691)) (node (lf 57729259986953) (lf 9372026969911710318676) (lf 57729259986953) (lf 57729259986953)) (lf 136905641320661) (lf 1144021520219095098)) (node (node (lf 1269901) (lf 9372062976718496792620) (lf 1269901) (lf 1269901)) (node (lf 696403) (lf 8707745985290935238668) (lf 696403) (lf 696403)) (lf 8389599297) (lf 8855148803294062952464)) (node (node (lf 35737416605713) (lf 8855301946572114755638) (lf 35737416605713) (lf 35737416605713)) (node (lf 6241820749) (lf 8707691955289546227748) (lf 6241820749) (lf 6241820749)) (lf 3424585) (lf 6862900447727854010392)) (node (node (lf 12886425772) (lf 7822338327135587500096) (lf 12886425772) (lf 12886425772)) (lf 16712016073) (lf 918841536031588368) (lf 7822338305145354944536))) (node (node (node (lf 9346855575561) (lf 9150666011339979096094) (lf 9346855575561) (lf 9346855575561)) (node (lf 5302214667) (lf 1098979471933562936) (lf 5302214667) (lf 5302214667)) (lf 16712130791) (lf 918844288233209928)) (node (node (lf 1319071) (lf 1116994970222805044) (lf 1319071) (lf 1319071)) (node (lf 729171) (lf 9002839851673342902292) (lf 729171) (lf 729171)) (lf 3178773) (lf 1080943082922737680)) (node (node (lf 1089973376620322978) (lf 9371873831031705026614) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990885) (lf 9002893911361545863218) (lf 1990885) (lf 1990885)) (lf 3473749) (lf 9150359763266782461976)) (node (node (lf 12953575583) (lf 9372026958916594040896) (lf 12953575583) (lf 12953575583)) (lf 132507057873101) (lf 918823944382414872) (lf 9372026936926361485336)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080950779504132126) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953526449) (lf 1117002667073142856) (lf 12953526449) (lf 12953526449)) (lf 17114718415) (lf 107212987924510)) (node (node (lf 10182981059645284720644) (lf 7379562415175108132908) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 131405666967695) (lf 8707664918298619166728) (lf 131405666967695) (lf 131405666967695)) (lf 2056315) (lf 1080980471888609364)) (node (node (lf 12416508041) (lf 1080976068271767604) (lf 12416508041) (lf 12416508041)) (node (lf 5973385241) (lf 936845490254381104) (lf 5973385241) (lf 5973385241)) (lf 3162411) (lf 8855301925681393827856)) (node (node (lf 31339772813337) (lf 9150485882748046737466) (lf 31339772813337) (lf 31339772813337)) (lf 15906676901) (lf 3342697) (lf 9150404799263056248856))) (node (node (node (lf 9597689991) (lf 8855274911780210950174) (lf 9597689991) (lf 9597689991)) (node (lf 8412670172895966150788) (lf 8855392031758801862734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1085498367650955440) (lf 900827140072210486)) (node (node (lf 84628054252196339615170568) (lf 8855364991469339918380) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62127843385361) (lf 1071944681640542220) (lf 62127843385361) (lf 62127843385361)) (lf 140204511772910) (lf 7600743184681767469072)) (node (node (lf 59926403964965) (lf 136347764326452) (lf 59926403964965) (lf 59926403964965)) (node (lf 680011) (lf 1062977066146562152) (lf 680011) (lf 680011)) (lf 3350935) (lf 9150539902853831098384)) (node (node (lf 1531963) (lf 9372026955618059157562) (lf 1531963) (lf 1531963)) (lf 13282196226605860044872) (lf 3416479) (lf 8855301930079440338968))) (node (node (node (lf 10403045515) (lf 9371846796239801221150) (lf 10403045515) (lf 10403045515)) (node (lf 99135754527527676485877768) (lf 1117024657305698416) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136355885498580) (lf 918841539252813888)) (node (node (lf 87971266199692) (lf 918834384642424884) (lf 87971266199692) (lf 87971266199692)) (node (lf 1728659) (lf 1098966279539032078) (lf 1728659) (lf 1728659)) (lf 3195139) (lf 774698304234946576)) (node (node (lf 1974449) (lf 7822320307239519846454) (lf 1974449) (lf 1974449)) (node (lf 1040479) (lf 7231916403891613597738) (lf 1040479) (lf 1040479)) (lf 3391821) (lf 7600770210677578252312)) (node (node (lf 69823350956091) (lf 9371864829330008408128) (lf 69823350956091) (lf 69823350956091)) (lf 16040960235) (lf 1080953530431176720) (lf 9371864807339775852568))) (node (node (node (lf 44531361882121) (lf 9372062969021915398174) (lf 44531361882121) (lf 44531361882121)) (node (lf 100344827939109294114947140) (lf 6272523563778688778248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114783927) (lf 109964250021960)) (node (node (lf 1319057) (lf 918839882200645684) (lf 1319057) (lf 1319057)) (node (lf 680007) (lf 801730904363253796) (lf 680007) (lf 680007)) (lf 3375385) (lf 7084369458605781860368)) (node (node (lf 29140480991253) (lf 9371900852629469298742) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990891) (lf 9002893917958615629886) (lf 1990891) (lf 1990891)) (lf 3408215) (lf 837753097467363352)) (node (node (lf 105015911309471) (lf 7822338331533634011208) (lf 105015911309471) (lf 105015911309471)) (lf 1080994218401956012) (lf 1116982327987077144) (lf 6715389548831227346974))))) (node (node (node (node (node (lf 1138821) (lf 8855211861385427648542) (lf 1138821) (lf 1138821)) (node (lf 17114325175) (lf 8855365006862502707272) (lf 17114325175) (lf 17114325175)) (lf 13503584177088541573222) (lf 1144021517937393688)) (node (node (lf 10035389090457605734408) (lf 94566321913900) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 114912724082885) (lf 8707529810309797806088) (lf 114912724082885) (lf 114912724082885)) (lf 8121131113) (lf 1080976073842098252)) (node (node (lf 352291) (lf 105561438289972) (lf 352291) (lf 352291)) (node (lf 103367511432038938879508502) (lf 1071946882005975076) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3522841) (lf 9371765723749927010320)) (node (node (lf 64324987297813) (lf 9372062982216054931510) (lf 64324987297813) (lf 64324987297813)) (lf 7852597349) (lf 3359067) (lf 954846689523826712))) (node (node (node (lf 4630683653) (lf 7084369466302363254814) (lf 4630683653) (lf 4630683653)) (node (lf 1663171) (lf 9371873843126332932172) (lf 1663171) (lf 1663171)) (lf 7584194665) (lf 107213927448620)) (node (node (lf 3691241495) (lf 9150449846254446313516) (lf 3691241495) (lf 3691241495)) (node (lf 1071970524325265550) (lf 720654015100207116) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 17114816755) (lf 131954482577520)) (node (node (lf 1044931881714614408) (lf 1080977167783411764) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14564368585) (lf 855781796473192498) (lf 14564368585) (lf 14564368585)) (lf 3506485) (lf 900799098633388048)) (node (node (lf 35737953542169) (lf 918836586887086138) (lf 35737953542169) (lf 35737953542169)) (lf 16040927463) (lf 3309941) (lf 7527109335172172431384))) (node (node (node (lf 40133852209159) (lf 7600923336363444011038) (lf 40133852209159) (lf 40133852209159)) (node (lf 6912794631) (lf 1080977168588996686) (lf 6912794631) (lf 6912794631)) (lf 2007157) (lf 878307492936286266)) (node (node (lf 1302683) (lf 9150539918246993887276) (lf 1302683) (lf 1302683)) (node (lf 14027432137) (lf 8707601870102859120652) (lf 14027432137) (lf 14027432137)) (lf 8523849849) (lf 9371630615761105649680)) (node (node (lf 59926403915789) (lf 7600896327959819272246) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825608356753915930) (lf 8707628904894762926116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178821) (lf 9372026932528314974224)) (node (node (lf 12819325107) (lf 7600959383852160712768) (lf 12819325107) (lf 12819325107)) (lf 16712016103) (lf 3539327) (lf 7600959361861928157208))) (node (node (node (lf 13758734477) (lf 9371864810638310735902) (lf 13758734477) (lf 13758734477)) (node (lf 8560262142083443769540) (lf 1098959680724262932) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8523817079) (lf 1080971125838446656)) (node (node (lf 10551960982613777367054) (lf 100063880069172) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 102762974726248130400632852) (lf 1062937482922655764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3350935) (lf 9371720687753653223440)) (node (node (lf 16174817457) (lf 8855355989767643299894) (lf 16174817457) (lf 16174817457)) (node (lf 1769632) (lf 9003074050948594499626) (lf 1769632) (lf 1769632)) (lf 3408207) (lf 9371657641756916432920)) (node (node (lf 69823216705591) (lf 9371873836529263165504) (lf 69823216705591) (lf 69823216705591)) (lf 15772246187) (lf 107212048400400) (lf 9371873814539030609944)))) (node (node (node (node (lf 1138823) (lf 819741997224329246) (lf 1138823) (lf 1138823)) (node (lf 4362592313) (lf 8855392028460266979400) (lf 4362592313) (lf 4362592313)) (lf 140203907735759) (lf 878307491057238046)) (node (node (lf 1220629) (lf 9150404810258172526636) (lf 1220629) (lf 1220629)) (node (lf 1062963875027648652) (lf 801728703729385480) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 113643491687329514818043960) (lf 954876383787122766)) (node (node (lf 1466531) (lf 954873077803057204) (lf 1466531) (lf 1466531)) (node (lf 1777815) (lf 882798996190953514) (lf 1777815) (lf 1777815)) (lf 3473695) (lf 9150422809263519252496)) (node (node (lf 93694038668630720082395158) (lf 7822284280641524072506) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7852564549) (lf 3318163) (lf 1143997876691959832))) (node (node (node (lf 13221568645) (lf 7822239229252087496734) (lf 13221568645) (lf 13221568645)) (node (lf 97926681115941660810297348) (lf 9371900864724097204300) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132507192107217) (lf 113262784528436)) (node (node (lf 10671546503) (lf 9150485875051465343020) (lf 10671546503) (lf 10671546503)) (node (lf 44535523155985) (lf 792721504743063564) (lf 44535523155985) (lf 44535523155985)) (lf 1144052310303654074) (lf 139651063988348)) (node (node (lf 10994736881380117200906) (lf 1080980466318344244) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1777817) (lf 1044936279357980728) (lf 1777817) (lf 1777817)) (lf 3424567) (lf 918813497142902800)) (node (node (lf 12953526455) (lf 927843786141843514) (lf 12953526455) (lf 12953526455)) (lf 15503777959) (lf 3449251) (lf 9150422813661565763608))) (node (node (node (lf 7379382255801213173892) (lf 864777998195752990) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 44535120453701) (lf 1144027563506499662) (lf 44535120453701) (lf 44535120453701)) (lf 68727329169461) (lf 1116999922454822970)) (node (node (lf 12550660251) (lf 1080958476891324460) (lf 12550660251) (lf 12550660251)) (node (lf 14027399313) (lf 6789194529629104635916) (lf 14027399313) (lf 14027399313)) (lf 8523817025) (lf 7084261372214724771856)) (node (node (lf 12819193999) (lf 7379562420672666271798) (lf 12819193999) (lf 12819193999)) (node (lf 1663131) (lf 9002803831672416895012) (lf 1663131) (lf 1663131)) (lf 3342661) (lf 6346391613663047041048)) (node (node (lf 1581243) (lf 900825486912454720) (lf 1581243) (lf 1581243)) (lf 136905372803273) (lf 878304191582781456) (lf 900803496679899160))) (node (node (node (lf 10671497359) (lf 9150539910550412492830) (lf 10671497359) (lf 10671497359)) (node (lf 5302231115) (lf 129756533358700) (lf 5302231115) (lf 5302231115)) (lf 8523800631) (lf 105561438314560)) (node (node (lf 855771900802154638) (lf 927843783054671924) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 972894631594852500) (lf 9002803822876323872788) (lf 972894631594852500) (lf 972894631594852500)) (lf 3440913) (lf 918813493921480720)) (node (node (lf 92487031301390908245950482) (lf 8855364996966898057270) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 106994141370981130044981282) (lf 9002839868166017318962) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375445) (lf 7527046284777389129752)) (node (node (lf 140200686117051) (lf 9371900858127027437632) (lf 140200686117051) (lf 140200686117051)) (lf 62129722466349) (lf 878304192119652376) (lf 9371900836136794882072)))) (node (node (node (node (lf 1204363) (lf 918821190502875166) (lf 1204363) (lf 1204363)) (node (lf 12953575609) (lf 9150666034429723279432) (lf 12953575609) (lf 12953575609)) (lf 17114718443) (lf 1080971123556745246)) (node (node (lf 46732801155093) (lf 8855274919476792344620) (lf 46732801155093) (lf 46732801155093)) (node (lf 100949364644900102929465358) (lf 1098966279136378888) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1121531563521802424) (lf 113260637421646)) (node (node (lf 1324114368157466630) (lf 1144024264971190324) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1777753) (lf 801737501433020464) (lf 1777753) (lf 1777753)) (lf 3309861) (lf 7527136352371890192400)) (node (node (lf 9076653869361651826838) (lf 9371810782835944980538) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638241477) (lf 3178857) (lf 7600878297068635340824))) (node (node (node (lf 13221666949) (lf 7084387480700872769566) (lf 13221666949) (lf 13221666949)) (node (lf 7822338331541218279556) (lf 1117004866096398412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507057856721) (lf 10939760692)) (node (node (lf 10330428896601853558792) (lf 9150503889449974857772) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 62127843418185) (lf 936836692819181580) (lf 62127843418185) (lf 62127843418185)) (lf 8523800687) (lf 7084234350616960499728)) (node (node (lf 26941055131661) (lf 1117024657037197364) (lf 26941055131661) (lf 26941055131661)) (node (lf 761931) (lf 1044942876427747396) (lf 761931) (lf 761931)) (lf 3440955) (lf 927820696397660176)) (node (node (lf 16711688377) (lf 9371900854828492554298) (lf 16711688377) (lf 16711688377)) (lf 66528037642313) (lf 3219847) (lf 7527136356769936703512))) (node (node (node (lf 9597722763) (lf 8855337962174994251806) (lf 9597722763) (lf 9597722763)) (node (lf 57729259970569) (lf 1117009264142909524) (lf 57729259970569) (lf 57729259970569)) (lf 136905641205973) (lf 900825489529700416)) (node (node (lf 1319061) (lf 1144008871808827436) (lf 1319061) (lf 1319061)) (node (lf 1745107) (lf 738678309348737038) (lf 1745107) (lf 1745107)) (lf 8389533761) (lf 9150296708473952649232)) (node (node (lf 62125695672337) (lf 9150449851752004452406) (lf 62125695672337) (lf 62125695672337)) (node (lf 8389369941) (lf 9002839860469435924516) (lf 8389369941) (lf 8389369941)) (lf 3457353) (lf 7084261376612771282968)) (node (node (lf 1564735) (lf 8855355995265201438784) (lf 1564735) (lf 1564735)) (lf 9150666052579048063176) (lf 954852740864573456) (lf 8855355973274968883224))) (node (node (node (lf 26939175854089) (lf 1080950780309930014) (lf 26939175854089) (lf 26939175854089)) (node (lf 13893214411) (lf 1062965523690389572) (lf 13893214411) (lf 13893214411)) (lf 16712130743) (lf 1080973872671359048)) (node (node (lf 10805829777) (lf 102262903357492) (lf 10805829777) (lf 10805829777)) (node (lf 778329) (lf 8707745989688981749780) (lf 778329) (lf 778329)) (lf 3277077) (lf 1116971880478572560)) (node (node (lf 1089973376418857106) (lf 8855392018564662329398) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1876163) (lf 9002893914660080746552) (lf 1876163) (lf 1876163)) (lf 3490133) (lf 774702707113295896)) (node (node (lf 17114341567) (lf 1116998269026631744) (lf 17114341567) (lf 17114341567)) (lf 132507057823949) (lf 1080953530968047640) (lf 1116976278794076184)))) (node (node (node (node (lf 1089541) (lf 1116979577059967006) (lf 1089541) (lf 1089541)) (node (lf 869299194036617376) (lf 9372062992111659581512) (lf 869299194036617376) (lf 869299194036617376)) (lf 9372026984762366017742) (lf 1144021518340046878)) (node (node (lf 954846693886673028) (lf 7527136367765052981292) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 131405532717199) (lf 9002812823478508863496) (lf 131405532717199) (lf 131405532717199)) (lf 8523849851) (lf 1117009268907638868)) (node (node (lf 15637717129) (lf 1117004865827602484) (lf 15637717129) (lf 15637717129)) (node (lf 8120901705) (lf 1044931881311469616) (lf 8120901705) (lf 8120901705)) (lf 3244331) (lf 9150449830861283524624)) (node (node (lf 66524279136309) (lf 900822188377571386) (lf 66524279136309) (lf 66524279136309)) (lf 16443547845) (lf 3162479) (lf 819738703387082776))) (node (node (node (lf 13355835527) (lf 837756400431480862) (lf 13355835527) (lf 13355835527)) (node (lf 1630279) (lf 9150539936938691559502) (lf 1630279) (lf 1630279)) (lf 7852679219) (lf 918841538581725238)) (node (node (lf 10330573028832560988168) (lf 9150512896649229615148) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 14027448525) (lf 1098966279404814348) (lf 14027448525) (lf 14027448525)) (lf 140204511772862) (lf 7822104113566684741648)) (node (node (lf 59926403964941) (lf 1144050653250650164) (lf 59926403964941) (lf 59926403964941)) (node (lf 679963) (lf 1099005863165591656) (lf 679963) (lf 679963)) (lf 3375425) (lf 954842294161932304)) (node (node (lf 34638576115755) (lf 1116994970491748410) (lf 34638576115755) (lf 34638576115755)) (lf 13282196226605860028488) (lf 3441021) (lf 9150449835259330035736))) (node (node (node (lf 13624270987) (lf 7822338308443889827870) (lf 13624270987) (lf 13624270987)) (node (lf 99135754527527676485861384) (lf 9372063014101892137072) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1117027414004498644) (lf 927847087293972544)) (node (node (lf 1302559) (lf 927841584031383604) (lf 1302559) (lf 1302559)) (node (lf 1744981) (lf 7674728318260832927758) (lf 1744981) (lf 1744981)) (lf 3252619) (lf 7084324422609508073488)) (node (node (lf 12953460881) (lf 8855337975369133785142) (lf 12953460881) (lf 12953460881)) (node (lf 778271) (lf 8707655929791062081578) (lf 778271) (lf 778271)) (lf 3457357) (lf 7822131139562495524888)) (node (node (lf 35738356211743) (lf 7822347334334842257472) (lf 35738356211743) (lf 35738356211743)) (lf 16846266603) (lf 1080943082922860560) (lf 7822347312344609701912))) (node (node (node (lf 44533509398537) (lf 1144001175227432990) (lf 44533509398537) (lf 44533509398537)) (node (lf 100344237589254090412032012) (lf 6493884492663606050824) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2039929) (lf 1144024269602144328)) (node (node (lf 1581217) (lf 927847081589604404) (lf 1581217) (lf 1581217)) (node (lf 679959) (lf 882795697656070180) (lf 679959) (lf 679959)) (lf 3408153) (lf 7822239221555506102288)) (node (node (lf 64324987412501) (lf 9150666024534118629430) (lf 64324987412501) (lf 64324987412501)) (node (lf 1925315) (lf 8707908145663846449220) (lf 1925315) (lf 1925315)) (lf 3424599) (lf 864774695634239512)) (node (node (lf 140200551866551) (lf 9150503904843137646664) (lf 140200551866551) (lf 140200551866551)) (lf 1067481769849749676) (lf 1116976278525206552) (lf 7084324430306089467934))))) (node (node (node (node (node (lf 1204357) (lf 9150359766565317345310) (lf 1204357) (lf 1204357)) (node (lf 140200551833759) (lf 9150512912042392404040) (lf 140200551833759) (lf 140200551833759)) (lf 13503521126143666995278) (lf 89620801290270)) (node (node (lf 6493974569610265067656) (lf 1144008871808237612) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 936861435992506508) (lf 738678308946083848) (lf 936861435992506508) (lf 936861435992506508)) (lf 8121131097) (lf 1117004870861127756)) (node (node (lf 417827) (lf 1144019866924613684) (lf 417827) (lf 417827)) (node (lf 1777875) (lf 1098968479770247204) (lf 1777875) (lf 1777875)) (lf 3359007) (lf 7084387473004291375120)) (node (node (lf 11363716797751741530148) (lf 1144014369366966326) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 7047258181) (lf 3391835) (lf 1080947480969248792))) (node (node (node (lf 9463472261) (lf 7379517371482252951582) (lf 9463472261) (lf 9463472261)) (node (lf 1613893) (lf 8855392030659290234956) (lf 1613893) (lf 1613893)) (lf 7584194609) (lf 105564055535668)) (node (node (lf 3691175943) (lf 864785694777147436) (lf 3691175943) (lf 3691175943)) (node (lf 1712209) (lf 720657313635139596) (lf 1712209) (lf 1712209)) (lf 17114816747) (lf 1144046259834699888)) (node (node (lf 1044936280432214152) (lf 1117005965339246644) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 16711885013) (lf 1062947379332612146) (lf 16711885013) (lf 16711885013)) (lf 3522869) (lf 9371846788543219826704)) (node (node (lf 66524816023605) (lf 9371864826031473524794) (lf 66524816023605) (lf 66524816023605)) (lf 15638257863) (lf 3342709) (lf 7600896311467144855576))) (node (node (node (lf 40133852209157) (lf 7822284265248361283614) (lf 40133852209157) (lf 40133852209157)) (node (lf 15503843527) (lf 9372026966613175435342) (lf 15503843527) (lf 15503843527)) (lf 68727597867093) (lf 900827140340645946)) (node (node (lf 1269907) (lf 954857687324721196) (lf 1269907) (lf 1269907)) (node (lf 16174948557) (lf 6494019602851450667020) (lf 16174948557) (lf 16174948557)) (lf 8523849841) (lf 711647909451644944)) (node (node (lf 130303739076749) (lf 7822257256844736544822) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728715) (lf 9002776810074652622884) (lf 1728715) (lf 1728715)) (lf 3195205) (lf 1116971880747565072)) (node (node (lf 12819325099) (lf 7822320312737077985344) (lf 12819325099) (lf 12819325099)) (lf 136905372803301) (lf 89619861766160) (lf 7822320290746845429784))) (node (node (node (lf 7527046280383705464964) (lf 8855364983772758523934) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7969930299079227113608) (lf 116009483894820) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8121147495) (lf 1116999922857476160)) (node (node (lf 86441664369572064459407374) (lf 1144014369366392884) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 102762974708232082422267924) (lf 1098966279941685268) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3547567) (lf 837748699420852240)) (node (node (lf 32439284441139) (lf 9150503894947532996662) (lf 32439284441139) (lf 32439284441139)) (node (lf 1704096) (lf 8707746005082144538672) (lf 1704096) (lf 1704096)) (lf 3440975) (lf 6715389545532692463640)) (node (node (lf 69823216705567) (lf 8855392024062220468288) (lf 69823216705567) (lf 69823216705567)) (lf 1941613) (lf 1144021517400522768) (lf 8855392002071987912728)))) (node (node (node (node (lf 1204359) (lf 837756396002246686) (lf 1204359) (lf 1204359)) (node (lf 4362592305) (lf 9150539933640156676168) (lf 4362592305) (lf 4362592305)) (lf 17114734831) (lf 918841536971112478)) (node (node (lf 46730922074131) (lf 819749698503360556) (lf 46730922074131) (lf 46730922074131)) (node (lf 1695823) (lf 828750301493657608) (lf 1695823) (lf 1695823)) (lf 136905775554745) (lf 1080977171206242382)) (node (node (lf 10773348927598900822020) (lf 1080973869248479284) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728663) (lf 1044928582776586282) (lf 1728663) (lf 1728663)) (lf 3490079) (lf 837748703850086416)) (node (node (lf 93696104730989123407855654) (lf 8855301948771138011194) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7852564517) (lf 3514795) (lf 6863008534118911098904))) (node (node (node (lf 11074117765) (lf 8855256897381701435422) (lf 11074117765) (lf 11074117765)) (node (lf 97926681115943859833552900) (lf 9150666036628746534988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 132507192107185) (lf 116561319460916)) (node (node (lf 12282224791) (lf 900814491796176940) (lf 12282224791) (lf 12282224791)) (node (lf 62127843434569) (lf 828750301762093068) (lf 62127843434569) (lf 62127843434569)) (lf 8389566573) (lf 5829855753602429288464)) (node (node (lf 8633913990596238000266) (lf 1117009263874179124) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16711885001) (lf 1098979474886524984) (lf 16711885001) (lf 16711885001)) (lf 3506487) (lf 9371864802941729341456)) (node (node (lf 12416639129) (lf 8855392020763685584954) (lf 12416639129) (lf 12416639129)) (lf 9076870068535266164902) (lf 3506553) (lf 837753101896597528))) (node (node (node (lf 1138699) (lf 9371810767442782191646) (lf 1138699) (lf 1138699)) (node (lf 57729259987013) (lf 9150666041026793046100) (lf 57729259987013) (lf 57729259987013)) (lf 112434528969722038816768052) (lf 102265521143866)) (node (node (lf 10805797005) (lf 9372026947921477763116) (lf 10805797005) (lf 10805797005)) (node (lf 16174948497) (lf 8707655913298387664908) (lf 16174948497) (lf 16174948497)) (lf 8523751489) (lf 7526983229984559317008)) (node (node (lf 855780697633505422) (lf 7600923349557583544374) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 2056347) (lf 6789203550022498926628) (lf 2056347) (lf 2056347)) (lf 3375433) (lf 711652307498156056)) (node (node (lf 1532077) (lf 9371846814931498893376) (lf 1532077) (lf 1532077)) (lf 16712081641) (lf 864780748316999696) (lf 9371846792941266337816))) (node (node (node (lf 7600770206283894702214) (lf 954849990743326750) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 5167996939) (lf 1098976173398581298) (lf 5167996939) (lf 5167996939)) (lf 7986798647) (lf 107215269625920)) (node (node (lf 855771350710796430) (lf 954865381221548084) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1098997070630109332) (lf 6789203541226405904404) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3457297) (lf 927820693310439440)) (node (node (lf 92487031319405306755432466) (lf 9150512902146787754038) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1892581) (lf 8707718984583891894322) (lf 1892581) (lf 1892581)) (lf 3391829) (lf 7600833261072361553944)) (node (node (lf 106115691372703) (lf 9150666030031676768320) (lf 106115691372703) (lf 106115691372703)) (lf 59930162339885) (lf 864780748853870616) (lf 9150666008041444212760)))) (node (node (node (node (lf 1597579) (lf 927828389891833886) (lf 1597579) (lf 1597579)) (node (lf 12953575601) (lf 1080973870054113352) (lf 12953575601) (lf 12953575601)) (lf 140203773452495) (lf 1116999920575774750)) (node (node (lf 46732801122309) (lf 9150422824656682041388) (lf 46732801122309) (lf 46732801122309)) (node (lf 100949364644900102929432590) (lf 8707601867903835865096) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1121531562716496056) (lf 113262784905294)) (node (node (lf 1499303) (lf 927853678659469364) (lf 1499303) (lf 1499303)) (node (lf 5973385289) (lf 828759099197292592) (lf 5973385289) (lf 5973385289)) (lf 3211559) (lf 7600923328666862616592)) (node (node (lf 1515577) (lf 7822320309438543102010) (lf 1515577) (lf 1515577)) (lf 16443613413) (lf 3211625) (lf 7822239225953552613400))) (node (node (node (lf 13221798021) (lf 7379535385880762466334) (lf 13221798021) (lf 13221798021)) (node (lf 8412634141899923931268) (lf 9372062994310682837068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507057660081) (lf 13087244340)) (node (node (lf 10330573011789929414664) (lf 918828890305691692) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 44535388905489) (lf 1044923083876270092) (lf 44535388905489) (lf 44535388905489)) (lf 8523735103) (lf 7379382255796850196496)) (node (node (lf 59926672416811) (lf 131949717749812) (lf 59926672416811) (lf 59926672416811)) (node (lf 1007709) (lf 1062957274937262148) (lf 1007709) (lf 1007709)) (lf 3506491) (lf 9371873810140984098832)) (node (node (lf 16711622809) (lf 9150666026733141884986) (lf 16711622809) (lf 16711622809)) (lf 13282196226605860044900) (lf 3375485) (lf 7600923333064909127704))) (node (node (node (lf 10403029131) (lf 9150485867354883948574) (lf 10403029131) (lf 10403029131)) (node (lf 99135754527527676485877828) (lf 9372062998708729348180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1117027414004498644) (lf 900827140743299136)) (node (node (lf 1319053) (lf 864791188308672564) (lf 1319053) (lf 1319053)) (node (lf 1728707) (lf 792721504877281294) (lf 1728707) (lf 1728707)) (lf 8121098305) (lf 711647914283483152)) (node (node (lf 62126769446929) (lf 864791192335286326) (lf 62126769446929) (lf 62126769446929)) (node (lf 8389369933) (lf 9003074047650059616292) (lf 8389369933) (lf 8389369933)) (lf 3539273) (lf 7379409281792660979736)) (node (node (lf 35738356244535) (lf 9150503900445091135552) (lf 35738356244535) (lf 35738356244535)) (lf 7315742795) (lf 954870333050617872) (lf 9150503878454858579992))) (node (node (node (lf 44533509398543) (lf 9372026940224896368670) (lf 44533509398543) (lf 44533509398543)) (node (lf 8634004080183119200394) (lf 720652915320127496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17114783987) (lf 1080973874818842696)) (node (node (lf 1319065) (lf 1144016568389681204) (lf 1319065) (lf 1319065)) (node (lf 974937) (lf 765702107344224292) (lf 974937) (lf 974937)) (lf 3293461) (lf 79173159125008)) (node (node (lf 31339638579237) (lf 9150539923744552026166) (lf 31339638579237) (lf 31339638579237)) (node (lf 1990887) (lf 9003074058645175894072) (lf 1990887) (lf 1990887)) (lf 3539285) (lf 9371720692151699734552)) (node (node (lf 140200686117023) (lf 9372062987713613070400) (lf 140200686117023) (lf 140200686117023)) (lf 132507057627309) (lf 1080971123154092056) (lf 9372062965723380514840)))) (node (node (node (node (lf 1409359877) (lf 86869740519454) (lf 1409359877) (lf 1409359877)) (node (lf 565315) (lf 1144024264971616328) (lf 565315) (lf 565315)) (lf 1974385) (lf 1080958479508570156)) (node (node (lf 1237015) (lf 7600923344060025405484) (lf 1237015) (lf 1237015)) (node (lf 131405532684431) (lf 7231952413996934955016) (lf 131405532684431) (lf 131405532684431)) (lf 8389615675) (lf 116561319788628)) (node (node (lf 12416589961) (lf 112158508154932) (lf 12416589961) (lf 12416589961)) (node (lf 5973286937) (lf 1062946279820984368) (lf 5973286937) (lf 5973286937)) (lf 3162419) (lf 864770301614358544)) (node (node (lf 35737953558553) (lf 9371846811632964010042) (lf 35737953558553) (lf 35737953558553)) (lf 16443547813) (lf 3285391) (lf 9371765728147973521432))) (node (node (node (lf 13356032135) (lf 9371783745845017919518) (lf 13356032135) (lf 13356032135)) (node (lf 5302198343) (lf 954876379022393422) (lf 5302198343) (lf 5302198343)) (lf 16443662515) (lf 1080963977066709046)) (node (node (lf 10330573028832560971784) (lf 927836089560449068) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 14027448521) (lf 6272631652368769122316) (lf 14027448521) (lf 14027448521)) (lf 140204511707326) (lf 8855121781696298680336)) (node (node (lf 26941055082509) (lf 139646433460276) (lf 26941055082509) (lf 26941055082509)) (node (lf 1007691) (lf 1099008062188847212) (lf 1007691) (lf 1007691)) (lf 3440961) (lf 9371900831738748370960)) (node (node (lf 11584834533905444192282) (lf 9372062984415078187066) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 136905372803303) (lf 3506557) (lf 864774699660869656))) (node (node (node (lf 13624500363) (lf 8855355976573503766558) (lf 13624500363) (lf 13624500363)) (node (lf 114912455614661) (lf 1144046255204171888) (lf 114912455614661) (lf 114912455614661)) (lf 134706416615636) (lf 927848738507571264)) (node (node (lf 10551960965571011592206) (lf 954863182198259764) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 64327135043605) (lf 738678309751390228) (lf 64327135043605) (lf 64327135043605)) (lf 3293443) (lf 8855211853688846254096)) (node (node (lf 16174817457) (lf 9150485880549023481910) (lf 16174817457) (lf 16174817457)) (node (lf 14564335777) (lf 9002803834970951778346) (lf 14564335777) (lf 14564335777)) (lf 3490125) (lf 8855148807692109463576)) (node (node (lf 69823350956087) (lf 8855365002464456196160) (lf 69823350956087) (lf 69823350956087)) (lf 15906726091) (lf 1080971122617221136) (lf 8855364980474223640600))) (node (node (node (lf 10035389073414974177288) (lf 864785690750517292) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 100344827885064449117683724) (lf 8707493781512778776584) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8121147497) (lf 954875282128011340)) (node (node (lf 12953329809) (lf 954868679756480564) (lf 12953329809) (lf 12953329809)) (node (lf 974919) (lf 936838893184614436) (lf 974919) (lf 974919)) (lf 3424537) (lf 8855256889685120040976)) (node (node (lf 31339638464533) (lf 1080963974449463350) (lf 31339638464533) (lf 31339638464533)) (lf 1990851) (lf 3473751) (lf 900803493190074392)) (node (node (lf 17114325179) (lf 918844283468480584) (lf 17114325179) (lf 17114325179)) (lf 1080994217999302828) (lf 1116999920173121560) (lf 7379472335485979164702))))))
set_option maxRecDepth 524288 in
private def p18994 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd825c0c22905c609ec2e1c55d0ae516ee25d829906a116d61a9822918120b8a2d9c59f0b5a0b3c60d45ad865605c2055c0ab00350da619483688b430e7411b446184ea0a8222dc46106e6116a2cfc0fb06cd16761a082928b0b15e42b644df89be16122cdcb7f016d164e19183608b2300dc1d081108b1f09b4148458b96fe0b8a2c4c029005a09da118c23105d50aae15583e904f60a442b185588a870d6460943ff871a0ffa283c35d0a0d12e60cc833282070c6c5c0405182060142071c35d01c505b6083816c82df041c0b7411582060452096c105025908b610f822c85cf0b4c173429386b20a4a172c2d305c90b8616982e081cf0d7407340df86ba037a072c35d01c90a5e1ad84b8852b0d6414b429186b20a42087c35905290406080810e8a73150c29c45278a86149a2c1c58f0b05138e2c784e289b716d426d45478b6a151a2aec5a10ab913be2d084ee8af716b42bd45238b5a148a2bfc5bb0afd156e2dd855a8b03170c2c045318b8614c229dc53b0b35153629d854c89eb167c27a436d8b660db226cc5b309b1161e2d9859c86db16441b645858b260db21a2c58b0689160e2c483448b0316141a2457f8b0e0d12182c57f060915f62c183048af715f418244e38b020c12221c57b060900062718000887f0294070c35d01c103fe07f8bdc821b03c45e8408b821a022a117c025045d0bc6086843e8467088411942d985b2110a176c2d505e109de16a82ec8493089413b4235844208d211bc221046d04be11182488217042c0974175821a05d20b9c10d02e530361948c0c83df03c40f74b8b86522e2a60fc27508220a8260ec0fb17b9306e45288a309a2229a60cc0f3017a02843fe4c17892211140cb856f012a21fa60ac23f04520962609c0df06820a4a007c00f013930466038258980b02546024c0f88e2131c4544c0d858a0d8a2afc5bf0b1e157a605c5750b7d2ece11f8b9104b22ecc2ad4c09976e095a601c35d01420382600cc011806234a2a9c5ad0aa515061098bf30179143e28785410425168e10385a2980f158c2a742e385a60b8a602c44b0add300e26b88ce9803133426788ca97ff08fc12d4bfd847e227a1d3c497074e0c4a2c6c4710929137e000858d09bd2fee05080b897f3155428045758b1e15d2278c54309e12fde05a8bf589fe13b22b1c5c30ac502fe26686e4816b02fc17c80b497e713fc29f4bf1881e12fa5f7c0a10add2fb60618bec864b0b541924bed83222fae0e1852b8a5614ce2dd853297d30b4c11482e08a53170c2944be7865a0d9220ac41508f12f9627d823f0af3170c2bc830488f311dc23c838097c703c45e881f7062212f25f0c2cb06520d822b4c5a10ad12f7e02480bc970711a40ce8b8297bb0b3c1b340cd840203325edc095016d2f660c180b683df03140f74bd7858e0d820f5c1eb019914462a185108a5b16b429644ff8b5a13fa5eac1f701d62f4e1a784bc97a307dc54d4bcf894e12941c04bcd8952080426142ef85aa0bba175c2d505d505c607d83648117022c0b84bcb970e02e25e4c0a117752f1e10483c7881e13021dfc3c7077d2f161d88bc3832e125a20cc41508320e025e0c40908160e020f7c1ef015e03aa5ccc0f707c5141e0d285068adf0c6c1698b988a83163c2a0450785a60c6c0508095017213ec27e85c30b76141c2b780e106720b925dfc32b0b4907ee0fd80af0199169607e836483fb07f42d24bbd8186127c1ae80a502ce078c0e185330b76142407045b98b7616e25ddc35d03b2030c0704bb984ba2ede2b78bb38b7615422b8c5ad0ae12e6617280b916ff15bc2dd84fc877f11c41df8381094e102425d45a78b1e143a1d6c1ab064202f21d5c3ad07560c4a2d2c4a90b4711ec25e454b870a12141db45038b1e140a2a4c39707f9147e086817082570c241858b9880a30144095451d8b1a152a272c21f05be08b224cc4e50b4d124e249830b093110162598404853f147414f8bb289b3136400044db89b6000228cc3df07f908be10f838d05be08ba282c10916fd139e2d9851e89c3139c28244dd86960a22228c451013213842d2423b844208ea01fc03f06250ffe10f822f08a215242cf85a2875304241ff429f89ba146201ec223007a0a7c1d48248976b0fe41efc3dd07be0d42088c109022113de1108037074208da11cc221006e0e8411c44e189c213da28dc5b30a350c9619282ee887f10fc0ba43ff82e205cc003837302210fee1fd837107fd2ece082803902292ec64fb84c713e92ebe2e18506975b134426584d713f12eae4f78b9f13e12ea6182850b0b5a15f25d3c87309a621d25d2c4d30e852e8e26889cc9743135450d4b9f89a2131426989f2973b1bd439d844d0e8d2e6e37a8789009224425ccc35f09760d2c15045558b4215525cbc329059a0d8a5cac813103a0ed440d4b9385aa0c8c18943e386560d92074c0c501d10ef61f183e106a1032606380c900350eee2dd856e86d70ef41b583ba972309b413e4b8f86520afc1b04b8d895212fa5c5c2c506c12e2605e8b878a0e170c27d440787460f6420340cd819a03aa5c2c19903ae2e0e0b381909703028c04a80ba8667059c0c442f585a60bd419982e4953703140754a8595362a144aa819b12052a6e3de879b03321e22542c1a5033e238a02cca8502f62a6a02bc05700b20d425bfc0330221) (ReplayFast.packedGroup 6 0x15bc418c0a1106131961aa8c4898bf0b041b34c1588b61fa42268c5e96e70ccc17289738aea14924b1c7eb0f161fe43d7879d0996059c3f88b7301fa0d9c5f082c70f9a08a43ec42a3864213442628a5312f626d45f080ff0666284c39f85250092140c151471180921c42382c98117c203fc07e836712c61c1415382c7058201244b58c1512e53176190819709963194172835318ba26e44d28c6d81fa31ae163836698cb0d6c23480a305a60c842b68577077614a42bc84e10b56040c2468253130a26e45f0899c930b07945c1496f86420d5426884c505ca24e4473857717c2028c07f84e1122a1be44afc04901751c0618d83050ae615dc2aa852709c21c040818333137e131c4db8be101fe266c024870c8e030c6c4c284c712fa2f8407e80ff06ce257c38082a7058e0b040248967182a25ba62fcc5f0f11315e4d8897714aa295c0b380a3098e07942368191149e14bc5f080ff0a06283c39d831f18c9121e6338c6b18ae121c225844912f131ae6348c55088e1e2a634c44b08921faa243cc6718ae121c225844914b207944d94c6798ce3154223893f0dee132c07f893698cf112c2248a590e7a132c07f8a50890f028c2438c570896112452c89b309962e0c528852f17c2140c5088c6580920a8a62bc485090e3154223893f099624dc07e8be106ce315c4894c6386ca085418680ea985b1e2449d88e3127a0c6c051835506b611b4263893517c2244461680fd06cd30b616982c7058224744938229047e30b2630c8e3088e239262fc7ad0fee1e6c62ec1e502ce316e10a8b7098b31ec426287ac98af0a9c163804910fe247a62ac92f126613144984aa5954a2a0403c8ad6879b0cbc1e682649893028c2268c4898a7304c5c3889a98a300140264c4f862e2e02626c0fd00fd10ee16084110875312e24082949893066c2b74c478a12142c29984ff016f02dc05e81790385311605c81910a5213ea5e0cbc10975310e11283508a77093c24640018a760002620c40f171930fe1708227050d30f62228be8854310341504c3b83ea106c2604c39975e226a1d2c3a5179d30de25e84c10b1a125c25384a5074a0e4c1c04c35894a117a619cbcf097530c60178110868301ac1a0810e985f0f4c24b47fd80d6037a20bc0c30ff901fe03f832d06ca03dc03f4413882e104c1c04c19897612f420081d518320a52097c12f062530ae0358c08984f0b842e1828297230d4c5c885c305c1308e1148ab2983f127c2c04c198ad6144407145af89c616ba60bcbaf01c5303e1ce823284d30f4416582688b83070c29c85c0898712a4261433f867e0a025dcc0c304da1602018c0310469229e03580e28b1f08fc2c74543847e150a451c471092d228623884ba87970f2c1c0423b874208ea44dc1e3018610fa1a0c34101bd222610380ea90ff08a41a98bb905c51ff60f38c028547028c0cd80ba80ff01fc151831506c90a8e15188a100fe1da619183648dbb028403580b70b6713fc612459b8aae138460d42a3914e01fc3b48355054616cc43f8095089a166c05180a111121ff40fd81d28b6701fc2d986dd0ed2012444d836985960da2151c8a71146303c15148a5847e01ac4528c248b37166c1724c0f80fe0f8a452c55304b5227e04a859b06090f5e1eb84de892b0ca41b2430586aa025422682e480ff229c3b48c0f11360c7c2d986dd0092125403f82a7060a22841af82c101e6227c3fe823f00d60284612855309fe096405b8227011a09da44ec30101790c161aa8305114a111c3b48c0f11360c7c24a807f054e16cc36e82c7058203cc44e889f0ffa08a411f806b01420b842b88c24860b0d5424a83cf05a61da4607889b063e01fc15385b30dba0d7c16080f3060a227c3fe846306b208fc03580a1184d303e24a82cb00fd0c163b48305092e028c61144959146229c24a82a28a8701ac2a1449581e61252551c201115312a425e44958ed2305c453807f11461ff40508c0f113e0af444e83fb07d20d5c26388a908e2125445082d503a616ee06584a90b75125644e876911360c7c2d986dd009201fc1af82a705ba08a418283b1079630a411984451546048c24a4c0f8ed2028460b889b063e16cc36e8049114e01fc1af88a3054e08fc0358c25181e154c27f825b178a02f260bc8a711460a8c079807f057e227c162889d04da229c45182a70b661b743b487fd014201ac60781d3098e22a45fec4a9112712f425d81d50802039408784818ad21432182c769182e125a13ac0950add02d65bf80b480af015c033424d860a155412d407f914e16cc36e876917a222941908c2f1136012403f889d056e0d5c1b083231142111c1148c2905c2122c2bb84e1183101fe3b485b30dba30bc44d804918562f44452832101e61ff4050835d114e13141b088a906120c8c13a88a105a60d542238bfd111207f4449849f0186037c284850b0a1a0eec2bf84ff09de0b8413580bd044e1204143857b00c2093403f4bfd864202841ae8469182613ec2bc8c1f17f909d60348274985f2f846154c2d88860eec170402980520132615c8a711462f44151c4d1114909d6035889f04ea106c1514c2984ba2edc1704c278af6309628585670a85308e0d888889843009c033800d00990a761de829d0491306e051819b0179304e05181a30179302611f829297bb00b411a4bd18656)) (q (ReplayFast.packedGroup 6 0x25044a389491286053c4a246bd86ba030c35e84d112e91af624f844905a60d54172856d0b0213444b2826d12d90b8e4158827105a20bc0a7882882c7040c05c8087089206cc1b28315092a121c0da845b001e06b40e6808b011a065c014816305c6208c3a886c9104e20b424f80490436074454c85b198ea1fea171c449032e11a464288370ea620e436580a304a2012453141638366003c24a8029020602e40438449036a116c0d681cd011602340cb816305c616c40b381e318b516c62248c65132e25bc38442e38142112424a81e50547256c4b786fc83ef028422481e586aa15ba0b1c35d020602e4043844903660d9418a81cd011a06b40b187970f1e0b4c1aa849f01860b942b6858109a21e6462f8c6b0f2a09b43c94163820602e4043844903660d9418a81cd011a065c0b186bd0d660d545b941638366003c24a8029020602e40438449090e06d422d8b81035a07340458a95165213440b387ab02ca317c591806f00ea2b6a043c10303660d9418a8495090e02e40da845b001e06b40e6808b011a065c043802902c607943d7879d18d232120f2c1e512f22584381844b12dd07960f289b314222a3439e41e588d202841ae844b04a232144ce4163906620f442c87630dae21bc0b3804908962a72043c10303660d9418a8367054e125424380b9035a0734046819702c603fc16482c303ee0794043886310b221d4437814f10d107963f587cd0fb21fc40f287e283ef25e44bf896112d225c40a7c3b50a75021e050835d011a11a4043899d1366112c128408788d2028404680c302ce078c0c8852f0a06169c05d80e7008201a406c8086820706cc1b28315090e073404681ad032e040c40f88f511ca1e2c08dc0c303c602945e5843e8207040c0d98365062a125424380b90966073404681b5035a065c08d81f701fe0a8c07f814e83ef0d9418a8367054e12541718c5f18d607dc40c8785121a248c37883e1847e31fa0fbc355088e0b942bb84e107c21d3c40986c703ee257a1f0c355088e0b942b682d306ba2fbc3bd87830f02127c5dc42e3829e0a8e1aa844705ca0eec2d5829b172a2fbc3bf83b50f0d0a6e24684d108d223820a7c4d11259046e08181b306ca0c2c25e849b09820f8414d8315090e02e45c081cd011a06b40ac841b081e074406c810b029e046c15182e306aa111c172856d0ae22ebc2de84b107d6206c470889b11e10b8e043881912462a94378429b820606cc1b2831506160d9c1538495090e02e40078b81011a07d4260829b081e074403782c9054613444968925121e246c1aa83f10b610a8e268888081c30b944b981888173040c0da845b03662e040e6808d035a065c15180b90f3625dc471831b06aa113418285770ae2149c2de818b18920744070888c81730a8c0e681b3011a06d405c88f3136231943d640e184362f8c24d84a70962042c09d814116bd02e61518103036602340da81970172059c08680e081730a8c24f81b508b606b40e6808b036602340cb848718fa0384171886d0186078c0e1853509fe03f43f48365062a02e2171c19706aa11341998525042a15d45b882e503c60c6c3b040e198fa24bc40e83550186078c07e8367092a0b8c28580e085c724443c4831b09fe15c405d82e3173608a4164891c890f0434081446592e60cca086c0f119060432151c1b5127606b44c181cd137a059c081808b01fa0d94185830d17aa21e40f181f51649079611f82e68207073404681b5036606b40cb8103054626f45308a5513061fd449d816703ca0c6c23680a318890a8e045808d032e11941518c57125d119660a878885470d54151808d0636119422684c7095e24d407e836706d231ac62f82a7122224742d8892688cb02340cb870118590a8e0468197127a295c3fb844d0e01040e0e681b3011a06d40d6819701fa121c1b2831508ca131426882a306aa040c172879f0ae6155438242a3898a315415187ec8207134426280fd06ca0ca418a83550f1a0b942bb852709c20ccc4cf8c591376040c60e871088cb06cc07e836506520c540d681b5039a0234243845b0116065c232894b12c629643fc8987127e287c051816714e209424b1c1b301fa0d9419481ad036a0734046848708b6003c265896318ba25fc4b08c1d0e0600a44b74c5d835a06cc0e681b508b6023424384cb12c6065c07e8365062a0ca44a584650116317462a8c8582ce2ca24b1c0fd06ca0ca404589630fe200d4635823498bb0d6c0cb80a318ba0944489494b88ca252c4e087af133a26cc051835b04a111962348465130d320e1868364801f000c0074c8180660e7e1cf8110907f20fc265883a9703001400a809c84a30b4c128856d0aee0eec2bc84e10b5602ec129848c8b6309b45c0453b847e16d217ac0a11796300a173c35304da16d42128b8084a30b4c17a82e704a202ec27d84e10af216c429d425184a209542bc85a9091931fe02486dc98fb0294051876098f70d4c1724a8d8092059c54645c386a60a042e182e4901b12141b541478736051c08841f78142028c47381f7101931263cd89771892260a63cc22905c52de61148b7898ef112c37b4aa580d62a924b7c04915291e36262844712de1e3263ac44906320d5417285770ae2149c2de818b028212c2639c31b060a0fc4638c5710b7a12c2637c0ff149d31261aa844d1892) (ReplayFast.packedGroup 6 0x14e1648366807306d40cb81b3010e058c05c8091023606b407f80970072116c1a98279092a0d94185821503a2014c06d834f097a01841148107088e207c44281e318ce018c558410786320b4c23482e10ada0eec2d5848d020e207c2628820820f0d7405281e30af22dec1298235005a2a82030c913098a2452029c1b3010e058c05c8091023606b40da80ff012e00e422d82150436125413c80610062014c409891303c6111c5994053863208a40298447103e078c598405384520d9c153810316d22e445bd842703c6206c62f8816807303fc18c82d308d2058c0cb8367092a05cc1ae80a50072111c48f8913057a24a444d823f175100e602980390f161e0463584d10f0d014e24a8913121231ac268890e8073078c06180a506ba0c641698469032e0944049808f187216a42b6848d07660ed40c38355093e0b8410f824f088615ec271857f0a1614bc0738191032600e4029810709b604520c3c91f18d624da08ac517022905ce24a836706320b4c234881f0e9e204c40a8447014631ac15e8b95102e0a6c1ac823f0b5d025e0d981b5010e02e4048811b01fe0c642348163032e112c0b38097012a028c22d8a650312094429085250a5215d45c1830503c6125442c4097889603fc18c816306ca0c2c0c3835302e608a4170856d0ae214a429885bd012e1d8c045c0a50115025e0b3849f098a12c40e883f10e9a1ddc06181e3012d061e1b2830b06ce059c18c82d308d2058c0c382e309a2131417287590fb6029406181e3012e14ac5c142e586ca0c2c1b38c6b057a1d7c3ef87f306ba029406181e3047e025c29c857c85c711a43b187d906ba02940f182bd17061f8c297823f09c5061e24a87cd0f8631ac26887c882e7112c1a984950f9a05cc1f881d10ed505ce0b387cd0eae127c06181e30b8212c207fc31905a611a40b181cd08b603fc0b9880f0dce23d43bd835d014a134424a88f111d6317c02488ed17ca304a0b9c469089605cc0fb875306ba0294225831905a6134424a87ab0f46317c63587a7030e08fc2c241f7812a31920b9c14f0f5d03fe0b181cd032e2e5c07f817306cd061e1aa830505c21e8c11487a482e70a9c16482c302e623d426888f082e70c640b989a5133a1ebc4dc89ad076a025429d4173863213443d5883b012a0b8a08dc0b9012207340da81ad023603fc0fb80ff08b605cc49684d1126105ce0b181cd01fe08540e8836706ca0b241618307030e05cc28f837b08820054063c0c704920d420c3c3fb02ce061c43788c714a228ac0f183ed16dd061e0b384490d96078c5b8411b812202e40438163039a06d40d981ad0236206441c875d0da2059c24a836510a60c2c024818710e2116c4378449042a074425e834f094a036c0b986cb153a31ac61041878366058c08d875d0da2073405c8091092a214c02480a3064220e440c89850a5e140c609411b817202940488469039a065c24a8187132e046c48642a38b4e14ba0c3c365062a024405c81cd0366061c37888ef0f0a0124629418786ca0c541b382a70172029404881cd0366061c3d487090092304c27d8baf0ac6150c4d48c5f03ef26bc26889b2830f02e4052809108d2065c08dc1670186078c0c8852f0b4e10fa04bc2150386126c25e40918172058c0e681b50366024449789b10fd221b424a8365141e0c5404b873b1136012428584ff1835025e0da8091032e06cc0b180b9125e07344d8809714ae06b41b2830b06ce21b40f1816701fe0b246378a29042a074425e8a5507f612941f4817316dd025e43681e30186059c3f48c7d08da064429785a7180502461b381b50366021c05c80910f120c6c0e688f302c6065c24a811b01fe0b0c04b8926823720743c48c7d17362e2444d4097836606d404380b9012224d41b2830b092a24440e688f312760a9c0b1881d03c6030c63e823f098e24f404b811b00d61bd40fa82c9097a24741a781d101b60fec01883e916f1046e62580e6812f10040fa84c08123058c0e6819708b6024404a831b012e11344de811b10f1025e0cb81cd02c6053c048c2d318fa17f42fc87ad0ec21fd40b380c303c60d741aa844d093e070c29a85370a62148c29685a70b0616dc1998187031a064407384b1012e0244235846f00a600e41c583d6817306b40da80b912ee06cc3cd88e3012a058c0cb8c48817306b40d9808702c602e40da8365061608540e8845b12f213144bd8bd311be112424a879701b613444ba8c1d18d630841514163818a318a05cc087039a06d40d680b9092a236410a836511ca3184185816301b60d3c25e84c511cd058e030831911ca058c46d8c6b09a223820b1c35506ce0a9c11482e1172215cc46e855d18be0a0c1f488e082070d4c1148c268173112c04381b5036606b422d80b902061e740a7c09515cd040e08181b3035a08541b2830b098a13443cf83c70f31040e0cb809503ed02e622581971066208c3a8849f012a086c0e885b115d9021e07e80868117078c5c14087890e02e40da845b035a073404581b3011a065c1b3849506ca0a9c18a8103010e11240b180ff05920b0c0a786bd0d960d5417284d10aee20ec29383328d97134443546bd88920b8c268835d135e28ec513849f02ce0ccc061826d06ae29bc2c0852085c702941ae846908920d5417284d10aee149c19987ab04a226620a7c2e30d7a))) (q (q (ReplayFast.packedGroup 6 0xcac2ebc0f306c9175623885d70baa130c1df84c10e7a1c240ea894706560f8c0958bd1058e228c3988729032e09b41ab82130a7a0a7407986d0928f17542eb83bf02a210e423888a1094a0cac248821508bd0efe1df84a51141251605788dc8afb030c0cc44b5847e0c7c050835d09f613845d785631806065419e84b50af910fe1958471092106660cc850f087d250e1fa83808b1316242a1454b812a066c05a44258952074a14fc4250a95014614f8050898311c426045a78a2a0b7c2d34941871e0614011810092670c7c5ef40b5816a110a486c095016a0c12073c0c3014a078c07348ef81f61da2476c0fd1391238e062874c88b3069408342a388be0a8c22c43ab960e2b7c16f8afc825f0eac097420b8416068454248df81e60da246ec0f31535236e5df84c900fd038e06181d901c5236623d841b040a13021e4c19904250f0e1e483c3179d203e2b18baf101d0d060358baf0ac6068c0ea84c108020d0246bc253092d08c622a832704610d3601c81b880bb0d3402e48a783ea2fc2221c3170885094618f825085cf0abc17341918562064244fc317185122261548bb290ff0e5c61a4839949e0c1449a4297893e12c2087c2ff052d037e03580df021d20de0d2819b12ad20c623881c0898707fc261482b881e2282414c3cf092d027600c800b0139208e5ec80bc85231004148459d809224320d1c563175e01ac07280e3060216720cec1a30efa06743c8474d85ae310a2cbc153010111763a68a3e87a30dd41bf845c84cb0f4413245478a8e165a407c06b06830d04180829483e311ec0f884c08ff7271c3d2c0a109b706a426d45818b021e923f6c0a503ba03923e3c23f055209623cfc399072e0baa05dc0bb17f22ffa06fc56b0a22037a3c7c40f09751e362b682e08ef70284052879c80430084080458f8e7a1c94114872c85cb030c17241958552163a08bc11708f608140ca47798f560bf43ef400f801e00a21fbc26b187d0a260d582f480cb074c1fb806505111d4e60b853c8ea3028408341a18342069c0d587788e9b112c494471185fa28ea382c23f09011c06114831906a60b82240c06b04da1202365c39904650f5e1608592857308fc1eb42818572018c2fc828089030394240864087cb0f9412442fd80d609b41ab835d0186076424f80e305f6142417e857e8d7b089c12b4641855a0a4a31fc2b704da30aa317c45b165d167e0ff8c4085df0c8c17745238b3e148c49b45fd856e02122c6c4490b1917e604085c189e215820d1c1a90346235a2dac4e9010516c627480808b5f1c940ab8a168b5711ec10283c685030ae403183ed050104ae20682c118be04ac1b042fb86ba09b403582ad067e037c17d857f0a1116a624e849f1329169e28e822c8b430dd41bf84588b3f148c2258a50860f0dfc1be8225060d0f561ba837907a9163622389328b0b07d41e34583885a12ea2c0c2290f5115d65fa80828a870c8c292c2ef0b420e2a19ac3ed02aa018c56742838642028405d427f84fe0cd414141ed83da14941b2453b86e20dec22c453981421ff229bc47b09810bb61cb839905d914d6136889288f30d7423c451f87360442192c3250a3d05ce0b982ee8a63116c579452f98d21e2a295c095089631ea293c3f100c60a0200dc63f0c82006a292c30b1151148e22384491259147e27b82ec8a2f145c0d181a911c1145e3c3819d0f31138e0d381ab0efd0cfe136806b01be12041494337866e0cfa26dc35318090eb60ec80a1031e2e1c1d644bf9016230403586e4891b1234224844711fd1236482844b13d50b6e11182d70625031e00a82db018d06060c0848d028204cc5b2448d96d604ec5af418b831631ea243c487028604d45b1448796ce04f45ad441585a60d4c2bf42b5856a0ed420a44798186307a076cc8301d911ae04a83d6840702bc1018a9a88870d4c63c4107889a041a213c31b113d105618b887e87af0c5c2da40978642025a1e6c32b0b190f2e0578888860b0c6c182438b864609da19dc0f717cd0a765d7835d093e2eec06182fd0b01017602e829c866703ec5cb42ab84da0d5c1554331866218bc22386368663112c224869e859b0c8c175404b8442088c19482cd0096099a183c4ad06a10c0e18b831d0d3905de0bf8af302ee2baa172c1e7114d0a86112822305410b8e110822307990a8e193827681530cc416b822308ea02a4189429b865e30ba13cc65b04521982126c24d07f20f7425d42698586167a0fcc11703f206520e0c1ff115106fe0e08343037d094e1e283ca849f0cac2388c36846f132c466418f8186300a0c6c84704522102093c18f06060632016c4f7046e00b4093424d87b60fe2081c317020508561c883970921079615e8360831715dc293818a83032d1c5ab8137169905fe0f2817f16a2060c574417f830205fc57841e596da2bbc0c28b4e806700cc01b8276830f03f40c341918a1a15a4285835d00d608fc2bd833b0525062620d8b8c830f1da401c417388b20e7413b416388f213020a3c02f028d046e25e8415097d02e6061849f0171022e0f180a50116030c29785a701cd00e607e8038822b022c151889a820f02540f240ff865209a2056c0a3106102ae05680aa8173059c0f18beb0115025e18c831d0f8d024604884c509961d0a048c74b09a21d12043c54f04b101861ac823f0499) (ReplayFast.packedGroup 6 0x167c10282091132223c40480a508d22eec1d6850b008213fc01588c70b260b3c165802680572eec28584ff06ba0b4c2bd823d183a03fc013c6e3126622ba012c18700fe135c26688cd11aa0da42cf8209115e226440483ad0092008e60e86e28043008401c82190ed1008603f81b90992134c10288d2803f2e6c1148a90803b0074597848b16790076244848516590056098802f002a0084013839b004a141400e80370056007c09a8ae1161a2a2403c802316260b7c19285d480470e6c1fd83fd083e0dec29d845f08fa0f3c16e8023161d007e00a8021004e00940158037003a00bc1cd8131156629dc00f8abd07f60ff420f837b0a76117c23e83cf05ba008c55b401f802a00840138025005629dc01b8ab3026200bc1cd8505154e0b7c01985d502a6055403e8ab5003e279c496803903062aba00fc42d086a2aec55b83a3090a007a019c445073614141924027804e2aac0998aa8804f04fc09a8af6804b04c428f802e8043005401780211611008e1c38255045a151c1b54021955a04e457c81310736141406d83fb07fa0dec1ed8b2100420e7c22f82a305d200ca010caad02722be4098851f16462ab409c8af902620e6c2828325083e2b8c001803700562c6454582df0baa018c319807b045e2b5c58d854500b610d42c3828f080e2c7200ac02f026201d4011802101a6146400a802194d604cc533401581b200841cc801515fa04cc58c402195c604cc56f4015872e0e441c18131004a00545918af9163a06140138a8b004209542d34027830a009c033800d12820b7c01285130a2a13d428e809b09ca02cc125804c802b04c41fd839707220e0c1b9813316022c1c0278a87004e019c02b8043002a05f44af8afa809f009420f825509ca14742cc880c808704c406c82ed07320e5c09983ab0baa2c1c1c88b0107f6107c1c1837306e2019c02b804f00aa2b5403b8aff085a2c1424283d90746010c1db8afb0b2a07242c384050959008e03a8131005e29a457b80d901a62b8401183df07fa0e0c1c8839707322c3c5898b0d030a0b7c08085130a2a13d428e809b09ca02cc125825518422a2203ac147005d010e21e838d043e0414012808905be02642ea84f309f2146c27384d906da153424c812d02da029c089846f048a08bc272844f037a0c7402182b70766096c2a785290912064a017c13112ba256c1d4838914da2c440828133160603640178ae500ae019c1cf801500aa2cfc19283ff15b208ec5938b37011210f40be821f071a0b7c01285d5013201d427984f91526139c2a68499023a05bc272844f167604a41d9836c871304c40a0813715ee29a401780d900ce2b8402b8015073e0c94589838907fe2c2c1f7817d07e230c448c83a105be2c321ffc1c9088205d21f7cae1064a2c4c228823b16190ea6098895d12b62c2458f8a6b02762be401780d900ce2b8c02b801507520ffc1f7896088a30b7c012845092c300bc618839f06e60e845918b1905be00942288b1512bf07240ba4451811210f40be845087ff0364571802f12c630c41cf837307422c8c0ba8b19162a0b7c012843d02fa0ffa1d4c0d902620fc44b1895f15c600bc618839f075225824afc0d915c600bc618839f03a606b41d08b23064a2c5c58c818312bd258e06c8ae3005e0724618839f12c32c541d08b23064a2c640be895f85be24624aec95d028604f4584495d962204d458f495b955a2ae409b8aaa92a7134c51c494b97e6084a37fc1d901861bfa4a4c32f08ea06c461740298052013401380da832b0654221494780c60fc413f48e1847e0ac414a452784da149a0cac56d0ac60652453c471115120be229845508311e6602489330422020a37fc1a50537025417a40f992fe0a6c4a480f912a613242698981106225f214dc8e101f2254c269897d06762f4419587990bae05c40d2882f0dfe030c0ec80a11806142c27f893312ba2e2c15f896505fa25b207cc97f05361bfc07c8b9712ba2efc4be873d105e229c4c081ed0e7e25244ba805304d20b4c1aa844712ca25b4380826d08f215b228bcbbf01fa1cfc1a6821c853725fc39e882f06761e6405088a713021cfc4ba879911c2041c21381970a2e01244be895d08e20a6a453c4c5177e25f244fc39509211cfe07e87688e7b2efc4be810d130213144bf473b861a175a39cc1e101421202368ca8304aa2b721e3c1d5078d10c636884308e33204c1148818879703141e547098d4a134c35045238da22072218c523103d0cc619884308da31b4443c844d10d91b46224844b10dd18ce55680731515148e223881881930314306860b0191016e02d80c500dd123609e8b40877f2e741df85d4871f12344fa89e9089a240a010c38f004110c634e8633089a1aa21dec52314b624d42268a4e84930ef414c8248877f111c63b43b9856e08a444f438588620efa00fc01f070a095416f822d0a8e0ee2241c31d0562154c27f8bff090624ca1b1c0fb06c51756384873b0baa1c6436889470e7e1cf425484d1114e1ce24a3c709128d25162af84b08da31b44384c5d5177e1c6237ec32b10511b46368873b0e7a1314268873f0b561ce2378c0fd04391b4638489450da21bf43788bbd0e7925162ea8719128a1cfc5df89478e76131439e49458baa043438c45d58e7a132426984d50e7e1cec39c840f0ba91cc610389448e53)) (q (ReplayFast.packedGroup 6 0x12403588a5184a0ec424b8463030706442bd833d0ff9008e011818281cb11143c6402381ca009c04d84c90045060e0138bbf00fe132426788cc81cb0394013832b17a2169403f84c9099e060c45f82c1119906d60d280a68307009c19585a500fe133c264803702d905be0d2809517f505b64668be1115d039601380e517c2026c267833b0ee10396072833b0ed50396072802706562f4419d85a50ede01fc16084cf0ee1039631f856b0a22026c03580270656008426781e10fda038c072809f02da11d40fc8497079e22520b6c33b0ecd00be01588d3100e00bc46287690b2605b44658be1059e0b0416388ad0dc222f445a816f006e31320b6c02f118a1da401588d3099e3132033c31f07c100be01588d3005e016e46584c711a100be0158057005d00de11f8738805f3074370807f0676169407e877317c2317c1b3831518d622b445e82a7116a012411f863f04523042015c16d00fe12cc013802b081e12cc013816d00fe00ac095805b17c200bc1b3836106160cb40de8067036a060c45682b1009203cc01b806b035e0d0410885b480cf12cc013816d00ce01fa0c1c4b3004e05b403f802b17c2134c457802f06c20cb40de81ab06ce04ac02d81af01e62022017c4b3004e05b403f802b17c204ac02d82a7059e0b1c0da81b703060d7c0df84d3115e0cec0de81ab035e00ba0e0c2070a6d06fe259802702de12cc013816d00fe00ac095805b17c222b411f831f009206fc1138229118a09dc04686dd0bae00da0dfc049063e12cc013816d00fe00ac095805b047e09642a785630c7e03cc01b41838966009c0b6807f005604ac02d82c7036e09b416781b5054e2f843b48be706ca0c2c1868315098606f40c188d1118a22b444b8229047e012417e8259006e153c074856300d219020c1c769036e05b403f802109a606ac0c141bd82da01fc25980270ee6134c3ba41838306231c11488ae836f05b403f84b3004e22d426988b6836b05b403f84b3004e1b8426986e2836715e42b68700835f01ac158823f014216cc499419398760c2c2d24185865216920c1cb2b181e08cc1ca801c82db05640b6417d916e1344459416f86761dca0b6c02103ea1bc2097c31f00922292077c805100e0ed43ff404f88d21fb40528190804f2efc013807f0656175c02780ef1012135440240ef80420f341958471092e0e4c03f8171009e05b40b7812f09aa189437180ef02ae07540e08205110a22642be888e825f01fc19581e5025e2f4415f816d02e20cec01083cd08e2125c1c983b1088a188436f87711156012403e88c308a6104c45084a704a505be027816d06760cac0b88bd1054e11c4010816f0c421b7c3b888bb014201ac1a084e909f61e644558b8b022614d4459416f86760cac0b88bd1054e0084238849709aa1dd437188bf014201ac1a084e909f61e641e988ae82db188c26a861e809f0cac01084711051009e5df807f06562f4419d81710bae1ddc40580a111aa13544678bd705960b04027820d004d04be45984d5116d00fe01f812e82bf0cdc258409983360262078c0f1028f057c0f9821c826314a45c2412d8026006405882da8253113404a830503361192093c19f023b252c499411388e20cbc1e18496820b117c19383c5092d04060d2890c81df11c426083a5097900f601e80ee81ff08a44444035806a08d2069cb7f088502d60518932814f025405a409b977e01fa04cc1e908da028c25080548113232426588c280fb0d4c1dc407b8ea6084a03cc8c1098a22fa03bc80b098a202203ac6e5098a1b8a033cc1d0055016e45f84d31179008601081ad036201fc0158021035a01fc0d8805b00af015c26484cd11a1016e2d58020804f1ddc050807f116203745eb836102e20a9c16086e5009e12fc107802680430cec010405791a6134c46a4037900e134c404402b8056233426b88d08057134c26a88ca8043065c0108037036a00aa028c31b0dfd010e024854a80570cac0b8807f0bae2f440218051111e0cac5e885d702e2014401588cd099e235202ac16717d900ae19585d717a20b043ba88d5101222fc0ef802a809f013c372405189aa132446788910eee202c3728be117ae0b0405181dd009f22c445c87051181010e23888a903a500de0dc873f069900ce46584cd119d009e02485751265009602480b4804300840d981b7035e01fc01284d50992134c46588d3111a220c2cf8209112e2ef4403402591a2221444784d7099a233446a859f0412226408a8808804307540cb8021036a06c403f80250eea223c01388d5099e233419583cf02b610ec45f802b005f175c404402b899e23341958bd7116e028c5e884cf119a0b3c16586e3115e12d44994027911e028c442807f03aa08240ff84711012226444d80c302ce1424285850d033214cc2968569038606fc5c281270936128c17f846f0f1e12ec02888cd0802106c2158295117d009626a84c9005e00942c980271102222c467802b03fe2ef444a4027865607545eb8027059e0b2c160889111721b9445888c1014608fc24085d7101500be3bb80270ee10096012802b004e232444381f7112100ae4028209119d00960508025004e230c0838880804f11c419583cf02b62f5c20788a108720f7410a83fc804b23240838886804300840cb877511a20c84012821900fe135c26688cd11aa) (ReplayFast.packedGroup 6 0x1060d580ef00d2032401c8115009606d403580e30a22133406181d906b208841118329092a03dc26b86a70bee11ec19083ad01420a24020808d04ce0e2c15382c50d361a14169835304da0d1424d8892809706ac07780690096032208ac1ab01de03240da84d701f2045431841b5835601a40da81e90c2906d606484d701dd012e26b804b0bbd06ae0df806881df04bc064806901de2f84350417b83b2030c035807a80d30324034812f0e1203be26a84d70d51033e104873b11b901a6064812f0072005c00981f9183a01a40da806f0676086404e83030016004c19d804d0442033c2f08617016a0ac402480a100d60b1c36888a4819f06ac269800b00260cec02682210bca1a7c0bd81af0c3603cc6358a9104521a22034c1bb0442089416b8069058e0a1c63580cf060d01a60978069067608742ff4069825e00e403480b50356080c15480ee8407174c0d7860e81df083411f8191099a187205ac23f0d0e178430b82a9032101a618f812f007203cc10185d706ce1da418682a701d201a405a86870bc203bc34e40b5847e02d4149826d041d02d60d5856709fe13342f380b50c8508762668604843317fc26986028423133426986ac841f1334345420d899a179a0fcc12f0cf20324269867a83d30ca42eb41b78ce2131433740c9819217440db8c1d0cc906de06485d1025e088420f81b700960f5432b80fb11de014c13c8b3483930e2c64082cc836f03242e8812f0cce0ed40258656819304bc06486650cce134433740c9825e199c0dd8039036e06fc32b80c9056200bc0e1c33b0be1032600582d70026032418341bf8442088c19482cb04c906de097866700720cec2f88be10cae0ac40db865b18d603cc017860c836f00e45f08657056208fc19d85f1032218340dac5d706162f1a0c8c0c301420cfa0bfc1ef0e7905ee30180490cf5043e03584a10566043a0bbc0c30a7104be19d812f02ee2efc394860c82ef04bc01c8177177e05ea0bec2a902e905ee33780c30be2127c1ab81790b5a17420bcc0a105f505de061812f007205e4035817b01e22efc2f8866501420acc3fe850d0ad213bc5c5817682f305ec1958bbf02f217420bdcbbf0cb505de32b823f00920a542118082821f14442e2850d0ad2100c0f3810f052904be09781770676180a0bbc32b0e5204bc19d8177025a11c4264860482f30b241b0417789aa13242fb85ab0c0905d61ab82d304520c5c23c85590ada09ec25782e082db133c26a86ac825f1ca4097414785960b8a097c039028e05b426a812f0c3a185423880b30656009c096412f82da00e45e4850d09de142c27f85090186127c26a835906562f440b882a7025e09b420a8174825f05dc09781790d0a2f84339417981e22e2c33b41778ba603c42ef41759792142406181d9093e0d64110826d06ae0bf42bf85d505e60e2c2e4808d034a0bd20b6c61b17921434277850b09fe00e40a380b306562f440b882a70d5a1794238812f025a252433d41478992186c5e4850b0a1a13fc27784c9099e0cac5e88171054e1a942648be10cf61794097c0a100d61e62078c32b17ad03be02480568197032c3a640398072197c077869909921a5a077c0390cbe03bc34984d30d2d03be19d80390cbe0064009832b08e20b6c2eb80b10d2e1354013869080731a5c01c8bbf0d2603f40f680ee807300e431640ef898a1a6201cc0390d1a2efc04ec5a104420b3201cc2dd00320dfc0ba803901de0cec04e40ef977e0b741e886930896002c1ba80ef03a20442077c17f02ee05e40bd8b5480730b7401c40db86920c4a05fc74510ee01ac523409b95862b2409d8ad0811306a413a407983b226ea03bc0a1025d01d611f82290555016e5668ac302662b2201ac031006a036a02bc23f045209b43e38c07052500ce0c8889a805701240da402788ea06c437e402388ea0f3c0d8849680430084011802b004e235445884d117c2233a013c02300421314265816c8043008c015802108fa015c62640218ed20084011802b06760d9c019805b1192230416182bd05821b9401388cf00920ad404a888680b70084011802b00b6317c03c405b8046131411b4033804600ac3bb876f09960b043b84021804600ac19d803300421ddc262877480670a9c158803306cd0086011802b0042016c26284cb00ea3074466405b804200cc3b4823f004600ac37288c9183a014c4678027076a11ac4434033804600ac07e80fb017e01fa010c023005600bc01080f301fa016a017c049063a0284452848b035d00863b48049047e0d64011831d08fa00ac01085670aa6096c12c847f076a01dc017808900660b4c03f857b03de028c07c402f8ed2008c015802f0452232426288c6805f31ac011802b005d01de3b4824b004611f440180ef045231ac4004021847e008c015807706ca0c34011847d005623740748069052609b401081f301350086011802b004231ac45c84cd01e201fa04dcc0100fd016e03f84cd101500be45c84c5116d009e0be8023804603cc01187290056015c01187290056234c02d80210046051c03f4023805e008c01388db101101ce03987c68047009c195802301362f5c5df807f099222da04dc027004606dc267809a837b08fc201806b18961ff20dbc33b004e0d6c19580210ee222cc0508b8b03ca0d8445588bb054e0b2418f823f0dbe)))) (q (q (q (ReplayFast.packedGroup 6 0x21f2117cc03034a143a116c2a9181108ae26a87f2844b0b543cf8bb480af0c5c1548056832b100c0ca42238822086210fc2390519087638c881484330af4230421187da0fac51a420f8fea13543f7420d85ba1134298420789aa1fd2101c22b09bd059e5e788a08263059c25c80e10a420be417b813083bf13543af408380920ac404141c1835e290206dc0a3033e077c2a040af89aa293a01ec3cb040e02bc23d82c506be168c0e0834f007a036a0fdc471042a0932019c0a508d200ca087c10f05c907ce15d831f009201ac0f9807683f301ac11f82b1183107ce21082bb047e23842b3856b0aa613c412d8429010507c6250849f14b103361f98942809b0134066418381e60d9a097c12f10ba28ac0c189d3021a07ca0c1c12f03e22172097c203025e175451581f91452134460e8a26825f04bc4e98a2b0306289c5df84d11451060e09789d31456060c510812b03e728b426281f2830704bc4e98183030a27ea0c1c06b01420d7418f8049056208fc61281f91452120c0c141f9825e2efc4e9402f856200ba0f9cbbf145107c607983e303f504be340867f03e6289c0f88a29065608340978a2d08e230745e885d5070a2f0c0fc420d83e22e64514420386761f4a0fdc1f1145107e63e9812b144206bc4fd82cb17a107ce26a8a2a83e3134c515413d89a2294a02fc05f06a104e602481a517ee021204dc13d16c2026c09c8b52836b0d4c0da41eb8b021e8a099c13303d607c40a2848c83e32b0409d8ac683db09b403741eb82662d2c5ae8139159d04f604d813d028a2d0a0f4c31f0aa613fc44e825883871c9c505806b10b506fe193831282c71294253841902c506f65de80f8835b13443dd4187864e061c22a8490822f06b408b41bb835202542258af2830f0e541c982ea82870c8c0b9414188aa0bba09fc205049d04de1318bdc826b13340c34133826604fc0a18135168904ce09b8ac502662b2a09bc13702822afa0b2c16513b506de16a8350836b0c5c5f441b3835627d44fb84c713dd06ae0c38a5d09aa29820c3c4c9099e296a0c0c1a5034e1fba0b6c4d3142905964a98a36828f051c49e84c91275051e26684d3127d04be2648a2a825b1d1c2648748822b13144ec40ef81de041649a893b09aa240a077c0ef120a134448040ef89ae134c49b40e3926208a448940cb91f6247c269891c80b7016c0658b49026a2d0a065c13f02722d62064c233181e227a060c4470e0101d611f8074803b0d5c00e4019863e006205dc3230b1101761a3805c80bf017c1f240b58542002a054c31f017502760aa8280811b0ab419f4075862e0b9a037c353189d01061b7837708e6041201cc351061e03aa00ec2ad0a4d005e06683111799002e00b800a80370c641698359047e06ca00bc1cd002d006615883e08017005c00580190cde01040654019802e002c06584a90421005e00c8c1d003206fc00b800b003a00e419d86470b9a0ac401785ec80330074325800b09a2194200bc00b003a006c00b80190c89005e00b801b018a0322033c0f303f5006e00b873b003501361888aa2808312a4020401b802e006c10088dc8037005c005801b01e607ac0db4041898a19c200dc211001500662698650802f186c00b860d09a6002a00bc01d0c12002c07e81ed01dd002e0208bbf00de0074005860900ea187430684c90c35002e00580170036006403a867080370104195817100160064020832b06c20a9c026866f0072002c2e8806b0cc2010400d80f1028e196c32b831700ae01240e1404d80160104195803904420e2c337808d067605c42f885d10036051c03386568037131c3324019977e010200bc00b008200745df86448017010400e80390016005c00c86530036009c325401b815217b4195801b02e2173200dc47500d60acc0ab834109d2020c02489490c8d006600b80410016006405a816c803307f401386a6802f01040058039099e132435280a9065605c40a380f10bca180c34480370cf5002e020801d0072002c00c80170026013431c809d003602d42678642816b20c4020409d813a01d4321409d81e218f40a3863b016a02742e540b586560b3c1b1409d847e1ce419d85ea809b01bc020801d009a027432884c90ca502761958471067604b2026c0411062010401c804d0d5a0cec1958603013a05c42f2409d833e133c0d786a5028e19ea026c041065600e4264833b0c0a01340b885e6809b067c0d7867d028e013203ac4a9019501be3948040809b05b43534041803a19340e6801d0c9a032c25486ab0d521324333401d8676010407e801d025e00e40058017002617fc05a8075181a19e404e810d0c2e014c2f0804d00de01240358a80813b00e4097801d016a1a8402080fd00ea303433c82af03760df41bf82d706f21aac20e84ad060e100c47180c10c2e028459c81bd0592178203ac12f003a010404e869d01fa1aa401c837d06ea1a1c1fc86a107d2088424a83d50cf201d4114842116f902d602080fd003a04bc01c80e3183a2f8463580b50cf1044624d8178821710040f840f780c6008200ec041025e06ec00e80fd013a31ac0b2837f06ea115c005837d002e074408583fd066204440c08020803b0104097837f06ea03f404e849507aa115c0c3801c81df1874262861a81c7010406281bb01930b5c086830680d30c34025c1f31535) (ReplayFast.packedGroup 6 0x7cc52641d582ae2e2c50f847117a20af41538b8b10b228241a0853d1226069410981d503b2229c4ce42199256239c23a82a0808306c4020419b80ee016c20f819b09ae13540d581c5041321e40f98a48836f1da407580d5094a050a0cdc05b1716066a075c5930ed20c8c06880d5036e0a1413b40778bae03cc062830d01d6082403b419b89ae2e8203bc5d70656016c032c41f05b9016e5c582c30336016c03289c9109207144ef81af005e01dc0cb89ef07620cac45141c588360862032c05b03360b0c5c5823517a20cac1f18471057a035416280a100ca0a8449281a5126613ec27f8baf0a7e2f240b689aa80cb002c5e882a708e2243c33a8a05068214f40b6899900ca071417785af177a20bc15480f8858b2e2c5e882bd00160f8c06a80d1054e11c419588551036184c4338875063e01240d28101047e21ac16a823104ee089c1428259036e155c5e784e11266306c04f80f903620e9a150c1af178a01da11ac05b03360b0c5c58108838b243c42a89990303030c11a410981de04245d38181014224cc27d84ff175e14fc5e4816d1372134c4db416d839e07f401080f902a607741e4412781420774093410982da285a032c37d10a9016e0cd8b8b01e20b1c6358bd70b26035c185810900b62f5c18582c700c9016e0fe819d00b504265eb830b18d6035c1638593033603c45c58065013707f4105805a80cb01941a5878e80b702d40e781fd0952130c454845b004206e420581c5038e0b6404d842f019a042402d408380d60ac41a0808283370b0c5c582a117a20cac07882bd06de2724480884913be06bc03b819703360ec4162436f86de0de443b436f89920dba1bec90f141a01444cc4379943224e41578a4686df21d449b8a17055e2912150c2c3054204d211eca5b047a27c2150c36f0541093e06181a9049d0dbe0f282c70b262e2c1bc837313ee0dbc4e7437389a62874024837286f3132426289e9109627844e5890306ef025400c437394ae040449e42a183ca2e2c150836d86da0da2150cbd7062a0b1c2c98b8b06e60a841b58b8b06d10a861638593171613341508375828e21e41578a4885430a844cd8a0f00a224421b9c1cf06d20dac0108147099a054c0d2887914aa07844a5816e810713a4041437193ee0dbe427802f13c90db643e8a61005e29321b5c9f513c600bc4264369939a287c2668a1a8587060c2eb80f3058e0cac1b4803d01f206e41958323058e0bcc0cf82c282db05b44e4436983060b1c2eb832b02690d8e40784b703450d7e16487c086130284111c049084d07960f2830904450d6e1ad84d1098a1fca1adc7f909961fc21a7ca1b1492006443c434d869a13142688a46869b29142658a4c869321dc2628874868f00bc41f41d7833e028c0eb811c868b13443df433f93ea132c4f8433d93ae00744f042eb86aa0baa19bc1cf00fd0cc603f81cf13250cbe18d8bda865b08ec3fa432790da040440e40ed81da1fc2009ca61143e29643a58a4d00260082173c0f311be0042157c1a5035d02ae47986f5103a247417e8926807721e43a38a1b146a29241578a5480531b5c437885910c621a4009c31900c603fa008c0c50022004c0144011818a00a41738003002200ec055432589a2212a181c3030d690c4e2d489db109e26544f283570623030c0bc430f920a20dc3df4307920e066c4ac419d833a2a12181c6e903521c7217dc0a10b6e16fc5d78503113624cc4a640f581ea1efa17cc6cd0baa1ad437487510e3d0bde47c88fd035e1df217ac71d0baa112c37442f388b60ef4597421f871e18ba04dc21f0135091642b80490da9072e22d8a8f165e2e6c1df84470b39017e0e5805e8403091436040ed89a61fba02ec4cd02c900e6190852a802f03142548201002e00e402e80ec85db157c00e40ff86a603fa175c357025d0ba638e89cb056e275a09dca7914fe04ec53d42e7801a31420dfc2d5037d0b8e5188a2f09a62752164c2c9098e133c3df42cb859604b609684d3099a1d2a16fc4c510c50b7626b81aa85b71c6c16bc721098e1c7a167c0a108b10b3638f86e90df607dc35a40ab815603a2165c7210e3e131438e42c98f7613243f842c5892e11d407c421984320c240f242c393ce1eec4f881f71201014e07d8052823304645e740a58e361d14264874280ab029402a42b586120c2c1d78c32826b2eac09a81ab09a6297a159c71b174a1d02157c06b00ad0ab6050804910450aae18d8353009203fa154c2050a6d0a8e1dd81b48543216c2668856852b1d643ae82290ead076e42183e9109901e60ed829500f227ca149c29313f10a6e42886cf00921d620edc84910ee076c41d429583c2079c4c7429383ce07844c94289947226940f3886284ab095443d418d831a210a140c7b9088e1ef213cc44d18d21fd2133c26707d60fb44ec426793e20fc44ea426591f608a447c4263939208a44ea425b893a127c4df425590fa134443b40f587d21ed2036c0f5041201b40764249868e0922126c24d0a45078e2058409081a002c1c0405583c60152127c31b053506461568190849b11f4218424b8676145a03bc2b100ed091626986c2847b133452f41c98b22072211dc4d70fe1021602482b1010908e626487f4845b09b41164237802a00820b1c98303ba21e208dc163023506660ee8198846b07641174233899e)) (q (ReplayFast.packedGroup 6 0xcc07e8c6d177e0d9c15382bd001e011436086bf09a21b0a022c0fd0ed22efc1df85d50b4a0c5418681d1039a01040258355008a1d0437a870d0dc20c1424f8082808b1da41df85d509a20d5416986f30e661c2c39185d90bba1b4c0d48095060a0d6411f80a101c209442b6857302d605a4233847f08f21554054827304e2095c02380450405012e3a386d70e4a1bdc3a1835d014206a404a84cb04a21d2c23481170e05010607e80690b49003e01980fd06ce0af415385a5061a1da40e88bbf039a31b45c5804b021a003c020804d09a21fa43e587e10ec21e243d6877306aa1134035849f07d612c42db8baf0ac6039c470810b0f35013608687630fc61fd43c587af00d6022c08b879c80831fc43f787870f561d7c05c811701f1003e0868bbf01fa1da42d2830b03a20104007804c81070fac638400f89a2003c05080f1024601242138a3d01062312091ca07141e046e1a0856d060903c648888830106249a007c45b049a0914436881d152a02540078ae681070554041404d821a1da40108155009a29541a780951275013622d83150616013403d81a901d6012401783b508ba2cf45978123152903ae5048a110682025427d8bfa80f7244c0178928809b116c126881f164606a410d8b2e8083043407e8769177e01040268a4f10e6290c50a83771269013602680a100f606a40838a3b005e283203dc925005e243a026c855103621ac02481a9121901060208874809700cc5df8c6d009601341ad87f5098e1fda026c35b0fdd012e01980fd06ce0af46368b8b0b4a0c3407e876903a22efc026804b0042055403d80eb09a2131c50e81f3149503ae0758209143503ae265834d005e287a03dc45b049a0564591404d839a012c01e8041009a01ec1a68a4280f705dc28483bb107213140178a18809b26dc4d583471331010650b8a5b005e291201ec34910e500ce019803d00820cac2eb86cd01e21c6c2e885cf0e3e013438384c70e4211c43748bbd0df6046c09f8187032e0be2026c03d006601340fe84a9059a03ac2ea404d808203c4019803d05b50106019803d0e3a1ad438f804105961c1c026807b0d9a030c1ae849f17161c4c18f82c718d62f5c2c980d7061617541698355088e0f1c0c7850907760fdc2bf407b83060b1c026c4d10e35010601e80330e3e1c745c587130d6a013437482f508b60c0c2ea8095098a1c840fe86fb0372028c2348a7304a100f6019803d01e20104361807789aa1afa020c03d06560d9406a8bd1057a002c2eb82a701e200cc5c58077106204b426a86d30de61c2c2ed807b177a175407c823101d60bbc0208bce825b1b5c392870f0dee1cd404d8743063e2f2406181d9047e1754285822f04ee154c21486bc819b135403d40b58d8e07dc364407b8da60b3c3794077807a03c40198061814a133c26a874a807b00cc1008077007a00cc03d81b70baa026c269806081371b5c38780510ded01ee0fe804d077e082c2ea807b09a60d5437a80ad04e901ee36b86f70e060774283407783060b1c01982b309aa135c3a340618e1a1b5402886f4807b04b4019c03d00661efc019803d00c203c419585d706be1d542f785f110621e843be8bbd0f2206c409f4061807a00cc3de8345171600f401987b30f760b1c6358bd70b26060c06b830b0eaa07943db80610f7e0ac41a085b70ada1ee43de831d05020d541708227050e0a341a583e703f20d0c2584061806600f43e087bd098a1efa019c03302ae00f45c5806117a20cac15e85d70016026c23884d50c021f343f1876300d620c43d780c303b207e403b807a8137133c26a87f880c300cc01e84d7040d00ce030803d171600cc5e8832b01e211c415382bd0bae17dc3f885f50f921f7c3af83410a7a026c3d580c303f212942538253092e06c40de8786813705b43c34033971603b41638c6b17ae02d409585930306035c185809b0286066c01987e10bf61eb406181f9094a13741fa80cd03c60f0408c82b480672f5c18a812b09a61f8c3d780330b561e720cdc7cd09a61f2a0a1c76109a61d8a03bc4a5094e065c46b4061807a016c07882c90fe5016e02d87f709a61fe202dc4cd047100f601e807700b60184024814317a20af4005819b038a02840f9865d13c623f421389dd046203ac254898b177a253c08dc20502350716195836501aa2f4415e800b0576012418f88450c16213411f8811038a211c11882770236089c10282590b3620920e2c60b121a07dc0cb813f1049066e0cd81f313ca131c4f1419b909a131c427414380c200f403b805b028607141b584d1109607cc4f0414380b601dc0cd4061807a01dc02d8b8b1082195432b89cd09a2131c4e589cf17a207141f18471054e271406a83410ada23e418289c7046203ac17784a9179e26245de8041129901363b480eb01aa12ac0a1403d83aa01242eb80f306560c8c18a8183057a0a9c03b805b033600f4026806109a227a44aa89910252240a030c9f513c627ac4ab83b505a6028c23480608337107c0cd8b9f098e27da0eac5d7065601dc02d8b8b1746272a0cdc33f13f101de02d807703362f4419582bd06ca035c26784d503aa08d426a815703ae07cc093897103fa26b406181d9045e24a20ebc47100160cac0ab8619106220f40eb8833040a12f408d834b042a0a2c1ce8395087d08d626a84cf10fa) (ReplayFast.packedGroup 6 0xf3c0b08125016200b4247803e8053267447a802b1365006648d885f00a2268200ac0130656003c00c812f0b261da400a80410676175c06a803d0716089c014872f13b62804432892109aa069451981af05822892014c2a7099200a438a884313860b0418f804913a208fc1b180868083003c00a8019025e164c009832b13b21cb451c891f13fe0cec2eb84cf0fb2218c51881a5058206bc511401980260cac007801500320cec2eb803d008e132402040478e2a210c4e1830911f5006600a832b13b21cb451c891f13fe0cec5e885d7099e1f644318a31012a0b0400c8a22808321941678920807b1ed426487da802b00545f0802913b613545194029898e13244ea401593b228e42678be11461004e0078013002a0cec01480fd030a07443b48021007a28dc3a487f714ae24f450e8c1d04d2025452e8075149500f619d8041183a09a4023803d093a0d5c26383f1149e24d41de87ef0962302c182403d8fea00f452a4047946a131c51740418e561b0437a8747077e17541a9849d18e500a601482ca807b24ec04a8a491436065452d403986a60254114858b02dd0056009800f002a0cec07e8185039a07441b38769012e0a9c0108039183a09a41ad834d007a010409e8a588083010426889bb146624e450c8129006205fc12a4041927e287c52f8033147100f626284cb008e285c49b8a51077a00f201cc091077e175462f8039098a1cbc36286f90e4e1cdc1f8809503d900e62ea80970e5a1bdc361858f0e4a00e439a403d845200e61368b91012a06a40378145031500ce04a8074806309b40be4029983a06ca00ac013059630745d681348027004c39f8014803f24e4160892a802b0cec01980290026003c0c285a5039a074418a825b0072008400f87e914ae24bc50789b1002a012443680a10186105c0f38c46803f018c1f880fd06ce0a9c0e8818500e2003c01e845b008203646108031003e11340a7401f803e2442020c45b157a2ae422686cb1846244200ac5a5061a03f4038800f002900f63c4827902061f2a01cca370fae04bc48e89a3060a04a42b68967175e07bc20b8860806700a4009833b001e28d43fa8a55127603f40c281d1012a0c6c1b38a1b0042110c15380490452018c2b980ff0aba292413f82c10422296a014c33b0066004c014803914b203f40e681d106ae163426889b51192294c0f883f118be12c41768a40807300a40198013063200e422384d101fa06140e8836700420a9c03183f102061f3c48a8a19012a317c2e1826d141500e600980330052003c3fc893f01fa06142d281d10352025401c8a1f061a00842bb804900961384141887c8053004c038800f098a132c01e87eb14a203f40c285a503a2317c508830d004228fc024804b005e00a201ec4cb098a00cc009831901fa06140e8836700420a9c031803d00820d6c3e6852f18be08a45c887e28083028426d893718be01ea01ec0130996131401e80410ec500f6019801303a2008403185a5061a061407e8319001e012c01e885918be012407f8868809701c400aca9b01d2085c0a680148067003c0978033009628e43ed82eb088e02840448920809700cc06e800f025e004c0e684c50fb2247c4d28289049d00ce007812f002600cc4328a390fb607bc0e6896b124204a44d34047898a132c51840338026003c16f85a5061a074407e8071001e2a6c0748217029a08da009c33b0026013c01987bd13ee2644250804713960124025831f0ed203cc42580a10186105c0f385090a1614cc27f80b71205012e02780330f7a004c02389cb009201c400782e913ae27a418d82291206025422185730aee1554270825906020cba023c32917c22e3c2eb89ef00962782019c04f0066013c009800f008e04d45f0804d0b261da416080f300b61314189405b86d60da2026c00f00b6011c09a8be10642013426289ed139e111c0608049056e08a403e85730aee122c2aa84e104b20c04499404d801e013202dc11502c9013e027805a80a701242fe404f80a6004c00781ab17c2013c0b28a61137e0dcc2c98769058203cc52582fd10f5013e0d58be1001e132451a8a1b028e013c015828f14aa0dd4079876880030c7c1a98443045206d4047809304fa096413f825d04de09041218001053d014e02d800f00a6164c3b480f309a6135c266823d17c20b041b6405380ba134c26b84cd028e296409a802b17c20da2009c01300e2003c02989d713ee073c4fa807f00c60fc45d889ef17c20ba44e580650b261da416080f313c20cf442583630ab101961c7810313d1014e00981cf006601fc007804d173e13145f089db120e273c03183f108920adc08189ed0b261da416080f306e101364ec89050352011c4f88be1139a012405389eb0b261da416080f306d5004e0078013009a06ac0a3805b17c2013c2648a4b07ae0dca027ca351492286c160802b0b262952026c013001e134c26b84cd026a051c02d8953149a2f8416083690b2600ac52c401380ca073c147800f0026016c0d5802117c2054c02684c902ca2874031801d0b820212026ca6114360c7c024837501b6019c4c14013839e0a3c038800f00b6134c266813512a62f8450f836d0092175c1918012801f0cec007404b932227dc087884a808f134426589f8808b0c74035804e801f014c00740338f7e13143e0400f9716))) (q (q (ReplayFast.packedGroup 6 0x69c19d800f025e112c59780d509a606ec3ec40538b56000201ec03d00ae014c3aa405780e2019c02b40718d9a01960248064808301044e6404793b204bc02387b4805f01bc05084db0baa28fc0178a1080df2164437802b0dad017e0678000803f2f84000812b0676003c00f805f00e2082c03786f50f12244449381af103901be269806e80e31ba4408819d05ed01be37b878b00f6207a02fc33b001e000400f81b917c203cc06282e7006a032c034820b00ba24ec0e5878880bb06e402f805c80d306e4031c19d043d017e0d0805f00c2134c071406188b62a7c5ba8049077d01760dc88f909c6244c0e5819a803f2f84095833b03fa1cc4065801f00ba02ac49d405d80ba017e269878a80bb0174269805e803f007c374405f80f61bda02ec81109a6207a02cc873136e0bf4521403b8076286a01ec3570e2626243d9849f0079015e2ea870700621c5a029c7a10f6e00c43dc404f893e20d201dc747007601243fa40418e3e0dac3df403f83fe0622009c4d50fa900060098bbf00260cac0b88000806f24044f380950f75007e3be881111f2015c47e401d80d6068c274801580c6165a000c01500020cec00e82c90f8208ac3fc401d80260cac5e882a70bae0cec5f082c1003e00dc3e086c50eca1f3c3f2863f05fa15943d8855b039e0074010403789921ad43aa87b30f6e18fc020856b00fe14440e782e50f41007e3fc86c30ec61efc3e687e303c208fc24080270ef5000600a80370002029403082d6800300dc009832b06ca035c06a80d117a20a9c2eb800f003e00041ab803f057e013c4f9884f139e0fa4050804900a6073c483842713da0894177838b0a8602ec27b8007152e0bc402c4053939e012418f89f300420fec0318155066a29fc029811f02421624275849313da0eec61e404f898e127442489c901420c7c024805d039e24044c78079009d017601083fb04ce018c53f8589026e279c1318ad2807f0d5c01f89f3109e2794189826d00d6073c04e8020807f0d5c263849d1092277c0bc8041018601fc0e7898e8003007c01b801306560d9406b80d517a20a9c2eb800f13e221344fc80a1007e278c15f89cd063e012400081cf120a264c14984a1009f105c0618c4680032734024866d0cd227c401083fb04ce018c0aa8a7f00a6162427584ed13d6156c1dd8553000100fe136806b0806037c19c80c3013a0cc200fc03700260cac1b280d517a20a9c2eb803f0992135443b80a1009e0a3c15f8a19003e0694015893314a613ec27e838b175e156c1138bc9128e01744dd404f8992135443b80bf148e0bf44dd81cf0042018c0a985f9003900fe01b80130656175c5e8803f0142013c15f805f14be287c49f8157063e01240d280bd023a14040ec84ef1382014c0e780f680bf028426781e1126e285c0d28933023a13ec0a98baf00422f240e789b8809f004c19585d7006e00fc1b280d517a20a9c00782d1009e297c526893f02ae09b4035805f14b20e2c11380690042073c0c089c080d3018c1f680810b8209fa02fc35300a202744e0805d839e0082027c4cf03c2291449b81a3034a14f410981530042073c4a489b9013203e201fc23310e900de009832b06ca03545e882a70bae02cc0078be1058200dc01f87210e3e1c5c24e826d009e175416a82ef071605042a180bb088a089c001800700ba0fc4016807e80bb0d5c4a2827a809f02cc025c027059900fe01b801317a20b045f0832b06ca035c06a80d10bae02cc007804b09921be436c803f0e4d012e009832b0bae2f845e882c1006e0d9406b80d501a202cc00786f70dae1c9401fc0390baa0b54177838b0282150c05d84f70006001c0ad803f005a074a01fc00f039e017c010805d026500e618f8038806f004c5e882c117c20cac2eb8037007e213c4e789e5035e0a8423a8306807f00dc0098bd105822f84195836501ae035406882a70bae02cc007804d009e00fc0e7804b00cf012403280a100b6015e024823f00d6064402b898c80cb0c7c408818d108a211c3e38bb7060900fe024800f0042018c1f8803f05aa0bbc05d8a7f00bb0f7c2a4403f80c6012418f8357007e0284020805b91fa109c4ee404f893a0d5c4e28841007a010419b404d816621344e689e3035e0a8423a830e80830d8c2ac801c807f06344448844807b26244e28311108100de0098bd105822f8420f832b06ca03542eb80b3001e00dc02680410042073c025804f009200f401f81a502020702027c99f10b60bf4505404180260cac2eb836501aa2f845e882c1009a0a9c031815300820e2c11389470ac213c402981c30101013643e893f143e0abc526404182a6018c01e804101420d5c1f8804d063e014c09384eb09da08642ad85b909fe0ab40af404d9426116448a404194b2287c1558a4c806f004c5e882c117c20cac1b280d701aa03442eb80b3001e132402081d3006e012e16a82ef071605042a180bb0006001c01640378052012c026802b103e00dc494404d90b20144489404189920b045f082a7001e073c010806302a6010402582d5039202ec02f804d009204ec21b8a7c809b2164504806b06c616c2025c86f142200dc51f40418992012c0208053010201ac504404b903e216404a8138808313b427f84e9063613241b1816f125100fe47b82fd003d00f6438885b00562082016c4f70046) (ReplayFast.packedGroup 6 0x1c5c78001000a2f44153800f08e220c4008800d088a00540d28017003a28fc02889ac803b0284136806b1126126c3fe817901be0234285835308020bfc29689b305522e144bc401781420ce40618275136500560508931125223d41a9826d00d6030c08888928023247c09780511349001e5c78001000a2f44153832b0bae0cec007886310d221bc00381cf107a1d8c40f81a5063602541a9826d001a11142b78c7b02620c042b688330ac60a44154400d87a610fa003c005000220c40e94003800200141f180d517a20a9c19585d70b5a11c419d800f02562f84005800700060cac0958011008e003417580150096175200ac471002a1df43d987b70f720d042268229062e1e3200ac47101420054150804900b500564e388f902362712008c71f009a1efa006c0470d9a210442680650ea9001e000812b00162f8400283e301aa0cac2eb84710676003c006800385aa061c13b82ef0a8602ec22980030012001c5e0802d084900365f0800102562f44153832b0bae16b419d800f001a0bac0088017003a007c00a80210baa1f7431f82fd00d615ac3d4851103fa1fb43cb4021802a000409585ad0676113411481b50ada15cc2ae80210d7609b414e859f0d650086000812b17a20a9c238833b0682251c3b781cf0f4e2ef42d58794802b2f84000812b17a20a9c2d6847106761adc3e282fd00d60d043d184e9039e00543b5401f801e0cec2d6832b0bae2f44153800102562f8400e82eb001611c409787d10d721f0c2f9844d06820c5c1c2853d0ada125c170819700460f1c3c98213177a054c0f581cf0ed9007635787570eb20a543ad875d062e11340da8b910ada15cc2b1855500e608b200bc12b00160a9c23886b10e9e1e0c3bf85e90f02005c3c24011801e000419d8bd10b5a0cac2eb8be1001a04ac15384710022069400d801d014211642ea801f054224cc27d8baf1792167c4d4401f940609b417e806b17fa265a00ec1a50256002c238832b003a007c2ea8611070a10fc2d583c7105a028c08e8151081e20ac43f8438803f00ac01380b4803b214c0fb8023104d006e097810108b2028414d4011800211c45f0832b001e03240958bd1054e175c2d680110036028400e801f0baa0a84491401f863e003c195800108e216b42eb812b17c200440058bd1054e08a400f86ef0b8e00c41c286e7087e12a40e788a90986071c22285830db610cc2438b90803f0284095800b08e20cac150862b070a10fc24b8445032e06d45bf8932803b1bac48582fd04da01ac5fe88ea803704ac00586c70c0e205c40c8813043a01241c2831b0f8e10fc2a884450545004648488150dda0a8448b400d8256002c15384710656003400887eb0f9a1d8c30087d90fc61b0c1a9801784520c5c1c2834101ca10fa008c471034a00440378017007217541508a3e802f2844392831b01d500464318a230e5a0a844ff400d8dee207c489892905421e2a002c33b001e00140088333183a09a400b8105001a27a44f789d70f7a278401989ca801b00140088c1d001a005c08283330676003c00d84d501da293c43982e30072285200dc333065a286c43c8a350072295200bc00d000a004407d8367054e09a460e83330676003c00b838f003a00f426889d50f76272401b89e713be028415c847f003500764ec89cd0f7e24144f589f10066278a00bc4d3001a00140088c1d06660cec007832d01de135c5188a51142e00e45d3400d800a00440368000800b0cec000800f05aa164c3b4832301e6034406a817304ee0dec23b84a5097612f41a882990492031c00680050a4a097c5c982050161004619d8001001e007c00b810500220e3c4f489ef13ea275c3de8353060a0fa40fb857112aa16f40fe84b1093e2642008c01f0022005c082833b0002003c00e802103fa2a1401f803a80430094107804101421164057401d8022005c19d801f020a00040078329092a2e3c1b080d5054e00bc0fe81cf03722a1400e80af041a025426a80ec803b1d1c43c8a49146a058c00e8020805f009426a874100b20b8a012c8790fea26f40288a54802f004400f833b0002003c00b802f004a134c26b80ed02121d0a012c047006a00f4268871b006e279c3dd81a9004a1fea01ec325109100be00b801f08b60cec000800f092a035401781fd039e06e41fd803d071e067403f826716ed00f622d833b09a6135c07681bb14a100be00b8011003e0cec007802f071e00d40d6803505d606a42688849006e2fbc4f3403593b21efc42687a513d500be19d84d30476135c5288ba700a226e200bc01f01dd004600f833b0002003c07980170e6206e40178a8501de087c06280f3092a00d419d8011007a083c021804500c208a4057404589aa2852021c967134604a4097403d8e8e260c50d87f5146a010c52a402f81e60004398801f067606e40178063034e135c179402f801e03cc00080c5092a00d419d80110e62032c02e8068803f0cec000800f02562f8400f805f005e16ac542803b0e3a27844e5884b035e1ef201dc03b007a011436087610f361f2c3f08c7d03ba1c12022c0ad008211642ea8a0f035e28f2020c245064d00f651a872b13fa04bc3eb8049020100be02f801f17c20004095833b001e014c0dc802f008e01042cf803c805f116c19d805709a600bc3e687630fc61e7402286c280af)) (q (ReplayFast.packedGroup 5 0x24dc0158a50801b20c4008400b800a001c195800f0006175c2d6833b0016077c0068015819a1752006c00f067600142d6832b0bae001c0058003001a135442a886b0056206a006c01b1029002e431876300de207a003c001000a0f8c06a8bd1065616b4238833b171e002c003800d0b9e00542ea894905990036000800507c60354007833b17a20a9c0018b8f000e16b419585d7002e007c01082ef08e209dc130825f037e027c22281870016008c1ab802707d2009432e800c804f003c000833b000a16b419585d717a20a9c1f18003171e001c00b8471003e008406a827704be098417781870016198c006402380020014238800f06762f4415383e300062e3c00385ad0656175c00b801f0042035413b825f04c20bbc0c3800b0cb20032010c47105d60084011877d0f761edc3dc80f500d60d0422685b7004a12c4180834309363062011c47100460fa41e980a108e20cac21f8497088a065c01288fd020e2772012c06b068209b42db8893093612c2011c9e71202046c4ef402191f62744097811b0f69007e0078001067600142d6832b0bae2f4415383e300062e3c00380170016035423888111092182c3aa884303b60d5c00e8015108d007618281f7089a15c441285bd03fa013c2584017801611c438f866b13b21efc426890513c60284035826d1126126c25481131326065c061819101be0bfc2008055098208144ab4007800200142d6832b07c6000c5c78007002e11c40c380d505de2f4413b826104be0074005800d09aa176a00ec001000a11c41f180d505de061c0058003003a007c26a800b1062003432482fd0d1d007e000800508e20f8c06a82ef030e000c007800d09aa1a0a00ec001000a11c419583e301aa0bbc0c3800b0006175c26a86130019005e00380050656000c2eb85ad0676005c2ea80cd00ed005e00e8017000e2e3c00780050002000c19d8831002613543bc401d802e02840038b8f001e001419580010006175c4188019003a116426a8711135d007626a88f105fa249200cc12f09aa006200bc007000a0cac00080030bae0cec0ef883109aa20ec435881b0252252407c4007971e002c000800507c6035419585d70b5a2f44238833b000e1b0c2f188310136175400ac18704ee0bbc130825f0019001e5c78003000200141f180d517a20cac2388007030e09dc177826104be0054238832b092e065c0058831001a1a8c34a864f02ae05ea00ac001000a11c419583e301aa0bbc0c3800b0bae1864006c471105e22840b38119075d001e5c78003000200145e882a708e20cec003800d0f161fc43f18157068214f441887af03b20f244a4879c801b) (q (ReplayFast.packedGroup 4 0x11c419580c917a20a9c31388f911fe18a41328a750b7623a424f817504d60d4425284a704a610fc24b8445032e06c417d84b0802723b44f382231201004617588111092076c00e8846801b2734426890513d60124050809501a60cba004c0050b5a003c5e88003000e0b44195800103f60f8c06b80d508e20b540c3827705de150c2dd822109ee114c00481d30826228426081670696091c152814d02960522005c005000616b419d800d002201dc008800f001a002c00280070b5a2f4400182d1054e004c26a800f05d60cec00087c90fce1e1c18b8229089a0b842b9855d128e1dc40e787ab177a236407c40138022003400780030676004a008c00d000a0cac00185d70b5a0054006800b000a001c001801109aa02842d6800f17a20b4400082a7002e069422c8a0d126613ec27f8baf0a7e2f240b689ae802f243c4968049045220c420d88f105522f2407c850b033e07a2008c00d000a003c001832b0002175c4188018801b002c00285ad001e2f44001800705a2000419d800d0f161fc436181571062106c3d782a9018606643ce400d8016001c00285ad001e003437b87250e5a00e42ea400d8016001c0018001000a003c006801102ae005c0c088310051005e0ab80a10c6a244c31b812711ca07f401481d9023a065c09f4011942e) (ReplayFast.packedGroup 3 0xc00780050002064c0c280fd06ce0b442d2830d03ea057408b824a800b000c2d2830b0b0a0002001c33b001e001419585ad0bae000c00380090016011c006877d0f761ecc3df87b901ea005c175844d0f4206d424f8c70801b003c19d80050b5a0024003832b0bae002c023800108e2032400181fb07c6035400686e90e261c7c38d85d504520fa404a8af4801b003c19d80050b5a0024003832b0bae002c0238bd100060b4400081fb07c6034400682eb0022028400983e9002a005c00c898d177a23644a84019860a11342138571009216f414b8988802f20c4000401585d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18994 : (runProg 6 (evenMask 217) (s18994,get4 s18994 0) p18994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 57] [40] 0 0 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  intro h16 h64 h78 h84 h87 h90 h94 h112 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s18994 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5214,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1614,Z5795,Z1614,Z1614⟩,Z2787,(R Z4114 u126 126)⟩,⟨⟨(R Z377 u16 16),(R Z5439 u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1967,(R Z6732 u16 16),Z1967,Z1967⟩,(R u64 Z3059 64),Z4628⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5613 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z2223 43),(R Z7302 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3436,Z4846⟩,⟨⟨Z1322,Z5704,Z1322,Z1322⟩,(R u113 Z2521 113),Z3722,(R Z4983 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5246 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5817,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u64 Z2845 64),Z4356⟩,⟨⟨(R u43 Z519 43),Z5467,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z2043 u111 111),Z6861,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u45 Z3121 45),Z4712⟩,⟨⟨(R u84 Z1034 84),(R Z5631 u90 90),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u43 Z2252 43),(R Z7340 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3563,Z4867⟩,⟨⟨Z1420,Z5728,Z1420,Z1420⟩,(R u113 Z2558 113),Z3830,Z5002⟩⟩,⟨⟨⟨Z141,Z5268,Z141,Z141⟩,⟨(R u43 Z1792 43),Z5842,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2937 113),Z4500⟩,⟨⟨Z618,Z5493,Z618,Z618⟩,⟨(R u112 Z2083 112),Z6934,(R u112 Z2083 112),(R u112 Z2083 112)⟩,(R (R Z3262 u111 111) u128 128),Z4748⟩,⟨⟨Z1108,Z5654,Z1108,Z1108⟩,⟨(R u45 Z2310 45),Z7411,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3618,Z4898⟩,⟨⟨(R Z1488 u30 30),(R Z5752 u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u84 Z2661 84),Z3879,Z5020⟩⟩,⟨⟨⟨Z247,Z5289,Z247,Z247⟩,⟨Z1875,(R Z5872 u126 126),Z1875,Z1875⟩,(R (R Z2998 u90 90) u126 126),Z4568⟩,⟨⟨(R Z747 u16 16),(R Z5594 u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2176,(R Z7175 u16 16),Z2176,Z2176⟩,Z3326,Z4810⟩,⟨⟨(R u84 Z1240 84),(R Z5678 u126 126),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z7593,(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩,Z3679,Z4934⟩,⟨⟨Z1582,Z5771,Z1582,Z1582⟩,(R u113 Z2718 113),Z4040,Z5039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5220 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1618 87),(R Z5800 u126 126),(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2815,Z4212⟩,⟨⟨(R u1 Z414 1),Z5444,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1993 u110 110),(R Z6766 u16 16),(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R u64 Z3065 64),(R Z4644 u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5617 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z2228 107),(R Z7320 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3462,Z4853⟩,⟨⟨(R Z1330 u30 30),Z5708,(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u49 Z2527 49),Z3739,(R Z4988 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5250,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1742,Z5825,Z1742,Z1742⟩,(R u64 Z2858 64),(R Z4432 u90 90)⟩,⟨⟨(R u107 Z548 107),Z5472,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z2050,(R Z6917 u16 16),Z2050,Z2050⟩,(R u109 Z3147 109),(R Z4724 u126 126)⟩,⟨⟨Z1051,(R (R Z5636 u90 90) u126 126),Z1051,Z1051⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z7351 u16 16),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3572,Z4877⟩,⟨⟨Z1429,Z5732,Z1429,Z1429⟩,(R u113 Z2613 113),Z3858,Z5006⟩⟩,⟨⟨⟨Z159,Z5273,Z159,Z159⟩,⟨Z1833,(R Z5850 u126 126),Z1833,Z1833⟩,Z2959,Z4538⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5498,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u112 Z2090 112),Z6961,(R u112 Z2090 112),(R u112 Z2090 112)⟩,(R u64 Z3268 64),Z4772⟩,⟨⟨Z1144,Z5659,Z1144,Z1144⟩,⟨(R u109 Z2323 109),Z7424,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3637,Z4902⟩,⟨⟨(R u94 Z1499 94),Z5757,(R u94 Z1499 94),(R u94 Z1499 94)⟩,Z2668,(R Z4000 u90 90),Z5025⟩⟩,⟨⟨⟨Z300,(R Z5296 u126 126),Z300,Z300⟩,⟨Z1888,(R Z6242 u16 16),Z1888,Z1888⟩,(R u43 Z3009 43),(R Z4581 u126 126)⟩,⟨⟨(R Z772 u111 111),(R Z5598 u90 90),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z2195,Z7191,Z2195,Z2195⟩,Z3392,(R Z4828 u90 90)⟩,⟨⟨Z1260,(R Z5685 u126 126),Z1260,Z1260⟩,⟨(R (R u112 (R Z2486 u111 111) 112) u128 128),Z7671,(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩,Z3684,Z4956⟩,⟨⟨Z1591,Z5776,Z1591,Z1591⟩,Z2748,(R Z4070 u90 90),Z5044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5237 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u64 Z1643 64),(R Z5805 u126 126),(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u87 Z2823 87),Z4230⟩,⟨⟨Z469,Z5453,Z469,Z469⟩,⟨Z2017,(R Z6772 u16 16),Z2017,Z2017⟩,(R Z3099 u128 128),Z4660⟩,⟨⟨(R Z934 u90 90),(R Z5622 u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z2240 107),(R Z7328 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3467,Z4858⟩,⟨⟨Z1383,Z5714,Z1383,Z1383⟩,(R u113 Z2549 113),Z3765,Z4992⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5255,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1774,(R Z5833 u126 126),Z1774,Z1774⟩,Z2872,(R Z4456 u90 90)⟩,⟨⟨Z559,Z5480,Z559,Z559⟩,⟨Z2056,(R Z6924 u16 16),Z2056,Z2056⟩,(R Z3183 u30 30),(R Z4738 u90 90)⟩,⟨⟨Z1095,(R (R Z5641 u90 90) u126 126),Z1095,Z1095⟩,⟨(R u107 Z2278 107),(R Z7370 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3589,Z4883⟩,⟨⟨(R u84 Z1448 84),Z5740,(R u84 Z1448 84),(R u84 Z1448 84)⟩,Z2628,Z3864,Z5011⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5277,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1841,(R Z5858 u126 126),Z1841,Z1841⟩,Z2971,(R Z4548 u126 126)⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R Z5506 u126 126),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z2098,Z6997,Z2098,Z2098⟩,(R u64 Z3275 64),Z4778⟩,⟨⟨Z1201,Z5666,Z1201,Z1201⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z7442,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3653,Z4925⟩,⟨⟨(R u94 (R u78 Z1559 78) 94),Z5761,(R u94 (R u78 Z1559 78) 94),(R u94 (R u78 Z1559 78) 94)⟩,(R u84 Z2673 84),Z4012,Z5029⟩⟩,⟨⟨⟨Z353,Z5302,Z353,Z353⟩,⟨(R u45 Z1904 45),Z6527,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u107 Z3031 107),Z4588⟩,⟨⟨(R u78 Z806 78),(R Z5604 u90 90),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z2206 u110 110),Z7246,(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3399,(R Z4832 u90 90)⟩,⟨⟨(R Z1301 u90 90),(R Z5691 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u113 Z2507 113),Z7710,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3710,Z4962⟩,⟨⟨Z1605,(R Z5784 u126 126),Z1605,Z1605⟩,Z2754,Z4084,(R Z5052 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5241 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1657,Z5813,Z1657,Z1657⟩,(R u87 Z2831 87),(R Z4246 u126 126)⟩,⟨⟨(R Z484 u14 14),(R Z5462 u126 126),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z2025,Z6827,Z2025,Z2025⟩,(R Z3104 u128 128),Z4672⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R Z5626 u90 90),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R u43 Z2245 43),(R Z7336 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3501,Z4862⟩,⟨⟨Z1414,Z5721,Z1414,Z1414⟩,(R u113 Z2554 113),Z3799,Z4998⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5262,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1781,(R Z5837 u126 126),Z1781,Z1781⟩,(R Z2888 u128 128),Z4472⟩,⟨⟨(R Z588 u16 16),Z5487,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z2065,(R Z6928 u16 16),Z2065,Z2065⟩,Z3237,Z4743⟩,⟨⟨Z1101,(R Z5649 u90 90),Z1101,Z1101⟩,⟨(R u45 Z2301 45),(R Z7385 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3596,Z4890⟩,⟨⟨(R Z1462 u90 90),(R Z5748 u126 126),(R Z1462 u90 90),(R Z1462 u90 90)⟩,(R Z2652 u20 20),Z3874,Z5015⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5283 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1859,(R Z5862 u126 126),Z1859,Z1859⟩,(R (R Z2994 u90 90) u126 126),Z4558⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R Z5589 u90 90),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7064 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3317,Z4783⟩,⟨⟨(R u87 (R u84 Z1232 84) 87),Z5671,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7568,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3671,Z4929⟩,⟨⟨Z1575,(R Z5766 u126 126),Z1575,Z1575⟩,(R u49 Z2694 49),Z4033,(R Z5034 u126 126)⟩⟩,⟨⟨⟨Z365,(R Z5310 u126 126),Z365,Z365⟩,⟨Z1943,Z6716,Z1943,Z1943⟩,(R u107 Z3042 107),Z4612⟩,⟨⟨(R u78 Z817 78),(R Z5608 u90 90),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u43 Z2214 43),(R Z7295 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3420,(R Z4837 u90 90)⟩,⟨⟨Z1310,(R Z5696 u126 126),Z1310,Z1310⟩,⟨(R u113 Z2513 113),Z7799,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3716,(R Z4979 u90 90)⟩,⟨⟨(R u87 Z1609 87),(R Z5788 u126 126),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R Z2781 u126 126),Z4109,(R Z5056 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5216,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1615 87),Z5796,(R u87 Z1615 87),(R u87 Z1615 87)⟩,Z2795,(R Z4116 u126 126)⟩,⟨⟨(R Z378 u16 16),(R Z5440 u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1969,Z6742,Z1969,Z1969⟩,Z3061,Z4634⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5614 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z2224 43),(R Z7303 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3437,(R Z4847 u126 126)⟩,⟨⟨Z1323,(R Z5705 u126 126),Z1323,Z1323⟩,Z2522,Z3724,(R Z4984 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5247,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5821 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u64 Z2849 64),(R Z4362 u126 126)⟩,⟨⟨(R u43 Z522 43),Z5469,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z2046 u111 111),Z6865,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u45 Z3125 45),(R Z4714 u126 126)⟩,⟨⟨(R u84 Z1035 84),(R Z5632 u90 90),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z7341 u16 16),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3566,Z4872⟩,⟨⟨Z1423,Z5729,Z1423,Z1423⟩,(R u49 Z2576 49),Z3847,Z5003⟩⟩,⟨⟨⟨Z148,Z5269,Z148,Z148⟩,⟨(R u43 Z1793 43),Z5847,(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2942,Z4512⟩,⟨⟨(R u45 Z634 45),Z5495,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u112 Z2084 112),Z6936,(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R Z3263 u111 111),(R Z4749 u126 126)⟩,⟨⟨Z1111,Z5655,Z1111,Z1111⟩,⟨(R u45 Z2311 45),Z7413,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3620,(R Z4899 u126 126)⟩,⟨⟨(R Z1489 u30 30),Z5753,(R Z1489 u30 30),(R Z1489 u30 30)⟩,Z2662,Z3881,Z5021⟩⟩,⟨⟨⟨Z263,(R Z5290 u126 126),Z263,Z263⟩,⟨Z1876,Z6023,Z1876,Z1876⟩,Z2999,Z4574⟩,⟨⟨(R Z748 u16 16),(R Z5595 u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2177,(R Z7176 u16 16),Z2177,Z2177⟩,Z3327,(R Z4811 u126 126)⟩,⟨⟨(R u84 Z1244 84),Z5679,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),Z7614,(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,Z3680,(R Z4935 u126 126)⟩,⟨⟨Z1584,(R Z5772 u126 126),Z1584,Z1584⟩,(R u113 Z2719 113),(R Z4042 u126 126),(R Z5040 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5221,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1625,Z5801,Z1625,Z1625⟩,Z2818,Z4214⟩,⟨⟨(R u65 Z440 65),Z5450,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1994 u110 110),(R Z6767 u16 16),(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R u64 Z3070 64),Z4648⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5618 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z2229 107),(R Z7321 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3463,Z4855⟩,⟨⟨(R Z1333 u30 30),Z5710,(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R u49 Z2529 49),Z3741,(R (R Z4989 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5251,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1745,(R Z5826 u126 126),Z1745,Z1745⟩,(R u64 Z2860 64),(R Z4442 u90 90)⟩,⟨⟨(R u107 Z551 107),Z5477,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z2052,(R Z6919 u16 16),Z2052,Z2052⟩,(R u109 Z3150 109),Z4728⟩,⟨⟨(R Z1065 u23 23),(R Z5637 u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z7355 u16 16),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,Z3574,Z4880⟩,⟨⟨Z1432,Z5734,Z1432,Z1432⟩,(R u113 Z2616 113),Z3859,Z5008⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5274,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1837,Z5851,Z1837,Z1837⟩,Z2962,Z4540⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5503,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u112 Z2092 112),Z6967,(R u112 Z2092 112),(R u112 Z2092 112)⟩,(R u64 Z3269 64),Z4773⟩,⟨⟨(R u87 Z1182 87),(R Z5661 u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 Z2325 109),Z7430,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3639,(R Z4903 u126 126)⟩,⟨⟨(R u94 Z1501 94),Z5758,(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u84 Z2669 84),Z4004,Z5026⟩⟩,⟨⟨⟨Z309,Z5299,Z309,Z309⟩,⟨Z1890,(R Z6246 u16 16),Z1890,Z1890⟩,(R u43 Z3015 43),(R Z4582 u126 126)⟩,⟨⟨(R Z773 u111 111),(R Z5599 u90 90),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z2202 u110 110),Z7200,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3393,(R Z4829 u90 90)⟩,⟨⟨Z1261,Z5686,Z1261,Z1261⟩,⟨(R u49 Z2490 49),Z7683,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3688,Z4957⟩,⟨⟨Z1601,(R Z5777 u126 126),Z1601,Z1601⟩,Z2749,Z4076,(R Z5045 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5238 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5806,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,Z2827,Z4238⟩,⟨⟨Z474,Z5454,Z474,Z474⟩,⟨Z2018,(R Z6775 u16 16),Z2018,Z2018⟩,(R Z3100 u128 128),Z4664⟩,⟨⟨Z956,(R (R Z5623 u90 90) u126 126),Z956,Z956⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7330 u16 16),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3493,Z4859⟩,⟨⟨Z1385,(R Z5715 u126 126),Z1385,Z1385⟩,(R u113 Z2550 113),Z3773,Z4994⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5256 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1778,Z5834,Z1778,Z1778⟩,Z2876,(R Z4460 u90 90)⟩,⟨⟨Z565,Z5484,Z565,Z565⟩,⟨Z2059,(R Z6925 u16 16),Z2059,Z2059⟩,Z3211,Z4740⟩,⟨⟨Z1096,(R Z5642 u90 90),Z1096,Z1096⟩,⟨(R u45 Z2297 45),(R Z7375 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3591,Z4885⟩,⟨⟨(R u84 Z1456 84),(R Z5741 u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,Z2636,Z3866,Z5012⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5279,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1847,Z5859,Z1847,Z1847⟩,Z2975,Z4552⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z5507,(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7018,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u64 Z3277 64),Z4780⟩,⟨⟨Z1215,Z5668,Z1215,Z1215⟩,⟨(R u45 Z2334 45),Z7449,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3654,Z4926⟩,⟨⟨(R (R u94 (R Z1567 u90 90) 94) u126 126),Z5762,(R (R u94 (R Z1567 u90 90) 94) u126 126),(R (R u94 (R Z1567 u90 90) 94) u126 126)⟩,(R u84 Z2674 84),Z4020,Z5030⟩⟩,⟨⟨⟨Z354,Z5307,Z354,Z354⟩,⟨(R u45 Z1905 45),Z6563,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u107 Z3033 107),Z4592⟩,⟨⟨(R u112 (R u78 Z807 78) 112),(R Z5605 u90 90),(R u112 (R u78 Z807 78) 112),(R u112 (R u78 Z807 78) 112)⟩,⟨(R u43 Z2210 43),Z7255,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3412,(R Z4834 u90 90)⟩,⟨⟨(R Z1302 u90 90),Z5692,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u113 Z2508 113),Z7716,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3712,Z4963⟩,⟨⟨(R u87 Z1606 87),Z5785,(R u87 Z1606 87),(R u87 Z1606 87)⟩,Z2763,Z4090,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5243 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 Z1662 94),(R Z5814 u126 126),(R u94 Z1662 94),(R u94 Z1662 94)⟩,(R u87 Z2833 87),(R Z4248 u126 126)⟩,⟨⟨(R Z485 u14 14),Z5464,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z2032,Z6835,Z2032,Z2032⟩,Z3105,Z4680⟩,⟨⟨(R u84 Z1023 84),(R Z5628 u90 90),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u43 Z2246 43),(R Z7337 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3517,Z4864⟩,⟨⟨Z1416,Z5722,Z1416,Z1416⟩,(R u113 Z2555 113),Z3800,Z4999⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5264,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1782,Z5839,Z1782,Z1782⟩,(R Z2891 u128 128),Z4480⟩,⟨⟨Z589,Z5490,Z589,Z589⟩,⟨Z2068,(R Z6929 u16 16),Z2068,Z2068⟩,(R (R Z3258 u111 111) u128 128),Z4744⟩,⟨⟨Z1102,(R (R Z5650 u90 90) u126 126),Z1102,Z1102⟩,⟨(R u45 Z2306 45),(R Z7388 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3613,Z4891⟩,⟨⟨Z1466,Z5749,Z1466,Z1466⟩,(R Z2653 u20 20),Z3875,Z5017⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5284,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1862,(R Z5869 u126 126),Z1862,Z1862⟩,(R (R Z2995 u90 90) u126 126),Z4560⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z5590 u90 90),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7066 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3319,(R Z4800 u90 90)⟩,⟨⟨(R u87 (R u84 Z1234 84) 87),Z5674,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7571,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3672,Z4930⟩,⟨⟨Z1576,Z5767,Z1576,Z1576⟩,(R u113 Z2708 113),Z4034,Z5035⟩⟩,⟨⟨⟨Z366,Z5311,Z366,Z366⟩,⟨Z1964,Z6718,Z1964,Z1964⟩,(R u107 Z3044 107),(R Z4616 u126 126)⟩,⟨⟨(R u112 (R u78 Z818 78) 112),(R Z5609 u90 90),(R u112 (R u78 Z818 78) 112),(R u112 (R u78 Z818 78) 112)⟩,⟨(R u43 Z2216 43),(R Z7296 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3432,Z4839⟩,⟨⟨Z1315,Z5697,Z1315,Z1315⟩,⟨(R u113 Z2515 113),Z7801,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3718,(R Z4980 u90 90)⟩,⟨⟨Z1610,Z5790,Z1610,Z1610⟩,(R Z2784 u126 126),Z4110,Z5210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5218,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1616 87),Z5798,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R Z2809 u23 23),Z4120⟩,⟨⟨(R Z379 u16 16),(R (R Z5441 u90 90) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1970,Z6760,Z1970,Z1970⟩,(R u64 Z3063 64),Z4636⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5615 u90 90) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z2225 43),(R Z7304 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3439,Z4848⟩,⟨⟨Z1327,Z5706,Z1327,Z1327⟩,(R u49 Z2524 49),Z3733,(R Z4985 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5248,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5822,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u64 Z2851 64),(R Z4364 u126 126)⟩,⟨⟨(R u43 Z531 43),Z5470,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z2048 u111 111),(R Z6885 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u109 Z3143 109),(R Z4716 u126 126)⟩,⟨⟨(R u84 Z1038 84),(R Z5634 u90 90),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u107 Z2270 107),(R Z7345 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3569,(R Z4874 u126 126)⟩,⟨⟨Z1425,(R Z5730 u126 126),Z1425,Z1425⟩,(R u113 Z2602 113),Z3848,Z5004⟩⟩,⟨⟨⟨Z150,Z5270,Z150,Z150⟩,⟨(R u43 Z1804 43),(R Z5848 u126 126),(R u43 Z1804 43),(R u43 Z1804 43)⟩,Z2946,Z4516⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5496,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u112 Z2086 112),Z6942,(R u112 Z2086 112),(R u112 Z2086 112)⟩,(R u64 Z3265 64),Z4750⟩,⟨⟨Z1114,Z5656,Z1114,Z1114⟩,⟨(R u45 Z2312 45),Z7419,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3632,Z4900⟩,⟨⟨(R u94 Z1493 94),Z5754,(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u84 Z2663 84),Z3886,Z5022⟩⟩,⟨⟨⟨(R u78 Z293 78),Z5291,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1884,Z6227,Z1884,Z1884⟩,(R u43 Z3005 43),Z4576⟩,⟨⟨(R Z749 u16 16),(R (R Z5596 u90 90) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2178,(R Z7184 u16 16),Z2178,Z2178⟩,Z3328,Z4812⟩,⟨⟨(R u84 Z1245 84),Z5683,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),Z7628,(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩,Z3682,Z4936⟩,⟨⟨Z1585,Z5773,Z1585,Z1585⟩,(R u113 Z2726 113),(R Z4044 u126 126),Z5041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5235 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u64 Z1632 64),Z5803,(R u64 Z1632 64),(R u64 Z1632 64)⟩,Z2821,Z4216⟩,⟨⟨Z459,Z5451,Z459,Z459⟩,⟨(R Z1995 u110 110),(R Z6768 u16 16),(R Z1995 u110 110),(R Z1995 u110 110)⟩,Z3076,Z4652⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5619 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z2230 107),(R Z7325 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3464,Z4856⟩,⟨⟨Z1381,Z5711,Z1381,Z1381⟩,(R u49 Z2530 49),Z3756,(R Z4990 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5252,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1755,Z5827,Z1755,Z1755⟩,Z2869,(R Z4444 u90 90)⟩,⟨⟨(R u107 Z556 107),Z5478,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z2053,(R Z6920 u16 16),Z2053,Z2053⟩,(R Z3153 u126 126),(R Z4732 u126 126)⟩,⟨⟨(R Z1068 u23 23),(R Z5639 u90 90),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z7357 u16 16),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3575,(R Z4881 u126 126)⟩,⟨⟨(R u84 Z1444 84),(R Z5736 u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u113 Z2617 113),Z3861,Z5009⟩⟩,⟨⟨⟨Z189,(R Z5275 u126 126),Z189,Z189⟩,⟨Z1838,(R Z5852 u126 126),Z1838,Z1838⟩,Z2965,Z4544⟩,⟨⟨(R u109 Z660 109),(R Z5504 u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u112 Z2093 112),Z6972,(R u112 Z2093 112),(R u112 Z2093 112)⟩,(R u64 Z3271 64),Z4774⟩,⟨⟨(R u87 Z1188 87),Z5663,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 Z2326 109),Z7432,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3641,Z4922⟩,⟨⟨(R u94 (R u78 Z1548 78) 94),(R Z5759 u126 126),(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,Z2671,Z4008,(R Z5027 u126 126)⟩⟩,⟨⟨⟨(R u87 Z334 87),Z5300,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u45 Z1892 45),(R Z6278 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u43 Z3018 43),(R Z4583 u126 126)⟩,⟨⟨(R Z775 u111 111),(R Z5601 u90 90),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z2203 u110 110),Z7236,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3394,(R Z4830 u90 90)⟩,⟨⟨Z1278,Z5689,Z1278,Z1278⟩,⟨(R u49 Z2505 49),Z7695,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3707,Z4958⟩,⟨⟨Z1602,Z5778,Z1602,Z1602⟩,Z2750,Z4080,Z5046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5239 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1652 94),Z5811,(R u94 Z1652 94),(R u94 Z1652 94)⟩,(R u87 Z2828 87),Z4240⟩,⟨⟨Z475,Z5460,Z475,Z475⟩,⟨Z2020,(R Z6777 u16 16),Z2020,Z2020⟩,(R Z3101 u128 128),(R Z4666 u126 126)⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5624 u90 90),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z2242,(R Z7332 u16 16),Z2242,Z2242⟩,Z3495,Z4860⟩,⟨⟨Z1411,Z5716,Z1411,Z1411⟩,(R u113 Z2551 113),Z3793,Z4995⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5258,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1779,(R Z5835 u126 126),Z1779,Z1779⟩,Z2878,(R (R Z4462 u90 90) u126 126)⟩,⟨⟨(R Z586 u16 16),Z5485,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z2061,(R Z6926 u16 16),Z2061,Z2061⟩,(R u64 Z3216 64),Z4741⟩,⟨⟨Z1098,(R Z5647 u90 90),Z1098,Z1098⟩,⟨(R u45 Z2299 45),(R Z7378 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3593,(R Z4887 u126 126)⟩,⟨⟨(R u84 Z1457 84),Z5742,(R u84 Z1457 84),(R u84 Z1457 84)⟩,Z2645,Z3868,Z5013⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5281,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1853,(R Z5860 u126 126),Z1853,Z1853⟩,Z2986,Z4554⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R Z5508 u126 126),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7053 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u64 Z3279 64),Z4781⟩,⟨⟨Z1217,Z5669,Z1217,Z1217⟩,⟨(R u45 Z2335 45),Z7451,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3656,Z4927⟩,⟨⟨Z1572,Z5764,Z1572,Z1572⟩,Z2675,Z4026,Z5032⟩⟩,⟨⟨⟨Z359,(R Z5308 u126 126),Z359,Z359⟩,⟨(R u109 Z1918 109),Z6638,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u107 Z3035 107),Z4606⟩,⟨⟨(R u112 Z812 112),(R (R Z5606 u90 90) u126 126),(R u112 Z812 112),(R u112 Z812 112)⟩,⟨(R u43 Z2211 43),Z7274,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3417,(R Z4835 u90 90)⟩,⟨⟨(R Z1305 u90 90),Z5694,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u113 Z2509 113),Z7752,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3713,(R Z4964 u126 126)⟩,⟨⟨(R u87 Z1607 87),(R Z5786 u126 126),(R u87 Z1607 87),(R u87 Z1607 87)⟩,Z2772,Z4106,(R Z5054 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5244 u90 90),Z35,Z35⟩,⟨(R Z1676 u128 128),Z5815,(R Z1676 u128 128),(R Z1676 u128 128)⟩,Z2834,Z4252⟩,⟨⟨(R Z509 u90 90),Z5465,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z2038,Z6837,Z2038,Z2038⟩,(R u45 Z3108 45),Z4684⟩,⟨⟨(R u84 Z1031 84),(R Z5629 u90 90),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u43 Z2250 43),(R Z7338 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3521,Z4865⟩,⟨⟨Z1417,(R Z5723 u126 126),Z1417,Z1417⟩,(R u113 Z2556 113),Z3818,(R Z5000 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5266 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1784,Z5840,Z1784,Z1784⟩,(R u49 Z2902 49),Z4484⟩,⟨⟨(R Z590 u16 16),Z5491,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u112 Z2077 112),(R Z6930 u16 16),(R u112 Z2077 112),(R u112 Z2077 112)⟩,(R (R Z3260 u111 111) u128 128),Z4745⟩,⟨⟨Z1105,(R Z5651 u90 90),Z1105,Z1105⟩,⟨(R u45 Z2308 45),(R Z7390 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3614,(R Z4892 u126 126)⟩,⟨⟨Z1477,(R Z5750 u126 126),Z1477,Z1477⟩,(R Z2654 u20 20),Z3876,Z5018⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5286,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1863,Z5870,Z1863,Z1863⟩,(R Z2996 u90 90),Z4562⟩,⟨⟨Z724,(R Z5591 u90 90),Z724,Z724⟩,⟨Z2155,Z7152,Z2155,Z2155⟩,Z3322,Z4803⟩,⟨⟨(R u87 Z1235 87),Z5676,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7574,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3675,Z4931⟩,⟨⟨Z1578,Z5768,Z1578,Z1578⟩,(R u113 Z2712 113),Z4035,Z5036⟩⟩,⟨⟨⟨Z372,(R Z5312 u126 126),Z372,Z372⟩,⟨Z1965,Z6719,Z1965,Z1965⟩,Z3052,Z4620⟩,⟨⟨(R u112 (R u78 Z819 78) 112),(R Z5610 u90 90),(R u112 (R u78 Z819 78) 112),(R u112 (R u78 Z819 78) 112)⟩,⟨(R u43 Z2218 43),(R Z7300 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3433,Z4843⟩,⟨⟨Z1317,Z5702,Z1317,Z1317⟩,⟨(R u113 Z2516 113),Z7823,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3719,(R Z4981 u90 90)⟩,⟨⟨Z1611,Z5793,Z1611,Z1611⟩,(R Z2785 u126 126),Z4111,Z5212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5219,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1617,Z5799,Z1617,Z1617⟩,(R Z2810 u23 23),(R Z4202 u90 90)⟩,⟨⟨Z400,(R Z5442 u90 90),Z400,Z400⟩,⟨(R Z1991 u110 110),(R Z6764 u16 16),(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u64 Z3064 64),Z4640⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5616 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z2226 107),(R Z7305 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3460,Z4849⟩,⟨⟨(R Z1329 u30 30),(R Z5707 u126 126),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u49 Z2525 49),Z3735,(R Z4987 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5249,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1731,Z5824,Z1731,Z1731⟩,(R u64 Z2855 64),(R Z4430 u90 90)⟩,⟨⟨(R u43 Z532 43),(R Z5471 u126 126),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z2049,(R Z6901 u16 16),Z2049,Z2049⟩,(R u109 Z3145 109),Z4720⟩,⟨⟨(R u84 Z1041 84),(R Z5635 u90 90),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u107 Z2271 107),(R Z7349 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3570,Z4875⟩,⟨⟨Z1426,Z5731,Z1426,Z1426⟩,(R u113 Z2604 113),Z3849,Z5005⟩⟩,⟨⟨⟨Z156,Z5271,Z156,Z156⟩,⟨(R u107 Z1827 107),Z5849,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2958,Z4520⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5497 u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u112 Z2089 112),Z6959,(R u112 Z2089 112),(R u112 Z2089 112)⟩,(R u64 Z3266 64),(R Z4771 u90 90)⟩,⟨⟨Z1140,Z5657,Z1140,Z1140⟩,⟨(R u109 Z2322 109),Z7421,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3633,(R Z4901 u126 126)⟩,⟨⟨(R u94 Z1494 94),Z5755,(R u94 Z1494 94),(R u94 Z1494 94)⟩,Z2665,(R Z3998 u90 90),Z5023⟩⟩,⟨⟨⟨Z296,Z5294,Z296,Z296⟩,⟨Z1885,(R Z6234 u16 16),Z1885,Z1885⟩,(R u43 Z3007 43),Z4580⟩,⟨⟨Z750,(R Z5597 u90 90),Z750,Z750⟩,⟨Z2179,(R Z7186 u16 16),Z2179,Z2179⟩,Z3339,(R Z4827 u90 90)⟩,⟨⟨Z1255,Z5684,Z1255,Z1255⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),Z7669,(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩,Z3683,Z4954⟩,⟨⟨Z1588,Z5775,Z1588,Z1588⟩,Z2734,Z4048,Z5043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5236 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u64 Z1634 64),Z5804,(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u87 Z2822 87),Z4224⟩,⟨⟨Z463,(R Z5452 u126 126),Z463,Z463⟩,⟨Z1996,(R Z6769 u16 16),Z1996,Z1996⟩,Z3082,Z4658⟩,⟨⟨(R Z907 u20 20),(R Z5621 u90 90),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u107 Z2234 107),(R Z7327 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3465,(R Z4857 u126 126)⟩,⟨⟨Z1382,Z5713,Z1382,Z1382⟩,(R u49 Z2531 49),Z3763,Z4991⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5254,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1756,Z5832,Z1756,Z1756⟩,Z2870,(R Z4448 u90 90)⟩,⟨⟨(R u107 Z557 107),(R Z5479 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z2055,(R Z6922 u16 16),Z2055,Z2055⟩,(R u64 Z3169 64),Z4734⟩,⟨⟨Z1093,(R Z5640 u90 90),Z1093,Z1093⟩,⟨(R u107 Z2276 107),(R Z7360 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3578,Z4882⟩,⟨⟨(R u84 Z1447 84),Z5739,(R u84 Z1447 84),(R u84 Z1447 84)⟩,Z2626,Z3863,(R Z5010 u126 126)⟩⟩,⟨⟨⟨Z194,Z5276,Z194,Z194⟩,⟨Z1840,Z5857,Z1840,Z1840⟩,Z2970,(R Z4546 u126 126)⟩,⟨⟨(R u78 Z699 78),Z5505,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u112 Z2095 112),Z6978,(R u112 Z2095 112),(R u112 Z2095 112)⟩,(R u64 Z3273 64),Z4776⟩,⟨⟨(R u87 Z1195 87),Z5665,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 Z2327 109),Z7434,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3652,(R Z4924 u90 90)⟩,⟨⟨(R u94 (R u78 Z1553 78) 94),Z5760,(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,(R u84 Z2672 84),Z4010,Z5028⟩⟩,⟨⟨⟨Z348,(R Z5301 u126 126),Z348,Z348⟩,⟨(R u45 Z1899 45),Z6525,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u43 Z3019 43),(R Z4584 u126 126)⟩,⟨⟨(R Z776 u111 111),(R Z5602 u90 90),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z2204 u110 110),Z7238,(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3395,(R Z4831 u90 90)⟩,⟨⟨Z1279,Z5690,Z1279,Z1279⟩,⟨(R u113 Z2506 113),Z7708,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3708,Z4959⟩,⟨⟨Z1604,Z5783,Z1604,Z1604⟩,Z2753,Z4082,Z5051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5240 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1653 94),(R Z5812 u126 126),(R u94 Z1653 94),(R u94 Z1653 94)⟩,Z2830,Z4244⟩,⟨⟨Z479,Z5461,Z479,Z479⟩,⟨Z2021,Z6789,Z2021,Z2021⟩,(R Z3103 u128 128),(R Z4668 u126 126)⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R Z5625 u90 90),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R u43 Z2244 43),(R Z7333 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3500,Z4861⟩,⟨⟨Z1413,Z5719,Z1413,Z1413⟩,(R u113 Z2553 113),Z3794,Z4996⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5259,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1780,Z5836,Z1780,Z1780⟩,Z2882,(R (R Z4464 u90 90) u126 126)⟩,⟨⟨(R Z587 u16 16),(R Z5486 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z2062,(R Z6927 u16 16),Z2062,Z2062⟩,(R u64 Z3220 64),Z4742⟩,⟨⟨Z1099,(R (R Z5648 u90 90) u126 126),Z1099,Z1099⟩,⟨(R u45 Z2300 45),(R Z7379 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3595,Z4888⟩,⟨⟨(R u84 Z1459 84),Z5747,(R u84 Z1459 84),(R u84 Z1459 84)⟩,(R Z2650 u20 20),Z3873,Z5014⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5282,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1858,Z5861,Z1858,Z1858⟩,(R Z2993 u126 126),Z4556⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R Z5588 u90 90),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7056 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u64 Z3282 64),(R Z4782 u126 126)⟩,⟨⟨Z1221,(R Z5670 u126 126),Z1221,Z1221⟩,⟨(R u45 Z2337 45),Z7484,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3660,Z4928⟩,⟨⟨Z1573,Z5765,Z1573,Z1573⟩,(R u49 Z2687 49),Z4028,Z5033⟩⟩,⟨⟨⟨Z363,Z5309,Z363,Z363⟩,⟨Z1939,(R Z6715 u16 16),Z1939,Z1939⟩,(R u107 Z3037 107),Z4608⟩,⟨⟨(R u112 (R u78 Z816 78) 112),(R Z5607 u90 90),(R u112 (R u78 Z816 78) 112),(R u112 (R u78 Z816 78) 112)⟩,⟨(R u43 Z2213 43),(R Z7294 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3418,(R (R Z4836 u90 90) u126 126)⟩,⟨⟨Z1309,Z5695,Z1309,Z1309⟩,⟨(R u113 Z2512 113),Z7764,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3715,Z4965⟩,⟨⟨Z1608,Z5787,Z1608,Z1608⟩,Z2776,Z4108,Z5055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5245 u90 90) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5816 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2840,Z4354⟩,⟨⟨Z512,Z5466,Z512,Z512⟩,⟨Z2041,Z6841,Z2041,Z2041⟩,(R u45 Z3115 45),(R Z4688 u126 126)⟩,⟨⟨(R u84 Z1032 84),(R (R Z5630 u90 90) u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u43 Z2251 43),(R Z7339 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3553,(R Z4866 u126 126)⟩,⟨⟨Z1419,Z5724,Z1419,Z1419⟩,(R u113 Z2557 113),Z3823,Z5001⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5267,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u43 Z1789 43),(R Z5841 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2928 113),Z4498⟩,⟨⟨(R Z591 u16 16),(R Z5492 u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u112 Z2080 112),Z6933,(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R (R Z3261 u111 111) u128 128),Z4747⟩,⟨⟨Z1107,(R (R Z5652 u90 90) u126 126),Z1107,Z1107⟩,⟨(R u45 Z2309 45),(R Z7393 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3616,Z4893⟩,⟨⟨(R Z1487 u30 30),Z5751,(R Z1487 u30 30),(R Z1487 u30 30)⟩,Z2659,Z3878,(R Z5019 u126 126)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5288,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1864,(R Z5871 u126 126),Z1864,Z1864⟩,(R (R Z2997 u90 90) u126 126),Z4564⟩,⟨⟨(R Z746 u16 16),(R Z5592 u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2175,(R Z7173 u16 16),Z2175,Z2175⟩,Z3325,Z4809⟩,⟨⟨(R u87 Z1236 87),Z5677,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u112 Z2479 112),Z7576,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3677,Z4933⟩,⟨⟨Z1579,Z5770,Z1579,Z1579⟩,(R u113 Z2713 113),Z4036,Z5038⟩⟩,⟨⟨⟨(R Z375 u16 16),(R Z5433 u90 90),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1966,Z6727,Z1966,Z1966⟩,(R u64 Z3057 64),Z4626⟩,⟨⟨(R u112 Z823 112),(R Z5611 u90 90),(R u112 Z823 112),(R u112 Z823 112)⟩,⟨(R u43 Z2222 43),(R Z7301 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3434,Z4845⟩,⟨⟨Z1321,(R Z5703 u126 126),Z1321,Z1321⟩,(R u113 Z2518 113),Z3721,(R Z4982 u90 90)⟩,⟨⟨(R u87 Z1613 87),(R Z5794 u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R Z2786 u126 126),Z4112,Z5213⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18994 ok18994)
