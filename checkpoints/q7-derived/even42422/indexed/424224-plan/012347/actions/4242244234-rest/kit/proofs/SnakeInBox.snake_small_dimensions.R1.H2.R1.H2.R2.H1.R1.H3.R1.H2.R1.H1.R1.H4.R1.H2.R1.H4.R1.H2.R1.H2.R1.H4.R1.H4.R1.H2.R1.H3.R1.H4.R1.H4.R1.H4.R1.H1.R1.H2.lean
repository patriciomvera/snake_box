import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s32943 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 201993) (lf 3589) (lf 3589)) (node (lf 10347922430116870) (lf 17070935568468) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 25954186911) (lf 11701391741966) (lf 25954186911) (lf 25954186911)) (node (lf 30726757) (lf 8176266186360874) (lf 30726757) (lf 30726757))) (node (node (lf 20573393543) (lf 209815) (lf 20573393543) (lf 20573393543)) (node (lf 14642600491) (lf 8881049655355408) (lf 14642600491) (lf 14642600491)) (node (lf 28104298181) (lf 11288263542792) (lf 28104298181) (lf 28104298181)) (node (lf 61707947) (lf 15969252575292) (lf 61707947) (lf 61707947))) (node (node (lf 6581132809) (lf 203659) (lf 6581132809) (lf 6581132809)) (node (lf 6589012497) (lf 7893277768440862) (lf 6589012497) (lf 6589012497)) (node (lf 15421268398224) (lf 8597100506931214) (lf 15421268398224) (lf 15421268398224)) (lf 64874163)) (node (node (lf 23360025) (lf 17343522076702) (lf 23360025) (lf 23360025)) (node (lf 8668436978558118) (lf 8741140826210350) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 6237280849675981850) (lf 12666411184164) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 65922747))) (node (node (node (lf 99975) (lf 217375) (lf 99975) (lf 99975)) (node (lf 43862665) (lf 7258857675439120) (lf 43862665) (lf 43862665)) (node (lf 50159263) (lf 16246159497252) (lf 50159263) (lf 50159263)) (node (lf 8601235784829092) (lf 12668021796912) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 11279883) (lf 210255) (lf 11279883) (lf 11279883)) (node (lf 62216869) (lf 7470927055968280) (lf 62216869) (lf 62216869)) (node (lf 54367883) (lf 12112897269768) (lf 54367883) (lf 54367883)) (node (lf 25166254492718) (lf 16799526607932) (lf 25166254492718) (lf 25166254492718))) (node (node (lf 14317311564936) (lf 221565) (lf 14317311564936) (lf 14317311564936)) (node (lf 98993) (lf 7895476791712798) (lf 98993) (lf 98993)) (node (lf 8600134121530564) (lf 9023985899595790) (lf 8600134121530564) (lf 8600134121530564)) (lf 65399525)) (node (node (lf 79507) (lf 26222881846) (lf 79507) (lf 79507)) (node (lf 33470902967) (lf 17068248854586) (lf 33470902967) (lf 33470902967)) (node (lf 24422989) (lf 9021514951204900) (lf 24422989) (lf 24422989)) (lf 9024618900871388))) (node (node (node (lf 51712645) (lf 199979) (lf 51712645) (lf 51712645)) (node (lf 61170313) (lf 7048850952969232) (lf 61170313) (lf 61170313)) (node (lf 5840188786643076100) (lf 16246162642992) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 24753131276360) (lf 9020691928090672) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 23123268740) (lf 210267) (lf 23123268740) (lf 23123268740)) (node (lf 8468059663) (lf 25809688600) (lf 8468059663) (lf 8468059663)) (node (lf 6020685853485730830) (lf 15961199507464) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62758575) (lf 8601235755161704) (lf 62758575) (lf 62758575))) (node (node (lf 40184467) (lf 17068640497680) (lf 40184467) (lf 40184467)) (node (lf 8527424342803602) (lf 7894104281216044) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 126663) (lf 16375128553492) (lf 126663) (lf 126663)) (lf 126695)) (node (node (lf 25677344399) (lf 26894762056) (lf 25677344399) (lf 25677344399)) (node (lf 8471737899) (lf 33873262668) (lf 8471737899) (lf 8471737899)) (node (lf 30256771280) (lf 16377544472614) (lf 30256771280) (lf 30256771280)) (lf 33619041470))) (node (node (node (lf 52236935) (lf 205107) (lf 52236935) (lf 52236935)) (node (lf 5372024291182003210) (lf 17343115753488) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 54365831) (lf 17620557430852) (lf 54365831) (lf 54365831)) (node (lf 127721) (lf 15967641958456) (lf 127721) (lf 127721))) (node (node (lf 23529857679) (lf 207209) (lf 23529857679) (lf 23529857679)) (node (lf 25681548967) (lf 8741137873420312) (lf 25681548967) (lf 25681548967)) (node (lf 10892382737) (lf 9021511193108488) (lf 10892382737) (lf 10892382737)) (lf 62235313)) (node (node (lf 40185491) (lf 17068642594840) (lf 40185491) (lf 40185491)) (node (lf 93751) (lf 8741140557774892) (lf 93751) (lf 93751)) (node (lf 56994505) (lf 7330053738222628) (lf 56994505) (lf 56994505)) (lf 9024343486091448)) (node (node (lf 85667) (lf 14183106911304) (lf 85667) (lf 85667)) (node (lf 17205014647962) (lf 15420836846668) (lf 17205014647962) (lf 17205014647962)) (node (lf 120551) (lf 7331016616210474) (lf 120551) (lf 120551)) (lf 34560393921)))) (node (node (node (node (lf 9735) (lf 216331) (lf 9735) (lf 9735)) (node (lf 5299825684776764422) (lf 17350645315704) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 50691767) (lf 28357195790) (lf 50691767) (lf 50691767)) (node (lf 30722597) (lf 8317828309491754) (lf 30722597) (lf 30722597))) (node (node (lf 27017941639) (lf 204101) (lf 27017941639) (lf 27017941639)) (node (lf 8200149541) (lf 6132958833949720) (lf 8200149541) (lf 8200149541)) (node (lf 28104297097) (lf 8314800089090056) (lf 28104297097) (lf 28104297097)) (node (lf 14657821229) (lf 17618526308412) (lf 14657821229) (lf 14657821229))) (node (node (lf 10884489743) (lf 215971) (lf 10884489743) (lf 10884489743)) (node (lf 40815057936) (lf 7893827524258846) (lf 40815057936) (lf 40815057936)) (node (lf 108227) (lf 14312731080718) (lf 108227) (lf 108227)) (lf 16808995429)) (node (node (lf 29165431433) (lf 26222876716) (lf 29165431433) (lf 29165431433)) (node (lf 8668436843023510) (lf 13769712898102) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 113307) (lf 14315683870756) (lf 113307) (lf 113307)) (lf 17346914877))) (node (node (node (lf 99987) (lf 199973) (lf 99987) (lf 99987)) (node (lf 61170343) (lf 8877338803584016) (lf 61170343) (lf 61170343)) (node (lf 17618139967664) (lf 14523744937002) (lf 17618139967664) (lf 17618139967664)) (node (lf 27577927) (lf 13492657616944) (lf 27577927) (lf 27577927))) (node (node (lf 87691) (lf 221519) (lf 87691) (lf 87691)) (node (lf 8468586027) (lf 13217533287448) (lf 8468586027) (lf 8468586027)) (node (lf 14649955909) (lf 8315624722817032) (lf 14649955909) (lf 14649955909)) (node (lf 12885122300288046) (lf 8176268870715454) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 39660179) (lf 11841665259536) (lf 39660179) (lf 39660179)) (node (lf 7933290003) (lf 6415536008748076) (lf 7933290003) (lf 7933290003)) (node (lf 48729) (lf 11427313110036) (lf 48729) (lf 48729)) (lf 66448085)) (node (node (lf 41760395) (lf 15419383005238) (lf 41760395) (lf 41760395)) (node (lf 99001) (lf 17342305179706) (lf 99001) (lf 99001)) (node (lf 66437853) (lf 9023439096567844) (lf 66437853) (lf 66437853)) (lf 17419646130396))) (node (node (node (lf 43330181) (lf 211245) (lf 43330181) (lf 43330181)) (node (lf 15966584522888) (lf 7893275889392656) (lf 15966584522888) (lf 15966584522888)) (node (lf 28641168005) (lf 31165818428) (lf 28641168005) (lf 28641168005)) (node (lf 65393383) (lf 8319478382252080) (lf 65393383) (lf 65393383))) (node (node (lf 6316368399) (lf 211297) (lf 6316368399) (lf 6316368399)) (node (lf 14914706983) (lf 17068239941656) (lf 14914706983) (lf 14914706983)) (node (lf 32132931215) (lf 17610473240584) (lf 32132931215) (lf 32132931215)) (lf 62773937)) (node (node (lf 40184453) (lf 13423423281176) (lf 40184453) (lf 40184453)) (node (lf 47008405) (lf 14182027140140) (lf 47008405) (lf 47008405)) (node (lf 111193) (lf 8317825356701716) (lf 111193) (lf 111193)) (lf 16271594041)) (node (node (lf 25543126158) (lf 27700068430) (lf 25543126158) (lf 25543126158)) (node (lf 8471209515) (lf 17345007384654) (lf 8471209515) (lf 8471209515)) (node (lf 52837) (lf 8317827772620838) (lf 52837) (lf 52837)) (lf 131837))) (node (node (node (lf 43855495) (lf 201017) (lf 43855495) (lf 43855495)) (node (lf 25144153739) (lf 7895062595801104) (lf 25144153739) (lf 25144153739)) (node (lf 10890808901) (lf 9776435043336) (lf 10890808901) (lf 10890808901)) (node (lf 29153899) (lf 17616915691576) (lf 29153899) (lf 29153899))) (node (node (lf 27824823947) (lf 203117) (lf 27824823947) (lf 27824823947)) (node (lf 32128196267) (lf 6415396690745374) (lf 32128196267) (lf 32128196267)) (node (lf 13040392721) (lf 9023435338471432) (lf 13040392721) (lf 13040392721)) (lf 67478193)) (node (node (lf 41758355) (lf 12528863702046) (lf 41758355) (lf 41758355)) (node (lf 8470160935) (lf 13219149673518) (lf 8470160935) (lf 8470160935)) (node (lf 65389273) (lf 8596691142857764) (lf 65389273) (lf 65389273)) (lf 9024343214502072)) (node (node (lf 20072002503684) (lf 27700010060) (lf 20072002503684) (lf 20072002503684)) (node (lf 21732013667372) (lf 8883531878035534) (lf 21732013667372) (lf 21732013667372)) (node (lf 124651) (lf 9019866489057322) (lf 124651) (lf 124651)) (lf 67486401)))) (node (node (node (node (lf 69253) (lf 205077) (lf 69253) (lf 69253)) (node (lf 48057991) (lf 10464707751952) (lf 48057991) (lf 48057991)) (node (lf 25684700831) (lf 17620543275022) (lf 25684700831) (lf 25684700831)) (node (lf 61196997) (lf 9023165023965226) (lf 61196997) (lf 61196997))) (node (node (lf 40178309) (lf 213321) (lf 40178309) (lf 40178309)) (node (lf 10562741395806762) (lf 7258858749180952) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 7614145052117128) (lf 8314937528044552) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 66444011) (lf 17620136927292) (lf 66444011) (lf 66444011))) (node (node (lf 21258769) (lf 199555) (lf 21258769) (lf 21258769)) (node (lf 90799) (lf 14182023470110) (lf 90799) (lf 90799)) (node (lf 15727897109) (lf 17611278546958) (lf 15727897109) (lf 15727897109)) (lf 13097123769010260)) (node (node (lf 14868143221908) (lf 15419380383788) (lf 14868143221908) (lf 14868143221908)) (node (lf 41907417654) (lf 15418980352054) (lf 41907417654) (lf 41907417654)) (node (lf 128715) (lf 16789594470436) (lf 128715) (lf 128715)) (lf 6849983639570143292))) (node (node (node (lf 9703941) (lf 208165) (lf 9703941) (lf 9703941)) (node (lf 48587429) (lf 7048713514014736) (lf 48587429) (lf 48587429)) (node (lf 34410426544) (lf 14526160865322) (lf 34410426544) (lf 34410426544)) (node (lf 62771943) (lf 16378886649904) (lf 62771943) (lf 62771943))) (node (node (lf 53288587) (lf 214357) (lf 53288587) (lf 53288587)) (node (lf 6589009423) (lf 8878439388961816) (lf 6589009423) (lf 6589009423)) (node (lf 11688643994620996) (lf 7330599735944200) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 122599) (lf 8599306777960516) (lf 122599) (lf 122599))) (node (node (lf 76309) (lf 13425300239376) (lf 76309) (lf 76309)) (node (lf 10774259140674578) (lf 7471067179277356) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 6165082517612825622) (lf 8315214016566292) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 31780407)) (node (node (lf 79509) (lf 26221254714) (lf 79509) (lf 79509)) (node (lf 127673) (lf 14595422988360) (lf 127673) (lf 127673)) (node (lf 129757) (lf 12116923801638) (lf 129757) (lf 129757)) (lf 67497663))) (node (node (node (lf 3936775) (lf 201009) (lf 3936775) (lf 3936775)) (node (lf 87595) (lf 13219141809168) (lf 87595) (lf 87595)) (node (lf 8036632260609156) (lf 31999188028) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61198025) (lf 9023440707180592) (lf 61198025) (lf 61198025))) (node (node (lf 4865508142411944966) (lf 218465) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 23802500751) (lf 8739488605966360) (lf 23802500751) (lf 23802500751)) (node (lf 16383207117966) (lf 7331836686534664) (lf 16383207117966) (lf 16383207117966)) (lf 67493585)) (node (node (lf 55915157) (lf 25812611096) (lf 55915157) (lf 55915157)) (node (lf 64320165) (lf 17343123093548) (lf 64320165) (lf 64320165)) (node (lf 23374361) (lf 6203878945082404) (lf 23374361) (lf 23374361)) (lf 17345860153)) (node (node (lf 25443857) (lf 30115186272) (lf 25443857) (lf 25443857)) (node (lf 33738815155) (lf 17072545394784) (lf 33738815155) (lf 33738815155)) (node (lf 58983) (lf 6697148158074922) (lf 58983) (lf 58983)) (lf 67498689))) (node (node (node (lf 3359904263) (lf 220475) (lf 3359904263) (lf 3359904263)) (node (lf 6556273527833738) (lf 14587878479888) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 14114132549) (lf 8594763239398408) (lf 14114132549) (lf 14114132549)) (node (lf 62773995) (lf 8319479455993912) (lf 62773995) (lf 62773995))) (node (node (lf 6132957785691270) (lf 203119) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32123997839) (lf 11840976345118) (lf 32123997839) (lf 32123997839)) (node (lf 54894281) (lf 6203738553337870) (lf 54894281) (lf 54894281)) (lf 17624191836336)) (node (node (lf 48049799) (lf 26222869534) (lf 48049799) (lf 48049799)) (node (lf 25684176563) (lf 14594344527918) (lf 25684176563) (lf 25684176563)) (node (lf 65385113) (lf 12116655366180) (lf 65385113) (lf 65385113)) (lf 32831035)) (node (node (lf 10280714512909316) (lf 30115938380) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 97855) (lf 28364553770) (lf 97855) (lf 97855)) (node (lf 124579) (lf 15965762910250) (lf 124579) (lf 124579)) (lf 204035)))) (node (node (node (node (lf 99973) (lf 214297) (lf 99973) (lf 99973)) (node (lf 31052353159) (lf 6062589015505936) (lf 31052353159) (lf 31052353159)) (node (lf 50165407) (lf 17620544847892) (lf 50165407) (lf 50165407)) (node (lf 62245541) (lf 9023989657692202) (lf 62245541) (lf 62245541))) (node (node (lf 52765321) (lf 212301) (lf 52765321) (lf 52765321)) (node (lf 31855040165) (lf 8877339877325848) (lf 31855040165) (lf 31855040165)) (node (lf 8177645701662856) (lf 6907837511914504) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 66443949) (lf 17623358165052) (lf 66443949) (lf 66443949))) (node (node (lf 28089589385) (lf 213919) (lf 28089589385) (lf 28089589385)) (node (lf 50684589) (lf 17343119423518) (lf 50684589) (lf 50684589)) (node (lf 6128983214411523092) (lf 8317824551395342) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 66448115)) (node (node (lf 79387) (lf 25815500334) (lf 79387) (lf 79387)) (node (lf 48590489) (lf 25818601530) (lf 48590489) (lf 48590489)) (node (lf 113245) (lf 8176265381054500) (lf 113245) (lf 113245)) (lf 6849983638762731580))) (node (node (node (lf 18106885) (lf 204071) (lf 18106885) (lf 18106885)) (node (lf 61174437) (lf 7893138450438160) (lf 61174437) (lf 61174437)) (node (lf 104131) (lf 16383600024618) (lf 104131) (lf 104131)) (node (lf 60657319) (lf 7331842055243824) (lf 60657319) (lf 60657319))) (node (node (lf 88715) (lf 210263) (lf 88715) (lf 88715)) (node (lf 14911036943) (lf 12802243720216) (lf 14911036943) (lf 14911036943)) (node (lf 14919441935) (lf 8597649457442824) (lf 14919441935) (lf 14919441935)) (node (lf 122543) (lf 8601230923323460) (lf 122543) (lf 122543))) (node (node (lf 9716662359303172) (lf 14182422453264) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 63794867) (lf 7893829403307052) (lf 63794867) (lf 63794867)) (node (lf 111255) (lf 12664263700500) (lf 111255) (lf 111255)) (lf 65400551)) (node (node (lf 16530971) (lf 17343529416762) (lf 16530971) (lf 16530971)) (node (lf 33470902937) (lf 27699223628) (lf 33470902937) (lf 33470902937)) (node (lf 115297) (lf 13491315439654) (lf 115297) (lf 115297)) (lf 34425400558))) (node (node (node (lf 18632199) (lf 208177) (lf 18632199) (lf 18632199)) (node (lf 5370334616419582986) (lf 14182019800080) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 54366919) (lf 34393341500) (lf 54366919) (lf 54366919)) (node (lf 33481411273) (lf 8317004749506610) (lf 33481411273) (lf 33481411273))) (node (node (lf 27821153931) (lf 209251) (lf 27821153931) (lf 27821153931)) (node (lf 32124526247) (lf 8739900922829848) (lf 32124526247) (lf 32124526247)) (node (lf 10892384841) (lf 8177086256685064) (lf 10892384841) (lf 10892384841)) (lf 62247633)) (node (node (lf 55913093) (lf 26212341784) (lf 55913093) (lf 55913093)) (node (lf 32797451428) (lf 17065547175980) (lf 32797451428) (lf 32797451428)) (node (lf 31765065) (lf 6485628801799204) (lf 31765065) (lf 31765065)) (lf 6777925770114281528)) (node (node (lf 20003) (lf 33337213048) (lf 20003) (lf 20003)) (node (lf 13081846043802) (lf 17069305272392) (lf 13081846043802) (lf 13081846043802)) (node (lf 120549) (lf 8315629286219818) (lf 120549) (lf 120549)) (lf 67500793))) (node (node (node (lf 9293624183622660) (lf 205117) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 8245948290253962) (lf 8739899849088016) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 5912387943877872708) (lf 8313700577454088) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 65920747) (lf 16243326221372) (lf 65920747) (lf 65920747))) (node (node (lf 7259959083474566) (lf 199029) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8385998717799566) (lf 8878302755313694) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 59089609) (lf 8314938333350926) (lf 59089609) (lf 59089609)) (lf 30729779)) (node (node (lf 6564361) (lf 14594742986782) (lf 6564361) (lf 6564361)) (node (lf 24608853655) (lf 15416541878318) (lf 24608853655) (lf 24608853655)) (node (lf 63069) (lf 8174890991509540) (lf 63069) (lf 63069)) (lf 66451131)) (node (node (lf 117413) (lf 15420862808142) (lf 117413) (lf 117413)) (node (lf 8470158879) (lf 14527762571272) (lf 8470158879) (lf 8470158879)) (node (lf 28627557) (lf 17615036643370) (lf 28627557) (lf 28627557)) (lf 209815))))) (node (node (node (node (node (lf 9733) (lf 204041) (lf 9733) (lf 9733)) (node (lf 10351222040579618) (lf 17345813477460) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 50691771) (lf 14522663851022) (lf 50691771) (lf 50691771)) (node (lf 28625477) (lf 8317003675764778) (lf 28625477) (lf 28625477))) (node (node (lf 38081159) (lf 222127) (lf 38081159) (lf 38081159)) (node (lf 8199099941) (lf 8741136799678480) (lf 8199099941) (lf 8199099941)) (node (lf 31325523653) (lf 6907425195051016) (lf 31325523653) (lf 31325523653)) (node (lf 8812479994762410) (lf 16244131530812) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 10876100105) (lf 211321) (lf 10876100105) (lf 10876100105)) (node (lf 20897309677584) (lf 8737702704864286) (lf 20897309677584) (lf 20897309677584)) (node (lf 108115) (lf 12663458394126) (lf 108115) (lf 108115)) (lf 8813030826419378)) (node (node (lf 5047131659050690568) (lf 13424770706476) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8668436978558102) (lf 13219151770678) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 113363) (lf 8316178236731428) (lf 113363) (lf 113363)) (lf 65918651))) (node (node (node (lf 75403) (lf 220447) (lf 75403) (lf 75403)) (node (lf 61165221) (lf 7469963909544976) (lf 61165221) (lf 61165221)) (node (lf 6768549873409182) (lf 14522670142502) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 118375) (lf 7331017421516848) (lf 118375) (lf 118375))) (node (node (lf 9364133860875275) (lf 213327) (lf 9364133860875275) (lf 9364133860875275)) (node (lf 16241464267940) (lf 7893139524179992) (lf 16241464267940) (lf 16241464267940)) (node (lf 16108059722890) (lf 6908249828777992) (lf 16108059722890) (lf 16108059722890)) (node (lf 12885122300288046) (lf 17624163474492) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 75283) (lf 211867) (lf 75283) (lf 75283)) (node (lf 90769) (lf 8739901728136222) (lf 90769) (lf 90769)) (node (lf 7755433910044820) (lf 5992633124538388) (lf 7755433910044820) (lf 7755433910044820)) (lf 65399509)) (node (node (lf 79499) (lf 26220206134) (lf 79499) (lf 79499)) (node (lf 48590489) (lf 17343126763578) (lf 48590489) (lf 48590489)) (node (lf 32815701) (lf 8319476771639332) (lf 32815701) (lf 32815701)) (lf 17626208790764))) (node (node (node (lf 76421) (lf 203051) (lf 76421) (lf 76421)) (node (lf 61174409) (lf 11976536251408) (lf 61174409) (lf 61174409)) (node (lf 5840189336398889988) (lf 28366633010) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 12674634408839240) (lf 8177091625394224) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 73231) (lf 212315) (lf 73231) (lf 73231)) (node (lf 14914706987) (lf 14182021897240) (lf 14914706987) (lf 14914706987)) (node (lf 6020685853350202382) (lf 16236078462984) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62773993) (lf 9023448223373416) (lf 62773993) (lf 62773993))) (node (node (lf 76435) (lf 17343518406672) (lf 76435) (lf 76435)) (node (lf 48588453) (lf 8738529217639468) (lf 48588453) (lf 48588453)) (node (lf 102039) (lf 17612083853332) (lf 102039) (lf 102039)) (lf 126647)) (node (node (lf 21381065870) (lf 50415180) (lf 21381065870) (lf 21381065870)) (node (lf 8202774059) (lf 14596228294734) (lf 8202774059) (lf 8202774059)) (node (lf 34418833624) (lf 16789862905894) (lf 34418833624) (lf 34418833624)) (lf 131713))) (node (node (node (lf 39657095) (lf 210231) (lf 39657095) (lf 39657095)) (node (lf 25144679083) (lf 13763242659856) (lf 25144679083) (lf 25144679083)) (node (lf 60657287) (lf 16246171031632) (lf 60657287) (lf 60657287)) (node (lf 119497) (lf 16242520913976) (lf 119497) (lf 119497))) (node (node (lf 27824824975) (lf 209257) (lf 27824824975) (lf 27824824975)) (node (lf 23533014671) (lf 8881875362824216) (lf 23533014671) (lf 23533014671)) (node (lf 13040393745) (lf 8319473013542920) (lf 13040393745) (lf 13040393745)) (lf 67490513)) (node (node (lf 41759383) (lf 17343520503832) (lf 41759383) (lf 41759383)) (node (lf 8470687283) (lf 8881878047178796) (lf 8470687283) (lf 8470687283)) (node (lf 65385173) (lf 8174478674646052) (lf 65385173) (lf 65385173)) (lf 9024343486083256)) (node (node (lf 87715) (lf 15420049113160) (lf 87715) (lf 87715)) (node (lf 8809174868251802) (lf 15421642156108) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 124647) (lf 8175441552633898) (lf 124647) (lf 124647)) (lf 67498721)))) (node (node (node (node (lf 34311) (lf 206095) (lf 34311) (lf 34311)) (node (lf 48062119) (lf 6062176698642448) (lf 48062119) (lf 48062119)) (node (lf 25954180767) (lf 16246153730062) (lf 25954180767) (lf 25954180767)) (node (lf 26511909) (lf 9021515756511274) (lf 26511909) (lf 26511909))) (node (node (lf 52761223) (lf 206149) (lf 52761223) (lf 52761223)) (node (lf 14642600485) (lf 13215385795608) (lf 14642600485) (lf 14642600485)) (node (lf 31325522569) (lf 6203875186985992) (lf 31325522569) (lf 31325522569)) (node (lf 16805829165) (lf 15970863194172) (lf 16805829165) (lf 16805829165))) (node (node (lf 12853769) (lf 217465) (lf 12853769) (lf 12853769)) (node (lf 40815056912) (lf 13219145479198) (lf 40815056912) (lf 40815056912)) (node (lf 124627) (lf 15962004813838) (lf 124627) (lf 124627)) (lf 16808995413)) (node (node (lf 29173822101) (lf 14591657289772) (lf 29173822101) (lf 29173822101)) (node (lf 94777) (lf 25817552950) (lf 94777) (lf 94777)) (node (lf 108235) (lf 15964957603876) (lf 108235) (lf 108235)) (lf 17346910781))) (node (node (node (lf 6836920372497540) (lf 202021) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 48582281) (lf 6133919832889360) (lf 48582281) (lf 48582281)) (node (lf 34410429624) (lf 14524550246442) (lf 34410429624) (lf 34410429624)) (node (lf 27577895) (lf 14317294483504) (lf 27577895) (lf 27577895))) (node (node (lf 104075) (lf 203089) (lf 104075) (lf 104075)) (node (lf 6589011471) (lf 11977609993240) (lf 6589011471) (lf 6589011471)) (node (lf 14651005509) (lf 8385993467518984) (lf 14651005509) (lf 14651005509)) (node (lf 122603) (lf 8317006360119358) (lf 122603) (lf 122603))) (node (node (lf 47000211) (lf 13423421184016) (lf 47000211) (lf 47000211)) (node (lf 15450533427) (lf 13217538530348) (lf 15450533427) (lf 15450533427)) (node (lf 42567) (lf 6204151675507732) (lf 42567) (lf 42567)) (lf 64342741)) (node (node (lf 49102491) (lf 25818646074) (lf 49102491) (lf 49102491)) (node (lf 50688665) (lf 8881055292500026) (lf 50688665) (lf 50688665)) (node (lf 115421) (lf 11704606938150) (lf 115421) (lf 115421)) (lf 17626207213788))) (node (node (node (lf 51718789) (lf 216365) (lf 51718789) (lf 51718789)) (node (lf 15967658264712) (lf 8737700825816080) (lf 15967658264712) (lf 15967658264712)) (node (lf 15696547384002) (lf 31193878588) (lf 15696547384002) (lf 15696547384002)) (node (lf 119527) (lf 8600953361059888) (lf 119527) (lf 119527))) (node (node (lf 10611335695) (lf 213345) (lf 10611335695) (lf 10611335695)) (node (lf 14910508559) (lf 17343117850648) (lf 14910508559) (lf 14910508559)) (node (lf 32132404879) (lf 6909211901459464) (lf 32132404879) (lf 32132404879)) (lf 67493609)) (node (node (lf 78485) (lf 13423691717656) (lf 78485) (lf 78485)) (node (lf 64317093) (lf 14594344003628) (lf 64317093) (lf 64317093)) (node (lf 25473621) (lf 8319474624155668) (lf 25473621) (lf 25473621)) (lf 17345866345)) (node (node (lf 13078081645710) (lf 28504573524) (lf 13078081645710) (lf 13078081645710)) (node (lf 5660817894048293914) (lf 15421667328084) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 54885) (lf 8390120662685734) (lf 54885) (lf 54885)) (lf 67500769))) (node (node (node (lf 52252295) (lf 205113) (lf 52252295) (lf 52252295)) (node (lf 31590275755) (lf 8739487532224528) (lf 31590275755) (lf 31590275755)) (node (lf 14112034373) (lf 6694807132445704) (lf 14112034373) (lf 14112034373)) (node (lf 28628523) (lf 7331843128985656) (lf 28628523) (lf 28628523))) (node (node (lf 23529856647) (lf 209261) (lf 23529856647) (lf 23529856647)) (node (lf 32123999887) (lf 6556134180149278) (lf 32123999887) (lf 32123999887)) (node (lf 13040390673) (lf 9023985094289416) (lf 13040390673) (lf 13040390673)) (lf 17624191848656)) (node (node (lf 48049811) (lf 13424767036446) (lf 48049811) (lf 48049811)) (node (lf 5588619561984091158) (lf 13769710800942) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 59093657) (lf 9018903611069476) (lf 59093657) (lf 59093657)) (lf 128635)) (node (node (lf 20079520533026) (lf 28496930892) (lf 20079520533026) (lf 20079520533026)) (node (lf 42445339194) (lf 8741145926484052) (lf 42445339194) (lf 42445339194)) (node (lf 120515) (lf 13079533877290) (lf 120515) (lf 120515)) (lf 199555)))) (node (node (node (node (lf 71301) (lf 206101) (lf 71301) (lf 71301)) (node (lf 60649127) (lf 7469551592681488) (lf 60649127) (lf 60649127)) (node (lf 50165431) (lf 14522665423892) (lf 50165431) (lf 50165431)) (node (lf 61196965) (lf 8390121199556650) (lf 61196965) (lf 61196965))) (node (node (lf 27017941637) (lf 214345) (lf 27017941637) (lf 27017941637)) (node (lf 46488235) (lf 7469964983286808) (lf 46488235) (lf 46488235)) (node (lf 8177095005538440) (lf 6204150064894984) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62248621) (lf 16248963387452) (lf 62248621) (lf 62248621))) (node (node (lf 38084233) (lf 201607) (lf 38084233) (lf 38084233)) (node (lf 25950510737) (lf 14594340333598) (lf 25950510737) (lf 25950510737)) (node (lf 15725791765) (lf 7331837491841038) (lf 15725791765) (lf 15725791765)) (lf 34022484723)) (node (node (lf 7612489329617032) (lf 17068647837740) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 41907417624) (lf 17343125714998) (lf 41907417624) (lf 41907417624)) (node (lf 104091) (lf 17614231336996) (lf 104091) (lf 104091)) (lf 6849983639570135100))) (node (node (node (lf 18092549) (lf 197927) (lf 18092549) (lf 18092549)) (node (lf 46484105) (lf 11839097296912) (lf 46484105) (lf 46484105)) (node (lf 35395) (lf 14527771484202) (lf 35395) (lf 35395)) (node (lf 61197991) (lf 16791205083184) (lf 61197991) (lf 61197991))) (node (node (lf 44906123) (lf 217429) (lf 44906123) (lf 44906123)) (node (lf 14911036967) (lf 13218607033368) (lf 14911036967) (lf 14911036967)) (node (lf 11688645606021706) (lf 12662653087752) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 62770895) (lf 9021519246172228) (lf 62770895) (lf 62770895))) (node (node (lf 11415071251) (lf 25812606992) (lf 11415071251) (lf 11415071251)) (node (lf 10774259677545490) (lf 8737704583912492) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 111315) (lf 12114507882516) (lf 111315) (lf 111315)) (lf 31247927)) (node (node (lf 113301) (lf 14594750326842) (lf 113301) (lf 113301)) (node (lf 65368729) (lf 15420056715336) (lf 65368729) (lf 65368729)) (node (lf 49759) (lf 6908253855309862) (lf 49759) (lf 49759)) (lf 67493567))) (node (node (node (lf 10228231) (lf 203057) (lf 10228231) (lf 10228231)) (node (lf 7931189803) (lf 7471888054907920) (lf 7931189803) (lf 7931189803)) (node (lf 15696546595972) (lf 32804497468) (lf 15696546595972) (lf 15696546595972)) (node (lf 65393381) (lf 9023990462998576) (lf 65393381) (lf 65393381))) (node (node (lf 4866635143709728262) (lf 220075) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 32124526251) (lf 14176633788440) (lf 32124526251) (lf 32124526251)) (node (lf 16383207115918) (lf 8316999112361992) (lf 16383207115918) (lf 16383207115918)) (lf 67493553)) (node (node (lf 76421) (lf 26222866456) (lf 76421) (lf 76421)) (node (lf 64320149) (lf 13767000756268) (lf 64320149) (lf 64320149)) (node (lf 25473609) (lf 11429460593700) (lf 25473609) (lf 25473609)) (lf 6777925770117435480)) (node (node (lf 25440785) (lf 30115151939) (lf 25440785) (lf 25440785)) (node (lf 25684694683) (lf 17347423303776) (lf 25684694683) (lf 25684694683)) (node (lf 58987) (lf 6908254392180778) (lf 58987) (lf 58987)) (lf 131809))) (node (node (node (lf 3359904261) (lf 198973) (lf 3359904261) (lf 3359904261)) (node (lf 8245948290520738) (lf 15412515346448) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 10890807817) (lf 5991532002289672) (lf 10890807817) (lf 10890807817)) (node (lf 65919723) (lf 8601229312710712) (lf 65919723) (lf 65919723))) (node (node (lf 7258857692533894) (lf 205711) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32128196239) (lf 7470927861274654) (lf 32128196239) (lf 32128196239)) (node (lf 28105872017) (lf 11289068849166) (lf 28105872017) (lf 28105872017)) (lf 17624190787760)) (node (node (lf 78361) (lf 13770109259806) (lf 78361) (lf 78361)) (node (lf 24878343847) (lf 15418978254894) (lf 24878343847) (lf 24878343847)) (node (lf 8741146621743256) (lf 6697147352768548) (lf 8741146621743256) (lf 8741146621743256)) (lf 129787)) (node (node (lf 88741) (lf 33337176140) (lf 88741) (lf 88741)) (node (lf 8471211567) (lf 14522662278152) (lf 8471211567) (lf 8471211567)) (node (lf 100003) (lf 16240641865770) (lf 100003) (lf 100003)) (lf 205711)))) (node (node (node (node (lf 71303) (lf 220441) (lf 71303) (lf 71303)) (node (lf 8104935922943110) (lf 13215383698448) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25683648159) (lf 14522669618212) (lf 25683648159) (lf 25683648159)) (node (lf 64342725) (lf 12255704933424) (lf 64342725) (lf 64342725))) (node (node (lf 52769417) (lf 215373) (lf 52769417) (lf 52769417)) (node (lf 62216875) (lf 6556133374842904) (lf 62216875) (lf 62216875)) (node (lf 104011) (lf 7330049980126216) (lf 104011) (lf 104011)) (node (lf 17349179197612) (lf 16386939738172) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 46473865) (lf 215421) (lf 46473865) (lf 46473865)) (node (lf 90797) (lf 14177439094814) (lf 90797) (lf 90797)) (node (lf 6128982939130169364) (lf 9021511998414862) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 64349909)) (node (node (lf 15482395) (lf 26222877742) (lf 15482395) (lf 15482395)) (node (lf 65368759) (lf 14182030810170) (lf 65368759) (lf 65368759)) (node (lf 25475669) (lf 8317002870458404) (lf 25475669) (lf 25475669)) (lf 34023009005))) (node (node (node (lf 70277) (lf 207143) (lf 70277) (lf 70277)) (node (lf 61164169) (lf 8737563386861584) (lf 61164169) (lf 61164169)) (node (lf 100933) (lf 16795916888106) (lf 100933) (lf 100933)) (node (lf 8671741968485542) (lf 8176266991667248) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 74373) (lf 213335) (lf 74373) (lf 74373)) (node (lf 8468059687) (lf 7894101596861464) (lf 8468059687) (lf 8468059687)) (node (lf 6020685853485732934) (lf 9019861925654536) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62758575) (lf 9023443391535172) (lf 62758575) (lf 62758575))) (node (node (lf 18977855382532) (lf 14590444349456) (lf 18977855382532) (lf 18977855382532)) (node (lf 49112723) (lf 8738254339730476) (lf 49112723) (lf 49112723)) (node (lf 108231) (lf 8316176089247764) (lf 108231) (lf 108231)) (lf 65400503)) (node (node (lf 16530959) (lf 26893914147) (lf 16530959) (lf 16530959)) (node (lf 65368729) (lf 28504533068) (lf 65368729) (lf 65368729)) (node (lf 33866321) (lf 14315952306214) (lf 33866321) (lf 33866321)) (lf 34425400510))) (node (node (node (lf 37556871) (lf 197939) (lf 37556871) (lf 37556871)) (node (lf 5372024291182269986) (lf 14594336663568) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 60658375) (lf 16243326232126) (lf 60658375) (lf 60658375)) (node (lf 65393381) (lf 13081412925496) (lf 65393381) (lf 65393381))) (node (node (lf 21378702983) (lf 199017) (lf 21378702983) (lf 21378702983)) (node (lf 25682075279) (lf 7895888303269912) (lf 25682075279) (lf 25682075279)) (node (lf 13040393805) (lf 8317823746088968) (lf 13040393805) (lf 13040393805)) (lf 62247601)) (node (node (lf 8139287) (lf 14182424550424) (lf 8139287) (lf 8139287)) (node (lf 32797451412) (lf 17340426131500) (lf 32797451412) (lf 32797451412)) (node (lf 23368217) (lf 11704338502692) (lf 23368217) (lf 23368217)) (lf 34559355625)) (node (node (lf 22051) (lf 33873282684) (lf 22051) (lf 22051)) (node (lf 17205419664554) (lf 17344184227912) (lf 17205419664554) (lf 17205419664554)) (node (lf 124645) (lf 8597104265027626) (lf 124645) (lf 124645)) (lf 34560406241))) (node (node (node (lf 9293625257364484) (lf 197951) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 88621) (lf 8880637338491920) (lf 88621) (lf 88621)) (node (lf 5911824443228325896) (lf 9017388024473608) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62772939) (lf 16380765699132) (lf 62772939) (lf 62772939))) (node (node (lf 7259959083209862) (lf 200053) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8386960926004366) (lf 13217534860318) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 30253879953) (lf 11701385712654) (lf 30253879953) (lf 30253879953)) (lf 64875251)) (node (node (lf 14955029) (lf 15419376713758) (lf 14955029) (lf 14955029)) (node (lf 25683644055) (lf 7895478939196462) (lf 25683644055) (lf 25683644055)) (node (lf 42523) (lf 8315628480913444) (lf 42523) (lf 42523)) (lf 128755)) (node (node (lf 45435525) (lf 17070130262094) (lf 45435525) (lf 45435525)) (node (lf 11192967450090526) (lf 14311929716744) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 30724709) (lf 8316591358901290) (lf 30724709) (lf 30724709)) (lf 222127))))) (node (node (node (node (node (lf 17925) (lf 206089) (lf 17925) (lf 17925)) (node (lf 10351220965000198) (lf 17072546181216) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 25954184879) (lf 12113708605454) (lf 25954184879) (lf 25954184879)) (node (lf 28625445) (lf 9020691122784298) (lf 28625445) (lf 28625445))) (node (node (lf 27015844487) (lf 200005) (lf 27015844487) (lf 27015844487)) (node (lf 14641550885) (lf 8881874289082384) (lf 14641550885) (lf 14641550885)) (node (lf 28104298121) (lf 7329637663262728) (lf 28104298121) (lf 28104298121)) (node (lf 121453) (lf 16381571008572) (lf 121453) (lf 121453))) (node (node (lf 12853775) (lf 213369) (lf 12853775) (lf 12853775)) (node (lf 40815057964) (lf 8878440194268190) (lf 40815057964) (lf 40815057964)) (node (lf 43603) (lf 13075775780878) (lf 43603) (lf 43603)) (lf 125557)) (node (node (lf 24870465161) (lf 13425307579436) (lf 24870465161) (lf 24870465161)) (node (lf 8668024526163094) (lf 8738530559816758) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 113355) (lf 13078728570916) (lf 113355) (lf 113355)) (lf 129661))) (node (node (node (lf 83595) (lf 205089) (lf 83595) (lf 83595)) (node (lf 48587431) (lf 7892176377756688) (lf 48587431) (lf 48587431)) (node (lf 25954185905) (lf 28363487270) (lf 25954185905) (lf 25954185905)) (node (lf 29151847) (lf 8316179847344176) (lf 29151847) (lf 29151847))) (node (node (lf 73355) (lf 215375) (lf 73355) (lf 73355)) (node (lf 89647) (lf 8737564460603416) (lf 89647) (lf 89647)) (node (lf 10891859525) (lf 7330462296989704) (lf 10891859525) (lf 10891859525)) (node (lf 25166254480430) (lf 17624968783932) (lf 25166254480430) (lf 25166254480430))) (node (node (lf 6040083) (lf 13420736819216) (lf 6040083) (lf 6040083)) (node (lf 50684561) (lf 8880639217540126) (lf 50684561) (lf 50684561)) (node (lf 8600134121530516) (lf 6203739358644244) (lf 8600134121530516) (lf 8600134121530516)) (lf 34021427925)) (node (node (lf 95899) (lf 14182432414774) (lf 95899) (lf 95899)) (node (lf 65368759) (lf 8880230658773050) (lf 65368759) (lf 65368759)) (node (lf 32815693) (lf 8390120394250276) (lf 32815693) (lf 32815693)) (lf 17626208790748))) (node (node (node (lf 84613) (lf 204075) (lf 84613) (lf 84613)) (node (lf 12668049639560) (lf 7259957187075088) (lf 12668049639560) (lf 12668049639560)) (node (lf 5840189336935760900) (lf 28368205880) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 24755145329736) (lf 8317829114798128) (lf 24755145329736) (lf 24755145329736))) (node (node (lf 4165213707) (lf 218459) (lf 4165213707) (lf 4165213707)) (node (lf 14910510607) (lf 14594338760728) (lf 14910510607) (lf 14910510607)) (node (lf 32132931275) (lf 16373517940744) (lf 32132931275) (lf 32132931275)) (node (lf 67493613) (lf 9023998516062316) (lf 67493613) (lf 67493613))) (node (node (lf 55913107) (lf 13421544225816) (lf 55913107) (lf 55913107)) (node (lf 48588437) (lf 13769710276652) (lf 48588437) (lf 48588437)) (node (lf 126615) (lf 7331838297147412) (lf 126615) (lf 126615)) (lf 127609)) (node (node (lf 25543128214) (lf 51216460) (lf 25543128214) (lf 25543128214)) (node (lf 8202769947) (lf 15420862021710) (lf 8202769947) (lf 8202769947)) (node (lf 34418833616) (lf 17614499772454) (lf 34418833616) (lf 34418833616)) (lf 17346916961))) (node (node (node (lf 43851399) (lf 213303) (lf 43851399) (lf 43851399)) (node (lf 23533541003) (lf 7261743893483536) (lf 23533541003) (lf 23533541003)) (node (lf 8106588688450694) (lf 16799283079276) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 65393353) (lf 16379960391736) (lf 65393353) (lf 65393353))) (node (node (lf 27829019279) (lf 199021) (lf 27829019279) (lf 27829019279)) (node (lf 32123999911) (lf 8883524630278168) (lf 32123999911) (lf 32123999911)) (node (lf 13040392777) (lf 8390116636153864) (lf 13040392777) (lf 13040392777)) (lf 67490481)) (node (node (lf 40185479) (lf 13423424854046) (lf 40185479) (lf 40185479)) (node (lf 7664854567) (lf 8883527314632748) (lf 7664854567) (lf 7664854567)) (node (lf 56994457) (lf 8315216164049956) (lf 56994457) (lf 56994457)) (lf 8777846451450040)) (node (node (lf 91811) (lf 15420057501768) (lf 91811) (lf 91811)) (node (lf 16793237037) (lf 17070915889228) (lf 16793237037) (lf 16793237037)) (node (lf 118467) (lf 8316179042037802) (lf 118467) (lf 118467)) (lf 67498689)))) (node (node (node (node (lf 9739) (lf 198933) (lf 9739) (lf 9739)) (node (lf 45960839) (lf 13214578389008) (lf 45960839) (lf 45960839)) (node (lf 50691759) (lf 16383592684558) (lf 50691759) (lf 50691759)) (node (lf 62247653) (lf 8319477576945706) (lf 62247653) (lf 62247653))) (node (node (lf 20573393541) (lf 209221) (lf 20573393541) (lf 20573393541)) (node (lf 14645748269) (lf 7047752515075096) (lf 14645748269) (lf 14645748269)) (node (lf 31327621769) (lf 11425702497288) (lf 31327621769) (lf 31327621769)) (node (lf 12815647313020972) (lf 16245742149692) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 21242377) (lf 219513) (lf 21242377) (lf 21242377)) (node (lf 50684591) (lf 13769706606622) (lf 50684591) (lf 50684591)) (node (lf 108179) (lf 16236883769358) (lf 108179) (lf 108179)) (lf 13097123769017444)) (node (node (lf 12664958429320) (lf 14594746656812) (lf 12664958429320) (lf 12664958429320)) (node (lf 16255315481) (lf 14182029761590) (lf 16255315481) (lf 16255315481)) (node (lf 128723) (lf 16239836559396) (lf 128723) (lf 128723)) (lf 16807942717))) (node (node (node (lf 68101) (lf 204069) (lf 68101) (lf 68101)) (node (lf 61174439) (lf 6415394811697168) (lf 61174439) (lf 61174439)) (node (lf 34410429616) (lf 28364535850) (lf 34410429616) (lf 34410429616)) (node (lf 29150759) (lf 15966568216624) (lf 29150759) (lf 29150759))) (node (node (lf 40705675) (lf 211285) (lf 40705675) (lf 40705675)) (node (lf 14911036971) (lf 7259958260816920) (lf 14911036971) (lf 14911036971)) (node (lf 5984586550283113540) (lf 8597099701624840) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772943) (lf 8177093504442430) (lf 62772943) (lf 62772943))) (node (node (lf 47001235) (lf 13423689620496) (lf 47001235) (lf 47001235)) (node (lf 10770410849977362) (lf 7048854711065644) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 61011) (lf 6485626654315540) (lf 61011) (lf 61011)) (lf 8883537143515348)) (node (node (lf 49100435) (lf 26222883898) (lf 49100435) (lf 49100435)) (node (lf 65372857) (lf 26893916232) (lf 65372857) (lf 65372857)) (node (lf 66435797) (lf 6907841538446374) (lf 66435797) (lf 66435797)) (lf 67499759))) (node (node (node (lf 51726981) (lf 219437) (lf 51726981) (lf 51726981)) (node (lf 15967660887176) (lf 8878438315219984) (lf 15967660887176) (lf 15967660887176)) (node (lf 14595424355460) (lf 31703737916) (lf 14595424355460) (lf 14595424355460)) (node (lf 33481412297) (lf 8390122004863024) (lf 33481412297) (lf 33481412297))) (node (node (lf 10615529999) (lf 215393) (lf 10615529999) (lf 10615529999)) (node (lf 23802500775) (lf 13764316401688) (lf 23802500775) (lf 23802500775)) (node (lf 16383207118022) (lf 7331424369671176) (lf 16383207118022) (lf 16383207118022)) (lf 62771921)) (node (node (lf 55915157) (lf 13424765463576) (lf 55915157) (lf 55915157)) (node (lf 64317077) (lf 15418977730604) (lf 64317077) (lf 64317077)) (node (lf 23374409) (lf 8601224480872468) (lf 23374409) (lf 23374409)) (lf 17345866297)) (node (node (lf 8139281) (lf 28505374804) (lf 8139281) (lf 8139281)) (node (lf 5660817894048289818) (lf 17070934782036) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 58981) (lf 6486041923969066) (lf 58981) (lf 58981)) (lf 67500737))) (node (node (node (lf 6977933276680327) (lf 210235) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 25144678027) (lf 8880225021628432) (lf 25144678027) (lf 25144678027)) (node (lf 9816541705) (lf 6905913366551560) (lf 9816541705) (lf 9816541705)) (node (lf 29152811) (lf 8317005554812984) (lf 29152811) (lf 29152811))) (node (node (lf 27824823943) (lf 197999) (lf 27824823943) (lf 27824823943)) (node (lf 25681546895) (lf 13217266423838) (lf 25681546895) (lf 25681546895)) (node (lf 11827525788405776) (lf 5851894829828110) (lf 11827525788405776) (lf 11827525788405776)) (lf 17624191848624)) (node (node (lf 41758343) (lf 13425303909406) (lf 41758343) (lf 41758343)) (node (lf 5588619149531696150) (lf 25815455790) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 65385161) (lf 6274934884556836) (lf 65385161) (lf 65385161)) (lf 32831091)) (node (node (lf 10280714512909316) (lf 28505319500) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 21732013667372) (lf 8883532683341908) (lf 21732013667372) (lf 21732013667372)) (node (lf 120483) (lf 13491852310570) (lf 120483) (lf 120483)) (lf 201607)))) (node (node (node (node (lf 75397) (lf 211225) (lf 75397) (lf 75397)) (node (lf 24607805063) (lf 7891764060893200) (lf 24607805063) (lf 24607805063)) (node (lf 25684696735) (lf 28358768660) (lf 25684696735) (lf 25684696735)) (node (lf 64346853) (lf 8601227433662506) (lf 64346853) (lf 64346853))) (node (node (lf 40182409) (lf 216393) (lf 40182409) (lf 40182409)) (node (lf 31856089771) (lf 7892177451498520) (lf 31856089771) (lf 31856089771)) (node (lf 8177644761352328) (lf 6485625043702792) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 66444005) (lf 16386402865212) (lf 66444005) (lf 66444005))) (node (node (lf 46473871) (lf 211325) (lf 46473871) (lf 46473871)) (node (lf 50684591) (lf 15418974060574) (lf 50684591) (lf 50684591)) (node (lf 6128983214411523140) (lf 8316999917668366) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 65399539)) (node (node (lf 14868143221896) (lf 17340436379692) (lf 14868143221896) (lf 14868143221896)) (node (lf 50688695) (lf 15417615620150) (lf 50688695) (lf 50688695)) (node (lf 128667) (lf 8316590553594916) (lf 128667) (lf 128667)) (lf 6849983639568037948))) (node (node (node (lf 9710085) (lf 200999) (lf 9710085) (lf 9710085)) (node (lf 61170341) (lf 7259819748120592) (lf 61170341) (lf 61170341)) (node (lf 101059) (lf 15971283161130) (lf 101059) (lf 101059)) (node (lf 62770855) (lf 17615841949744) (lf 62770855) (lf 62770855))) (node (node (lf 53302923) (lf 218453) (lf 53302923) (lf 53302923)) (node (lf 8468585999) (lf 12527365811224) (lf 8468585999) (lf 8468585999)) (node (lf 11688645606021700) (lf 7331012052807688) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 62770863) (lf 8319481066606660) (lf 62770863) (lf 62770863))) (node (node (lf 11415071237) (lf 26222862352) (lf 11415071237) (lf 11415071237)) (node (lf 49114803) (lf 13218612276268) (lf 49114803) (lf 49114803)) (node (lf 111303) (lf 8174888844025876) (lf 111303) (lf 111303)) (lf 65400563)) (node (node (lf 57750676) (lf 15419384053818) (lf 57750676) (lf 57750676)) (node (lf 50688665) (lf 17069324169288) (lf 50688665) (lf 50688665)) (node (lf 48719) (lf 8315628749348902) (lf 48719) (lf 48719)) (lf 65920703))) (node (node (node (lf 10231303) (lf 204081) (lf 10231303) (lf 10231303)) (node (lf 14376786475) (lf 13769702936592) (lf 14376786475) (lf 14376786475)) (node (lf 101959) (lf 34393335356) (lf 101959) (lf 101959)) (node (lf 61197001) (lf 16241715607602) (lf 61197001) (lf 61197001))) (node (node (lf 21378702987) (lf 197987) (lf 21378702987) (lf 21378702987)) (node (lf 25682075303) (lf 14588952221720) (lf 25682075303) (lf 25682075303)) (node (lf 16383071587470) (lf 8598474091169800) (lf 16383071587470) (lf 16383071587470)) (lf 62759601)) (node (node (lf 55913093) (lf 13770107686936) (lf 55913093) (lf 55913093)) (node (lf 64309909) (lf 8739491290320940) (lf 64309909) (lf 64309909)) (node (lf 31769177) (lf 8314941286140964) (lf 31769177) (lf 31769177)) (lf 6777925770117427256)) (node (node (lf 38679886864) (lf 30115987552) (lf 38679886864) (lf 38679886864)) (node (lf 33738815147) (lf 17350644529272) (lf 33738815147) (lf 33738815147)) (node (lf 6381115388755739682) (lf 7330466860392490) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 131777))) (node (node (node (lf 9804456457) (lf 199997) (lf 9804456457) (lf 9804456457)) (node (lf 8245123388097674) (lf 7473262444452880) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 14112033289) (lf 10188751906824) (lf 14112033289) (lf 14112033289)) (node (lf 62248651) (lf 9023441780922424) (lf 62248651) (lf 62248651))) (node (node (lf 7259957204161670) (lf 209263) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 6697148857535630) (lf 7893140329486366) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 59089615) (lf 8314800894396430) (lf 59089615) (lf 59089615)) (lf 17623922352304)) (node (node (lf 7656975893) (lf 26213914654) (lf 7656975893) (lf 7656975893)) (node (lf 25684176551) (lf 17068245708846) (lf 25684176551) (lf 25684176551)) (node (lf 48733) (lf 6908253586874404) (lf 48733) (lf 48733)) (lf 66451187)) (node (node (lf 60119717) (lf 14596229081166) (lf 60119717) (lf 60119717)) (node (lf 8471211551) (lf 28355622920) (lf 8471211551) (lf 8471211551)) (node (lf 8530729332999330) (lf 16378081343530) (lf 8530729332999330) (lf 8530729332999330)) (lf 207763)))) (node (node (node (node (lf 75399) (lf 210207) (lf 75399) (lf 75399)) (node (lf 46485157) (lf 7047751441333264) (lf 46485157) (lf 46485157)) (node (lf 50163375) (lf 14523474927652) (lf 50163375) (lf 50163375)) (node (lf 64342693) (lf 8175030041076784) (lf 64342693) (lf 64342693))) (node (node (lf 7047339141565572) (lf 216397) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 46488229) (lf 13217264850968) (lf 46488229) (lf 46488229)) (node (lf 20748875) (lf 8174474916549640) (lf 20748875) (lf 20748875)) (node (lf 122479) (lf 16799258171452) (lf 122479) (lf 122479))) (node (node (lf 54862473) (lf 217469) (lf 54862473) (lf 54862473)) (node (lf 50684589) (lf 14589757528094) (lf 50684589) (lf 50684589)) (node (lf 32940337861) (lf 8390117441460238) (lf 32940337861) (lf 32940337861)) (lf 34022484709)) (node (node (lf 15480331) (lf 15419380908078) (lf 15480331) (lf 15480331)) (node (lf 50688695) (lf 14594347673658) (lf 50688695) (lf 50688695)) (node (lf 25475661) (lf 8177090014781476) (lf 25475661) (lf 25475661)) (lf 34560404205))) (node (node (node (lf 39129733) (lf 208167) (lf 39129733) (lf 39129733)) (node (lf 48587401) (lf 8878300876265488) (lf 48587401) (lf 48587401)) (node (lf 11428729413) (lf 17620550615082) (lf 11428729413) (lf 11428729413)) (node (lf 119401) (lf 8317004481071152) (lf 119401) (lf 119401))) (node (node (lf 88721) (lf 214359) (lf 88721) (lf 88721)) (node (lf 6319525391) (lf 8738526533284888) (lf 6319525391) (lf 6319525391)) (node (lf 6020121941324106766) (lf 13487288907784) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62772911) (lf 8319482677219408) (lf 62772911) (lf 62772911))) (node (node (lf 18977856170500) (lf 14594739316752) (lf 18977856170500) (lf 18977856170500)) (node (lf 63796915) (lf 13219149149228) (lf 63796915) (lf 63796915)) (node (lf 126675) (lf 13488899520532) (lf 126675) (lf 126675)) (lf 126707)) (node (node (lf 5155429569463331854) (lf 26893960776) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 95803) (lf 30115151948) (lf 95803) (lf 95803)) (node (lf 6345578553394901072) (lf 15965226039334) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 34425396414))) (node (node (node (lf 39654023) (lf 199987) (lf 39654023) (lf 39654023)) (node (lf 5372023466279846922) (lf 15418970390544) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 52792967) (lf 17617721009726) (lf 52792967) (lf 52792967)) (node (lf 61197001) (lf 13493731358776) (lf 61197001) (lf 61197001))) (node (node (lf 23526186631) (lf 201065) (lf 23526186631) (lf 23526186631)) (node (lf 32128197295) (lf 8740313239693336) (lf 32128197295) (lf 32128197295)) (node (lf 10892384785) (lf 8388192490790920) (lf 10892384785) (lf 10892384785)) (lf 67492561)) (node (node (lf 14430743) (lf 14594741413912) (lf 14430743) (lf 14430743)) (node (lf 32795871380) (lf 7895890987624492) (lf 32795871380) (lf 32795871380)) (node (lf 31765017) (lf 6696735035905060) (lf 31765017) (lf 31765017)) (lf 33484559033)) (node (node (lf 26147) (lf 33874083964) (lf 26147) (lf 26147)) (node (lf 17205419664538) (lf 7895482428857416) (lf 17205419664538) (lf 17205419664538)) (node (lf 117443) (lf 9019316733239338) (lf 117443) (lf 117443)) (lf 67500769))) (node (node (node (lf 9293625259201030) (lf 201023) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 6588487205) (lf 7895887229528080) (lf 6588487205) (lf 6588487205)) (node (lf 5912387943877872648) (lf 5992631513925640) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62772907) (lf 17617720998972) (lf 62772907) (lf 62772907))) (node (node (lf 74257) (lf 205173) (lf 74257) (lf 74257)) (node (lf 8386960926002318) (lf 7048852832017438) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 54891153) (lf 8315213211259918) (lf 54891153) (lf 54891153)) (lf 65923827)) (node (node (lf 7656974857) (lf 17068644167710) (lf 7656974857) (lf 7656974857)) (node (lf 33201942183) (lf 8739903875619886) (lf 33201942183) (lf 33201942183)) (node (lf 63051) (lf 8597103459721252) (lf 63051) (lf 63051)) (lf 128747)) (node (node (lf 60119717) (lf 17345008171086) (lf 60119717) (lf 60119717)) (node (lf 21861263498270) (lf 14519711049742) (lf 21861263498270) (lf 21861263498270)) (node (lf 27576901) (lf 9020278805920810) (lf 27576901) (lf 27576901)) (lf 198921))))) (node (node (node (node (node (lf 5639) (lf 208137) (lf 5639) (lf 5639)) (node (lf 10351222038742022) (lf 17347424090208) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 25954184863) (lf 14523469160462) (lf 25954184863) (lf 25954184863)) (node (lf 30722629) (lf 8177090820087850) (lf 30722629) (lf 30722629))) (node (node (lf 40178311) (lf 202053) (lf 40178311) (lf 40178311)) (node (lf 14645746219) (lf 6062590089247768) (lf 14645746219) (lf 14645746219)) (node (lf 31327621829) (lf 8174062599686152) (lf 31327621829) (lf 31327621829)) (node (lf 16805844557) (lf 16793889441852) (lf 16805844557) (lf 16805844557))) (node (node (lf 21242383) (lf 214393) (lf 21242383) (lf 21242383)) (node (lf 20897309677584) (lf 13218608606238) (lf 20897309677584) (lf 20897309677584)) (node (lf 109267) (lf 13488094214158) (lf 109267) (lf 109267)) (lf 16808995443)) (node (node (lf 24870464137) (lf 25814976044) (lf 24870464137) (lf 24870464137)) (node (lf 8668436978551958) (lf 8879268049220662) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 128733) (lf 13491047004196) (lf 128733) (lf 128733)) (lf 17346914925))) (node (node (node (lf 99979) (lf 198949) (lf 99979) (lf 99979)) (node (lf 46485129) (lf 8736601314180112) (lf 46485129) (lf 46485129)) (node (lf 25953923248) (lf 14523476500522) (lf 25953923248) (lf 25953923248)) (node (lf 31248999) (lf 13080339183664) (lf 31248999) (lf 31248999))) (node (node (lf 79499) (lf 216399) (lf 79499) (lf 79499)) (node (lf 6589011495) (lf 8878301950007320) (lf 6589011495) (lf 6589011495)) (node (lf 14651005515) (lf 8174887233413128) (lf 14651005515) (lf 14651005515)) (node (lf 25166253431854) (lf 7331843934292030) (lf 25166253431854) (lf 25166253431854))) (node (node (lf 13380115) (lf 13421542128656) (lf 13380115) (lf 13380115)) (node (lf 91699) (lf 8741138678726686) (lf 91699) (lf 91699)) (node (lf 8600133718083732) (lf 11289874155540) (lf 8600133718083732) (lf 8600133718083732)) (lf 66448101)) (node (node (lf 41760403) (lf 14594749278262) (lf 41760403) (lf 41760403)) (node (lf 33468804761) (lf 15418152491066) (lf 33468804761) (lf 33468804761)) (node (lf 59095765) (lf 8601226628356132) (lf 59095765) (lf 59095765)) (lf 17626208786652))) (node (node (node (lf 100997) (lf 208171) (lf 100997) (lf 100997)) (node (lf 15967660887204) (lf 7471063421180944) (lf 15967660887204) (lf 15967660887204)) (node (lf 30791799493) (lf 28371355708) (lf 30791799493) (lf 30791799493)) (node (lf 24755145328712) (lf 9021516561817648) (lf 24755145328712) (lf 24755145328712))) (node (node (lf 4165213703) (lf 207763) (lf 4165213703) (lf 4165213703)) (node (lf 8468057615) (lf 15418972487704) (lf 8468057615) (lf 8468057615)) (node (lf 28105873039) (lf 16785836374024) (lf 28105873039) (lf 28105873039)) (lf 62773969)) (node (node (lf 55913107) (lf 11841667356696) (lf 55913107) (lf 55913107)) (node (lf 64320179) (lf 25814931500) (lf 64320179) (lf 64320179)) (node (lf 16934037458070) (lf 8317000722974740) (lf 16934037458070) (lf 16934037458070)) (lf 17345867369)) (node (node (lf 25543128206) (lf 27699267150) (lf 25543128206) (lf 25543128206)) (node (lf 16524801579) (lf 17070129475662) (lf 16524801579) (lf 16524801579)) (node (lf 34418831568) (lf 8317003138893862) (lf 34418831568) (lf 34418831568)) (lf 67500793))) (node (node (node (lf 52240007) (lf 198969) (lf 52240007) (lf 52240007)) (node (lf 31587130027) (lf 7472850127589392) (lf 31587130027) (lf 31587130027)) (node (lf 102985) (lf 17624990548084) (lf 102985) (lf 102985)) (node (lf 120427) (lf 16792278825016) (lf 120427) (lf 120427))) (node (node (lf 23529856651) (lf 200045) (lf 23529856651) (lf 23529856651)) (node (lf 25681548943) (lf 6133921711937566) (lf 25681548943) (lf 25681548943)) (node (lf 10891858449) (lf 8601222870259720) (lf 10891858449) (lf 10891858449)) (lf 61186737)) (node (node (lf 48050839) (lf 13423693290526) (lf 48050839) (lf 48050839)) (node (lf 8470687271) (lf 13218612800558) (lf 8470687271) (lf 8470687271)) (node (lf 59093705) (lf 8385584908751908) (lf 59093705) (lf 59093705)) (lf 9024343482937528)) (node (node (lf 84517) (lf 17069324955720) (lf 84517) (lf 84517)) (node (lf 42428822572) (lf 17350626701388) (lf 42428822572) (lf 42428822572)) (node (lf 118435) (lf 8597654020845610) (lf 118435) (lf 118435)) (lf 34559345345)))) (node (node (node (node (lf 4650039322884967428) (lf 199957) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 60645031) (lf 7047339124469776) (lf 60645031) (lf 60645031)) (node (lf 50691743) (lf 17611278558734) (lf 50691743) (lf 50691743)) (node (lf 64344805) (lf 8600952555753514) (lf 64344805) (lf 64344805))) (node (node (lf 38081157) (lf 211273) (lf 38081157) (lf 38081157)) (node (lf 14645746213) (lf 10878098357272) (lf 14645746213) (lf 14645746213)) (node (lf 8177645701663940) (lf 7329775102217224) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 12814616116631596) (lf 16383181627452) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 10884489737) (lf 221561) (lf 10884489737) (lf 10884489737)) (node (lf 46489233) (lf 25811261470) (lf 46489233) (lf 46489233)) (node (lf 109141) (lf 16374323247118) (lf 109141) (lf 109141)) (lf 13097123365570644)) (node (node (lf 14863981684872) (lf 15416291016748) (lf 14863981684872) (lf 14863981684872)) (node (lf 41890901016) (lf 14594346625078) (lf 41890901016) (lf 41890901016)) (node (lf 108187) (lf 16377276037156) (lf 108187) (lf 108187)) (lf 6849983639570143324))) (node (node (node (lf 5509637) (lf 207141) (lf 5509637) (lf 5509637)) (node (lf 61165193) (lf 13217262753808) (lf 61165193) (lf 61165193)) (node (lf 17618139967664) (lf 14525355555882) (lf 17618139967664) (lf 17618139967664)) (node (lf 27037223) (lf 16241447172144) (lf 27037223) (lf 27037223))) (node (node (lf 44899979) (lf 212309) (lf 44899979) (lf 44899979)) (node (lf 8468586023) (lf 8737701899557912) (lf 8468586023) (lf 8468586023)) (node (lf 11687544482993220) (lf 9019312169836552) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 62772911) (lf 8317831799152708) (lf 62772911) (lf 62772911))) (node (node (lf 7400970914441363) (lf 13424763366416) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10774259678340642) (lf 11980294347820) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 60999) (lf 11702191019028) (lf 60999) (lf 60999)) (lf 126583)) (node (node (lf 49100427) (lf 13770116599866) (lf 49100427) (lf 49100427)) (node (lf 94873) (lf 14183106124872) (lf 94873) (lf 94873)) (node (lf 113365) (lf 8315216432485414) (lf 113365) (lf 113365)) (lf 67499711))) (node (node (node (lf 69127) (lf 198961) (lf 69127) (lf 69127)) (node (lf 15967660886152) (lf 13218604936208) (lf 15967660886152) (lf 15967660886152)) (node (lf 15694935983236) (lf 31730751548) (lf 15694935983236) (lf 15694935983236)) (node (lf 65393383) (lf 8601228238968880) (lf 65393383) (lf 65393383))) (node (node (lf 10615537167) (lf 217441) (lf 10615537167) (lf 10615537167)) (node (lf 25682075307) (lf 7895063669542936) (lf 25682075307) (lf 25682075307)) (node (lf 14321487285390) (lf 8175849306094600) (lf 14321487285390) (lf 14321487285390)) (lf 62771889)) (node (node (lf 40184453) (lf 13425302336536) (lf 40184453) (lf 40184453)) (node (lf 48581269) (lf 17068245184556) (lf 48581269) (lf 48581269)) (node (lf 31765077) (lf 5992772710976548) (lf 31765077) (lf 31765077)) (lf 16271069753)) (node (node (lf 25443865) (lf 30115151907) (lf 25443865) (lf 25443865)) (node (lf 25684698795) (lf 17345812691028) (lf 25684698795) (lf 25684698795)) (node (lf 54887) (lf 12117460672554) (lf 54887) (lf 54887)) (lf 131833))) (node (node (node (lf 70153) (lf 212283) (lf 70153) (lf 70153)) (node (lf 31590276779) (lf 14175560046608) (lf 31590276779) (lf 31590276779)) (node (lf 14112034313) (lf 7328125834763272) (lf 14112034313) (lf 14112034313)) (node (lf 28087851) (lf 9020693001832504) (lf 28087851) (lf 28087851))) (node (node (lf 27829026447) (lf 201071) (lf 27829026447) (lf 27829026447)) (node (lf 32128196263) (lf 7048715393062942) (lf 32128196263) (lf 32128196263)) (node (lf 30253883081) (lf 5992632319232014) (lf 30253883081) (lf 30253883081)) (lf 16386971771056)) (node (node (lf 48053911) (lf 25812614174) (lf 48053911) (lf 48053911)) (node (lf 5588619561984085014) (lf 14182027664430) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 56988313) (lf 6486041118662692) (lf 56988313) (lf 56988313)) (lf 32831083)) (node (node (lf 20079518696452) (lf 30107549772) (lf 20079518696452) (lf 20079518696452)) (node (lf 42445339180) (lf 8883534293954656) (lf 42445339180) (lf 42445339180)) (node (lf 124611) (lf 14316489177130) (lf 124611) (lf 124611)) (lf 203659)))) (node (node (node (node (lf 83589) (lf 213273) (lf 83589) (lf 83589)) (node (lf 31050256007) (lf 8736188997316624) (lf 31050256007) (lf 31050256007)) (node (lf 50165423) (lf 16246155302932) (lf 50165423) (lf 50165423)) (node (lf 62245573) (lf 9023439901874218) (lf 62245573) (lf 62245573))) (node (node (lf 27017945737) (lf 211277) (lf 27017945737) (lf 27017945737)) (node (lf 45438629) (lf 8736602387921944) (lf 45438629) (lf 45438629)) (node (lf 8177645701663880) (lf 11700580406280) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62245549) (lf 16798721298492) (lf 62245549) (lf 62245549))) (node (node (lf 54862479) (lf 212349) (lf 54862479) (lf 54862479)) (node (lf 46489233) (lf 17068241514526) (lf 46489233) (lf 46489233)) (node (lf 6128138514200037396) (lf 8177087061991438) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 34021435093)) (node (node (lf 14868143220872) (lf 17343525746732) (lf 14868143220872) (lf 14868143220872)) (node (lf 94903) (lf 13769713946682) (lf 94903) (lf 94903)) (node (lf 17209452237978) (lf 7331840444631076) (lf 17209452237978) (lf 17209452237978)) (lf 6849877879488034876))) (node (node (node (lf 18098693) (lf 202023) (lf 18098693) (lf 18098693)) (node (lf 48581257) (lf 7470925982226448) (lf 48581257) (lf 48581257)) (node (lf 102083) (lf 16246161070122) (lf 102083) (lf 102083)) (node (lf 64868007) (lf 8316592164207664) (lf 64868007) (lf 64868007))) (node (node (lf 74379) (lf 221525) (lf 74379) (lf 74379)) (node (lf 14914708015) (lf 13219143906328) (lf 14914708015) (lf 14914708015)) (node (lf 106063) (lf 8316174478635016) (lf 106063) (lf 106063)) (node (lf 122575) (lf 8390124689217604) (lf 122575) (lf 122575))) (node (node (lf 18969802318852) (lf 26210244624) (lf 18969802318852) (lf 18969802318852)) (node (lf 48064147) (lf 12530050165804) (lf 48064147) (lf 48064147)) (node (lf 126681) (lf 8315626333429780) (lf 126681) (lf 126681)) (lf 127735)) (node (node (lf 81439) (lf 17068651507770) (lf 81439) (lf 81439)) (node (lf 65372857) (lf 17344202078280) (lf 65372857) (lf 65372857)) (node (lf 48671) (lf 13078997006374) (lf 48671) (lf 48671)) (lf 64872127))) (node (node (node (lf 10235399) (lf 207153) (lf 10235399) (lf 10235399)) (node (lf 14376787499) (lf 25807591440) (lf 14376787499) (lf 14376787499)) (node (lf 20746823) (lf 34415116348) (lf 20746823) (lf 20746823)) (node (lf 119525) (lf 17616110385202) (lf 119525) (lf 119525))) (node (node (lf 23526186635) (lf 204131) (lf 23526186635) (lf 23526186635)) (node (lf 23802498703) (lf 15413589088280) (lf 23802498703) (lf 23802498703)) (node (lf 107089) (lf 9020686559381512) (lf 107089) (lf 107089)) (lf 67492585)) (node (node (lf 109205) (lf 21917374488) (lf 109205) (lf 109205)) (node (lf 24742807700) (lf 15416273442860) (lf 24742807700) (lf 24742807700)) (node (lf 25473561) (lf 6204153822991396) (lf 25473561) (lf 25473561)) (lf 6777679273082794040)) (node (node (lf 18979) (lf 33336411768) (lf 18979) (lf 18979)) (node (lf 33737762475) (lf 15420031539272) (lf 33737762475) (lf 33737762475)) (node (lf 118501) (lf 8174891796815914) (lf 118501) (lf 118501)) (lf 67486401))) (node (node (node (lf 9290325648739332) (lf 203069) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 8245948021818506) (lf 7895474912664592) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14114132489) (lf 7328538151626760) (lf 14114132489) (lf 14114132489)) (node (lf 62248619) (lf 13494536666172) (lf 62248619) (lf 62248619))) (node (node (lf 7259959083474570) (lf 218023) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8386960926004390) (lf 8737565265909790) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 54894225) (lf 11426507803662) (lf 54894225) (lf 54894225)) (lf 124531)) (node (node (lf 14955031) (lf 14182426123294) (lf 14955031) (lf 14955031)) (node (lf 25683650215) (lf 17343123617838) (lf 25683650215) (lf 25683650215)) (node (lf 47691) (lf 7330466055086116) (lf 47691) (lf 47691)) (lf 66451179)) (node (node (lf 84613) (lf 15420854419534) (lf 84613) (lf 84613)) (node (lf 8471207455) (lf 14311926571016) (lf 8471207455) (lf 8471207455)) (node (lf 117349) (lf 16790399776810) (lf 117349) (lf 117349)) (lf 208131)))) (node (node (node (node (lf 83591) (lf 213279) (lf 83591) (lf 83591)) (node (lf 48582309) (lf 10877024615440) (lf 48582309) (lf 48582309)) (node (lf 50163359) (lf 28362962980) (lf 50163359) (lf 50163359)) (node (lf 60132005) (lf 8315767530480688) (lf 60132005) (lf 60132005))) (node (node (lf 71179) (lf 218445) (lf 71179) (lf 71179)) (node (lf 62218925) (lf 11840171038744) (lf 62218925) (lf 62218925)) (node (lf 61710027) (lf 8315212405953544) (lf 61710027) (lf 61710027)) (node (lf 25166254492750) (lf 17623895038012) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 54878865) (lf 219517) (lf 54878865) (lf 54878865)) (node (lf 50684561) (lf 7473264323501086) (lf 50684561) (lf 50684561)) (node (lf 32939281045) (lf 9023573582732302) (lf 32939281045) (lf 32939281045)) (lf 66450165)) (node (node (lf 81563) (lf 13425310200886) (lf 81563) (lf 81563)) (node (lf 25952611993) (lf 15418981400634) (lf 25952611993) (lf 25952611993)) (node (lf 32817757) (lf 8317827504185380) (lf 32817757) (lf 32817757)) (lf 34021432029))) (node (node (node (lf 43324037) (lf 197931) (lf 43324037) (lf 43324037)) (node (lf 61174449) (lf 13217531190288) (lf 61174449) (lf 61174449)) (node (lf 13578312261) (lf 28366108720) (lf 13578312261) (lf 13578312261)) (node (lf 24755145329764) (lf 8387373225773104) (lf 24755145329764) (lf 24755145329764))) (node (node (lf 88709) (lf 217431) (lf 88709) (lf 88709)) (node (lf 14910510631) (lf 13769705033752) (lf 14910510631) (lf 14910510631)) (node (lf 6020685853485732878) (lf 14311925774344) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62770863) (lf 8601232533936208) (lf 62770863) (lf 62770863))) (node (node (lf 40184467) (lf 15419373043728) (lf 40184467) (lf 40184467)) (node (lf 63792787) (lf 12804928074796) (lf 63792787) (lf 63792787)) (node (lf 108183) (lf 16237689075732) (lf 108183) (lf 108183)) (lf 64874167)) (node (node (lf 25677346447) (lf 26893914179) (lf 25677346447) (lf 25677346447)) (node (lf 8471737907) (lf 33336389708) (lf 8471737907) (lf 8471737907)) (node (lf 17622442815696) (lf 16240104994854) (lf 17622442815696) (lf 17622442815696)) (lf 34424347838))) (node (node (node (lf 43848327) (lf 202035) (lf 43848327) (lf 43848327)) (node (lf 5372024290913567754) (lf 17068237844496) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 60661447) (lf 16246167885892) (lf 60661447) (lf 60661447)) (node (lf 65393353) (lf 14318368225336) (lf 65393353) (lf 65393353))) (node (node (lf 27821153927) (lf 202089) (lf 27821153927) (lf 27821153927)) (node (lf 32124526223) (lf 8881050729097240) (lf 32124526223) (lf 32124526223)) (node (lf 13040393801) (lf 8599298724896776) (lf 13040393801) (lf 13040393801)) (lf 67492529)) (node (node (lf 14433815) (lf 15419375140888) (lf 14433815) (lf 14433815)) (node (lf 32797444244) (lf 8740315924047916) (lf 32797444244) (lf 32797444244)) (node (lf 59093717) (lf 6907841270010916) (lf 59093717) (lf 59093717)) (lf 9024343486091480)) (node (node (lf 84643) (lf 26894702664) (lf 84643) (lf 84643)) (node (lf 17205419660442) (lf 8883531072729160) (lf 17205419660442) (lf 17205419660442)) (node (lf 117411) (lf 12667216490538) (lf 117411) (lf 117411)) (lf 67500737))) (node (node (node (lf 9293625259201028) (lf 203071) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 8200149547) (lf 8740312165951504) (lf 8200149547) (lf 8200149547)) (node (lf 5912387943877871624) (lf 6203737748031496) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 65918635) (lf 14319978842172) (lf 65918635) (lf 65918635))) (node (node (lf 4464137) (lf 207221) (lf 4464137) (lf 4464137)) (node (lf 90673) (lf 7471065300229150) (lf 90673) (lf 90673)) (node (lf 59089553) (lf 12113702576142) (lf 59089553) (lf 59089553)) (lf 64349875)) (node (node (lf 14955017) (lf 17339227109406) (lf 14955017) (lf 14955017)) (node (lf 6697699689188502) (lf 8880641365023790) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 38427) (lf 9019315927932964) (lf 38427) (lf 38427)) (lf 128699)) (node (node (lf 85543) (lf 15421668114516) (lf 85543) (lf 85543)) (node (lf 25954186935) (lf 14521858541582) (lf 25954186935) (lf 25954186935)) (node (lf 27576869) (lf 7331841249937450) (lf 27576869) (lf 27576869)) (lf 200969))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5856215998de66e815e33e83e613a4017796843e64790ba3f6906a0ec847266c8c5610280aa637815e005818a4308fe646b90b63f590e600283be2fd8df22ea8cce13a853265f99b6063cf1a1f6418b0ec854a101840a1b480aa66685ce637400b798994a0028c3266d851a65f400b13d9e6265283be5fc997e13f851a64d99b60548cee13b84ea1de854a7ba99a200288661f599be1aa86a21a598ee65a99620ee824e790991e17085c666698de1b1865a42d90ba4308fd63f68fe642790fa3f886121fd818a063801d790c3ba15286ca19690ba3f6906a7c284066668e2331685d266e47d713d997e798994a14699b613f993633b83be05484ee1de84ea15297f27ba99a200287d665a843e11c86861a7991e249996263b83b27a79ee51f5d7f20548cee7ba99a230383be13b877a13a808a1f58fd641990b67c099621a4879e63b999a7bb9f0a647844679099b246e8e9e3f691f63888f0a34d5f0b15283b21b384061008c5a02a99ba17598dd790c4461729e417c0c3ba37c9f0219747d75fc815233b9eea6688c0e0ef84ee1de90e646d9f061f5400b0008006002806e63b86aa1a4869e66f996265a8c0e37c866642d90ba3f58fda46d91f241a9f063868e9e66c844664786ca1005f073c499c23628dae790d9ba66c8e9e7905eeb022886a2298d360ab8e527ba5f031b186ca66685c26475eff33f8b2d7bedeba1845ef77b08d357bcc20a6375eef2878a267b899a17bac86a2298d360268b5a2b08a497b9cdf20938276199901b406903748890b53fdcff640d51ff1a199613facfea47f4f473d18b0e3d55ee321a88a57b7c0d62a35edb3bd8e057b5d1e647e51cf346860a4739ed348990a17b3c54a798994a0ef856615891d766e98de0579dc13fccff24755ecb488906546ccfde41b50ab2ea8ff246c504b42a91e64125ec733584b57b0cce633a8b2d7afd9366529e2a15486ee6665ebb41992224275ea7427860d7a8d2264205e6310e9e617a5c78265f5e7f16684e5798de6265f5e4b15d9e4a64d5e63798999a7a599be79f877e7a85e7f7a99e7e64d5eb73f990c17acc34a1ee5e4b15285921639e4979fd91e14e846265a9e6266686ce7a599be0ec9e7e63b83be054846a1a599b26588c56093865a42e8fda41a840615285927abc4ea33e99b97a9c46265a9e62666991e1b39e9666f83b279f98ee15d878211a869666c9962315824e1019e8e1965e637a599be7a9997e66d9eae64d850e335991e0ec9e7e63b846265a8696658824e1b2878619690be3f7908679884bd7abde9666f991e79f853a118996a0ef859e022846a1a599b265886ca05498ee658824e31583b25fc84ea1388bd63408cfa1de87a666e865a42e8fda41a840624c859602798de015825e2a1838226681f57a9dea665f5eab766826d7a9de9666f8c3a14e846265a83be5fc8db636f99b26708ea27a9993633b859e13984ea1e987aa05a8b2e3cf8d357a9de9666f991e0ec9e7e63b846265a8696658824e1b28786196872242d92224335ea31a599617a5d91e7a5846a66c5e9765f9e967a4cf1a3c49e9266d5e97118996a3a78bf63159e9631f409b21a809a30f889d7a7ca1e28999a27a6c86a0268c3e2285e97118996a3a78bf679f98ee46e8fda47d8e222878a26668902721a809a30f88a53facfea4095e87488907d79fde8666d846a1a486aa66c997e65899be2fd9e7e3c49e9336f99c17a3d06a7a2d22642e5e871a486aa65f996266f8f1a3009e7d7a0c15213b5e7f37c83ba118996a10e846a64799b21b28e9e38691f23f5906642d893279ec0121985e7700d84e979ccade24b5e6f2b09e6b2d78a49443d2024435e6716784e1798c142637822a14e813e797c08a0605e5b1a899bd795d1d2794d2024155e4f340816a13b5e4b63799ba0579e4733e84e9790cc4a31f5e3f2d38abe2e0503b0ed80aa15e840907cd24640e41ef07b803607c5e3b0298c561025e3705a8b2d65dcdfe3078e5965cde3665d8e9665c5e373a88e9e6755e331d4886178bc15e33b84f144ad21647b912978ad91e652854e64d5e272b389f62e05e2306d9e19787cad23f18b85786c33e0e15e171e786822f484f1784ccfe13a5e0f1f09e0b3c18f022fa5db776d8396781c3520154933315840d249c93229a8925780c86a28f8c362295dff21a8c3e0ab88a577cc54a0649df177eccf633c8b2d77dcade0c95df3544819a5485def0d083460155deb2b78329779d196323d2324574c8b3238b923225de348c9195777c93a2575ddb0ef83c21255dd73bc9dd313187bd773c8b22695dcb3bf8f79771cef23d45dc333e84f11edc4e213a834a33f832f3408b2d0c6c32e29c83191ecc7b62ca87b176fccd63465dbb3128cda3515db70b4834e0e55db3178843576bc3560e25dab04d8929769caba1c68ea9768d62e5e883a252f4aeb58b97a20e79591294ca0a2948aea28c5d9f0cf8389766d8ee0bd9969765c14e0558b2d764c3b6161878212d5d8f0eb83d9) (ReplayFast.packedGroup 6 0xeb8c120f540af647994a1c5864e0f2800a64283ae419907e1a2868e63b997e66f806a14483d241592024748ed23f59936380878e1e0878a6668fde02b8f126708f6666e8c5a33690cd02bc00a64283ae01a83d241691e647e8c125fd97ee43984ba2e78ba633784061028e1a38780ae3988a221b58b02432923246150e7002990a30483ae003840a2e88c5638799b22898c1a668808e7bb4fdf002990a304994a1448fdb66d8f1a76f4fd7002990a0eb994a65f851201a83d241592024748c123f68cfa33b8e233888fd53f6d97e002990a0eb994a144806a0f4905648090ee05484ee14d99b63c687dd3f5d9b666e8cd23464ed3002990a0eb994a14498ee01a83d2415920243b87cd380d07e41984b612c8b9e00384091f3c77a1f34c03415920243b87cd12bc4f264d44172b08a8d0d7c3ae2ff83e1005c096780400b0f98e020059936798994a00284ae1548c026669ebe0d7400b105801664d8e0233699ba33599b62e78b9611199b210f996a0029e62652860a36290a66708fde3a891be31f4e03105844666c930a31299ba65f8fda43986966668e021bb877a3008fd53b0cec229b8ed14c2d97e105844666c843e65a800a798994a3f6869666f8bf63a790e666686ee30093071828c7e47fd0a6477d20246f4e0310586ee300843e65a844666c99be3a7800a0ef85de31a9656599843600e86823808fca3b04c03105801664d9e6265283be30050e70059936798994a1549e963f54fdb798994a005993665887863f585520d799993f5de62652801664d83b600284b64c1907d0d7c3f20fb841611199b210f996a00599360029e6265283be152855a15599ba6378c6a03284361be835e59e880e5758fd637a8fca3f496865a08e9e0e799be54d86aa0c64fd7002930a1058c6a0fc844666c843e65a83be3388d8a2fa99c23a8968638a8ec10d7c7fe4c49e0e0d6c35e0d68055300c55a15599ba6378c6a0329db1105c4161a199620059e6278a8c0241f8fd6427800a1829949300d91e105847266c8c560059e6278a99360029e7a0ed84b612c8ba6003801a1029e8e19944170059e6278a991e64d83b6002996a300841665886ca101906a3f6908242e997e1e18fe62e984b5105cc020059e6278a991e64d800a65f869666f841666d8cd63c690e64334417798849a36199ba798994a0059e2a0f9800a64d991e3008cda4338fd6427860607e841679750cf0ed906641f840a00384b9300c3e63009e626478c5a66e8b9e65a801678a99360ed800a65291de12d84ba7a5800e050999a10098de179906659596523f5880e42790ce57386060e6871d477de6265a8c02647801678a99360ed907e4208fd63f690ce41a871e100800e79699621a49d99439cfd643987dd300c0167989e2a65a8b922e7991e31699ba1b3999a64d83b60028c023f5907e12e814263785e63d988625954c0365a991e1b2996265f869666f90e646d9e81105c41647791fd105d1de658996a1a5997e66f841641f8fd643991b63008b927a0c00a1f78f1a7c199b5300c0167a0991e3009935105de82105813e0059e6278a991e64d83b600284b212e9e962e78cda666903a7a7d9ba17998dd7a0d1de658813e00980167989e2a64d83b6002906641a8fd63f691b647c908212e8b962e98cd666d8c321a186921a5996a63b997e66f9f067bb8e1d477c13e0059e6278a99360ed800a477906a3f6908212c9e7b1e1997d477c13e79684160059e6278a991e64d83b6002840640e86d2637999a17999ba33684ba4208fda4778d41796c0167989e2a64799360ed800a2e78ba231584ba66c908242184723f68fde65a906a42f86ca79e8401790d246481545742191b240e44170f9841543accda66e4e233c699b5300d03a05298dd105de620059e2a05298de0029e62652820a0909455005c152105999a005991e17084460f99e620ef84ea33b8cfa3774017105999a0f9801665a800a798994a0ef8e221b299621e7869665f9ece66f815213b8cce33b99b63008f1a4734e2305483b2105999a005996a0029e6265290ea15285ce6378e225fcd0664c1cfd6427860943ac41666683e60029e6265283be13884ea33e99ba15996561ff96513c0c5c603284ea2f08435105c1525fc8fd64199e421f883f20fb83e6005996a0029e6265283be13b84ea1de854a7c2860a64790a242984461068416172841e3f68fde66c8dde43a91be3c086c6658869665f99be1f48bf67c14f034c180562fa86763c05e43005996a798994a33b8cfa66e8dde15b844664783b21b38c5a10157f30f9800a798994a0ef909e054860a152856e7ab50fb15b86093c0cbde3c0805642dc35a1ee4fe70ec86ca1974e231529f0a02a999a38884091f5d0664889ea5005c7d633e80151f5c472798801633b8ddd005c0160f9877a0ef9e81005d1fe00587d53f8d20243b47db2d88f511f5c43e64783b21a8869e66f98ee37c824e199401710f991e11c99b231590ba3f6906a0629e6265283be)) (q (ReplayFast.packedGroup 6 0x4f801a64d413f0549e65006c3d2413922241f818e00685ba43a87a1006c13e66d83d2413922206383ca3378d9266e8cda433991e1bb80ca00650ff0088181337c13e66d83d2413922241f800a64283ae637997259946f30f28cdd04fc3d2413922241f818e0f2800a64283ae33587a21bc803604f814a59484b91e8c00a64283ae15285b612e814263746f302b86361bc98de08a81820219d9a0c6864254e46f333584be0f4904e488907e06383ca002990a0eb81421e284ba647858a1bb845266e99b231a843600e87a112fc18e18d80ae002990a0eb877a1e7993665f85060f4904e488907e4c286f266d8cd643f84bd1bcc18e1e79936002990a65f85061de80ae0f4904e488907e4c286360eb86f212c90ff04f814243f98dd1bcc18e1e7993618d80ae0f2854a1bc80360529653637858a15e99ba6478c6a1bb84351bcc54a002990a65f850643f86f263750ff08a818200880860788802766831a54e46f31629665063c6360f2800a6429db6063854a65f851e14199b664d8cee594418f1bc9db61de999a18d80ae65a83ca002990a65f851e14199b664d8cee05484ea166968279d991e41b86ce48090fe0635e7776d863602b996a0f2800a64283ae054997e060851e016808e66d99a233b8c1613a9682229c8a64195e4b152859a1fd993576dc6f21de9db53f8cfe24155db765f967b30083d1595c2e61c9484b39b8a8d1e0cc6a33e9e7610d46f3666863602b996a0f2800a212849665f86e60f4904e4889066190967a4c4878264d968279f84e25958fd600d802605787ee1bc9db6576484b114991e65f83ca18d9e4a02b996a1b3800a64283ae1b983d24139222419884a10199363169f0a66e8cfa1395e7b03284351b9c00a1b99909797ccda4335e2b66e98de65cccda162814212e47a302b800a0f2868237f8f661af99c265c9e79006c43603280ae0f4905a4799022413922241f8bc62f2842631a99ba3369e5e02b83ca002990a0eb86821de84be04f801a015808678a43d3002990a0eb83d11e2c0aa15e83ae1e2840a2e48b9e0f587a2798478b0eb906641a9222489904e42083d62e59e610f4c3d61e283d230299be1e399b57a0c0c62a350f347990f179ec2560f2800a642868237b8dfe66f997e304878a3c4905a7b58e19798c14215e84b9433c57e4335e5f091825678a50cf31690cd796cc5a3505e2b002990a63b806a7aa5e030eb83d176fd0224799059764cb4e29257f72b68cca3b257ef0eb85921015683166859e6479f0a66655372d58b893f6c15e3f650ef2d88f49229d22241383dd212d06641f88a51fdc00a64285060eb8ed212c99ba05085be63747af2e78411063c22a63783761fd40af002990a02b99b60638277147997d063c00a642953602b99b6002990a1a399be30482761de83ae0f8905648090ee063997d1e8de8641340af09d80ae0d2884902bc27602b800a64283ae1eb87a265f9936666868a1a3850663b99be01a8c120f8904e488907e3b4966736499b9445d18e4454fdb16884e9212c0ae14f83ca2128cee3f6965305484e93f6c2761e780ae1698fd9573deca4134fdb36f9dc9212c00a6429936212850665f484b212805a64d82761de8fda02b530b002990a0eb854a16e90ea12d4fdb002990a0eb8db636499b266e930a336904e488907e12d857e3f6484b212813e64d82761de80ae002990a0eb997e1418db636499b266e8cda12f908648090564c2953701a868a63b530b002835e642484b64d827602b997e1ef884a060822a637800a6428506364862e66e858a59551fb2d88b2d46fc8b624b4fdb112991d1f3cb620da427702b83ca002990a65f82761b9c506147993666d815233b91bd09dc00a642868e66f8c121a298ee01a997e02b83ca0eb83e24139222419907e1f382761a086c21b886e6666991e2299936149815246f84e27928cfa16899ba6378c5a388c0aa10448a715d878212d84b22e7800e1044277002990a0eb8c1201a83e241691e640883ca0918276014802a0118a1e28999a22298e2264d48a746f8bb22294e2328999a2002990a0eb8c1201a83e241592024748e2230b8fd9388ca266688a1e014802a22947cf002990a0eb868e66f8c121a298ee01a83e24159202474997e02b87ce11f99b23a58e2267051bf14984ed388c00a6428c123698dbe3884a2322e80551f3cdee002990a0eb8c1201a83e241691e647e9e9238640af65280ae65f8a22415920243b800a64285121f350e7421920241583d53f7ce020f54fd70f28bc22f4843600e86813b4ccda76440af65280ae1b984ae002990a65f85122888e034149ed218244af0f2854a12b8cdf00d804610d8bc61a044af15283ca337843600e80ca1a098de2f4855612b4cdf1528bc231a84f266e855a64d40af65283ca64780ae152856278a856615798de66e999a0578cfa1e784f102bd94a02b9222413997e288c00a64285121e2868e66f478f30a800a642805a01c806a66898ee21a8a3e229478b) (ReplayFast.packedGroup 6 0x1d588617a5c9fe2e25e933f09e797a3c83276b5e7f3e59e7b2d48b85439c33e4395e770a58319799ca162cb5e5f040816e3f35e5b0b182960c85e4b2b48e39791c9ee2695e2b2a29e232009dad764ca0e7645047441904540cd21240c5de339c8e6a2fa5db70a2805566fcb623bc8f4966ecd6e26659b32078f762ca838965ac81e76759633be8ef62fa591f2859ed95fbc58a71856833bf88323e0567b2838a49290ca0e29051a346991a13d0cb623d05667210965335c8f7d329c2da22e8a8d1b4cca61b4530b35e8d7e2fa521b38a8e422fa51d719a87b1458cb623d3515f19a87b943dcd563588be943acae20c850e720382de0e250832b89081434cae21b150cf0b69e21430c35206a838542fcb560da50bb2b6908b32f8ecd420c2960c8817605b82c20b28055337cad2337507f33b84e941bc66a1c1506706a8176015502f0a583693f7c29a0da4fcf0a4827e0154fb72d59e1d38ecb562e14e2722c892d388d23248b4cdf2d58fce2e14c03457893348c9121229d21245847fb20882de76b47f7457923240b47af3bf8e6e3e888063dd44bf2b484bd1e8c2c60c847933188f711e3dde248b46d339b8c922fa8efa3558f711b1c2ce0c844c33898e3a2fa44bf2d48fb62e1441346891a648644030b19dad0f6c0720f643e32b08b5e29143df05485ca79143d303c827741992223fe418f31c8c6e2a3418b3bf80af3a18f75001c00a642800665287fa0f4997e30080ae666801a0f89961001c0ae666854a0069962002990a0eb818e66f8c1237c818a1e49936168859a16998de64799ba02a86d23168412419906a488922641390ba19880060f7418b006996206399be37c800a64280ae666854a0eb840264d818a64785ae09d98de05084c2421920242f865e1b1844a65a418b1009936006996206399be37c800a64280ae666854a0eb86d219790c2479907242284be63785be66e8cda316818912fc14202a87ae1304403006996206399be37c800a64280ae666854a0eb85a216685a6637991e66e86d202a8c5a1979e8e104418f002990a100818e3028bfe66d8db666c440302b999a152801a658800a64283ae2e7827664786d210099ba16985be64d98de1e480aa104906a48990821fd997d100c01a65880ae66683e2152800a64283ae09d991e2e7801a65880ae66686d2336993616898de02a841241a922642e8ba6197427716685b243a9935063c0ae666801a658818e09d86d264785b266e8c4a11499b109dc0ae666854a0069962002990a0eb827666e85a616c85be64d991e637879202a81421309086480906e10042772e880ae666854a0069962002990a0eb8c5a647859a16b9936637879205084c2421920242f865d063c4be66d827606399b909dc0ae666854a0069962002990a0eb85a616c85be64d991e637878e1b480aa42191b2104418f12f99b602b999a152801a658800a642818e489905242090ba1e3993609d83e31df997d09dc00a6428276006996202b999a166991e1b4800a64283ae19680060f8478f0eb87921429ec5063d06a02b999a002990a06399b211f996a1e88452647418f41a84be66d800a642878e65a997e063806a1a998ed1e3c0ae666854a0069962002990a0eb968264d879214290e67b1478b0eb83dd177d06e48091e2350418f02b999a0069962002990a0eb818e1419936168859a637991e02a86d2229893112fc78e02b999a152801a658800a64283ae65f818e1419936168859a637991e02a86d22298411063c01a658800a64280ae666877e15283ae0f8904e488906641f84b6792993664785a21b48e22637418b104800e13040af002990a0eb80ae64785aa17085de176994a64d99ba63784fa12f997102bd97e0629936002990a141818a02b9935062c01a658800a642859e174994a66e8c5a0629066488904e1fe83d102bc3d24139222002990a797878a7a7401b002801a02b818e122456b021805512bc566796418f3378fde0f4905248991ba413922241f801a65280ae0f2800a64283ae15a999a1bb84ae4348fd61bc90ce13c98de64d814265c84ba66e8b962e78cd606399b5434c56a6668fde0f4904e488907e002990a0eb85c217785da78a9935433c6e6127456b15a8fdf006994a002990a1fec51265f456b006994a337856a1b084ae433456b006994a337800a64283ca0eb856a15287fa64d8ed266d8c0a1458fdd3b4ccee054853613b47fb15a854a006994a002990a13e83d24139052488922641f90a218187fa1789ef11fed94a002990a13e99ba3b4997d15ac01a652856a64d855202b996a002990a13e83d241492264288606434871e413922243d839a1fe456b15a8152337801a65283ca13884f6433ce020f450577b4905115accde006994a0f2856e15a91d5337c00a642801a652877a65f851259e47a31b38c5a5fb46e73199e7912fd08648090560f4418f02b996a3628d8667099b23a88c7d059c1662cb401b0f284be00686e665f401b0f2863606384be))) (q (q (ReplayFast.packedGroup 6 0x4c393125a69d9a5a79fd680c9f62576a0365a5801b0ab801980dcaae7ef60337f5953a5a6930e4c482620e7801a576602f76390561855fd75a6930e4c49fd65a59f62576a02b0cf90ce7f0602724e89797f5d69a766969e54e8aae7f59fbf7efa0232cd8f8a3858b667798a317f5c2f254e5f630e79539766d69a7f59d9a2929695006c33e05d90ce05b9fee015801a7bac2d20975d9b5a6953a0e795da7d88aae4c393127669eea7ddc11e7fb5f7330088f5766ca1e54e82625a38762766811e04c968a226887a7355f63037953a5a68aae0bc839e5769fd67bad0ce0cf969a4c393125a88b3e7988b664839fc25a55e634338f86330864679b824237a8de63588d562de8d3630c8491483d1963238a2e483968d785ca4e02686bd77fc95a3428f4576cc01a00286b1491cc22227522f48b8ea548ccf8a3859da548bca5e23c52273b98f71392ce4a3dc497724e8975488c6921118709484ca823b2520f21d887a5a28cca249520301e808229151f70308a8d47bcb4e2df51eb0b5805506dcf9e06d4ec72b88ec5479cb3e48b51db7dc9f75471c5427ba47b70f187b51b4cf9e1b451af0229dfd46ac3ca78551a72789f610f6cc160f64f030f18f0104fc52604f51070ec9e611e0c3c61e04b7b0f09db1198c3ba198465f0ee865d199c3ba199465b0ee8659102c3b210244070ec840512ec3b612e44b30ed84b112dc3b612d48832198881221c866221488b219888928dca0a28d43d70eb83d525ecb6a25e4a332828a3128aca0a28a4b672d98b790decb6e0de49872da8985260cb6a26049772da897525fcb6a25f50e344190e12c0d1a62c050034809001463d22647d510b4899109407d22640750534899051051d1ee051513b47b9139425d1ee42550134849011462d212483517748c917544cd23244c517b4919179436d246436510344091e9461d102471511b4409119405d18e405500b4639009435d1e64355023479902145fd22245f518348891d92ead1ae2ea517f46a8ba92c0d18a2c0517b4608b0145dd1862c04a6345f8a61404d17a2984fef45d8a61051d012051401f3fb801d807cc56103c3b21035f830cf82c60e25da73989da57decae27de50d33ee9f811d3c74e43443e328383e11b9c3c21b959730ed99713f6c3c63f643df0f183dd78bc3c678b5e130f19e11770c3c6770489721a8895228c86a2284e072858e05097ca1a09744370f08435138c3c61384a4f2838a4d291ca0e291494721c8945226c86a226489f21a889d232c86e23244f30f184f1139c3c613944ef0f184ed13ac3c613a590b00299091a0c3ca1a05f3b2089f397d2cee67d25eab2049ea9647ce7a6474ed30f18ed1793c3c6793601b05d816e805c0563f382c20c75e972d59e95804cb567b1600f2d5a00b2b389f22e060072d589fe800cfa62e25fff3be8ef635886d24868ec17fece6e3b34a4b2b18b5e28382ae2925cdb7398a267365ff72c383697fcc87a23d5fef433816e0899feb0159fe70b49e19292ce462925fe30e795d97f7ccbe3af5fdb0d5882a0e35fd77ed95397f4c2ba1b747933a08791392ce4a38b90f57f3cee62d89fcb3d59fba3d35fc738c90f57f0cb5e0da82aa0a29fa97c8cb5e28382ae7c85fbf7ed96a17eecd227b64f5734a8e4e3d55fb74c393120e783a6576945e7ecc33e4339faf1f382860a99fab05b80557e9ca8a0c85fa322c8a8d7e7d23e44fd1a644f5f9b45a923d7e5c8ae77788f624cc93244c4ec739b876606dcec63b38e2a1b441ab06a81b6015522f2aa8f8a48b5f931c08f2548bd22e3c95f2f1cc9f2d7e3ceee3ba8be97e2cb127e1cb2a3d4512748491257dfcd2a7df5f4338f9f417d6cb527d65f832d49e957dfcd222fa5f573b988427d55f7b39d874e3b35f7735b8f723de8a823a188460729e453acce623ac40af20f80ad7dccd6e0718f722a09e45447d1424474a2f2828a2d7d7cb527d75f6f22b88f97d0c7667d05f6b3e38e6e3b15f433ec9f417d9c62e27e82417d8c8b266e516b46991697d7cad62e15143491914141fc3c641f5f5b3ee9ec57d5cf927d4cd723de5f4f29c8a8a3b15f4b3e39f4739b8f75100c8321005f433d18ec634a8d227785f3f3618ebd773c9e2773522f3aa87031c0922d7c6df1a3aa456b0a1856976dc2b276d5f3b0b79f370d58395242c90a2a35ecf2838b5e0ab9ecd1c0d23248246ff1bf8a8a1c05f333ea88557aace867aa5f2f0a682ce2b283217aacf9a7aa5f2b2c38b121ee5f272828e1628c5f233948a497c7c1ba090418b20981897c6cc8e4825f173ef9f13192886179bc33e437c2de20f8389432ca0e79b47971b5879643292324375f0f282887a28a5f0b01d8181790de421b550c749190c57c1cb563eb8b853f7cb5e3f75f0335e9ed9790de424315ef30d287cd7bbc2860155ee722b917349191722985edb39e8e822fa5ed319386d579aca0e79a5ecf2b28a497b1c9f27afcace2df5eaf0a587cd453d1ee4535eab3b98f757a9c7560c65e9f) (ReplayFast.packedGroup 6 0x21e8a2d5f2cb462d297c985dd1a22d944133aa84122d9552f85d952e0e895c185dc3a60e6964d85cd42e513839e541616f21e969112cc14215584b185ac9ea2e2616714d907d858c4d62fa615f2a78e162d1a0a5856c61a21661572ca9ff5007d0aa02c801d7a8dea2428615322c89e224b43e30d2a0ed0aac8920aa83e1853c9a629a8b7d852c71a57461473858ea932fcada32f891d7ffce6e3dd9ffe3df6143319843584fc02604e5fef2a69fed84ec15e0154f030578f0184dcc1a3d140e342a80e200761330579e1184bccfa17284e984ac9ea35d8de5849c15213a612327489d65a9611f21c8b2d846cc3a39661171d48499844c73a1908851843c806842cd7277248d72358ead841cfca42e4cb732d8ec141bd9623dc47ff29c8a6e1ff906d840cca232e8be983fc41a12260fb30aa0f73388be983cc34a19aa0ef3bf87b983add8e839d11a41860e32b58e3982eccc23b055db30b889d232c35207483850c2c8ca2a3401b006830a2b595da38e60af2b59e7d82ac076822609b48a8f1d805c19680e569b28a9fea25a56932d09dde7fa8a2945ecee245e55db3e98309490c75e0c850e3438924123fd046487430b00688fe0c2945f2b2829a2d78a4659e8c361d7831a048889d4c4c75e0c6530f0238a450c2c8fe0068aca0a6969a0c283225a4a0b90c2c8fe0068aca0a68b5e29188925a6930e4c495da04b81120c2945e77b8182052838682a55db23f801a2b2829a5a6930e4c4831e0b282c680595da05ba0997f3cefe3e05fbb2a0892d7edc8b2266569704382ca0c7522f462912648b569304b83195a2cd2a7ee4ec724e917923fc8fe82b969a5a28ec55a3ca6e2a2831d5a2cf865a296962cd8a964c393125a389ca21e8ee67ed8a2a45691425a49fce3dc5fb72d88e0a3d24c433109f3f02388995a8c08e5a7cc362284ec723f8f865a6801a4c393125a88f8a3b1969d5a4cd3a35b969277fc8ae25d5cd72b88cc21dd8ecd23fddfe23f4fb32cd8a96272887a7ed4f4307381d601548ff82b968a5a696962cd8a96006a0e25a389ca21e8b66465919a323912628a8e0a3d0969e839831a03788fe3a781222269cd67378dba2d89f853d0d69682b968a5a3887a5a68b362a589ca2d991963238a2a382a0e20068ae23ec8ee639b8f727cf8f412dec0ca2de5f877e187cd839c75e00660e382b968a5a696962cd8a965a8968e272887a2d991963238a2a006930e4c48e165a7a0df2b8876606d5ffb3e79ff906dce6e06d5f6b2b8877638f9f69836c12a0c660d739b8f71834ccb62fa60cf21e9d5d832c2c678660af006969a04da0ad831cb060da60c31ab99761af60bf2a2832982ec2c682a945d82dd14e46760af00682960068ade0c782c6576a0ae2b7831e2a1892224b8c2282cc08e7b860af27ea09954ec29654e60ab0e895d9826c3a251760030b2a0157dccc7a3a95dff0a5801954ec7660c6512302f848d006c01a517953a8008b6282aa09a7d68fba5a28b862e280ea2af89ae27a96965a396922d0887a22b893a7dc88f6382912244c9dfd82ad53a2ab8aba5a684be5a760a77c68a31826c01a517953a0e99699800c01a517953a0e9969a2d5a09a26ba001826d53a8298aa282660a754e801a51783a65a68b565a8a00e5a2a0a65a58abe0ab967a2918e5682760a754e801a51780ea0e9969a787969e2d18e167dca001826e09a5a560a30ab8a45827c08e227609b006945e54e839a576a0970cfa0870aba085824df9a3c7608f0769e19822c14a06060872d783697dcc9ea5a3969221e88ae7dc8a29820ca8a0e2603f278a03d81fc2de786607b2598afa3c760771a9836981cc2de3a1883e1c1606f020813981ace8620f8f81819c0b604e606320ca05f3bf8f75816c92a815ca823b3605313687bd813dd9606051ef2af91ed812c93e3568999300c8fe19bcc0228a42d70b5866d811deda3dc604301d818200d813977eddfa26589453acc71a3ac603f22c899d80ec8ae25e5fe30208899006e0060065e272d59e2547ac2e247a5fbf2b48fc62df401b00689ae54e969a191968e27289b65a2969204c9fbe0905de77798a297efc1c67f8401b00689fe7ef5fef21e8a2e2569feb44e91657f5c16e05d9fe97eddfb628b5fbf54e969a4c4930e006839e6a295d97edcc8e4658b656a2d0ce6a25db30ab8e59766d132777493323c89322565a8b05d822e05b9fe963bc2d2015566b29c9e19484cada332921224a520f05d9ded006d53a7668716006a03a0bf9fd65a7871a59a9e3e5a5930e4c48b567898b8229b8a7263b82860a9920e76c81067ea58ef63b811e6a2520f0a982861a6870a1089fa9006dd9a54e930e4c4969a48396960bf839e00695d919bc66e0975e6330d889d483d53a5a68aae80e9fbe80e969a54e8aae5a7839e5769fb6483811e4c393127fb5a8b5a28a1e5a3889a21e9a89483cb364839e622d9603b76682f654e5d9b80c9d9980dcb523e58b8980ccb568005fd72b49f632d58b81766d53a)) (q (ReplayFast.packedGroup 6 0x13f9d19913cf9a3d3644b0a5a0d9911c64a3f2886185de17648f629b2d7a299910cfae8384b4f2af8b4e290643f21aa43b2af8b4e82864371dc8e6e3e8a2f590cc3e61af4f333858f317e1cb620ab8e527e1642f3e6a42d90ae42a49f839a4af642f00c804e7c5a42e85c8f461a9a40990bcb6200c804e0da8b2a85c8f4d90ac39e0e89249909cee63d363f327ea3f1908c64233084997c5c7527c5641f1e98b2d906c9ce5a664178a98545904cef23d3640f1d4a40976acade21a886e3319da9902c642218640718e88618f6ce868f664032d88872284a3ff0d28ef22cb63fb7149a0e1559bd94f4d3d226d89ca4f053d34f489be4ef629b2b2a2998fdcee621c8a122d8833e2cb519f44e919d8fcc86a21b812e2b789218fbc9ee8fac87221b99b932fc86a21b8cbd8f9c81e21563e32d78a458f7cae2284886e39da3db0b38a8d8f5c39e4b063d30e892698f3c39e4b863cb4bd839a49f49434e2887a4e641b306c894226760d33e7a0d5824ca962d94f332d1a09228c4f232d38a4528fca3e2284c9f327a0d12bccf222bc8f31808caaa80863c70578cfa8b763c30e69471505c39e0e894158efc3a650c63bb008803606063b70238c2e7b863b352e977a8ebc9ce5d963ab0e894198e9c6921ee63a35e996320e79595592c19a5926167054a1658e7c3ca0f187c18b5c0aa8b55e3b0ec9e398e6c69e0da63971168ddd8e4e3821e2638f05484e18e2cdf219961db2aca1d9407c0ee09b901e3ff638703ca383402905d8dfcbca10b80558dec0be02d85f18ddd62621e96192e6cb9a198637333584b98dbc6861ee636b5b7819651f63673348d1d0a8c2a23966363573a3358d7caa65d8635b3048df23866357029a3218d4c6ce101634f428860d8d2c0a61036347015a3430a183698cfccda12e57bb27489ba27397b98cecc4a320633702a85968c863333348f16346632f1d4848d8cac75221363270bf80ed8c8cc5a10262e3050a2e18c7c14a079631b31584098c5cc4a35063130579dc18c3c6a21c2630b40090a58c1c40a8c0cc828bfd18641e62fb02d81e58bdcae23b362f305785c613a62ef0189d8d14accee14a8fd98bac09a227808212762e724480998b8ccda156860e7a884b98b6c0aa8b662df17584e98b6cc568b5c5621839eba10262d303c911a40362cf0e795898b2c6262134d6735988be26662c72458c2202088a15a6ca9a5a662c33068c2a3af62bf2a989be2d962bb2a9a2b72cf8b658acc0ca88d62af0a68b5e2b28a4659e8c3605d816e227812e8aae0020c762a705484f18a8c0823088916227629f16984e98a6c29a29161db272a1d98a5e2966f89b1613e9c598a5e29613f85126b162976bc85066eb629333ea1258a3cd6e2808de98a2c6be8a1c2561a062830bc80f589fcf9a869627b192885989dcee6458627300f80427b65ae76e89ae61419c4d89be26e89c9b2a1469b0989cc5121459cf189bdae671b851e713626b33e84e52decc6a2de62672d38abe2e162632478486248625f361a239896cf7a3df8e826586257331a151894cb3a2d9624f20781a9892cb3a2728b65891c1da0748055890ca0288fcdea2648dd988ec3c20ef849188dc4363a08c6a3e062332d78a4188bcd6e27b8de5392cf4e3928f4988acac2854613384c87b9889cb0e2c487bd888c9fa331892d887cd723df8f7a29b8e822c38a4659e8c36658621b0638435885ca860b6899e884c942015620f33a8945882cac224b620713a8cfa33b8de14c3c0864c341ab0d381a9880d9260bc9a55392cee65a28e49298c97a4538a6187fcc1a1245fc377b9fc106ac1aa781c34e0e4838e0b69e0587ededa3df41af06b81ba01561f70d1834287cc11e041805587bcee23c961eb05281e9419c33e433834e419838d7c0cf767c08f79879c9e235b8de57dddf7609061e304c8241877d18641861db21e88ae2cd9692777913644c912646588f23a58b65875c24227e9f3d874c3560e361cf29c8a8624a61cb23081be267502b04c90290d3c34e0b483897eac1767ea5eeb0d39ee9871c2d278861c33aa87023cc61bf2d8a1bb0cf836986dcc8286cc0f286bd00a47061ab3bf9e2a3dd497f24e897d869c64221661a334c8f4d63bc2da63b619f070838d866cfae8658b8666cca6e29c99b1865cb122c3881e820a1932078f757b9cb6a7b9618f35c8dd927dcace27d8b8d862c1de0e361870d089462cb61830d283695a6cb4221e969985fce628575bfb1f984a66fe617b13884ee17595b73be8f81487cd163ca502b33189fa2494a5313e85161449be528dc5061429c5d237caaa56d48d728288d6456916e32391723fd920a0c188de3ab48db0728241235ca0a2948a36236830640a8ff645c921e23548db23688ea45c92063ab55b72a78aba56d57d72d08a3156ed5ba2ab97d57facb422599fea28c6137307a1350edc3b613e83d9412c5061449bb93f8c3d61f7cfe21f743ab0ea904a185617334c818154bd52e85c5ca7729820a6904a2f) (ReplayFast.packedGroup 6 0xaba621991c93624e978a93cc1ca93c661f903973e0cda61e5b9a53a990c01a98fe40e98e653b3b88b4a94e521f3b88b4a9038e22487a62598ec39a05e94b998dc17a8a466333b98f92868662f47a842204181be23080d998addc283f83462cb662705e801993ccd6e93c66233a18d728558f81987d73e1fb96e5986c43622f8c6a26a661712286e612766131d5a449983c756902660b26a8da22676607052a5fd980c6320604bab2db83363b88ba997fc0b607865fb2069651979c75218fa5e597dc75290165f308f8b8997bc64296c65eb3638f7196cc75296c65e73f088617ebc0360d19fad978c9e623665df0d08681976c15213b5e2f1739e2d8a2e28a1ac65d705281e169dcc1a1274a4f2d78a4e4329a7682763cb8f292bd785cb5e0ab9e15974dd3a72785126d365cf0d88b2d764cabe7648f22972cc3682760ff05a84f165bc5126d44aef33b84ed25ac10683f49632588aee25a58f363c996d971ca6e29c8709943cfae201a50e2e152471d4863e96c490f24392457c9ca9e7c965630d28efe1ef649f29c8a6e1c2a49e95865c322e811624a5a9b6a682f267365bf2ec8bd239665bb3eb885563cc2f60bf98f196dc2f669f65b33eb886196be46283086ae1238bb61bb868110ac3c69188bb22ee815205fa2a60b58e8647a805610a870d96ac4a614865a7149a57d82ccc3682c65a3201a505967cfae89948ff2ae82b63aa88fe0de46672d786a2199659b3a18f7d826cee245ea099965cefa13b5a7730a8c2e293596f69d82f265b55771f2957545ecb6e45e659322e892d5f5ce0a5f562572b0a255963c9b6894658b3eaa10d961cfaa201a279960c1be09064d79358ea995fc152060657b13487bd40cd0320c15fc77f18f7193cc9ee2684c5f2d78667432a4f1051cc2a39640ff1b586de1998c5e03f401f0af87e20dd87ba1ef864e12886da0518c5e007640f3eaa40d32acd6e32a65776fc9bba1449ad595cc752734656f2d790ca293864e02686b995acb5e2cb65671f284a66ef65631088055957c806216655b44c895d955c64a78c60472d78a4d507c9ca274941d32ad1a68798b2224f8caa81165532019dc9953c6760155123448849d252c94a45a8a2994ee54a1f284a694e6177272a176952cee248765473498be9448d12204e628f8a38dd90b5c3420b5463b2c38faa2018f7a216a22635c863a8a465433859de594fcfaa201885594ed0e21e6521f1f2921d94dce1681e653335b8ee67f28f7194bcd16259652b0b19969949c08a948c3e6060651f8229e19908c33e9089d9d946c1c678664230e3814a908506720790651d1c18626a43271d18325945e4e28ed8925943ca6e8175ea70a59ea51cfce8620482ce1cfa50e0c6651321e9d65943c84e113870d93fc2969434bab3888c8e2d28a9e3858a2a93f8ba9914cd169145de7272887a7798b65943caca5178fde91f9ded942c72a204a50718f884d940cefe78d87bd785de1659e64ff2548f1d785cac2785607b38891322d28d1681e64fb0a5a48193dc8060d28efe1ef82961d59fa621381527f3852683c64f30268a4d93bc12e2b7a47e80664eb0ef86ad202c80a8b2649322ea491939e4760228076127520f4839fad938cac27c864df1298799936c4221265d7f00880260785a9375f9a922899d5d935c7023c764d33258cae65864cf52a957e0e69619932d60e559839a5275bb36bd8a366ec64c770a9d3a1419b4d67ec82e3bf99f991cc29691c5dd358c95960e694c167ec34a77459eb68699ea14199f9930d2a24b7839a49964bf4a9926a0e692e192ed4b2561a4b70e6962192cc86e2848a8d861c046286a18592bd56e585839a52864ab409849d91be29a2b29e6291b600329ca001929c2c20975aeb7149aea1479c797e9ca6e7e964a318b89ee236649f0f283c21c2649b7149c662899a65925c8ba036649324b89223089ee1923c82e35c9fcd922cee635c8f923dc64870d083ca1a08bde77b4bab2828b4245d466f19b88f103fdeb62ea40fb03e800203f517b0cd91793ccca9e3cc64831d7a0d94b5c6be1ab8dfe1a052d34b492d601552ff4bf9302015647f0b281120c7647b0d2902d91dc4da131818191cc1364c4646f0a69e69490c2964905daf20a9dad15ac56a1f3646b2d7834a0ab8369277cace2778b81917cb4a21e9df9775cef277587be13681817e6df9a28a48370b7883676761e327ea1e128bcb4228b64230b68252015617b057a179471cc2e471637f2aea45d8b7c76e908629f0f0a37d86ac83286a4a3713e8a3556ec8de56e4eb32ae8eb1824cb368244a3f30d8a3d83cccfa8a747ff057a2dd1e0c72a1ff43db209a0f10ebc3ae0f6413f0f1813d172c5ca1e064670b19e213c8cabe3c8621326989a2230a2117c6ce8239e996243d8f79105ca0e1055dfb3859f1a28a41632cb816277e64631af86ae37f8e59917ce621c68ead916c3560e160a321a8b5e82864574ee8f8a4ec484b284886e2b88849867c33e86764537049c8a)))) (q (q (q (ReplayFast.packedGroup 6 0x381836a0cc95ae55c953e55a8ee21f28e620af87ea4798ede1e54e0707e8a922b082ae05ea1469968b5e91a8a6e0ada65e0da83320e793e24f7974e5ab972a3b887ca39887ea1e5864e2d782ae0da8b2a381864a3ea88623dc866643d8e561ae665f07e8a922b0817a917a65b91a8a620e7a40e85dcb4a006957e85d956d959c16e138839e5d396ae95996f1851c17a2b0a46a2a4a1469969cb7560957254f88121ca87ca2029cb61fb9555996e50a917c39e5de614705ea46a07e8b4a298839e85189ca2d99196388a40e0068eb255b6147942957d5d5c0b601557532a7a1455d2cab2917429f5d297565d44123048829e0c64e375bf81965264b033a1883a2c04e0738d8e051b1c7321b166572d5a181994dd96251664f098a15d992c0ca07849df2778d6e27a8b0a2c3899a2a08f7177fc9b277f66474c29e353f7c34a3f75f272d19f25990d102418663f2cf84132aa841198ec9fa37a662327f9f61480cd6e48041f321ea621007c1f2007a62f3e9a0e190cc75e90c66232a78b4228a64cf9338b2d5bdcd6e35c96f596be0b2873655b14ba57d1d1c4f6813442b0fb83e681341f307ca40e4e893aa0c9cee638441f3007a47290397a62d28a6207e801e2db836e5d98ab20a583265c88e620af945e5e58a0a21e8e16917a55a28a87165e2915a45c88aa35b81f25cfa1822c289aa7e9831a923a60507cc1f20af83361fa917a0de89361d14327903801e5d98ab25e98b4a0c9979621e8e1628a88a648d842a0f6973d10ae40e5e99796385801e1cc82960b58b4a3a2877a3b8a54a3c7801a34283e618d854696b8429480ce862099fcd0c9cb5e2b2829a91b92020c9489730b8895298ca62987e40e52e43270b383258abe29a21aa2ad95bcf9247661c3398a1c1298e4fa007e40e298801d556c1925564e4f3938e322fa48f32ac8b4221e8a2a3a788f1556c1965564a632538a623b992a24a98e11956cb4226e893a21e981e9569145759df3e75965032d58fba85a64cf3bfa5021efa4cb3408945842c9ba777601721da4397e6cb562774af37e68af1298e00e2539596801a4ca55ba10a298581f273893a8054a63253941a55f89ce2aca4ca55b8b562db836e55481923e989de062958607b956624e88ae6078e620af8a61932e00e253941a2d5957e2738fa6277958624e819622b897a4518baa930e26656264bb48f913e25961a329e8f71842c82e3e9a1097f2c82e8424a2321b8a215c6cfba868494f803894e0f6836e8019fca5c6871a9325fcb0e69fc95c6c94e82983da801a4ba0dba4ce2d5887a2d08aba5c68e6291794c227789ce03a9f965e4571b21e949e5c9971a2738e165a464bf0f9801992ec39a52d60a70ab9d915c6cfa6277818a5c65fc73b9938e4e48e11253c94e8018f963b98b563d3836e7f14e0f4e0937a3835fcb3b9926649a8e117f1e4be9308e0d5d5c87a5d55e373a1883a3e05bfb3a1883a59459fb3e996513cccd76377494f253836e8019dd1277cfa685a49533a18f71253cb4a2ae8b560db839a62e99fa1c582f60bfa00692b94b63b88a0a3859f263cc89de456801a45e817e0f98952253a00e18d91229338c7a30059fb0db839a62e8b56801a4ae52d8e162ea920a769a4ca80294b69339f3e21e8fa61cb9cdd277ca0a2d2836e3458eb2826923e24e916a92e8a2a277887a93358bb3e9a26562dccc637753a713e9b254e7de361ed5217408826d007e40e007958d3b7ce0a95b4edb35c85f13accb4a9524e132d88f923d38e0f5a2826512ac6be30aa4610dcce163c9401f90384aa007871a0dc9721362e62e01544ab903801e1c697220f6801e90397a6987973e3b8871a5c882f698e801a3458f325e582ae20ea621128c41a124401f00784a2903a46a5e58b427bc82622ae83da5c88e628298e0a3e499bd128c4a20078b6290393aa4e884a92bec1ba106861e3b485f112acee63e49fca92244a390384a25c8836e21196e6007973e4ea93a20e694ba7eba62613d84e23e49bf9128e40e00783734ea93a23a182673b98b623e48f567f190ed03fce4e38c9309007e40e5e984a25c8801e90384aa5cf8e622d293a64e782b62ae8b6e0e6a46a52e97962828e168579dfa0999da621f920605e90c645c801a345a4d63b68ede03f401f90397a6128972212a973e0d28b4a4ea93a21f887f25b98efe67e83e292387be006867a3a084de3458bea2fb801d09ace5679a401f3bf834a39893a64e782b62ae8b6e0dca46a5e58a0a385a15e0999da6935826a48192162be8eda3b790c6007917112ace622d2a40e4e9939e0ad8aba0cd8ee21faa63e00687ca345a54a870922a48d8e1238381f243190da462837a1b7879a3ac8c5612a90aa41e9039128c3da90397a6128a61d2c0cd723e044a3903a64290397a65cf839a52e921e40f8ee20cd8b4a0ad8b6e1f28d16952922a48f90da992837a1e68186128883a9918b0262e98b63628dbe17d664b90397a65cf8ee20cd8b4a2db87e29918b022829796) (ReplayFast.packedGroup 6 0x5a0a3c61ef60ab0b19ea6786822682a65eb26689a223081e1978c0aa1588409968c33e0e3430b063830995bcee62d48f963d244e733f84e5904cb6290465672da8b3a3b1654f3a18f81942c18a3a184f233f8f7193aca860e14af72bd8379935cefe3dc64ab23a8881921c79e770647f1dba409917ce6e3e79cd58e7cd0213a60b782d86b51cfc2961cf4cb3658a645326ccb232699618b2c03e01281e18afc34a9215f532069f517e4ca967e44a2f2a68a2d83fcade91f46f3340a0fd1bbc6ee170879e1bc8fd73f584f1235cab62355fc305d9fc1885c2d28855fff3e79ffd488c4724884c032a68c017e5c9b27e5625f39b8fa297e61e322f89a9815ca6a81556fb06581925be617720b9fcd854cd72834496b1078499187c61e25a5f533ea9f51467d19e2584e133b98b623e48e123d3804a00ba171851c08a956611f1fb9705846cefe0d287be4e7a29229e9fcd82fca128474f2b2cf8f2982de11a1ab609b74e9bee1409c65814cdba97a5df70f2a4e9044c11277d5fc711d8de9444d0224445f932cd8a297dcca1a28586817c7c41a1265f1b331891d7a0dcd273a850e6f454f706794f579dca820365e6744291b90b5c2860b55e172fa9e0a7995dbf3a188123df5cb727b99b95f5c61e7c7574f1d781215cac29a0c6557382d8b654abd91e43d522f1cc9e75479ca6e82f4f57452912623f4eab0d6a05201541b393e81b1397cee695b4e0f7c68f7523ec9ca5b548f30f283be1ab86b209897d5099c39e55f41b306c880a4ab88de3b98b622db956a1918f9259e8eaa3d39fc61c5879a38388ae26f957246491964668c8e44982663a488fa28288f245c82b656048fb3b9939a4e58e11099d1264628ee63e490ee3828b623d388fa48b8ea6037894239782668978f713aad2ae55a81b220288de05d8ee62d88f923d590ee3d39ee2382902a383967a7f19572466918a3aa8e5e0e791e559ecf923b98b628fb91da94c959b0d2a39d55ce2be2cda2cd55ac01e5de52af43481b1479d2a64a88265438c06228fcc0a1e240970258a3d108c4220364edf4409079395ca46798967923cc9ca23c4e5309b9dbe7634e0740a8cc6191a3b637a4a934148789298c3ca0f08711296ddb64324a4f191a1e1252c3ca0f187b1234c6ea3dd480b0ab8e522939f8506cc80a06ca4fa56541b320281b223495822b5a62123fc8ae26c88f5234c1b22dc801d22acc2e30a8a41202c80a0e7a0065e9480b80181b11e0cf763dc8d72211426b0e7958106ce4fa09a87161e081b2202a5a2560480b06c826a1c5a5a207e8a622d281b291a88de1e0826a1c5958a3859de655f879b04c8cc640a864692a41b31e081b256b826a1e081b256087162cf87991ffcae60339e811e6c7fe20287991ffc7fe202c81a8b2479b05e9572555953e56a83363b887ee12987ca38587991ffc2ae2d7817a0da833255c9556785953e3b887ee1298e0a1f2879b1e690e23c941b31e0a40e07e8a622aa8b4a55b83361ff958a06c817a559801a85d87ea952a53a04c923e55491a21878b6697889b656147ff2aa8b4a2828e162ea9196824817a0068d16952a09a252923d06cd56e4a992a22aa8b4a28382ae05e82d6006a17695290ca0aa8ac248f923638291a24628b6626b89b656188b206c91ea0159fa20428e5e7dca1511e0c26a1c68a92917839e942972909acb6e1e0826a1ffa46a237880a56b92ae56092b256a8b3e0f68a0a385956a39882be77e8eaa104887648189ae45c817605b88aa234959a20189220f8810a953480b1ff826a07e8a629038b4a91a88de5628e16779957e0f6a6611ffc26a1ff95ae1e0826a1ff880a23fa56524dcd0a3b88f1d23fc26a1ffa145202c2ae79a817a38295ae72d91e51ffc26a1e0a40e07e8a622aa8b4a1ff958a3818e16779957d1ffd56e3b881fa2988aaa2d282ae79a817a382801a85d8d16952a4d648a8a5a45e893624e91a6561426b09aa46a2a4a45e0e783da9999f9109ac7822a4880a0e78ede20282ae2d7a0a279a826a2918e0a5de81760daa09e0cc972a5d393de39887ea77b88fe042818627e864a090479726d97351e0c7961e087fe395a65a55a95aa5608e62857a667098863b18ea181996c7961e087fe3958e8a2b981fa298a65a903a6633858b4a5598e62857841209889b68609586997cb0a469665b9619589395ce5656ba56756a8e16479c17a55c956a54f8ee239887ca4794e573a28e551ffc7823a287962b98a7229ba5660d28a920e7977a4f793e27e4826205ea1822c3817605b88060f89fce1ef867633e87fe1728056042a495959c7821e58a920e78edd7e4d72a85f97c53b7c17a5ca974e5f196ae3b88b4638587ca7e49da51e0c3da1e08ede851c17a72d4edf1e08e8a1e58e572b9a40e381c1fa2988b4a55b958a2828e162ea9196824817a26d801a5618d164698936826478338187822a4a45d381ca92202e45e1ca880a05ea5652a4c1fa0e78a611e5ca9207ea46a0ab8b5e2b0817a851a65a)) (q (ReplayFast.packedGroup 6 0x2c38d0583ece723248ecd39ace7239a8dea83e8de5505d4168ef950d9c6c3a251e615b019a1599c5cd563414c9b39b8ada3268ecd9c4c436126640b0068f869bea4099c3db6267f857a6e7670b0e4838e2a28b2a864545b0e69459947c33e94780860da670721e9f95300cb4230067030e694751fdc7f60c166ff26b9535392cb5a3b98e499bec752006503b02888ea03ca1ae32241a315e80aa40e81a2405d01641d415b0df815a9bde5ea07b66f3308a09d9bbce9e23b8c899bac2fa01780f58bfcc4a32091b67b2857e78e4e1f3158c828bf9039222ca26301824e3878d1622266e74608d459b8c77a1a0630331588ea301a30278e665b093a6598c1cc5602aa3059b7c91251781398e2c24e8e250cb023889e4329ee12a4ca9246e5a2f3159a2d9b6c08257666d7321a1ae03d66d32f48d359b2c8ce04e66c74339fa9816cada81660e72b68e761d29089039cc16221a0e60eb40e303980e19afc07604e653b94e8a2d9a1ce861c365fb2b8a5f9994cd16258652f24ea52d98cc14a85c65fb1dd832995ecb6298c653b456914277f64df39ba05d92ade8e20c8efe9b2645b2ca838585bcab2385a16d3e3ce3e3b98f8e43b4cf733d8945913c83296864232b68ecd7e8cada7e861c70b49fa9856cbfa92a5bff0d58efe20c87bd2e8cba21035a3f3168cda15fa68568bc40a8bf8c7d689da3636a9a3d637da2e63788ea68959376ff88ea64d610723a9b2d823dd466fc857e6e25e9321081de3e08b222ca89aa2a1839577acfaa6fe50eb1d7813677a42830b0828243a5e670b2a08d78adeda9225d2f1d8a0b9626c3ca0f187c5624c8427e056d350d801e52b53130a593115b3cb4a94b55030cf92e24b79ded53fc87a5da54fb9948b2d53ac15a0cf81e5517d45e22654e30f083c617c54cf5b495f61fa96cd0b3c2ce78688450b3c2ce0b1884552dc34a1ea939d529c18a139a26a3dc546f08a838528dd46e2948a366e7546f6b89b1a1409ab50d4c3520e154475118ea23a69d2d511dd4a3a79d31509e0ea220527b015835a95e4c03273887a30052773569fb53cbc05e2fd88ea28988867998c8518cc566351438b0b1a459058cee62d8833e79f8f962998a6e29c8f720589e190b6c63252d880652da1a618c94b693d82da0e294f90b6c63252d942649e92760e7944620083560b6438b3eb94b50b6e5a28719e2a0e2814a0b6805605fa5f918cd4b618c94fa3eba5f618c94fa52d8f2e540946e7a4548f205a15951bc63253e8f2e5408b528418f862e2863253e8a6e3cb95022d494b63b9a0529134f2f8418f8651b863253e94a652d8ee21f2a42253fa19a5118b6e0cd8b5638ea00e85a8b8a29b94ce53894ea26b8d162d2893a523914638891763cb989a3a58db2624548f24e88ae52d9dfe25e8d3a0678f7e206948d908d4b618ca6c5841c63253e94b68418cde53f610784194465388632007610752d863286694f918cd4b649e92763ea8632509839e5119f63207833e865836a215c2a690846337d894b63ea875621587e220686325235f6349e92768419f62937610752d927a49da1061d6a4df53f8f8a0c99501841d27a49d83265408f8a84181b653f610750994b629ba53a84194fe3e295027aba4dd94ed4262dc94b649e92762b99ffe207a4dd1e3caa62728eb21e3a251937c39e511463352d863294a944518ce6be52d9ea601d82961d5a4de152927a49da53a05ca6d201582d618c83e6918a0c22eba6659b4d4b60439ea594ed4a60cda4de540946e94e94e19afd4b67a980760a587569379502529927a49d8ae29af87a20b080ba51180560cd94e205ca53a51b64df937875652d64df52d8f9a52d8b6249e92762188ee69139f435a28d9248951533b887ca93750472b89f41404c0ae2ca90dd2bdcb6e452915240490462bd66cf7a388323bf8a7e9b2ca8a96881623e046d31b48ef683466c733794f97d8d27a49da0dd2b5cad67d866c30b1a6bf0a590eb1d990e99aec2de76766b774f9b261429bf19acce423068ec1959c9b6894a566464545718290a646ca335441d45644166af39b8f7d9aacc2222866a725588e6220633301aa331276c9722766333302851e8cc9e5676366a391593a99a7d6ee5b98f8a5ba63638d887899a6cc5a8b563af8eb94b998fcf8a98f66972dd94b99a4e69201a807269e6693693806e6c3668f304806a1e26383019a38203c668b2ff8789996c6ca996508f41e908e9a1c40a00384b99a0cb2a0e564ff35b9eda41b627f207a2797abc81e89f511302da1e93fac33e7ab495f44c895d0aac2aa93f4e1f0938a2637c82723fa8e1d222c272444888999fc24e09b63ab545a3aa563667b66488ea744667701380320606673012802e060666f24f89a9960c03a01181e98e0e3820eb49e7279a58199ac15e13c6667127848e02f8435998c8320d5a05e7728a8a8f18395996deca40da34a2e88661991c15e138495f21e895d988cbf231588ee3204a933058a91933cefe93365fb0d58efe) (ReplayFast.packedGroup 6 0x1092ca49381e666a9302396886a8a692f2385a62e3ea92f63e29a42729819a18a59ab95e99a918ac62a4b359ab2d880322848ee68134bcb76a877216e872a00c8a124a28aba4b28bca4c08b623b9a57a8134bcb4a28aba4b2924e0e992f64ba8f0a493928a21a80322f78bba0108bca90f92e604e92f2396887a03a8e1666a52cb80192f64ba8b3a7c593023e2a58e4658e22952817a4b25e3f0e992f56eadbde6ea85126b048171dc80422d58fd238e8b8a29c8815779c19a4b35dab1dc804e010881e9688752213863e18681e9758c77298488496d6cac288c58d72b7a3d9540d2820e692f94fedbf271a850274f53f70aba0454fcc84207085f517ec45e17e527f49f9269250cac282847731dc926a250a4fa4a949431dc926a16e872a21a902a4e093f24ea938a27f93b221a8bde2ee89b243493ba78f939a2508e5a3859d614fcd38a8f3886a40a93828fd93ba915878e98953eb3c886aa2d353cb06c92e14d0c3a64ea4bcb21a886e4d047731dc8bca4ea53432b389f27c64bcb3e9a0e24a981fa00c804e0108bca0e692e238e8a6e29c966607a83852f2c39a540477316e872a271877249f9daa4e08bca4eea3f64974bcb4ec886a2ee8f0a3e28ee28ae9196388875e8a682964e68e163c987ca92fa4611dccb3a4e2474320f80ae0b7a68116ec77216e87422f2927d422cf9e6fe4bcb16e81fa1dc8032010908a04e8bca897934210da2dd4d0cfa245ec812844508b39b8fa2422474339b8fb64ea8fa21d0908b2b6876e42247433ed85ba07e8e6e4ea872a1dc917a2078fa29aba1922ca87424d492be00c804e010813a4f280ea89781ea4ce819a1f998d51d0c04e01087420b7870e0e592ef17881e949fc3a64a9524b2a59de545ec1fa8f2485f0e992c516ed17a1d6917a4bb8fa23ed8772492804e010927e493881e9ab885e96885ba07a527f0e7927d4bbd17a1d6a445189c81a189885945ed26a3ed93aa1dc92a68f38fb64ea938a2ce872a32f938239b87724a9877a2f5804e2f2804279b8f9e599933613c84364e2886a29292ee4e6484b0b193411dcc84a45e93ea0a587721de80522f786c21a0831a11d86ad4fae43621253430138042852484b2128fb649a93ea0e893a945ec84a2b88fb645e93aa49a93427f5925f0e892e145ecfb645ea3de4d4517b2128032014804e010917a8f7925e0e89f824b4517b00c805201380428f7925e0e892d20b1a141212cfb61ca9e562129f6a4ee484b4e2893a4ea89b621aa29a4e693f221282c68fc92e245e93814fcc86a8a6939a2a58a0a3b8a5660cd93eb9b092e14f0c93a4d1517b2d28a0a21e8a9a45e912e456895a4e4cf0e28a534b0b188494bbc93a22b89b221e8f56257914625e858a1659b593d5c87a2a8a53a77f82f23d54cbf27e8cbd4adce6e3e7966549ccefe2d5834a82f472b1ca9391235c35682f472b1d4a53e90b93fa7aa93f61ca934a39880522f786822db92b61c693c223592ee82593ea9939271235deaa0148bde1ca868290b8b6e4ad88d60e793f14f0e42e4fe9eaa4fd8f8a4fc88d686692ed49ce42e7aa8bde1ca80521a092712dbc86a2f787568a6829682d48d790b93fa7aa93f621aa43a4fa8e162f78b561ca934a0af8b6e39880521a0a62e3eb92b67b1871a4f088d609892731d4a0b5205dd9e786881608ba1e91cac72a4ada1c24fc90e60e792ed1cae1c24fc872a49c61c31ca881296e527391290e649c92ed852df82850de1a20581e97aac75a7aa92ee82bcfa28f95eab3379ea97f5ce760b7a4b149cc3a249c5eab4fc839e0e892b649c9e571dca449766ccd23028d1a795a2ed353ccee8bc4d4b3528b9e3535cdf34ba54523dc87a7fb895a44d91260bc88f569cc3a60b656cb29c8e395b1c6a23af56b7650911f08298d143fc14a43fa1e923fc8ae21e893a23f911e25e56ab3308dd942acb6a26c88ae2828b4221e9d9a3fb43b30ec8c5a42a566f59b9a720bf98e959bc2f60bc9965578d0ce7f5554f122a142127547718fa32950cdfb241944bf12f81624194fc3007966d12fc4be419a5e600644bf419a0ae419954e12f8b720068fc251d94313f0cfc212f95e25aa950d578e26657788ce902839a85295e67cf95e257cc87a1d49cdd553d0667aa801951ec0ea4cbcb429c14eab5668ea94cace76330874a3b35067870954e902906657c839e5b18fb65b2801e5ad506741996c68668019419e1c2553932e4ca83a6006906651e61c387095f282a8019870e62e5b1a4fa9c6429b2b29ece0a68b5e0cfa0761e85e6b1d884992b1cac679a619f04da5f951de40a519801e51d5daf0b19dad7c1c84286745bf2a78e1687045bb16f85ba96855df00695de2b39f055aacb72902953e337801e55255df2dca40a33796aa86695de00796a59c9c83e966672345c915a07c670318fa701852d5ee852950d7b7c3c20ef848d538c03e01281e6538430b7b7830919bca9a21e89b222b866d9c7c5a29916123848946627294610cbc32e1f163bf))) (q (q (ReplayFast.packedGroup 6 0x410cb464104a4701c8a45235cb4a235466f2d0866d4b2cefa9c552c3207a7093efcfbe84340e701c80e54afce8652952bb301a6a5279c10a279529b3f2a47d3c8c04e3c8524b2ce924925ec50225e5283089a60549dc93e49d5273174a48505ac16a932526f05aa39d498e3ea06152338fb818545dccfa98a514f3e4a531410ca9e77e4f230129fad39ccb427fb4cbf04ca2212f2c1065f54b4f2d49719199c2ae1994b3f39c8c668bd4b330be80f5297cb5e7b84a473059425261c08e8eda20a576497f3029d8d25ec556050a371257d41e50a89ce5674943302a2ed235c9ba94b41272b781260c7484f2139b9615c99f1213c5661589a39212c20a18190a679491b27638b929784817175a311201c2f61c7480358c9626385962d1cacd827a4463b210a189186cee63e48f790e2c3e6830418790381850deca9e2828b6a22ba721061c37a06192724ea41870e28e8a186a45606181b28f4461b900837916eca6e489437b18685ba061838a0de8fae3e6936a1ca8e8a2f78052291461b0de935916ec37a4d681860de861a4da85ba0de861a4da818618e935e8fc872b0e7929d18ec38a0de861a4da8aaa061886a0e7929e18ea42e4dca29a2cf9362950936518ec38a0de861a4da8f8a90b9371186d246061837a83892620e6929d16ec3a249841870de861a4d685ba0de8186186a19a4da461b186818616e838a49c92be900940e1ca90e6788935229c8e621c6a0a24ff863a0988806857463b18e872b49c81864ea462b3c886a62d3461b16e8402061837a98b9369061c5ba2358186984884a061c37a186929e06183a618a9261061c72a061837a186935e26f88ae4a7895e0e28aaa2da9366282a09246489861dcce620ae9171186c8028748772013804207a861a8ca418720587720618e0a21a9b5a205884e061838a0e982da385914d213c186205838a25f92ba385a4024b141872508816200895e0e2872a00c90e6900a1d206192c64ae929a2cf8e624ac89b680884120988716860884e889822a9694187205a402439895e0e2872a061934e5018e621c68b3e10489b64f6418720588027678a720e2a1d2439895e1ca8b362aa818628c8c8e4829196769a58e4d141870e98b3606182f62cca09210491922978e6245093c225e4b3321a886e26b89b6248822649b4817257838a0de872a4a788167ab93722cf90e64cf8e621c6841226d9361261d0e64cf48170de838a25f9366385881525fce0a21a9b59235c5ba0de935a0d5895e21a886e20c8efe2358b327a3838e29c8a8a061a0625a08d3a3688d96247838a2aa897e4f49571260c9865a0497f1ca93d225f898222b93bd257c37a3e1895e4d68b6f81889872a29e8d257c38a3e2837a20188177ab9371201cf8686a45bb0e2837a4b685ba4bd88063e28815201c72a16e92f625789860de92da3bf804201392e27d481f63ea88069548d3a1d5a506214924e2db9a25261c9c626f924e8fc92e5257c38a16e837a4b6872a0148032010804e4bd928a900930225783da4b4495f2cf8f8a2aa8bca2d9919a462886a48c9da64bc8e0a4fd4817900930116ec37a49c92d90e2c5ba0e28cde0de92724d6438b0e293aa0e2837a4da87ae16e438b16e838a205864a0de935a207876e94148170de85ba0e2895e2958815257c37a205895e1eb92e1257c95e1eb9389257ccbe2ce872a24e8d3a4f4886a0e787ae4e092a677fa29a451895e4e648174b6839e205929d0e2c5ba0de90420e289861eb925d295ce6e3e7a4d50e2c5ba410837a0138042295935a0e9838a4a9503f2b68929295d04240f837a2128a5540fc04e0108802874903e07a514f9009285410c37a49887ae49a503f3f2948d2dbc1967794a570e9929d261c3a24b648177959359192ce6e3e7a06116ec5ba192a6124ec464b1ca837a4db85ba192881650248f72899a7d205d2c216e837a4db839e4be93b21dcc80251d464b4b093e624ea40205e9e26504a43e4c993ce5f2940234588ae26c8ab623d45bb0de936e49c85ba4b092820e9940916ed28216e92fa19283a2502464b91093b116ec37a4db804e010838b0e29dae07a437b729837a1dc85ba192940a26192fa75892c22058faa89f49870de85ba1dc877a2f7805226192c2291c73e1a08b6d261c5ba0de864a0e79409205c3a64a0464b98b837a16e92c21dc837a16e8fd22059e96540462b21a8faa207a50686599b229086a6291437b1dc837a3f49e9600c804e980a5b1189c81a67e437b7299e9e690862a0cd87721de872a4af940e0ad8ee290a864a4f8893a0078b4a3e192ca189836e1ca8b6a2f5804e01084f207d933a067837a40f904245d914e2959802602855a2615e9f1dca42e2aa8b72690862a1ca839e90a92c64ac8f8a96391963888eb205e929176ac01e4f85ca790b8771690c77216e877a2f780521cf86820a59ea62db8f9a7a784661d592d54b2c7ee1fa933a77a93512f2c9b64ba462b76a886a2f2a29a4bc8a9e1dc85ba1ca8bde0138bba) (ReplayFast.packedGroup 6 0x11098461c286ca5c247df02c98361f486aa61d985a3c6986e3c4872736b98791c8d86a611985602c983629e8a7e29986aa1a498763b298521c28e9e1b29675185c88615987d5181ca0e29d8a6640989290c3c30e5f980b260d86061aa9826017843a118846a611985661a80a6315861661888ea2cc8ffa7b2840e1b28696614461702980b260d86aa609805e2839e9a23386962cc934661446070c380b260d8a0e61d860610e846211a9846615986a2fd8e9e409986a31597e602980b260d986223a8c8646d9eca10386ca1a49851181c0b260d86061189855181c30e5f9982601780b260d8a0e0be843a11a984661a80a63158bf63a78f2e6189e9a233a6d50c3c0b2119983502cc0b2615861611e8b9260980b2615861601e830e28386a661d985a212986a2ff860613d83ce29d8a66151817a1c9a3b61f78f1261e8722601a06636ea2611c8c0b2615861618183ce1518726212986a61387224139eca2e884566114ba3315a5e12e4c2621f448f32ff8a05212c61602c848661547d32c7a0c5185c7d2185984e02c847e61547d35f9986a0c0986a5f980621c890624618bfe1f4986621288f11f4d7e601887224189186185984e18180b2615853e61ba6221f4484b1858daa61346175f9884a619821e018872241490a218184f6185484b5f98b920c088492e4d7e62e4884b61a8d9a61a97e601887224139eca2124b930188722417900a0bb980641891862ffa33a61c92ee6118a073158c8123ce33a61c484b61c80b2615884a221c5668d5484b11698451c8c60613d9e01197cc62212465b414a6890c0ca0e0c04607197865a304860602c985623c97e6018847e61a88861e29062461872123cc60602c847a615488731587d31129845197d85a61ea40a4d78b1a1818a7a3648f71196d87602c98562c78b0681d4607613985a14480b29be985502cc0b2611865a1f4865e11797e60bf8605212ca162848c1a83d465f61383c22129806085865d212c20211797e51f4c65a613985a144986a2ff83d641490a202c98460f087d25f99362601820a185472728380721c947d319687160f380de12747278ed9861196c0b261183c22858a12196987231a844e5f980621f48ce22fa8bee3068c2a1e2986a61d905a3a790d60bf87251f4c0b2611845202c984611397e6018985a4d79e024169ed643c90d661b8a16286986a212986222198763a78f1a8d687d26144887283a0b1212c0b2611865a61c844e5f98062616935e780905e445986e23a92ba61992ee60180a207fa381201c8ea5da465b02c9846113845261a8c4a19647bf2c6a1a11c8cc8237488ee619465b2ff8a0e5f980629a290624618c7e3208e9e23388ea61d96a261846075f9806261387160f3849e196986e43885164178606402809e03b465b0188a0e8ed9862305878a417900a03e88e636c9865181c7160f39e02416905243590a21c786061b0854a553430323388ea7cf98610bbc0a208080f102cca0e2e487be417900a2e8986201c80b21b298520f282ee4d897e6029a3260c082fe08680f661988ea37398690c0c7be417900a2e8986201c80b21b298520f282ee4d897e6029a326085984d0bbd85a1ef8ba2618807260182ee0c082361c843030bb87be2e8986201c98068d89872196985a41690d60c08723613851215888490c0cb1e29f83862c18a663d98b86120987a1c58a7a299986a3b38ea2595952d0bbc7be2e8986201c980602a905e40297e607fa32502cd85a1ef8ba2618807241690d64139eca0ff87160f388061c8871e6098e8a0b982fe0c082ee02197e602c984e1448fe21238f0a0f38a1622098761ac8f1a0f2986e4d88c1a3119805220cc1e76c40b308d80b2120986902cd05e445904e7b287165f88a068078e9202780b202a813a3fb98062338c8e4d8888223c8885311ca1628480aa8d8840e61c8c4683d50373c690652e8d062461905e4028a0e0238ba261aa2c69aa97e6233806202982fe03d4ba3283808e3158c8231f88ce3a7969e61d47bf28387be2838b91196ca0e1968b933058c0a618a3b661b465b196906a4148a0e1efc78a0f58072618a3b64d79859196d85e1b38a0e196903641387be807840e61a8b921e2807201898628b197e51efca0e00080a61e2a68a5f98c1661aa2c6618465b1969859197d3625f9465b61786ce29e871629f83fe1c38b1e2c68a1628687be1a098521df865a19780122e8536301d8a12286814a5d5535f147850661b535b2998b2d276c20625589d94d4cc5a8cd934f3b78d454d1e65a3fe533f283a569078c04201381e14ceca9a7c34f6f2a08f6e266533721e97d94c9c15e078495325488454c0d76e21e979d455ce86211510f0eb897e74147ab1eaa41d276d2ba239910e45589d94bcc35683b4e3738d819253d525b06192ce498933a27b925907cce1607c52cf7e681854a5c8ea66d525b49693360e983a24a5a52a4b347df1f79d8d1f4c7221f486c29b852ef052822e26480ca4bb52d33e49f41)) (q (ReplayFast.packedGroup 6 0x2a4c06a2a454571589455253c2e625347732ae8771068c142068586b2ffa305056cb26056586726ca16d618ca2224b585f25c985b16593512bdcaf660b56fb39e8781591c8423a4428f2108d72887828e5a856075be96060669645615c35692a55c319d9ee9135cd5a13595c124fc93e93f582f24e982d43dce860b7883e29890f54b4d2d237092614fcc84235c81c25a853db35c93f14ced89a4f68cae4ce4e4b7b6a0510accf92392428f0ac828e3d0585321b88725684e933a49f01613dcca6ef858a681584789982d960dc18627b8a5160bc9b280e58274869d2d602ca8a5fd580736a9d21600d91e4c257ef35ba0d15f9e2a63b2499f26781855f8ca720e148ff2a689b223f41af06181ad5f6c87a7444ec72da8ec5063c18e123514322b89b2450a0255f5ccc698e57cb35b9dcd5f1d4965138fa67e681ee53c819e68857772eb8cae99955cb18d95c94dbc8421ca834e061936d1cac8421ca81de2a283915d5cf7a5c6cefa99a567759d96815c3d9fe5fb9b9d5c2c83277256a33df8f7a2a2a6815a7e06259dc8322a29f351f1c8320d587c5078c872078402f00f83c200b83be776848e1918139595d962835563b360a175572cd2e32b8de9570c93e341470739f870556ecb222c987b9383dcc61459b01290ca4238340af20f8a4202b50f732ba4d243da54d56ae16641255a326a81854f6c49a8db84914f5d79e3e29799491d2465f193d658e839e0e895aa0a5a4820b653d75dd92465f1881e7e095aa4f5817669c53d74f692465f193d62079f8256aa24e69c52475dd92468669639567cd722108f79491d24656aa0e23eb9775491d7760e692460b646fb05a87a91bdc6f61be830955ec02e00f8ae22b6813955cd372191a1f2090550335b81c627b89a27918b2693a54f72729699533cb121f053ff13e9bed4e9dbaa4ff85064e953ff4ff9b11529c17604b8ade806a2ae924548f3bc86961f054771589efa2e8542b0298c5686d54276508506649541f69984fa697541329a8a6e31d54076fa857267d503b01990394dcc8724dc540311c88614ffdbaa13f9aed4e9dbde13e9c55412e57641293a671a504b41284fe6bf4a5321b8872266818528dca3629493fe13f851a6b253ff6bd850e6ab4a5328d8a521479bb142dc67642d53e705493e33b4a5963d353d311b88613efc4ea3ef84ed4cecc962fa4eeb2d0933938bce2e6c09bbe13e9c4138bce2e6e685126ac4e2f14184fe6b74b5b2d68eea38b8f494dcc86e4dc81854f3defa0ca530b35d81864c253c33259f8d4efc5626d5537327b899d4dbcf427814e7739d82f20bd992939dd8e60bf9a591c3ce767d3870d324cc921304e7324e8e7135fcd7e3a0a1754dace6e90845bb16e9e794d9c3220b092d50b2c6ae4b5836a00ea2bd044c2ca044535f2c88f6a26a53472c38f714bccefe3835223008875218f83ee55351f33859249463c2c60c750378ea90360e9839a58a517f533917e1f987f2585517f847960d445dbce6f48e966f150f32b68e6e3e79fdd43bcb6277150733939f8e43b50378ea94ba0e794353fbc8324bc423317580b626482323f9c15e07a427703b82768d54fe308aa1e93e6c08e2974f2f1408202155897a7a8860d237d5ba2378a962a895c13b2c54628da4093a4cef63be930a87e4e1b66399923c39985321c3c20f185ed290cef63be90f687e41e321b818648c81e235b89a922ac8aa3768c223078a41311cc3a6584c132de9b892e4c57a1629b812cccc3287f4a13173a645212c2f209e47df171a6450cac5660ca47272449fe11c8c572183460760b98ca28998bd0eec5660ee455f157a351101cc4a2fd8e9e31f43bb1b2832b31684050c3c6ca1014303156a33d02cc0b260d83e602c98361f486aa61d86926148df21a79856616830e61383be28387de212a3b66188c0e0ca87ca0c0936211d8442601986a6118ba23a7906a4638e190c0c3ba02c98361f4869e61586aa61d97e61c8986a1818e9e0c082960bf95a11c8cb1a2c180b260d87d21aa87223d28dae212472302c98361f486aa61d884a1a798561c88e9e3a6872661a47230ee87de616832a1f280b260d87d21a798560a582fe57243bb61687de0ca87ca02c98361f486aa61d8a0e212a3b66188c0e21986926148df20ee869e0ef8a162848a7a2998e8a3b28c9e38684461978cce47c984661c8c5a45f432b02c98361f4869e61586aa61d8a0e29f8a66006a40a61e87225f9832a0bf95422cc8e163f295492cccf9a419472302c98361f4869e11d84421c8484b02c98361f486aa61d985a0c3984e2c68b0661b8f5214690351f7c7de02c98361f486aa61d86926148df21a798562c68b1e1f0830e61383be29e8a7e2c1884a11d844648897e661186ca3f9970e7ad8f5241c865e2219871212c0b260d87d21a798561aa987629e8a6621247df02c98361f4869e61586aa61d8a7a29987de212d86a3b28e9e02c98361f4869e6158b1a2c786921f0985229e8a7e0a5957a0bf97e6) (ReplayFast.packedGroup 6 0x8ce4d1f233850a6fc815213da0f27518c0a01889ae3479a22028820603c8ffa4039eca461a3368ce9b8a1149d31347c15283c822a3f685a23409fb643f494374f8c0a2509d2208fa5a6021808e6a19d122a48625308d0524384943054a0f20f189ae2948942744808e227889a9698bb213a8bca7f0494312c9d3e26b92ba4468646375900e9698c220219a8517adb26302999217a9d2208f8942347904e418987202391824619d329699bf238988ce8ce8daa7514e273359d222dc8a0236a896e7518c4a34f4d1f7449d2230299920eb90624618625308c45211f9b8a73480a69ba46273738daa74c9d4623aa33917adb2650e9d1202389ae3029992018894241790624028ff246185ea3478c2230d9d3275288ee9bb86267344d1f02399928279ee22338ac203c809e02880a66889b8a11485ae3898fe117ac1fa274a5a617a8d1d50edb263029992018a0ea4ae44bb50e860e429909e4779e8612e8b962e78c8150ec54e1109b89508d1de48ae33a2b4cd8e75147bb11da23d17accd66fc44b730ba09d12cc8ee2399d329bc9d110a3c8ce120844e74c88f26e241970658b560a39e2638e8b8a29c822e7869a5a2b4428f0658b560a3834a62b922a1889e3250e801a12d93fa4129ec212c808a30c9dd634d44b71889c6a78c801a12d9d3e62b8b5650884de0f19ec6838834a810a67617a8d363bc99be2cb87ba37f816a7df8c9684a45eb91d808e1888cae2cc9d3293985c699e85ea52a44b71459b26022a47512ccb560d298ae7b0877a50884b230c8d3652399bd12cdbf271a854a6c9904a12f8f0a34d8c2e74483ae4139e8612c84b5508c5ce17486fa27aa14d4b0c14a688522b4b0922a78c9f9a508543b2d59ec64b0a5f62b4522b4b0864248a44b768884b61798cda7514ad38388b562b4542307b944268852c32d598ae615476b2338a01065c28e2db828e1da8195439cba26e250ab2a690a9065c19648c8efe566943a2958e073558d62609476b0a3a586065dfca06545eb71a9a22080999201d845691d85e9065c76a58a819668881ee35b8a56508476b38190e6218875a1da50e75809c6a512860297d95e9065c196067819253994ee35b8a55065d6f2524801e0658a565c04e0719090369179da255a96290ead77a5e5887a5d943372108d725a8428f0cd836e0cf828e38e8b568389e968038a720da9e1a0528086060836a021a06613d999218d9c6a08583a90a3c3360a390ce48ca27e52993a227e9fc2381463b13d81810a3c3360a390e66fe883e1d0a72673e8d6e20594ba6fc96e65de978a15489ba6019c690a3c3360cf92c2599989218e8a8a061996a7d5959e35c92b656393a25c897a25e9871a0a3862293497963768d0a16f4ca72b68ca54b0c33620796e652e92c271a8c12085820a6fc9992688a66a20580b62f09d4610d85666e252c35b9973e5c887e673e92c218da64650f52c3688819a07f978a6648d6e04f844e823481f0cf92c2865881e0da885a021814a980550799e9d31405c1767bb41a740581a5529d77a4e893aa5d99fc27cf955d189c47e11e84621129d326649b266e28bfe8bba1de23c43371898335510d4428da819206794b1510d436588819a57d43370cd922b2d5a0e28038ad38999e1e7cf9d122b499b50cdd43a62a8e6e58a9442854a48a2c38ed62c88b2a0da94a693c817a5cf83365de97a65e2801a2d28ec648a8eb1529c29640d544350e952691790365cf817a4af943f6fc96e6129801950ed62a508d56a5e8529b27e94a51dac76a547481305e8d35189d29a204943a7e6a0e27a58e3a29b862607b9a22508839a50f801e5f1543f521819e53754235089df254b543b7e6a0e28049e9638ea59e7cf8a6e744862654681ee688943a1909c6950ec20a0b6943a510943e54185723d5550757e887a57f48139838812955951d204e60e54a964e5419dbe2049dea35ba27a580964207b95ae5125507584871a95c54e7541801e53955af0669a212b4d42e0e695ae2b494bd56bc01e06c94ad50bd5820079591508d42e0079421557d7da5e5555706c8ae954bd556007955d304c54e155855a304551f547801e54b552745f884673e551f539839a56b551b547952621e951969cd5820e694ad2b4c9f68998e3a7cf8ad2744976a5df887a5e65a5b78c8b5697c5a43151a41668ec6f27bf5a275d081b258559fb5ea81b258c59f306c951566de37658759b35ce9742385974564ac4f67718f529658a3560bc07644856f72eda6d15a7c19a60b55cb0f9863612443eb0fa9775304dd463049a21065c19206596f54ceccda0298c5a15f888b177840901bc06e22252f30ec907908ccefe818970a5a7818a20c83564bc9bfe39e8d562de95ca08c9339639cc161e246333168631632e4020c9589b294a2115f5c6465f549db01989d9397df16397567b7c5967961eca1285e47c73bf87c516ecf9616e5877018835d4aec0664ae5873023890d49dc9e249d586f3588d5635b81862fa45bf2d185bd))))) (q (q (q (ReplayFast.packedGroup 6 0x664800e14f98ae99da67212e89260238c2e2618a5e81388b63399f8e34d44bb23b84b63649d127518c4a32091ba442a15a274864252a439336d800d050cdc2003d9922dc98ae003814207e839212e855224991c63388de5154c392748999207e84ba74c88ee30c85420ef809a74480662fe942a6e28de63388c6a34d9f164e0907112edc6a1119b8a3619d4612cc8861599ef90e4dc6a08b9a2236c9d323639d460e489fa02643936649d1299e828d050cc3202285420ef9c6a664a55a99d81826fc83460529a2208085560509d220e49d3237988ee3388d36945907235a94810e4dc6a022a55a6fc8542060814a688855608084463618cc617c84b25204143155999230c98ae3638db27519d3205088ce0a39d124098a5e9389ef50a3c0662fe82ee86ba339050c09a2809d1299e896e2fe94224789db9003d99262b9b26018800e07e817605b817a0a39d2212e9d3223b8bfe50a9b8a0f08142249886a8ed8c2e2618a5e2a188b622e8a2277b9db62969ec20978dfe2fa414312e9d3200381fa6649b26018817605e828e74888ee2ff942a6e284b674481420e49a22353904912eccc6306800e05d817a0a3816e6c9999262ba6f27448392412a16633b8aee34d834a2d88ef22cb88da05a439330581fa71a8303018a02d0a3c1fa08b9a2236c9d3205089fa57641436c98bfe66480a271a8062744a67a0bba3823fe900e4129eca4618ba28ce9b8a0f79d45003d99271a9b2601898ae0509d22087800e74c88ee2ff942a6e283c20a3892621a808e8ed8c2e2618b5e22d88b222e9dee7b08bea2d68d3605c8a222968dfa861428f74c9c6a6649d220879b260188bfe23b942a6e294c6379849e26d94ca35da1665209bf230485521ba9cf9003ccc63069c6a748821e6c9a6f212c8d867449d4600384f6412a57e0548cee2bb80867bc8d35003cc168bba382518904e00385367a183026fc41436649b260188db274c8bfe05088ce1e28bfe418918648a41436c98bfe6649c6a0188d8e75184b6744a67a8ce91b646e91c27b2905240283ae0bb84f64129a2235388866e240e706585ea03984666c99d3e01d82369699bf214281420e4807608da5a66fc850a302828e46e90520f54393748823618da121050c07608da5a66fc850a33581410bad062461a339050cdce74c8daa7518c4a01d82369699bf211386366e2818244192c1039c5ea06580e62dc9fc671a807608ea55a6fc93fa0ba88ce246908e74c9a22050820a12e42eb01d823a9569bf271a9d3e28087ba688847625e9d3242191b211090e5039dd3e71a9b261458c0a17a80e608e82266888dea71aa2a23b79d11039dd3e71a9b2614585ea065839223380e6748824a744a2a237a424b2558a45039c8ce1458c0a62a98b226b89122469d1274c80720eb80e641690622a5a0924088ff246191924668c82322918a2e78c4e3148d1a45ca0225d482ea092826d0e4dd3e71a9b2614583927488dea302a2a274483ae25590622918ff227589be8d994de35b9d450e4dd3e71a9b2614580762dc8a0225b86324468dda6888d760e4a57e8109bf2517a29a1559d12598965a21e965d0e4cb722809d3e01d9c6a6c9896e18c8dda356898a35d911a62b854690591ae744889a5178b5e04e87aa44880ba0e4875240d51af6889d3e71a9b261458c0a3b7c072082a02d18cc5168a88d9a7449d460eb8cd2413918218c86271179b8917ac19617a8ede11a83be6649d3e2dc862646b823e249886a4098ac29649fc146bdd3e11a9d3214e808a96981826fc814a688843a6e2857a8c09d1230f808a29781820d191ae0da462718981fa08f822a7489a2202892b9189c09a744846a74c8bf214e808a96981826fc814a3359a22028862674882064ae46272808daa189896e75191b6312858a9b94edf17a819602299923b784f64fea57e05481fa47fa63a74f9d322fc93fa13d99920269d1299e806650a944a6e251ff4fe808a13da57e07e9d3e11c84466e280a647f9d2233192bb02684b274480668b492b947fc0a673481fa71a987208b9d12688806615890af0bf80ee40290ae1844edf2dc8ede37a9d3e74c8bf271a999250e88ce4239a22080a2da3cb9b8a6fc815214ba12e751a33a47f8721423dd3e74c8bf271a808a052822e060852e6fc8cd64239b8a4bb8dd9423c54e3158c82461908d50edc6a74f9d32664911a68882028b6943a3cb9b8a05b817a6fc944b84b8dd9446c22e8904edf71a999274f8ede748821e331911950fc14a949511b02684b274489565a9817a5314edf71a943e2dc999244688ce61c9d120198d9a7518ede029888641d900a03d83a603c543f05e8472218801950ec08a3cba55a6fc511b2808d9a25b9d463348d1e3b7c4466e24d1f2218ede18c45eb664819617a8d1d389c2fe03e4d1f6c99d3e71a85162a4cc0a0188943085a02d1c8c2021c845eb74f9b2617a850a6fc815213da0f27518c0a66489422338d1e748823e96980860239a867448dce74c8a92) (ReplayFast.packedGroup 4 0x3814204c800e0508226688817a03c9d226c99c6a2dca6da74481a63619d3223883b66fc904a15583910ede1660f7854a61a9b89069cde6751822668881fa0699c6a6fc904a8b841a73069d220899a22751897271a8572294817a05b81fa0f18cee2bb9f7634d8fbe66f9ef23249e5e11795566e2a33602a81a5050c00e03c9d2271a8076050a57e060904a05281568489a22084946626da03e51a414300380f27489b2671a807613d853605c9bf20509d322ff8de60ed88ce12e9d1221aa3b630b8a5e18985ea6e24627153855117ac3c202f9dee76d8369154cbfe31588f246d91ba7b29052102800276344bb71a807229189d280b43b79b69d122388a4626d89d235b94c9050c5366fc84f68a89d120508d8675143930ed8a4641489d28d341430ed904e7b29e8668f862503cdb2671a80762dc823a050a57e03c41432dc823a14d80f36fc8ad236c9d322ff80f223389128ce9d1246e90520ed40f31568db274c8a029b6896e7449dba99083b5003c00e14f80f210e8d923709d221919d466e2808a95681826fca08e0528cda68889724d440f300399926c980620509d220e49d3223b8bfe12e81fa08a9a22028a39203c44bb6c9839274c8bfe0509d22)) (q (ReplayFast.packedGroup 2 0x3649d226889d4625c8cda16293521139b89050cdc203cc00e71a80f211d844274c9b8a05081fa0899476688414300380f2150847674c84426e29c6a01d8b7295681826fc814a1539a222e8907a7b2910242781427488212184414311d9d328b98d8e7449d462fe9dba387896e1da40f3) (ReplayFast.packedGroup 1 0x4608d4103cc516302a36615991ca4749eca794a322000897d039c8863168566177400f06580e603c853e003807608d8182052a5a66fc8142))) (ReplayFast.packedGroup 0 0xe4c0728d841a723ba2fd065c5268494143)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317174956040),(2,14315832778760),(3,67174460),(5,64326293),(6,50419756),(7,8812358572575),(11,15969810466456),(27,2111524470667882517),(37,32935873173),(38,52529829),(43,9022893381731487),(44,55399466),(56,141381939357200257403511378953),(57,7642101861897),(60,3912965938236965),(62,18151611834377),(63,8918514539257506),(68,13837351069831),(72,48312965),(73,13833189533829),(79,25684435627),(80,26746802457646),(81,8883537143519956),(86,4294758343465836687),(88,66437791),(89,8811239545853579),(90,54105771),(97,105667),(98,67204791),(99,2143991252886201911446),(101,31453437099),(104,3591766132924431),(105,2003299476452429321),(106,6838846670840452),(107,3717134510257938052),(108,13213634720287),(109,17140191686818),(120,51207326),(123,14179607584911),(124,11971292707461705),(140,4618524660822525087),(146,3840672517085221),(151,12252775786643),(153,7050088983859231),(154,13214566094879),(157,1024624332264245038084),(160,65352339),(163,2003297550698028553),(166,55918233),(167,4547101280164678202),(168,4548371017479828117),(170,14664277247129),(172,34013021346),(178,3969724634148972676),(179,3465497535185498766),(181,93843),(182,28491950096),(186,20149732427848),(187,9293628614382084),(192,3521810378530825),(194,4439156316495236758),(195,10351222444547111),(198,24736245896),(201,66421922),(202,20218438509095),(203,2310084147881922356378),(205,34405695118),(211,49888915),(212,21380013195),(214,6838640511356036),(215,20080191621636),(220,3507191623460580272700),(222,1118157802722487996950),(226,4548370188808051348),(228,3912346520799759),(234,7895894770892869),(235,39209687077),(236,7335878853892539431),(238,10351840919839271),(244,10384339718376452),(245,39217813541),(246,95927),(247,32123213479),(248,49903282),(250,8069890065915053),(256,49102489),(257,24754744250937),(258,20217228447238),(259,20217230544390),(260,1182775522677467684920),(261,16933632445590),(264,6979101507784839),(266,17209452219024),(269,15829952974470),(296,8174892483678343),(298,4548370463685953684),(299,25166254465575),(300,7634448818185),(301,62230725),(303,30244141100),(304,4566420599288202402),(309,8812342414243501),(312,12805221734026),(313,17273598859435),(314,16103756617354),(315,16105367230090),(316,16105367754378),(330,31856088719),(340,3699313057222181),(343,10351223251427879),(346,8914999500674182),(366,66444513),(367,1182847685273247051831),(370,16448427742887),(375,20287171644462),(382,4295637884322258057),(385,4403831274281687125),(389,3908838472032265),(390,66444478),(391,12667914887815),(394,30254926009),(398,19363596333),(402,65369759),(406,52775111172),(407,16455825729186),(408,21043474884114),(409,55931557),(411,4088545417140809),(416,16655125669522),(433,29039080084),(436,17143154705570),(441,16036111404687),(443,25682597543),(444,27295046827),(445,3898512979292679847),(446,7755020648674987),(447,13081444705446),(448,195449),(449,8562883862291606),(451,4620463720179527334),(456,10703683565133321),(457,28509047433),(458,54353567),(463,50687641),(464,34407792270),(465,8811239530629165),(467,33468265108),(476,7444210364093853209),(480,4620499042259528862),(482,39217809924),(483,2310247731867973165),(484,34425393895),(485,3717734287257410106),(486,28506943633),(488,14868144796308),(490,7755020111804075),(491,65372859),(492,25550480554),(493,7755016348718730),(495,67230931),(497,25145463967),(499,66401428),(500,108180),(501,20278834386960),(502,34022746348),(503,12804953034383),(509,6146009968129091592),(510,49114783),(511,1173419879971549268221575),(512,4548368743007840798),(513,4474620915042519561),(514,129749),(516,17349179197585),(517,32126883471),(519,34410413712),(525,48062111),(530,18977855377924),(531,4295741783590068783),(533,13357122403989),(535,8879882497999377),(544,8883537143517845),(545,20218437193225),(546,3912763268681222),(549,31865278661),(550,28506688132),(551,30654171780),(552,15696547383940),(553,215893),(554,4620075665329334960),(562,27824827531),(564,9024412190076583),(565,11689812091492881),(567,17072550654041),(573,4256613390003505724),(574,3609647071566797358),(575,2996110820121608),(578,4439156316898143369),(579,31327619716),(585,15970888681608),(588,261619953289292855430646852),(589,6853818942688901179),(591,4619794119884899490),(592,3521810378527236),(593,31461054090),(594,49903267),(595,4060003876428070425),(596,2365695228162574212254),(599,4042272605250820632),(600,22829382801988),(602,8178673266024072),(605,11759150178277958),(607,20080728492548),(608,62486175),(609,8354667072948872),(615,14320815146638),(630,3912966614556169),(631,67224271),(633,14251955659399),(637,34418823825),(641,24753130737703),(644,13150429730447),(650,11970670340647492),(651,23376050819604),(652,11970670340647444),(653,16241463478317),(655,39220169220),(656,17622838639778),(658,127701),(659,52765326),(660,62496963),(661,65395899),(662,4403021346264126598),(663,30659676804),(664,16930540701334),(676,7497011186185),(689,33484286612),(693,59089049),(698,8741143252119672),(699,16311525660298),(700,605617924788394745169980),(701,285722791715617888622357518),(702,8390192083575431),(704,65629871),(716,16317298068616),(719,9024341457063577),(723,34022736557),(729,12393708111573072),(731,67204767),(734,32125832847),(740,8385296055686671),(742,21041730053650),(744,20217631886863),(746,3848456388750651717151),(754,27963236999),(768,2093335253306581512),(776,52776159753),(784,4403832721836708004),(785,8848144587115170),(791,32805046932),(801,16380783058595),(802,48349893192),(803,213845),(806,4620534434000105634),(807,8777570231616674),(809,8777841879891591),(810,9021451215134882),(812,4367592539002068642),(813,17625670339256),(815,29043821713),(823,65389249),(829,32132142730),(839,3912760048242185),(850,49152826414),(851,16309646347919),(857,31058927306),(863,60651183),(866,1912739254832059454596),(896,39338662956),(897,17625669010594),(899,4257883250764046893),(900,66421904),(902,4620287241299982344),(904,213885),(905,18151620485129),(907,6486041952284717),(909,4546888381588585999),(910,67224280),(914,4511954434569634978),(915,8918513877615778),(916,1802990509167485956),(917,7755433907398788),(919,34011444369),(922,1211226897444379904532642),(924,1948551218833166868),(925,6485626675287065),(932,9022893383573154),(938,2309344500429298928772),(940,13378874284209709),(944,17625670340792),(945,7444245411029359130),(946,8315629300941372),(948,62223531),(950,12118160657550),(954,23380213668425),(960,12530075127439),(968,66396811),(970,6849983639568040508),(971,7497010912777),(972,8319482703208623),(976,3500961729889246852),(977,34426185964),(981,3876132708717081),(987,17001682408639),(995,129785),(998,59882181),(1004,4510276845343252),(1005,127713),(1008,1681756699178783234079),(1011,6836921314907270),(1013,3357094002668949130),(1014,16104159270543),(1015,55932569),(1016,14180014431878),(1017,7259960828305030),(1018,66403993),(1019,49112223),(1020,208749),(1021,221977),(1024,203529),(1026,207625),(1028,67202719),(1029,6836920776987782),(1030,157461),(1031,433085675141860356),(1032,204565),(1033,55675557),(1034,52791441),(1035,57750681),(1036,7587161848887650312),(1037,15418974089360),(1038,4229349460942345),(1039,8776878598490248),(1040,2310249386641492024),(1041,17419498767513),(1042,9019316742717485),(1044,201509),(1045,156453),(1049,33868019756),(1051,4620357760126649506),(1052,4620603775853364386),(1055,16309915047562),(1056,8774264967213713),(1058,65367727),(1061,217901),(1066,4157607685427734),(1067,1028547912518601732),(1069,33604335251),(1070,17625670849208),(1071,59061396),(1072,21380014731),(1073,211767),(1074,32808995476),(1075,41755271),(1076,66437777),(1077,204601),(1078,211771),(1079,48053914),(1080,39220169225),(1082,52769430),(1083,34021169339),(1084,65398985),(1085,16661437050527),(1086,20905635635756),(1087,14179611254927),(1088,208751),(1091,5268521353663760900),(1092,14179603914377),(1093,2365586930112693301290),(1095,5005534751367688),(1097,215881),(1098,193353),(1100,213837),(1102,217933),(1103,219981),(1104,28391767314958),(1107,17415609877666),(1108,5660923447027194394),(1109,8703759729908894),(1111,17205419667098),(1112,34426189036),(1114,219989),(1116,7444104811786046486),(1117,4512023838819179691),(1118,67207863),(1119,6768205737049151),(1120,199535),(1121,208745),(1122,215929),(1123,14864787777672),(1127,24272491813444),(1128,220001),(1129,54367433),(1130,3447165995216348298),(1132,203559),(1135,8178677569393288),(1139,2237627809432624172),(1141,25550483114),(1142,9024406957421713),(1143,203625),(1145,33200091784),(1146,6838365632402564),(1147,34418830032),(1148,2310249383822924361),(1149,8670227165942407),(1150,17419637200026),(1152,54359735),(1155,17412108395142),(1156,8777703231680648),(1157,27422297957380),(1158,8777776389260450),(1159,14681864697846331),(1160,6803114149875845),(1161,34426186990),(1163,48050824),(1164,99985),(1168,56701590),(1169,55617612),(1170,4511584128113225),(1174,51207214),(1175,13426109235729),(1176,106691),(1179,27291900075),(1180,16449637537418),(1181,61710025),(1182,1182384384219665763208324),(1183,13426107687009),(1184,23395376777),(1189,2180467588098120782405),(1190,13838695608977),(1195,8601441397204130),(1197,65363615),(1199,17616793589931),(1202,31737091242),(1203,115395),(1204,34019304098),(1205,6556962062936210),(1212,5318266220830557223),(1215,2327141174671534258206),(1216,4547101280969988677),(1217,2165429203028433964),(1218,16662251265698),(1219,29584632453),(1220,78472),(1225,6133853018201734),(1226,34425122999),(1227,3102076522762760),(1229,2328764791741979333189),(1230,14909459977),(1231,33610372250),(1232,15419385590289),(1233,34424347869),(1234,33471413913),(1235,10387031881980974),(1238,17209454072986),(1239,17276423732878),(1240,28362481289),(1241,3897667040111047316),(1242,17625667179192),(1243,23530651268),(1244,51192462),(1252,3138274755487652162116),(1255,4511354643719214746),(1257,7330466882428973),(1263,3068292482136298511),(1264,8918926059734178),(1266,6874167941333113),(1267,3909182742351376),(1268,17618136287881),(1269,4548368743000228436),(1270,12118160653969),(1272,4620602807860418186),(1273,9024614859102379),(1274,30254925989),(1276,34405695121),(1277,64072388),(1278,4620001647718856749),(1279,4401502559093938725),(1280,17623509459109),(1281,4293417954743442986),(1284,16386434642598),(1285,6062590115496492),(1287,3176525659471366676),(1289,3176524833227033096),(1290,1895035233745506820),(1291,4474336692358102552),(1292,3500856176772708396),(1295,43327631),(1296,7261198185209871),(1297,9023997977327673),(1301,7634450140687),(1302,3284682143588957721),(1307,12184728448145),(1309,7222131957775),(1310,1588263179654541841),(1325,3970569540789164203),(1331,17209580414122),(1336,4294686944065830032),(1338,14177053777542),(1341,4088821907233353),(1342,8812202962820250),(1343,4474620915037280837),(1344,54345361),(1345,4619862280056640060),(1357,67224272),(1358,65352328),(1363,3321064999489704070),(1366,3717098623224259087),(1372,7329501583580298),(1373,2069391371005626440216),(1374,17140317757577),(1382,65631907),(1383,34425364127),(1384,16382399448718),(1386,4620036832637288493),(1389,33080071870),(1390,27296102066),(1392,25140471955),(1394,31183948936),(1395,151333),(1398,31862131332),(1399,30244114476),(1400,13353363513998),(1404,2364720862934015971896),(1409,4474830789428650511),(1422,33071920815),(1425,9022893379634335),(1426,2328006287038678049295),(1428,34424323247),(1429,4620463313242916002),(1433,34424315551),(1434,56966798),(1435,12664283625497),(1437,31992921742),(1438,66428561),(1440,33080047263),(1442,17419241620642),(1443,33191962760),(1444,2092772303757417028),(1445,29031213191),(1446,4088820295309897),(1447,11757019470257681),(1450,17625668769968),(1453,6202225922679304),(1457,4620463863264015013),(1458,67224215),(1459,11689812225725485),(1460,3464333557426864144),(1469,33886689964),(1470,4620498836101098654),(1474,34422224543),(1475,4293630996130062383),(1478,17273598858895),(1482,28636689032),(1490,1182847685960446284344),(1491,78469),(1492,6777926045398510136),(1493,4620072980695307919),(1501,8069890065915044),(1518,7895482424924689),(1522,54366862),(1525,34421707409),(1528,29167006862),(1529,2180937726360179245628),(1531,65663695),(1532,39607098412),(1533,17144231334584),(1536,8601441393008290),(1538,17143951618199),(1543,11757019470249489),(1545,9024341871789218),(1547,2143431678293348262025),(1549,62490257),(1553,17622422824976),(1555,4293912471106777135),(1556,62490254),(1558,7642109464079),(1559,7642110250511),(1560,1097585026463819270525060),(1561,4406372997044809),(1563,32543459490),(1564,61186757),(1565,20080191621641),(1566,16930000950927),(1572,45956761),(1574,4294759441364491396),(1581,16386965476016),(1582,115413),(1586,66418338),(1589,14458119876249),(1591,2143576213353649967630),(1593,39209683460),(1595,6836922120737924),(1596,8316176096614425),(1602,14311925762056),(1607,64087730),(1610,2337916957214335112237),(1613,1921998196476869644842),(1624,17279518606498),(1627,2365440418530687476269),(1628,20493313791503),(1629,8883537141147827),(1642,66422416),(1644,4548368743015180858),(1645,7472856589437470),(1646,27971654854),(1647,34426185915),(1658,4257390680574286350),(1660,3464334109466227224),(1662,4548367364051501180),(1673,4474339032859738170),(1675,4229353629568518),(1678,4241138667688122010),(1679,10505161318356519),(1680,1116511421385442548074650),(1692,13214578415647),(1693,8354457687509128),(1698,14388451425937),(1700,2254761506879107541584),(1702,4403826936893200409),(1721,3428939870628241453),(1722,4258306301824622637),(1790,67202735),(1791,49108127),(1837,27836124305),(1845,34425138329),(1846,2254761083836634001429),(1847,8530935482505890),(1867,67236596),(1881,4619159425838522436),(1887,11978433175173),(1892,30254928020),(1893,33612211339),(1894,4370504642218505),(1895,49888918),(1896,8741143252115576),(1897,13238136269205017),(1898,7894716857499679),(1900,8883537143515285),(1904,16448965138058),(1906,34422226107),(1908,8879677152239740),(1911,11687544483519044),(1912,8777913827689634),(1915,13353362459780),(1916,3716535675418321423),(1917,48318100),(1920,39203129860),(1922,8847113526539938),(1923,2125489689979423114394),(1924,17271987721866),(1925,1107159247597303021520026),(1926,41757838),(1927,65389276),(1930,8917757148618402),(1931,16312200418959),(1932,67207856),(1933,33616916143),(1934,20217631100425),(1935,7894720860140049),(1936,6795584262119384086),(1938,67236577),(1939,27295045803),(1940,203557),(1942,29039345305),(1944,32935873156),(1945,27824829063),(1946,17142334442632),(1947,93855),(1948,8177095005516424),(1949,8701967509033095),(1951,66437848),(1952,4620002197474668589),(1953,199467),(1954,201523),(1955,49102486),(1957,67224209),(1958,28506688165),(1961,50672264),(1964,33604335282),(1966,156455),(1967,17622442811593),(1968,16318114931866),(1969,34418833609),(1970,199463),(1971,64072345),(1972,5590769657777778198),(1974,17005177570466),(1975,31186837667),(1976,30657317508),(1977,7444104398663094806),(1978,23932512403),(1980,66418324),(1982,39607098384),(1985,45956753),(1986,23123268745),(1988,34410426513),(1991,8175442376593543),(1992,66433237),(1993,23381431069204),(1994,29712021170),(1995,55930521),(1996,50691256),(1998,25146769038),(1999,55677125),(2001,34425402046),(2002,66450110),(2006,66437833),(2007,34426176153),(2008,17618274960543),(2009,13836141010056),(2011,5912387943879447048),(2012,28368792755),(2014,17625667169945),(2015,8918308121838754),(2016,49888921),(2017,66443477),(2018,34021169307),(2019,8918925657080994),(2020,23380216818244),(2021,1660426326808758280),(2022,115407),(2023,195405),(2024,8777841881485974),(2025,33200091796),(2026,13353360106118),(2028,17412108402321),(2030,8706511870202504),(2031,33479309520),(2032,14663329325702),(2033,9023445014760073),(2034,67204783),(2035,33080048827),(2036,5588619561984085017),(2038,25144671886),(2040,28506688137),(2041,41756302),(2042,1071859813390835029012),(2044,3026854291336740506632),(2045,65877140),(2046,33481142456),(2047,17137237848226),(2048,3500503713500958852),(2049,115345),(2050,59095241),(2051,115401),(2052,67224265),(2053,59091525),(2056,4406374609231892),(2058,14663329332881),(2059,3521810378530820),(2060,115408),(2061,66437840),(2064,13767020716169),(2066,31595798214),(2067,8811239537975428),(2068,33619040977),(2069,17625667178168),(2070,4620462897025347720),(2071,34424323259),(2072,34424321695),(2073,7047339143139972),(2074,33616916127),(2075,7050432593597062),(2076,24744125599),(2077,32941109914),(2078,7516516383606217261),(2079,48053902),(2080,33201667738),(2081,109210),(2082,23123271300),(2084,24206461151824),(2085,109215),(2086,4403828865601927213),(2087,59871429),(2088,56732355),(2089,59091656),(2090,25949191833),(2091,33470902431),(2092,64334021),(2093,4548370807283344532),(2094,34425137336),(2096,4548370188808046740),(2098,41759374),(2099,2180469699157761759817),(2100,65663726),(2101,34425402094),(2102,24736245905),(2103,33471153305),(2104,67224217),(2105,34425115319),(2110,17625666924728),(2111,27017947271),(2112,8530729728574626),(2113,1921997983236976035849),(2114,11687544348772369),(2115,34410428079),(2117,15968868846728),(2118,15143835360428),(2124,1755815654322231653519),(2125,34426180325),(2126,3500820990655270020),(2127,7047339142091398),(2129,44911248),(2132,65663663),(2133,128660),(2135,2310249386641485844),(2136,2236207379969595496098),(2137,62217387),(2138,34418833615),(2140,17417875035268),(2143,2310249382204698132),(2144,57767572),(2147,17623922335919),(2150,59081375),(2151,33472983702),(2153,67207870),(2156,12706508276239364),(2158,57753236),(2159,66403988),(2161,6836922120741510),(2162,14321487258247),(2163,15969947823752),(2164,25550470798),(2165,7472648280153224),(2166,4263986241247817),(2167,185125),(2168,16386294125710),(2169,17623378924208),(2170,14179603914374),(2171,6849983638758520891),(2172,6836920374334601),(2173,13353362465417),(2174,4620076009994681506),(2176,3176525669672703001),(2177,4619016485848831626),(2179,31863707274),(2181,1922197201079376878724),(2182,3898511326529268870),(2186,15971561345672),(2187,17623378911377),(2189,8809174196113030),(2190,31184733832),(2193,3735817413582200452),(2194,12393708110518857),(2195,6839052829270660),(2196,12393708110520397),(2197,28642742920),(2198,9023585142799522),(2201,67224277),(2202,16448965138603),(2203,8316592178887725),(2204,33213237383),(2205,67238636),(2208,9293624854711300),(2209,16655125669525),(2210,8601641915870372),(2211,4620005503276245136),(2212,32123738283),(2213,8174891812573229),(2214,55937177),(2215,8139638313653380),(2216,61180553),(2217,31455796395),(2218,1995748863673729880196),(2219,28630921873),(2220,8809174196113039),(2221,12393711870980176),(2222,12393711870976073),(2224,9024343484254936),(2225,31328406153),(2226,11979107934351),(2227,7472301448931359),(2229,3592179123232783),(2234,8178469260587184),(2236,16103487917711),(2238,7258857692533897),(2239,2003299475244469769),(2240,3842321375841801),(2242,156425),(2243,4440174804092930710),(2245,25166254494254),(2246,20217631100422),(2247,14177456430726),(2248,20218436406790),(2249,9292593391471620),(2251,15968868846756),(2252,4546426507119125),(2253,39489129999),(2254,24753937369160),(2256,57750675),(2257,3970004593532275844),(2258,20217230544393),(2259,26944623630352),(2261,20218436406793),(2263,7472856573456980),(2264,3912342493732356),(2270,8385998717784711),(2271,13237654558633497),(2272,1299467442984063494),(2273,10313970974198788),(2274,21043878585877),(2275,25010198699),(2276,35593931268),(2277,8390126319526055),(2278,29576481434),(2280,8881880740475004),(2281,8809174864835733),(2283,4042275354033824333),(2284,7895069050847313),(2285,62236869),(2286,45162631),(2287,8390129952855210),(2288,4041286886624345625),(2289,32123213455),(2293,8739145008595487),(2295,33471426201),(2296,29046966420),(2301,66422431),(2302,3537026258733922351),(2303,17415610668219),(2305,34410426541),(2306,45154860),(2307,193),(2308,34426181819),(2309,4259643996797229732),(2310,4088820294521361),(2313,34426181852),(2314,15419375165471),(2315,66422465),(2316,32794555028),(2319,59091651),(2323,49102478),(2324,2180468999736296249901),(2326,33730407566),(2327,127641),(2328,4548369845210663060),(2329,25953123993),(2330,109243),(2331,28640883332),(2332,103065),(2334,57767577),(2339,64583343),(2341,7083486392946823),(2342,4402421487757457456),(2343,2004973011832383542404),(2344,27829019272),(2345,12252776573075),(2347,6768202510049338),(2349,7261196016693777),(2350,13412679838374474),(2352,9022686946699288),(2353,4403828452479785005),(2355,7755020648412826),(2356,33749828770),(2357,34424347835),(2358,8175443316379783),(2359,34425109691),(2360,66431689),(2363,7085412151797905),(2364,27836112529),(2365,50689689),(2366,78481),(2367,4619934997631829154),(2368,66437839),(2370,9023579097749130),(2371,30256759483),(2372,2364937141269246810697),(2374,27824827537),(2375,15141412088976),(2376,22183744644),(2381,3848456388750652512813),(2388,34422227643),(2390,22994559108),(2391,34410428080),(2392,49903274),(2393,1182792796278001277466),(2395,66447585),(2398,129709),(2399,23130349700),(2400,14179604701327),(2402,50689711),(2403,12393708110519885),(2404,8177645701632135),(2405,17273598334602),(2406,34422226103),(2407,59091649),(2408,49888910),(2409,23801438340),(2410,5408123596130246189),(2411,8636142587293320),(2413,8313696806793753),(2415,17350658479828),(2416,15971962423431),(2417,14936870577318),(2418,64327877),(2419,17209452237973),(2420,4403828864796645421),(2421,11978433175174),(2422,31455795371),(2423,16655125669531),(2424,20217229233679),(2426,2198916836731160961162),(2427,115393),(2431,6132957785691273),(2434,17688741645454),(2436,50672273),(2437,3321064999489707656),(2438,3736100264967216262),(2439,30102568976),(2443,115353),(2444,17417875037828),(2445,32123737745),(2446,9023448242544785),(2447,2256065247200976952),(2449,12805221734031),(2450,6133578140294794),(2452,11689812225722413),(2453,59078292),(2455,58040009),(2456,17617329936031),(2457,4187445528637824164),(2458,16105367754383),(2459,16386830994574),(2460,45172368),(2461,51206288),(2463,18973426985476),(2465,13081444699286),(2466,39219120644),(2467,39222266389),(2468,13491067975685),(2469,7894512848642576),(2470,3908838472032271),(2471,4548369567645762094),(2472,8883534312603777),(2475,34425134270),(2476,17625668504248),(2477,4620001234596689965),(2478,49901215),(2479,13764334260870),(2480,65355417),(2481,13353363514513),(2482,5357938585176137),(2483,29577002650),(2487,7367090866818180),(2490,9293629689696774),(2492,61182149),(2493,2198916658883004014218),(2495,67224145),(2496,2290879283522041822745),(2499,3176526907431739439),(2500,2143972110662565957766),(2503,12805624387215),(2505,34422222495)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32943,get4 s32943 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32943 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7a6a208c9035351c34a0628d6235c815233e83c65dd8a4278592720d986ad182d1ea1c240175aa860a0059402376460b0058dda182800e11c8d467a58dda11d84466509c626d8808a956933a6e74d473768de2717a27611d99421119b620298cc63099c6233483be9a88a42934933a3dc9b9e2a09eda3408d46280888a165822e67f488b3168889351dc621119b6211d99424ce9b9e31680a6710896e26a8d3e17391e246c840e1b29c361a5879e1a48c5e0e2a645109cefe3be996287e84261078845346d4965268f8a5244667199902520ec83a9664cd729a8a6e31d906d250c15e2504c936e19b722899a5118ccaa251e460b376860a11d8015182cdda18280160038c260ef84721118631314ccd2617463305b8de227e983627b89fe325822e6a2886218c8cc260da4fa9348f722a28a820368c237f090163088c4f5e997aa5e7976e5e4a1da5e04c232ba966e304cf8a563460b18280160038dda309943e61483be3258632022a55a37898723308cc650f847214f85f230489ea78c96de5b696d65ba96ee61993ea5b84c1333088629a74bd7052a5212e7d8a66238a2660a4b5b7a19a3d288d4c252f8f8a52e460b182801525fc216447491b0d29e0d182c44637645eb6599a067318f2e6ef453f501855a1559a1d0ecdbe26609d263cb9a15039c516749401700380e600599420ec84f614f45a728891e114fc0763b2a57e08e8de10eccde203980166509c626b883b267f8dda61c845e7148b5a6d843b3039801665080b6003823a01d9c5e7189ae23028cd29b79c520eb90623fc85a63468f0a00580e6650800e01d823a02d8eca9b79c522199ae27178c0a7188cd2376853e2468c1e6d8a06633083b291b8dee39645630889d19005c01637844af4608d490c0c4562184143159a321005c0e60059b1e0c0998a0509a1e37698721179d0a6e083ae1589052428820a1834143039801666280b6003823a3b2815201d83026c783c637698722469d0a8198c963308cae12180720eb82e68388862416905240890a2182854a0508bd60158fce091826e6a041430f184f290485e9005c00e039814207e822e08e98d2640998615c85163348c0a473a02e3c3807201a998e65e801663a414300380e63b28142902a57e01d99021459985050c00e03984f60509b1a64084ae67985723049b162fc897e6c084562e74c131178b9f5159aa512bc0e605099026c68cd2003817e13d8eca376853e2469aa68198c5a159a0e2280896e1828d4644090b1050c4f603984ae0508dd92a4cc4a3169b7925fcc4a3a89305050d8722a4897e0509a1a7418b5b8cd95ce0eb41431598c5a61c81420eb9a0e2b4c20a8b5497f6dc897e67b4a9361c845e65e98d225fc3ae15c8e0112bc4ae13d800e3b28dda14f98726df9d061598e020eb462787783ad12bc4f600380e63b28dda61c853e12b8a9215285ce1898c5a05083ae25f9cee00090fa7aea321050ccd2050904d189db721899b6d12bd87233484f62d88b5e0d9a692443904e46084ae646848633083892a4d87205f8eca05483c62a4997a6dca5fe24680b6159a0664968fce86e4a933028cd213d83ae41390624608ff23468f0a12b984a05f8eca05483c6646a5fe24680b60cfa06607a836a85a9a42330a4669a88fcd14fc53e3764a4721b95a1288de521e2498b7469d2623b8bfe196e33a19691b90a3c8ea0a3497b7469d260bac8ee2ff82ea61d4943171a64923cc14242740e737680e637848db23388e69bc9d0522dc21e0809a111eec24609b430374d85166c740e70c083fe00380de12280e61ee9ae27179c620188c0a22da36267f48b71ee9c5e7188cd23b2822e95f88b6316854a177a35522de38e5c29d7d213cc5a4d3a355203c3c6782a5951eec7ba0ff880e686884e74d82027bea335203e40a1459b1e679888615982027be47bb3b2822e95f8022021880e25b8cc61ee480f902880e74d8886159907a212d102352480f1459b1e3348d1d1eeca0253a90bd039d87213d80e66b89c527179c62018910e3028866334905a41883b276690223fc8dee3c285a63078eba39686a6287884a69940e713d80e674d9b1a2218062573910d039c7ba6c78cd203947bb13d8a9118cdf8e458430300383021ee9aa661c9b0e0199b1e6b88eca18c845a6799b02028820222d47bb003830290287ba003a40a3b2845a18c880e2369c5e71081fe02880620bf80ee3088ffd236c0a2018a40a08085167319d3622dc57242b480f67f851668647bb6d885166df463305485c69428f01189c3ae41590f9169dc5e7189c663348f0e346430313d83026d89aa62a49b7d0c0c4f661c845a16983026b89b0e6c79b026798202019872202890a6400a3250c0c4f60c080627419c526838c0a18c430313d83ae417900a305806218980a207f80ee0c0876b0bf9c410c0cc160c0462701884f61894633080a02d189c94267f45eb280a6a293f45a70038eca14fc152171a50a1b944bb20388510edc5a633e8195) (ReplayFast.packedGroup 6 0x4cf83664098dd60c6966e249895e00281fe684442b0058642003801601683b618da40a36a8b52188864635b90fe10a820e9a5458f2e59d25160cb765b9457b02c981215e984915dc58267b857667d458316385826d551076409986142992d43eda0a6db857a6f550e7021a1bd2d4cb52746405b89d805942fe1364f04f7b6f59b0a1429cf1375d77a5df8f8a5e0405b0058642016808a005853a11a8dd608f8182052a676969801611a83be0038f7a10e84622e4a69e311ce6e8358ec28158c763114f7b1888015352ddca5d54d13295971a8354c9b3dca4d61394bef77284e63de405b005862201641930649b7d2e5db161429be1016c016190805924fce3658245a70da9fa64d1442b0a79a19016c00e005842a375823e42fa3ba99ca676902893e01685a6917a0d69ab903620f8b9611e8c9a8104b9739ba6ae8358e8a3758bee28090ba1128d4a2e4829e0648d1202a8b962fc888a74a4bef2c8935e98688be6588bee3448d4b74d9be6661933a6df4d132e4829e06480aa68b9d2a660933a6f84c0783e8435169c42a375823e8ee814a97581820cf80867fda0d5016d0be24f8016003a69e01685a674d9be61629a19169c93e003801642f805a9a7842a375823e2e4844e4158a2290281fe0a7d9e614299f5016e69e10a8dd608f8a228eea40a05290fe975818225b89e20cf970a9c9805a021807602390e60da8b0e2d78f725a390fa0a79b7e74d857e6f9429f3528c063458d120a784a66fa9ab62a485a634f50fb5de83a656050e710d8c6e7fd8f7142fc636005508f3519035415d92e662858a634500f15f9919161d00e1619b8215d9be9403dbd673d857e6db458716485866d54ff326a903e280493f005800e149815224f859e3b2dfca37be5963de493f10a8dd6065823e149a3ba969808601d8eca0238dee24f8bc21128436816932a2808a6a99b4ecb8e3834a0549e1249b9dca4cf879e387e5be1ae4def149a38e08fa3ba5c2a5d524fc762125442b191842a74d893e1909be618884523309b7e15fa69d24fe5a6021862214981527848e1d10ac6423b28dee3738a5218da40a99c8b523308cae3318c96288842a3dc8f7a24f8f6d3efdb76646820667b4ecb969808637b8e1e1678f79387c5268e3926e0d2847e330933e8304b932e49b826d5858a67b4def37b863699c4def3738a529344b9337b8b9215f9a1d37bdbea16599f5352db0e1429bd92d4dbde1429b1110ad7ba41589d627097c1064daa61429b55005c1920058b5290943b31748e91005c1923ed80160648d4a37a89ea27c89fe0ec9c5a0038d6235c818661f9c5e3fc8b56387809a8999c5237b9c6630e996210a4e1f3b28fbe0d286fa9334def3a58f0e37b93365f34def3a58f0e5ef4d4b0058d4a0644c1340e9941064c00e0058dee064470b1c2a0e635a491b0869941064c01635c8191066c20667f419378c83b261f800e3fc8016355a27635b8d629a8819237a900e4239c6630e86967b69962290819a98e8c12246808a05b9a8a08e87821a8849a0b5a49e1bd419b89d8a2235b81929a8900e716a69e30490be7108ea25e3819a38799fd42fc43e387a70d423dc5a7178e963c397a9403cd6e61f8ff23b28fbe054a2920d28efe05f817a8a3816a2cb83662db903604d8ade8aa419389da6a235b8d567178ff232b8d9a3319eda2909c56403819211d99420269c5225588e6415d7ae5ec8f8a5ed419389da69e7178eca3efa292818817e05e81ee7988a2267f9c52064819a2559635403cd9a7158cc632b8d6e7178ff271992ae3c3900e11c9c423a697d25ef89be5f7500f3b2879e3ef500308e84913fcc3be0f18ec93efceca33e97e50ece2760ec47771dd90353cbc18a2054edf0cf9035381c7aa45d43b300583b20038def37b8cc237a4def37b83be35b81863814def35b81863588d563b283c637b921a43c4def35ca29205e8d9a3eda28d324cc920b64d4763b9e19304c52e8a4439763b83951c2cd5a7de8d690ecde320058d460ec800d17ac6861a892ad0eccdee0ec823a7f143b335c8dee7a5a69e05ea2925f5809a1c2854e8fe8eba111843e0ec85ea23a8ea25da470b35b816e33d808a5f59e960618d560ef822e37a8c2611ca4d2111986e7b68a1693e870a2cb933e0d98c4e59b8c12564470b0cf834a77b87820318709172d2be1724def35b8d728518ede1109112153a69e2d5a0e27b18ded3b7e1463b78d6e35c8e1e0ec8f2e17a843e153a69e2d59ec6899897e0b6948a521948252598665264f2f3a8897e52f4e1f35b8d723874edf35b8d723668476111a14638788b651f854f3b799f615399ed1c2c6721c24edf15593bd3aed8d2155992d387c3e643f4def0f9a041351c0160038eca33e8d4635ca292957a41522dc8b665f82126344d6b1238c6a9994d473518b563b2815233e8d7235ba2929058cf63bf834a4d68b85356d82e1274d4b3669535351ceca0548cfa9a88d7235ba2929058cf605e8d463b28cfa35ca29290583c6)) (q (ReplayFast.packedGroup 6 0x68817a90285ca8a58e2e3a88ae9068c00a05681a2338a6b220442b368585566f841a335b8d723618c6a33893720f08d2a0ac9f7e0688a422858b328ed8d6a127902a1bd812a2b94b3331a8ce234445eb002815a363844209045839ac9655153c45609044c329a8a828b041a31308ec1056c15a35b8d720688d8217a8009068c00a0568d9235ca1661538b3236381a290293a643e8d7216041a32cc815a0028d86364849201d8d72859854e0688d8e4988d3243e911a4cca45e3264b330568d72002a16636392623588d6e3648ce20ef883a17a9826360846e153886244648fb26e89d25e241a3002815a3648d7285985ea089854e04a813243e81fa3638d865b9955223e839e06845eb36392623618d921248b3288e85ea12648fb5b688fa5b950fb056800a3618d928cb93d284541a36dd9d166849bde31581a1360c22644443b336081860f183b1423cb620d08b2d41cd58e1c6972141bdbda6978a266fb4e073da8e053dbdd1665f88ea73f4d1330c83be41c4c9b05c908d2bbc4fa6f6499f21b8872267499b306911d056c00a2668159291ca462bba6a2308cd12173a6ad2bbccee0f19eda896a4d678b415b002815a054907e7f28aed291c3c648a8d32186804e21c8a46173907d2e5c03684f4b932d8a3fd266c536056481f0549f09070dd0a3269d41056c15a26681c20028c320ef8e6e2e498361b4881d2e4e0d62c8807e11d846e9178b964daa066291499b26681c279a8cc2070499b070815a0028c320ef8e6e36d8dc2294881f33596c62e541c3070881e78c483b30c83be3489071070c15a0ef800a30c906e60d8a4220e881e08b82262e4814a3798472331911e9348cea3dc899a4798dd6070a69e3db90f9070c1c206e8c2141bc83a002815a400c08a3efc542822483b207985220e4f6f2dd89092e4cd2230c83be08b8b923794def022a631207c646207499b2668f6e22f906d311cb62813481f056800a3708466190862216190fa37b8c45056c15a2078fbe330900237950bf08e8de53efcfbe0569e313efc81e056800a60d883a08b82262cc88b53b3cb764e848b73798cc660d800a22d817a9028d363b38bda33a8ce68968f6e3dc4ecf4e98b765de890b5d989b25e248b760d800a34c92265a2a40a4e9967a2dd93ee4f189b24f7483b002854e17c91f69a7481f056883a47f815a20ea32e207815a4488839207c15a20e927200290be1248b3236c8a5222d814a3b38d26447881e8b248b71538d1a3ef88b66e79c624ce994120ec15a20e8cc2834a45e379849201d910e242a0668799111242cb2239b87be002854e61492ae4738ada24251cf04e8a0203089a9443c07617c92b68de814a819a1e6079483b20e815a00292ba9a78a22153910e473848601d911202da1e64b051cf47484923118db208790f920ec00a056883a17b884217c814a473848601da37a37981e627892c31d78139473c00a21092ba9a892c234b8d26288849236c911e4739c560858005447deda44752c34ae814a99c81828ee807607984922cc8db29348d363dc8a8281252bb34c922699ca6765a2483b17b884217c814a7f2883a122848e01da37a3258cc632b8db2079813a294814a01da1728a881828a68d2693f8be2396a289443c15a474800a1238db244390f947fccc21db848d42fcd3247fa40a99ca676009925a2d8a04e42fa32d3b3cece06051ff85c8ecf01d87521224b933259071056c646056474b77b9ec1161e69e4cc92d1056c00a3708a5236d815a1d88ecd056c74a05286360028dc2188864247f858643e815a2e48a220869f0a3114b9385c80861f3474b0028dc22948db618886361908b9247fa6ae295a0d24ab8ece4ae874a21152bb916a0d13b3ce6e125a6b23b3957a33552af39b8a722a1a2c231d933265851ff47fa69d49cc81a17b525b60f987e13e80b148ad68a48951ff99c92d147dd2264cc9689474db626e7857e71851cf37589d24e8453f14f970d472c45a21851c73a597a946edae26509c5246ba38140ed94267f9c427149c5a3a8903946bdc5223a9c593aeceba650419b22d819a650519325f8a213cbcf2e2de4b3f7de8b3e10d51772a29e75458da1a14099f5448c486218511f9348f7125fc97e5ad424b71488e6092511b35ca69d066c19a715497f25f81fe67f40ab2fc80aa3a8859668b40bb02e91f5153c54e9c3510f2dd822252e4def086a695326ca266a04bdf39b8c9904fc3b6954813e9548ded16ccbde21c930a29145ab16c85aa9ab510b6ef9cc61429b0143edb766f7857e747500f76c9df53f8c0ca3f949c727189d62709789271d75e2719765311d92e40399892e5c3be311495f4db903515edb1e1429be910ad97267940170328fe1002c0161908009003c00e74088ee65e405b2719771003c8e22399981002c42a005843a003842a005853a01683b60efa2763678daa11984621918622002a0ba30e857738a986d002c08a060815605283be99da3ba77ba69e288857615e90fa3daa04e) (ReplayFast.packedGroup 6 0x1d0c8ae1dc44271098cd51c0ce162d197521c0a1ed1cec2ae0b6470b060a04e0528a7e786403f00f80429af403f9af8b96008803e02d8d451bdcfc6564460f67c959117ac39a58b45cb0079245169d8ee76745875b494bd160da72587454f8f1a1d114fce627f444c382982d912ec33e9b343733ac9f9e235430350b95150accb460dc41a352f962e0e69591056cb5659a8b81055d4be5da89ce5df401723ba38661d400b00281a236482b2055815a16b80ca1918636975a72610d8bae31c8dc216b80168128d350acc00a068815a05585ae032864613041a3056815603283c200281a20ac83021178456218822601d814a360853e9a8a1e635b805681983423f385a50c0c2b2068815a05580ca0f0800a0c084ba052a5d687a853e9a88d6e9c986e610d8de62eb8bc231ba25a34da0520df8b0e05fa34514fc0ca130e5d605290e685c44bb0c084c2068815a05580ca12e430313081a2055815a002853e153814a08b83023798c1a22d43030328301153cd4e34b8f2e291453f08b8862116873a2de8de512ee5d61d484ba98544c3068815a055800a111808a3ef814a032822e37983032de901235b81f50acc1a205681560328cc20c084421158b3e0ac8ada0898d590c0c7623308156002849e0c09001107cce22064303330a0ba002a6b2055815a0f0822e15d8de50acd32a301400f0038f6d068c15605683c200285e2176830206884562148076052a6ae85ca6a20608d2e3a441a3056815617685e217183c200281a20ac841e116843e186a6a23df8e9229b8a8230b8c2a34b892a902a296130860e3a59769107c15605685e217681a20ac83020f0800a107849e3068db22948e91107c15a0f0800a30c841e9a88a41107c00a37b8155068c15a06881550c0c15a05585e20c0845a08b8de50c0c15a0558226072818617683c20028e9230c9a750acc15a05585da178a6ad068c5da216415705682b21138156107854e06883029a7853e8598009068c2b20568456110845e0688e6e1d2454f0ac815a1158442117815610781a20028d6a363854e0c08a229a78d6e1d0a16640d81362719c566f78556684454f05682b2117841e11084560688709055c15a0ac844e05683c200285ca0028d2a0ac815a11081a20f08c6a363899e7e38d32207807605543030ac8302056442b2eb854d0acc58210781a205683c200282b2114844a1db9852204863637086421618a221bd87be859984e3a8a3ba17a9056249880610a48131db985205682b211284520f0800a9ac86428359ffa2ca97e2109476f0ac8d9200246f768599820819d150acc58210781a2002a1660ac853e1bd897e34646f7107800a85982b214f985216081a205683c28358ce63bd8c9e206849e1db897e51f42b3107800a8598582068815a31a88123618d8e0668a223468eba0ac88621ce84360358986249a3fa23a94d21bd94d5204c15a31a800a33883c2363899e60946f73e294d9160c15a0f0800a4b481a20028d3299d815a0f0922a068800a34ca3ba99d8d2a107815a0f08c6a3619f7e7e3883a10d849e39f88d10acc2b2716441f188841d055cd3285ca40a055814e49691f9107c41e160854a068815a00286f6204a6a24468de67f283362cc84421158ed22bba40a8a58e2e3a89da12bbcd2e3498aed2ccc1a24644aef0f08426392481b30c854234d4813206a1a51bdc15a0f0800a35c85cb6149229130c5ca8a588ea1bd441f16081a205683c2002841e11084569aca0560c084c26148de61d28a8a778a66e2809e1a86790351d2dcd642e8d59130c4563b0841a0f08d8e2678e6a73590ba9af441f056841e16081a20f0800a35c84c237945eb30b808e297874a34d44c3614a1525958b2230b84c23fc4583068815a0f0800a114845e1608d8636c8cc2614819a48a8a21172c81265045830568452472454f2f08d3510ac42a74241a319181a110ada0e1629bd9068c15a0029372068854e1168de627e842a16084b617a85ca8599fca3b445cb902845610f845a07e83c214fa2961bd85ca3a28e969a7841a1838c2a34d9fc296f460f71993fe6c845eb068815a00293720f09229172c60e46190b21848c1267f45831d4854d10ac1a2056854e1168de627e845610f81fa00284f614d84b614f842a172454f068815a17a854e4dc815a0f0800a2bb849e30c858233ba16678a8d35160c00a05683c24dc81a21538aee1278de627e886216081fa30ca2ea40e89ee14f861242791822cca69e34d841a3338c8a7f08dd631383aa3e294fe4f54c8b742a3167404b3305683c248a8009160cc323e38d362f085812bbc00a36c8241242c90a27289b65d7481364b84fa64046f76c38aee714460f2fe8c8a31f88ea3129989153c1a2056854e17ac45e42f454f0028d2634b81a24dc815a0f08542447849d10ad0a64279e527a1842a0eb9d0a68399726f6442b6c7842a6ad41a3056800a363854e06845cb18399fe65080a246e41a30028d860568d7221885ea35a849e1d0812a))) (q (q (ReplayFast.packedGroup 6 0x3a183c20f2883e0b7871118fcefe566415b08a823e05645474d68b81078c54628d8019061cef2566417305c8019060cb5686e417b00c83c684e411f3bc84e5014c032420404f3139cf9010c17a006403321880322a9a43e4ea8aa621aa29a010803249f404300c811e2a9818621aa29a828a43e29ca51a1eb403300c811e2a9a43e013878500ccf2e006811e2a9886a8a6a0a22b0803201092aa4ac878e91a929d010c04e00c8aa68288ac229c8f2e0068aa621aa29a2dc839e18f80424b9404f8258aa5010c11e2a9818694692ea1e3a46a4b640332a9a0a221aa29a4b18a720618032014804e01083a64a1a51a0e792fd047cf86277811e0608aa6061886a21c886e5039cb64a1a29a21741833c281822a981e290fa6a1277c9de0614aa74b38862078818621c81829a88aa64ee93b24e6938a385924a46993812a9c1824ea48d7272a0cd060cf2e061803221c886e0139cb606047af1eb8785218e42e047a3f666a92e207881b24ec47af4f281e28f592f91e1c1e25029daa4bd411f3e181862d8a16a8fda42e061967a047475365488ea71e41e348c81e1193caa689241e31d481e219392a51d4cfb61d44757238999d1d4c64e49a864e4d0473f1479afd193ccde078863e1d6a0ad18fe42a4939e3e4a244bf40e93fa6ee850e72841e38f7803201381820788b561d982963ef41e307884be01380320608f2e04744bf00c80522f98c6a83241e34d281e1047d26a49793a9006c11e193863e12f801a1cf83a649492562bb473f193801a12f92924a38aed18fc01a1d4863e3e3464f006a4fa0a5a4f67a987561cf807606080464b584663e345cb3bf834a0f887c220b94b512fd416047c01a172a19a337a62e902811e543954a007953d047c5ca3eb917a8668cde047871621884be1c695d218f945912fe70257b411f1728fae804a59e04795de337a40a12f96b27cf95f112fc5ca3eb917a866a40a12f8fc257444bf17284be967811e385864e3eb8e3a29b8a662d5a40a0ae8e62769a17e1c0920609890c60da8b262ca8f723dd8cd61f886d61e187526f4464f1728b56943a19a337a40a5a195d6007967d172c01a1eba40a5b085ca41595e9172c64e09885ca51c90ce2e595464c793229029fb20ab9016419811e43082de2359671193c5ca51c931e4c88bae17294724338b96551931e4c8a40a76790c21f8943231b817601582d67ba967219382ba1c68e627909da531bc5ca51c931e4c88e1680a811d2e5cb96172c01a1728c6e55147af4c793223e89f621eb95e9172c5ca82a95e9172e40a17296c2415c01e5ab4c6f4c793220e695ea2bbcfaa7d845773e79d2e2958aee15d47af3e8875a17295467c4a3c1172c7ae1d68fa20a59ea62b888621198c6d047c11e5ae801a86685ca579411f41595e64c6931642282da79b9f06006811e893508b42283a6550508b006905682a95e5415c01a0e890560b645cb90296ba33785ca5af50574c681764c5a24e579839e984954140ed3fa13f851a70b50079ad90066d4850e6b55007141851e70b50030f1a1613fccff26a7858a6764ff3165857e6774fe314399dd39dce7663c850e59b4e0f057926e7848b2d35ece0e71041cb28d81528e384ee9658d7a78d41af07281ad3efc3e60b24f2f1d48f2d3e3cfaa2184f6f68e84f13dad8ce6308a2660c4f43045a5913cbcfaa9014f071af82561ac49d7275a2b9104cb3a1044b372ce8b364914ebb3139d313aacc4e72b4e7f3c599cd39ad9d666b8a2663d4e4b7b6a05d28ccaa228c4bbb01380360098046252927916cc94a3bf85b242d8ea916cc1860728bba16c4e2f0f283be1ac4e074f9904937bd1a652c40af0b7818a3a18d1a02b4d5b0f986b9353c9fa3784d2b1d886bd1c1c8221c1454f20c854d1c1c3564759f3a19aa13119cc6721c14d1b2ec83fa34ba415344d446734454f260854e6ff4cd71748e0532dcf9248a4c9f020a6dd267c99e885453f1c6853d04fc52604f4c9b286908d308cf9e30844232fca3390b8c2e210844d73c184d518bc62e4f64c8b1718fe131cc23a089899e57842cb86082c931bc6c64d9432f3c1832d31ac1de0618f41002c00a71a4c4f3e18009214d2be2118851304c9ca52a461b3e48ee62548619047c11e4884c0743590052ebd0ce87145b716d85e63774a5329495952e5e4fa51c4aef1d88e4232d44278378f9e39b87622bb8a6233087823909ffa2908f6a1094aef3308aed2cfda6e71e8a267274b332a5a35d1f1c3ca0f187c64d54aff55887ee54c4aef1cb8e863e79d2e42e802e7fe908a38a8e42078986e109a0d5298cf9e74b4a530e994c1291d4c25e983a656549c75e996320e894c1148c4a63458522424909a436913e4548afe5b3495b27589d25d648d7398871a85740af20f8a6202b48d3210a082599413f054813d22dc0ea7e5485389a8bed20ed14244b481321e957d201c93a22b89b245c912e25647732a6932d1d0cb6a1d0476f38e8a72786822e54d474b2ad80ea2739ff1) (ReplayFast.packedGroup 6 0x803976a4eb81564be818202182622878a2e21e889a459913a9949dde05c978e35189ea85a81da2b586f69af80ea66840e3060826222d92fa2ac9f264568a0a80380e25d68fa67e6a62e404977256087425c540e380392fa22d8ab238580e20c1a41a21ea00e06080864be88b62ac8a1e2268fa67e6a62e4bd803e65e8f1666b43077e6975d038c1820988ab27c98c8e482916e3fd915a4318e162d18a9e282a00e2d589ba619893a5a4937e4dd937a7fa887e3e984ba98b90122158d0e5cb957e5c487e23b8871a0ae8e621b5a37e3b183061b78656194833a0384ab30cfa0860608262803833e49197623e99f9a234a62e4048ab25e196e2562971e5a780ea1c682ba40c914922dc8b605898ba5e748b74bea00e2a7930605897827e6a62e2d0887a5e488b65655307058976d4bed2fa05894c14becb5678794be80394aa0cf92fa4bfe0860b652fb52b98667e694b14bdd75e03a95854bbd42663f52eb02c92ea13f850e62052eb61f850262752bb4ae994524fc1fa24f8e3659252e777c955a54452e303680554b6e582430510b44292da6ac851e6f252db141850e6c14f1b77487ca92b4e7f39f983a610851a60f4e7f39f8512147988139fd89e145987d386ce1a3c68e7e6754f1b3c48f1a67452d347f927e97a52c74b19c894b3c2a60a180554b0d2ce4b492c263f52d3145851a64052cf654991214499854b1c51e6bb52c314799414afc5126cc52bb14499054acc5126cb527b30c9279430c14a03280550f4c0a60f488850d6c35a1f0496b3258969318cc6243052af0b694aa21e94ad4aacbe693552a727ba20d266cd8636b89994a7c0ca8864c138eb89d2304529b0b696260e8979509ac26a5de5293360831d399dec230b8d351b7ce6631586dd4a3cf8a06c528b0978055281cbf2281528733e84ed446d2864469c6e13f9bf5446c51a446528773c9bd61409c4d488d2226ff527f33e84e949ecc26377527331d89dd49bc6aa1a59ee949ac69e1a19ee92fecbfa23a9429448cf86863a69d134c4d2169c17e16944f713d9121498c4f64f8525f13da5d9047c4f6047470b13d8709153c4f6153500313d96f5172c4f61724e0f13d8e0d072c4f6072401b40080190fac3ea0064bbb2ee80193cbcf2e0064d5b35680191c1c4f61c1442b13d8429496c4f68224d1b3468019214c4f62144e0713d8e0502bc0ae0064bef13d8bed495c4f68ee4c4713d8c452f7c4f62f7481f13d881d3b2c4f63b2480f13d880d135c4d600652535728019493e432006423308c801941fc4f641f523313da38d48ac4f69c74a1313d8a111f7c4f61f7438b0e28019419d06600650ff13d90fd489c4f6947522313da661486c4f696544e713d84e5483c4f699151ff13d926d47ec4f699c51f713da1192d3cb4e00651eb13d939d479c4f695f51d713da291474c4f68bc51cf13da3c5472c4f688151bb13d98793c0c4f63c04fdb13d8fd90f7c4f60f7519313d9e4d45ec4f6784454315080190fdc3f6006452f14b801914ec53a006453714d801905fc17e006453314c8019149c52600644cf1338019132c4ca00643e70f98019138c4f61384d27349801918dc6360064d3713d8d3513bc4f613b44eb13d84e934bcd2e00643fb0fe80191edc4f61ed44c71318019134c4d200651730f283be0a587661ab45231f2860214851533139cd1453c07602199860bc9a7d450c85686f513f0b190e9014c76601443530d4805544bc0b244b84fe13e983d44bd87e141983941bd92a05481e123de49a41b850223d9d05448c086813511f7318e9e749511b1439ba1444d11a4449c91446c4fe1469c19444c50e6eb4b5b7b28b59443cc4e74f50fb0d9a5cd43ddd1a6c4851671550e70be90db8e480f5435cfaa3cba5529628d5613a50c333e89dd00cc03293b50bf00ca6c542cc03280a42ab00c82a9400c032400509f00ca245392c0323924cb300c8cb1109c03210940af00c80ad426c0324a6499b00c899932dc03232d480f00c880d182c0321824d4700c8d450e5c0320e5509300c9655423c032609508b00c9645420c03243d423300c8231290c0322904e9300c8e91419c032737505700ca1f1393c032393504700c98ed296c032296503b00c90451b4c0321b4501700c9fb13f3c03293f4fc300c9fa9384c03238440ff00c80fd3efc0327854faf00c920d3e8c03287d432700c8325362c0323624f8f00c914d32ac03232a485700c88553ddc0328004e8700ca4d115ac03215a4e3b00c91e90d6c0320d64d3300c9fc106ac03206a4cdf00ca101335c0327ff4c6f00c9a8931ac03283741b700c81b5301c0324864beb00c8fcd2f9c0327b64baf00c99612e5c03277b4aef00c9e092a9c03278349df00c8be9015c032015487321c9b461419c1921cc51e1439ac5039c8726c580e6716487321c85121479c9121cdb461469af121bc4fe63e486b1439ba5218db226d3851a6be45a700c85a5217d576571471f03b8c061c747af34c80191e1e57a0064713)) (q (ReplayFast.packedGroup 6 0x47ccefe486506f2d8906d218c862147851671951a30bf886543dd0f6589516b13c9dc256d50f78b39795423d24634595bd3e3ca76285927123ec8fa5de4f5767e89c53b7d1ce3774def1d88f9e3308d627b7908d174c5d20e54ca73608319301d09e35140d72a380d6886963a0c2406f0bc806d2c6c802587961a589924a58a48ab29b88aa2f94b072c185161469b1d2c1dd361449b490ecc3b23dc4a371888a351e3c90a09ac26a587473b0ef83c6078471b5cf83a2585456b43d92c614685126cf43332b28f0a52e926652b856a52f8a221ce83320b682aa3b7a0850cccaaa5278e622828e1649294aa0cc8b0a46994b226da63e1c6a4722194333860836a52883322c98ee29598ded15ad4ae52e926639b8a4a31a82da40d878e134856a52887ca3e38f123c58b762c18c062c681724b3969a3294c074998c6a21997ee83494b234e8d623558f5630190f252a4b070cf8e6e499836a05c8b065a68056329cca652a4f8f499856a0cf8a4a0b68f9e39b94ae52e8f8e0da81722c18b0e01597ee32992ae3048a027594acb52e92663138aca52f8a4a0b68f9e31a886652b8f8e6a182f61d891513e3cf9e39b82623ec94aa43c86a642e4acb3e394a23c2873a5278e6231394ba2b2886640d871a0cf87024bf4acb499916a2d78aca5a592f145acee25278e620b6870238582b21c5923e0c6916a04d92ae7e44f8f31394ba49984d291a90360b694ae385924a91c94a90aadece8a682aa9724aaf3f7903515ac04600e833e499856a0cf82860da9fe600a803a4998aae4db81e92abd4c252b8b5e0b694ba2c38aae52a97ee52f8a2247c4aaf0b48a1a2ab94be0cf8f8e1cea65e0da4f8f4998b623e34aaf39b9fa11c2cee61c2478f52b886640d802600892660cf878e15a94c11e3d4ba2ab82a60cf94ba0da8b0a05f854e34594a23b887ca3138f2a1e3923e52a91a2469a58e52c473b1ce82623a28a225308e167c98c8e48282962199036769833e437949d4bcc36a4c38b953e5cf969094fbb3ee8f45441c82e9584f4f022925932fccbe15e850e1479acd3bccef24864d134418d12147850664f4d7735d81de26947671d98f4d4bbe47a40d52e33018ec1498cc4e49852db2c28b0e1e492c9359cb223598bad4b2cbae4b28be63dc526374f8eba7449b8a8c09991489cc4e6c48dd26c9457b15e8cbd45bcb0a8ef51673738dd23b0515b2d8a412498495b256a3b144ec6425ea4a0741e918623a8a05430e62e3c64e9b27f8de937cc4e22a6850e4459c1e3a69c21303d2e62194a9b2a69e827398e967384a9b2a69d8a3a79d852a6cea23a69d8126ac80624accfa33881e11d6c75a7cc44d36ff883215384d1248c8560da486790394191f4de6e40d46d71cc814a048831a197c0b6015433b2a68a0a2d29ee61b5915a4e440b35c9871a56540930248a0e40940930f987d202483be29d8a6602c833a4baa146054892208b823a39c844624a433b29d8a660ce40b329d8a6602c833b11a846624a40b31f486921aa83be28580b262398a661f98862198c0e37c833a11d865e33784465fa98a2333984a4bc88850cec7d21a780b262286aa6298a7a5fd80920ef8b1a2c58a762c18a6624a891e625936208e84423638e9e1c2981226aa14617c833902cc7d290380920ef8b1a2c58a762c18a66331892a247936208e8442363870a26aa14602c85f213f9442603503305c8055248ca76299892211d891d3fdcbda34d4fe3249a3b626188ba34c4e3738d8fc121bd2ee144886d13ec4fa3fd8fe20bc886f21b98fd13ed03213e82f250744fb50984fa64b503369382f26404ff714485068804fe369284fe6914fd334d8cea339933d3decd362d79ec138dc10a02ecae602e493f24f8e365144f4f0a586bd3b2c29612a4ec76ce851e75e4e8f4868b2d39cca7e29d8a1a4b84d0f29a8a720364ab32ac8f790a7d9ea0a7851e3434b532d48e72143851e6b04e7370485066cf4d1363e850e6444d0f3f899e932fdc2674d85066d24c63215818121ce4c6143851e6b4458f21c858d311d4da34594c524cc9323a386d52fed00205144e733b8c3234d44e334494467308e96733416747f84e605984e12dac04600a86392b5c5126ae4ab32ac850e1419b292acdaba1479bf5047cb620478f4d28dd30a37648b705aa20e078487f0f092d920ec63634643eb18d83e916cc82e16c48078a981e11dcc0662fe474326c8e711bdc3c243046df0f18c61135cd26135418706198c9150c3be022854212d863a8ed8ac27c88cbe22e8b5e30c8d3633a8a0e3398b962cb46d72da880515dcc461eb423318d8231109c576109465735c8ec9194c9ba21e8772080883a7774633085877112ed16644e887a2d0a1090ced60653c944e06794950c1cb0e53341572ef83be2f68d3628d40e30388b563cb8fd25b29225038cb56787a00e4be80e25da830605597a90c1d77e3ee9f5e940a266564978e18c9799055cb5678780e20cf81568219799055cb5678780e25df8b4a) (ReplayFast.packedGroup 6 0x5e646070788efe6ff8c1a30aa22e181a0d239b90f23af8d8e2b886571e393a5181d04a3139bfe181820d193dbfe0788c2e30a93f640d875e3b246072ef864e8ab909a18181b22c6464f3bf834a1f0a5620788c2e30a912e4fd86061909049181c1e2306a29630b8c2a3a586066be85066ed464330b8c2a19d93f62ef8fc23068dba3d88e363f887fe09041ab3e1885a3e18a4230c8c263768d6e0228e9230e92c63d183fa06a86423d38c62430944245899fd190cc4e4448f1247141ab3e18e9a06a8c4e4448e96083460731384fe1449ad26af8dd640a8f124c045fb1ce8dda0788c264b2458b37c8a9a3a8850e44541274eb97a25df812605d85fa26b89b616245fb04993ae05d81aa40597aa5e8833e821979a5df860617ea091181d3ae04990165ea8f863138b6e5d085971f28041049d7a20cf977e821979a52f83a627495923faa0ca0a5902e5ea814a2c281263e18c4e3c58f12234969a5daa0fe46981e9049d4be0e995923fa97aa0a582c60cf977e274a0865e6a09216591963829132181817e04994fe99446078328296496924d165c33e821979a492976a16594be0e9913e56445970cfa0865e693ae05d81aa16585fb4658e2220c80423ac9741165ca964eba09296389ae162d78e94681c626742675ea97a27688aea4eb829601080325df976a345864e272887a467420f4eb83265e88b763139da24eb8aea8ab979a5ea8f163c4829600c8dd65a69769072c236010823a11d81e205b81ca4728d7237841cb330804211d823607881ca4c6804211d823639f81e233f8d0243e823a1ce822605b93161af95720418c9a34c9975072c04211d823636581e2089816e13a925e20b85f904fccfe96f90fa1af40530999619012d172014403f162803e3748da601291fa2da813e969925a32f8b520a7989a25c94b200f813e969925a0a7858a374820e2d4413f012803e1628dd237286220238076249813e48c8d122d4858e23b821a52a413f01280861af813e47e84d21d7903500fc58a3e1813e012803e218906e07285962d7854e1904597012813e07281e239f8596860873a0d988564bb45970d2815247c879e20b91ea0d986b9072c1e205491f239f919207290fa1ae8b6a204458b165858a078815239f9fca6fe91f249791922f486062da8681190dda24a68e163d5459716281e24758595162c58a0ed8622165c15245e91fe1659231181d0fa1ae45971ef8bee43e879e1ae458b0128f4604f803e4018a2231388723c4858a344821a2d48dce471858d162c47a120910a1638ea244e413f3e9a6fe2d58fa67b1a2667cf92560388fba012858a1888642975813e49186062d489ea165460705491e61ed80862e78f6a3c58605190cb5618886422d48b7e0548a661ed46430389256188a5d62d589ea36a893e0a7815247987b602197fa604981660697fe8cc982104fcb563e9804a49580e2345813e27aa31e162862236a859605487be1ed4597510829d162cb563e98b6a0788e7e05491e61ed80861ae86be4ca865504fcb5615a8b52631862205487b5012c04a479804a0548faa04f802a02186be1ae932a216413f0128faa04f404b01281e23ea900697b8c4e21c8f123d186423738b5201d8d122dd821a542404b19081e21888dce3678faa3d1a5ee4018c4e21c8f1218e8cbe2d481e20098046012814a114989a0a789725bf8ff2165858a1479b5d190c76619081e11d9cfaa04f815237691d6843928500fcd2a00f8cc237a8fca3308fb600f8766078815234a8dde47391d64a19fda1dd47673e7a0b900fcd2a1d886be3c1a0ba0218fc63f287669698b52442903600f8d1208691a100fce2e197803e6029e19059cb122c7834a0594d2b34a87624594d2b078815234a932f02186394cac6e21e788131a08bd213b43ab66d83aa0e788128b353275e5978626d92454c8c6361274e93188a18d197c076052865d392ccfa3924017018801537bca6e7ee4cf369b9a661479a492acc08e47949237a58b691fade96479475b3708dbe47b470f71184fe6f045ab84199090fecf869ab8e6e594870e93785aa0fe863626a43fb0ef83fa29045ab3e1870e7d18b2a2c3875a16aa39a335475b1c383be16a470f3e19f469ab8cf23648ded16acf867d1a6ae33ca4de4978fb63139f4a3e1a4de0788ab21d6896624885aa5d18f163c4a4c63908a4116ae4de7d289661f296321fb87ea5bb97263a485aa1cd8e421c349237d18b2a2c38921259d3561f293b51d5c7566669d4e23a9d591d5c75666588ee75447572398755055c3c60554963258896624e978621e975d16cc1524c684ea207925e08e80762f285b14c7cbca4b3531b207823608e8cfa1218ddd3a3d1923a34edf3b782414c5d0fa1ab530f62f851a623530782190254bfc4fe70152f3146850e69552c74bc92c54bec4fe64f52f769884fe69b52c782692c672752f3826851a13f9c294b1c50e6ed52af08985ce02d932549cc0ca9754863218a5d148fdd9e968854e2a291b9)))) (q (q (q (ReplayFast.packedGroup 6 0x59d262ff8c4a9a2905a41886be408918632088ce2389d060208c36228a06e05e8a1e0b9824609c40976c6807a69f806a77d821203d9986746801601d865e09183d27498bfe312a68a41690621af90224618c8223388e28199d060b98c362288a1e09c407b73180f6661809674982ea41383d203d998601e821202d845e05e9b7e091825672a86ca1209c5e0ca906a0a39e8a2e642eb0259d2603d99867b2845e6df9cc608482ea1a69caa0ee848271743d312081e10bace2e3c1865d025c21203d99867469b1a31e8bfe312828e418918631f8c82447809674e428f01e9b1a005925a0f5409723388e20259d0503ddb1a03d897a03d828e7179b1a1149b7e0ba83931499be50bac0622d6904e78040f7746828e71782ea03d8212168989e48a8d3a005815e47fa6f60d58e0e3f68bb21149b7e0299b1a0188f9a7418c16239847e73182fe43640f76c684526df80626f980f60bf847e73140f715fa35641d900a33680a603d80ee270884d0badb1a01889890a3cd3a17f8dde0a3821217f81e200582ea6df89421f787fa3c042eb6c69d1a087806223683d10a3c5fe0789b1a746821e08482ea74988d2746821e17f8d3a171828e15b9cf21718016250883e1b9428f74680163778cc62369481084db1a0e4821266180620a39c5e7469a1a08084ae0bf9cc62449b7e0f488ee2369d25244cd3a8e544af746897208080a215c80ee12b8ff90a3da1a0e49c5e08499860809b1a01880a207880160a382e603b8ffe41484162ac86276399d050a3da1a0e49c5e08499860809b1a01881e200588661898ab27418c160bf9cc624f83927179a1a084998600581e22ac9d060a3845a7494627717820215c8416414a34d105d8760eb9d2661c9d05084c3927179a1a08480be6df8c5a2b48076105421308480760e481e20549a1a717873a6c68016015892274986262888139189cbfe00588ce244a33a20786267414a231ce80766c681e2054805609182e62fa9a7e01aa68a01a92164164923371845e4439b7e2489455084c3920789c5e1ce9a1a6c68d3a7468dde0848152005881e8a88a2202fa69a6df4a237418c1601c80760058056091899e0b98bea3949a7d267c0763318139105c1e2054801618e4393686841666183921499be665c908646c844e26749cb1209d250e4c4166619a1a0e4844e7469b7e6178cce3369be618881950e4c4166619a1a6c680161209d261138bfe6df9256327839274144170379a1a66181fe6c6806234e89ca3748dca10549cb005910e98b8866443a01289982fe7cf9cc6741847e1129d261dc9b7d267e3366df493f8d89b7d09dc0a6159827516cce162d18af1155d536443441774d9d1a74988ee3128bfe50a8c826df91c2112900a3899cc50bbc09a4098dee105401719182ee0059d263318cae8279d061559d1a16c99862399b1a01c8cc20789c5e1ce81fa627824201091ce74d83d26df845a17180ca1f791d247f8d322e4813d16cc0160729d25005c6460bb8c7a005823a37785b201047231159b7d16cc1e20f785b2123401731e899e68686460bb81e20549b1a717873a07e9986124801624f83de27e9d360a39d06827a1d62ec8d3210684e9005cc7a2679a1a02882ee6c680621919c5e07e835e005905274690a227f87224438da274d499f19182ee078822608b8ede010455727f8dc644342ef010864671781fa2729d260bb9986089844268694766df42ef2729d2607e855674187720bb9b7d155c9ca191873a409809a27e8ac23d08d310bbc9ca749864671782ee27f822e4439a1a368899d0bbc0662729d2623a808a1919c5e07e8dde0f79be60bb9a1a1bd82d62de42ef15582ed285c0de74983fe315877278e849a741907a026918623386a23208bf674e49cb1119b7e11d99861919c5e07e84b274d8d967a5910d267c28e74d42ef184a30a0bb493f0189d1a7498dde23b8bfe50a83de6df48d31859b7d218c6ce4f3485b97b8faa443441f12f841e412457702191e64b3931e08e84a113dc6aa30a84f61e488d215d84f63488e4d15dc57630a86aa13d87922f6815647e8b620d88f3627b94f915dcc2a1aa84f61e48862021893e0f1904a4e9885a9038f3615d90d23b3485b24f8bda216493f30a86aa13d879221c8c2a13d89de38c8d351e4ca1644b83c633b89dd13dc42a3cf8f3602186aa30a87923638db224f84f676592a643e493f2f38bc229e8a1a44b8f8e054a29e8594793218893e218842a3cd879124fcd6237948631aa8c2a3ce886244b88d334d88733398cea43e486333b885b30a8d3520bcc4e36e8d8e36c823a7449c6a6888eba751828e66447ff0ef83251e5cd8e8788a011dddae613f8ad51d9d73e1e59731193ced21eb8d222d88ee63e4861a3d28d8e3648d623938f922d883be47e93a6381a0063b345470d88545141db42748850670546434738241181dbfe2ef860640d8c6a1934607078912e3bf834a1f0a5626ff8bbe1818f863e786428ab909a099cb1a06c8266) (ReplayFast.packedGroup 6 0x2e81e21ce97ca35b801a2a08e8239e8f6299b89de32ba28d006c15203090d635b8a5659d97ca935801a269a60a3718b0a2c5849212780d60348a8e860831691a8ae5035d0362faa181006cd6e05480c2935879e1e9920259d97ca29a8a8629d88be23080d6553849232b8dc64b489a203c8019030cd6e13c86f233fa66e2688a822308f7245a8dc6124849e1baa61902ec1e205497ca35b80762078f2e02e84f21bc8cfe99b8a6a2a08a76230916a43e813a1b182cd02ec1e21ce8d6e03b848637680ba1e7868a7f3a1822a08b0a98240bb0d28d6e29597ca0f880f63d88056030810e9828b1682180b903dc03a04e8bea92940ef1358efe4808d6e29587865f283ea2f992aa3e0879e1ac86ae76c8bc69998dc6269989a230827e04e409735b814a02586361ce81e203b80f6260a5fd03dd20203e863698580f612440fb3bfa2b220c894103dc4d63bf814a35b8c9632b8fce2f989de37196823e0a6f61e9879e03ccb0a81d991d03bc09618d81e23cb814a35b971a1bc80ee4a092729bd8492371895235240ef0258636078a66a2f086f25c6883a35b81da81a843635b81da49d8cce18d81e2308873a25b8016313800205f833e1e1909e227933e286a5be04f90fa1d7813a12480ee03c8dc60029d466648d1e6e240f365f9d1e6dd8d1e71540ef03b80f608780f207082d903dc24a6b840f30878d1e32440ef662991a640994265e895603c40970528d6e25b8016313800203b920e15e81e24018cd23748dca2d4858e3128d3e47891de10888ee0258d1103bc14a1539d7e18e407b159888901ccd721888de1005c0722d5a00a3e9a27698b80e27e68fb697b8b72000858677485823458b4a18d9c6a01e801e588961a194801501ee5ee038a62e3ed8b7201c830217a858501ce62e0388fb697b81a297b9f9a038a62e2d5a00a0008fa689d9dd21608d1618d8f0e01c94b252a89b222b807a452897634e8dda31e866e130407b2298eea611407397b9f9a038a62e2d5a00a0008fa689d9dd21608f0e01c9516561957e60791463238eea930407397b9f9a038a4b600080e23e9a2767e6a62e97b8b568029dd21608f0e26e839a58680ea01c8aba3e9a5ee3a49bfa31e960e7db912a8df407397b961a98b858251088fe005e26658940030058072038800274d885a7e68d7201e407f2d58f9501ec1ee5109a1901cd10e3ea910e01c800274d801662792663d98f5a73c807a7e094360dd9a1a01f8b623d480fe50d947e07b87ee2658b92528407f3d99f823d689c62b28b0235b81ed01ed26640d87d24508aca29140730009d3601f8072368910d01cc072717807a01f8072717873a0009d3626480ee060885608585e6360998503bc07e0009d3626480727178016052a2fa085998501fc0721589c5d01ec20a68640730009d3636a8da6155406b1598861000c06a01c807a6619c5e085800211c843e6df8566285407b6619c5e085801673182fe4c4886501cc0020f9800201c80163d3407301a8072000807a1109b7d01eda1a7179be61568cda31685de9784073000852e000806a71784767498c4a11b84427319b7e01c9a1a01e9d3a10191b67b2855e0ee9cf272a879e284407b000807e11d9d2611b9cc61109b7e01c9a1a05780b605e856631280161aa869672a9eea0c3a2fa41e896e21240731598c4a0008ba241a907a7a29186440840674e86aa69f869672a86ca09386622e98d4101ac00201a8016851406b6f98002022806a6618016118846a10e9cc62a49b7e0bf80a615f840a41d900a01c886603b80fa5ca80662339e9a741407300581fe686814a18e853901ac466000c07a078806a0848016627807200080f66df827205f86f509ccc8a26392720d386ee09c83667ba40f70008072084827666180f64a0427701e9c5e01a9b1a22195ce10540f701e807200082121ce9c5e03d9cf21598c5a078806a6c6801662780b61978d8225b898e09c8c9e0d99d067ba83ae1e7904e99a91823338d5103dc7e203d9986197834e4a0400301c807a0789c5e0849b1a15285c61739b7e73c97f271780f66618c5a157814273180021219d26380835d03dc2161854073084807a05281e27179b1a00580f674180720a385c66df881e661821609d914e18e428f6c6801608480f674180720789c5e483925697587fa3c0925a2079b7e4539986085827509cc15e0df87aa3db407b01e806a08486360058dd244389ea43f407b6c6807a661806201a8212005854a16b9b7e8d5906a414841618980f7023925901ec9ca084801601e814a025c07618e407b6c68bfe0f5904e1139b7e2d6839101ac0f6661806a11e80f6661806a1c8821203d998601a9c5e1219b1a74980760528016159875e81988ce18e855101ac21203d998673180b66c6801601e9a7e77d806a02582720a3a68e1e29d3a3059d06245a2c6020a06e28e817a0b083210a3c0f666182126c69a7e01a905a408a5b619787ba69f42730259b1a01e9a7e01a821203d998602d9d1a)) (q (ReplayFast.packedGroup 6 0x90394c11eee40e5e347b390395851eae40e5cd47a790396211e2e40e52c473f90397891cde40e5ce472390395891bce40e5e546eb90393951b9e40e5e446d790397a51b1e40e5e746bf90397a91a6e40e5e0467b903958119ce40e564466f903958d198e40e55946579039741194e40e5c1464f903973118be40e55b462b903973d189e40e4d5461b9038ae9185e40e5b945ff903955117de40e58b45eb9039629177e40e58945d3903961516be40e57d45a39039631162e40e5454587903884515fe40e5e8456f9039745158e40e5c8455f11d84861af8cc2121847665d86ad156c67a0d645579038965154e40e2ab453b191853a1ce8e8514ecdea3d68ddd14bd2ce0da4527313950513ce40e291412f04b8049138c81633e85d213c43d70f584d72498049134c13601243570d58822457448326a8d8635a44270f9849d0a8d50636e800d00bcbbe2f8802e38b9df691782a1104c6360f9834f41981e10b7c83e0b786361cb83e61278672420416320f8736335415b80180e1014c15a0108162055404b903834e120937a012976a014961a0e894aa4a383265db4053903975a903834e120805252a83a655f829a5d88402624a0ca79b804a5da84d2109a582104976e43f8785104e40e0d38482274972e5c48e623e28e16808837210482621c583e64b544d3903834e120805252a89d20e9957e0a6976262482c6012976a79b97123988aaa4de9e6623281d22fa8b625db8f8a385a2b610491961c5a07a0fa84c30f9a461014e40e0d3975a014950224240539039e6e4de8052405976d014e40e5d6937a42c9762012976a5c48e620d384823e28e16808841209887160bda0da55f404b903834e120937a014976e0128c6a1928a4a55f972e2cc83a652a95025d68426130859631344c3963921e465404b903834e120804a5864053903834e4de84c240e8051130e40e0d3848213484c252a44d3903937a40544c30e9a6c255f404b0e8805201294a90d3cfb6903a62e55f975a0d3961a5da894e3e18b560e68b8a27f94a90d3c0e290381824de834d12bccc21d883e64c841d38329e6686e81d22fa4483903976511fc2d683282961b5444f05f903110bc63e1344427903975d02ce40e02c441736b8db20e5440b71599422399c510f8c7627fe43d74e9a29623b886e003430b0d2a5dd013e40e10a804e00e912e0f0802a2e583d23c1845610d8b6a2ec8ce63388cea7b090fa4cfa4f22d58a5e1ae84fa40a825a18ba4fa2ba8ae60c283d608b86550f5e40e18b85f60908f6220b904a2178f8a8e843d34008c2a3de8145013d0021a083d613d8c2a05183d234d8ce2903814e2ca8b121ab83c20cf82aa013808e05d862a40d404f90386ae115912e0f086f61d180562be8a4e090815e2119d9236e804d0f5e40e40086821ae80861bd86b210a83c20a583d62778cae11583e200d92561288d4655c815e2118dba27f804f1dd804d0f8e40e02186f60f084363f0936e25780d23c6897d0f5d12e21c43d330a8fd205143bb49781e10ebc3ae17c8c7622fa31d0ebc8c610b8c750e5dd1266488e674843930cf83950dfcb964a2405b90388fa2748059014e40e01497650d7e40e109434f433832b05b92cd0c8d94207e9c5a0008dde71889fa08b809a67f9c52028806623aa1b210843177cfa09e2eca46a497430f0a78b5225c8cbd0becbbe3fd420f903820d0bad70a20c8e4a6ff42cf90390350adcb2a2c3902d0a3e40e8e84277903959509cc7f628c41db05e82fa08741a356a81a104fc13e068c1da06882726c941a3068996d076c00a0689ca1070c4e21628a9a07081da3a78df109cc516000421308480026978502699424b1f28afd087c21e4be9951087c50e1469925084d2f24bd41db1439c31070c58a7a0417b05e850e13f9c49068c51a1cf417b6e6851a6f2415f1f887b245f413f4128ed27f295a9043d04a3b48cee3068d3666f84f67bc40fb30a86b903ddc8213f9c0903cdc8e13f9c15034e5ee3e980d103bcef65be40d70518dfa37d8781034cfb67e680d23428b567b1a62e21980e22dc94ae52f94b250d858652a8aba0ad80d5034c0d22d59ec698b88660388b727e68fb600594ae53094be52c943616194aa2ae82b63c580d70359845034cb560348f95035c9b224e88ae2828b4221e8931034c0e27e681860348cb6186862253840d306180e235c864d030c73a3788dda3378a0102ecf9e5aa40974cf8e59006c63600f801a0ed80b9006c63600f801a0058c4e4018da63748dca15e8b521638c4a0008cd243f829e25c985e34f91e2477842223388ee238a5ca344844e6dc401b0058c4e35b80965f2801a18d803e47e8b6a97280ba401829e3e48dd2372989a01d8b520008d12003820631140bb054819647f923245e81662ec8bd24cf8a560618e59006c0965f28d6e005873a078815202e80c24808efe0069fce7728a6e2a08e8239e89a6982a66e2778dc62c291fe56e83ea124868a88d8022395868e310401b0058096) (ReplayFast.packedGroup 6 0x1e9a9609499c501ec07a23a9a8e094c2f2183407b672807a648406f01b8252222a31a6559c7e2819c99094d91623a9b6501bdc9670e994e69a9c7601b9c9107dc1c622281db6629d0a23a9d29071d91a6dc88ea6de41930d283420cf8b2a2c9873a07883ee0fc93122e5819206881ba106849a1a186a2600991e17c8d0606ba2720eb89dd064c73a2e5809e0d8821207883420d184721118e7607d86c238e825207e8d8a07180ce000824234382e2243a3e22a081924b19f8a07642532c78b2a2c48745092dc5221a9c7907dcb1e2ca873a2e5834a0d0833e2c481ba1d181e2111873a06b8bca36685f106ec5862289119068c72e93640cf0ef816e05d80ce06b81ba0d0852e03381a217985ce0ef81ba05d81ae089822e014816e0108b622d5836645b81f60df85e60ef927a19f868625a89dd07dcb0e17385e60ef81ae089822e2a282c23dc8f8616d86d211c861a39d81b20e39531068c3be033817606b834201081a22a28252096836a7ca8b0e07d91ba35c85ed07dc5e23e041a30ef80ce06e8d3205d81ae0d0822608b805205b8042068837e0da8b622d582ed068c3be03381ba0ca40cf089822e014816e01081f603380c603281a209283620f0a3a648c830d0f0d17a0c3d11a1a4869e1bf815d092e1560929eb27bca46a99582ef1a18696409831a09a828e34598f21ec872219b89b66a4424b48c821244688a248ba68611c86a20bb87da09242ef0bb800f249800e012424b08782f2092862d068c042014816e07d80c603281a200e822608b83be0c38efe209a46a0f091fe46a927e13a8bd215e849a13d836643e854602487be3e1835e099457b089822e01084723b744f71ada0b63ad8bdd0f0c34a1f086921a1a65639d831a09d838f19b867a26287b10c3c04201480c603281a2033889e48c85864ba8a8e06480424b186c2032809e08981fa48b872e9718692317821239d90260718002076c8f642341c7087817a017871d068cb6203c889e161a4263d787da064c6968c340f343b86aa7bc40b327e8049014c33e0109f06153923202c83c20ef80f2014855605582fa1f48002064823e08a829e0e38f6615e830e3349859014c0f202c80522f683be7c1833e0108b620718f9206841c73b9854e51b8a7e39794f903cc0b20148bda010854e0cf816e3e18c4e54085562518b621f38ee689d8f4a2cb84f629f946d02cc0427c1854e48c816e05d8d4631b81c608a901603c8f861db8c4e02c93a62dd87661f286d502cd0ce05b804240580f23e1876e313854e4b38176351822a31c90be7c192320cf90de49b926a0c681da20692c682e817a3c480b204941db433816e010901603c8f861db8c4e15392ce31c90be49a831a34c902605d8d4608a81c631b9f0648c833e437836e2ec8bc2355909240a8126231878a23480b21c340f307680f11fdcc9627741db42f80427c1854e48c90ce34c8c6e31c816e05d8d4608a87ee49a92ce0cf90de1f78e7649b92c60c6902607688f61c847ef01081e236ba3b60f541db433816e4b38176351822a31c90be0109f0615392320cf90de49a831a1f7821207687e309d87ca18b47df010842a36ba71103cc16e05d8d4608a81c631c90be31b90ce34c80427c1854e48c876e12f81a28ed92ce49b902a012839603c80f625988e639a47d30ef83c60be90051e2cf863e28c4e17a87ca2db86291d3cace2e343537f983510ccc8ea01242db0788e7e47a40d303488620c941170458049034c9a21f887de0b687ee0348b7226d890a1e2833222c91a62c598d621942db1fb874e0b680d3034a61d0b6c8162aa87de3e2a2524658b720cc89a21f883da1fd8baa0b69f2e219474f3eda61e26887e221987d2269874e1fe47d326987fa3ed82961f449a73ed87de1b08331268c7de26886c20348331169c33e0da8b0e20c863e1538bba16949a379b87f9265c8b201248670e78865264cace01240ff95b80fe16e498f7af804925ddbda6f788e6238992e6f8847636b8975262c9b6914497b0f1814a03285c6127865e4a083c64b382d61ab95c23f5497708d81e125ce00e012458307e858125bc6223cc43ab90383a9049e40e04949679039325099e40e09947679038765256e40e2564583903858103be40e03b496390390f5057e40e05740d790380d5181e40e181495f9038961254e40e2c6494f903895d1e3e40e1e3471b903871909ae40e09a47d390387d10cce40e0cc493f90389c524ce40e3c649239039dd1245e40e4484913903928d242e40e30447c790387c523fe40e2944853903885123ee40e4c0460f903860d0c0e40e0c048db9039071234e40e24248c79038dd5230e40e66c48bf9039a25200e40e20048a3903917d227e40e4554887903a69d1e0e40e1e041b390381b121ce40e476486f903938d218e40e499485f90392dd216e40e4e8485790392a1212e40e5c94847903961d20be40e5de48239039385205e40e52f47fb903949d1fde40e52847ef90394ad1f8e40e50d47df))) (q (q (ReplayFast.packedGroup 6 0x280123708db6261401312d800a2418902069400b00480668ed8a0e12d808e0248156050800a3318985002c01201984b627e8009050cc2e29788ba2e58e65024c01201984b6938a3b5019c066004809227f9e9636b800d024c0660048c4e0968091019c0d2019822102ac14a7e680e249581e5019c01236c8012034819a086804a002cdba27c8009004c0120198141004c06603492c2085806639f81e202a826e69982464b09ae201880d2097905a408827a70da67e03a801109ec0d21bb897e250a6ba3c0426f05480d20d9897e17187b5004dae20189a66097905a408845a0009ae2302806235e876a439801209b425f0008a3e6b8424700081e202a83de71880662ac9ae230292c2018821a19680e502ac0660788ab202a804a08692c26d881524cb80d201280ea69980a66b880620788002438904e4169eca408827a99f826e9269c360918c1e37f86de7188c5a8d5840e15285921b091aa89b40ab4b09b6202980026b8806201981e205488ce18e808669990e2417900a8a0409340a8049019c25e01998b602481e20978641024c066097873a022809240a902630fa2562b08cc63778f4205b8a5e2e58cf614e8b2d019c25e000804a02a808a026806610283961408c4e1fa806a64b40ab01292c215a80aa23ba6f2039425f27e89fe313825e078813e0c58065097c73a31b816e27f8c4e27e8002026806612f915a0a240ab4b080020b0840901adbda2399bdd019c04a07e800201a89fe7e6800e1028d9614580aa0199b0e076c0ce09040ab000990211180ce02a406b01281fa00081da3718d9610285161408976097806673f9d0a6c38cd211c844672e9b72159884e01a985e26c89be73b9a0e17396f1019c8e60199d1e15a84721119cbe6dd80a615990ad097d97a65f895693e805209a41db01281fa000873a003821a01b822e368851607682e2334831a10f8c6e01e825e66098d2312857223c8611097c04a0979cc2740a0864c482fe0ea8679097c8ea6839cba028857242b861201790a669e91de1aa840674342035fa988e23a9895071cef23d4419b07e819a7e680e2495a31e25f419b31381fa00382166648dba00092c2140808a479992d002c0d2313800a664813e0808f4e688401b1528dc200641430348f4e25f406f0668dd2368825e07e822e27e804a124809a07181da2a4806e05099428b598d101bcdd208b8da227e8492026804a27b89fe36e80021ce831a31b806d0c6c0020c88502081992d01bc73a124808a05b8e7205a806e0c6921a43e93121f381f50c6c0f20a2e4fa07d425f0668dd212480d20668dd20228bd625f421b46b9941081dbe223a9bd9050c0a60509c5a1dc9c51050c5661f58141066c1a60668492003809a4098ac23d0a23a34c419b069800e034819a023814a08185420ef8c3e377809a409a22a2b0892e6188a8622e83420a2a5820978a5a37f9309081c492069c6460038636069808e02695da798803d069c00e18d81a6409a3b682c803d069cac246f800e224888e283863647e863a2978bae7654017188871608a801619180d20c6800e0868da636f800218d8496409809a8958ac22338f420ca90fe02a81a60819a1d0cad97e6dd9d1e74584222fc91b68bf9eca6f7a3363f99a11086c0d231399920869d210c6c016313822a1c58dd23708daa3ae99926e2800275180a631584960c6842246d91c27b2900a8d2a6ea1b29a861a48ea90c6c8ce0268525005c64600541a7034820667b9a162fc81a6023a5a667d40ab646998a65f8c5263440173e99f9a98b8b560389ec601280aa005875a22540ab18881ee034822a00395060718dc236a800207680aa03a8c0e68588ea68340ab66080aa634422b08a8db63729e96005422b36d80023728d9e3738c4e7489d466649b8a334985e688822a3728c4e3739d2208680d10c3c30e18540c334b80c10c3c5fe0e785ad0bbc58622786090b8d2c203988ea6c342a300d814a0d4422308882a10b0c56a14588e66c342a32469c55088c222085997d096c4160a8425301e873a06841f709a8d160a341a302281520da863a0148b5e4098b562d881a238286a21a5831a63c826a0a38722162866e244867207d94f601241f7332903e87388ba0df41a3000808a054836a18e80522d58b5e2d881a21ad81f64c487620a387e218687ca6a68e161cd41f70da8b622d78b5606886b6022815218e8052409877a094a4fa409815218e826a07d83a9094d9a675c9cb20bc805e8e2901a99f41f711c815287389260df822e10fa495068c002022815218e805240986860c698f209a828e1f88722162866e1e7867619a9cda244866219c81a248483a9068dd560dd86ce68a86f66e3409f331804901ec3460d2806e02281661ce8b960d092862ca8b1e2c4874610681ae2f291763718f7101bc346022834a13b8bb24c481661ce8b961068cce0d09286027854a0cf8b2a2c78b12068849a204869e1a887621d181ae4328d0e970804a45d83b23e181f601b851a) (ReplayFast.packedGroup 6 0x2980a26a88f026784093078815239f86ae1d8810a93e809202e8bca27f805201840bb01481761ce8b960da8b560184093000873a08e810604c848615a8d320129fe203988e2065406301e81e20b3804239f816e1ce8176018849e1d8810a128857634c837e1aea5ae024406301e82ce01092c20788e7e05b873a07e80ce11680ba6da9c3e6bd80a6018811e69b82ae0d983624b380923a389e632e8ca21be95ba0cb8fbd047c2f2093901d042d1fe059923245e84ea8218b9243e8e1d033c1e21ce86b21ab848a30783660d892ce1068c6620382d902ec2ce010800214481e21169aaa02e830e98d85662c140bb0b3804200085121169aaa07882ce01081fa33184b20248b0691a8d5e497409300082ce09a81da010407b0b3873a0248fae04182ce01e9f86409826a010800a087816a1aa869e3d1817a3e182fe19b811e1c8407b1ce8fae00e804205b81921aa905601e87cd024c2ce05b804207d800202e80ce11c846e3b780f202440cf0b3804207d8002071a46a02e80ce8609f2a409826a07e810a11d92ae04c84420ea9d6a68a9c7a51d9b8d042c2ce409826a01081a61e683a9033c2ce05b80420a181ba06840bb07192ea0c185c9008c02207881f61a586861a480024b1817a317821240982f61c88b3e28992fd008c2ce05b873a05d8022059a08607d8002071879e19d8fc208181b2024c2ce02480ce47240231ce82ce05d81f600081c6136867601582ce0f2802200e81ae07d8002071834a821879e07e821a02e82020798b0a072823a04280be93c815d086c1f60009fca071420700d81f6000826a0b3a63613a8bb27b8820606583aa0248d4d081c6460b3420307d8002071867625282ce860868a3f091f618782cd079c26a00282ce7d981db7cf83aa06541b30b3834a821902609a83be06c836a08e8b0a2c390b63f0810a87283aa1e39d5d06cc2ce0a1816e06e41a30b386aa06482ae1a7826206882ce07d828e409866e162891218692121c8866e000826a01283aa3ec8f1275c41a30b381f6000828e1a786aa06880ba06c41c70a387ca1f881bf174839e18a41bb0ef90560b340bb02480f202e41b367482fe73a41a30008f863c48e1a0bf9ce5064cb623c881c5047c69e1aa82621838fb24848049033c07a821902609a89fa024811e07d828e0ea9d760338f121aa9d7103cc64627e823a08b816e27b89ae03c821e09a809a0128192098869e0ab817a0bf83aa1ec8722092851a1d0419308782120bc816a44187e105ac1921f340f309a809a02283be05a807a03c921a82181a21f381f60ea81a70949a8d068d0fa4b3841a39c40f301e826a026804a03c81f60a38b4a91a83aa257913622980ce0988a2e25840cf0ef80cd02ec09219180ba076847635c8ddd057c78e07d9b927229d7a51d9a3102ee4a211d896d024cf861918092057a166068923298d80f2377a46a02e8cc609941a302491fe1918e7e05b817648c826a0598b9213a917a1ed81f62ec933e297819640a83a9065c1966ba415f02491fe19189fa36e8dc6012815e0398e7e08e92322e492c20c581f623a8012065c5126cd415f3718dba27e8092191809a01291fe08e816e48c807a45e80f291a815e07d8011057c09a012851a065815e09a83aa75a419766983aa09a415f0f188ea4c390fa033c1a26a34093191809227e8dba371804a078911208e809a08788ea09284fe1469c05024cf8619180924e9826a3e4828e1f280ce19181e23a281b222f85ea91a860626d895234d92761e940cf3e78619024c3be05d816e3e186460658092110846e0418fa204c905634c8fae0da82d62c380ce1a58a6209940cf1ad835a06e82ee3358bf9024c196191824203384721cb8686199815e02485863d7834a1f040cf0ef817619180ce3f08b963eb82d60da87de2c381ba19d87c1033c64603281be1268dae03341970ef816e191869e0a192ce415957203281be1268dae0764143249804a3b1814214785a9050d29675740ab249804a63788ee23898d9024c756135406f93585863df40672a88271006c1f6010401710a82fa34d8cee2a940131d49c91003dc7223a9c85002c00a006801211a800e10e8462019801627c996672e8332730401b002801a367800a006801236a800d006c01a002801202a800e08f806a166844a06592322f091e6495808610d866a1ab401b002801202a800e08f806a006800a004800e0548622024806e4988b5627c87b6080804902ac00a114822901ac09202a80120028002344850a01a9bf23748002142800a0048d1201a9bf2372800d01acf86313814201a874e01241433138142066c9f20124143373820502adb1e0049b0e024814200299020008dce3729b1240189da2398c4e679804a27d80a9050c0126c38092640800a003858e26b88ea01289f24894093004800a3708db6003406710e846211a806e0244013023806647e92562e5930600440930059151004c08e019925a47980d20048d1207f829d019c6460024013)) (q (ReplayFast.packedGroup 6 0x2bdf3e23e92326e940a3014809331380ca00b80963e180a602b88c602480ba0288146244839e01aa2ae42686c68768049028c09600b8f86062811d024c09206280a1032c63e15540af0298032025cc4e033803e18d80e63e1885a0258d724fc8181025c0ce313803e00b86363468f8603980ae216833e00683e612080ca1238c963a18f7239e8be68a284123408095032cc4e033803e00b86d60f9862a3e180e618d80ae15888861f98d1a15f8e623c4833e00683fe032a0ca236806a2ae853e43192063ab8c7a9998bc68a2a08639640cb3e180ce0068c4e00f8636039802e02b83e612087be2168d1a290833e0e0a6164a7a08601480ca0c4a46102bdbfa02b40e70338c4e18a86d61f28636033862a0428f8600b86d631387ca006817e03b83e68a280d60b28b5e91884aa0e28e920fa40d703b82ae22080d6039410b03386d6313862a1f2804e033802e1b58c4e0b5862a0298f123c587ca216801a0e6806a11382967cb88c604486f29068049033c0ce3e1818a7f2801a21680a648883ea0ba40cf00b8f8606286d615882be3138f120db9fca0838e6203382ce15486f2042873e35b806e29b8a8a490410b0b3802e083802e91c88c60de8049033c02e3e1818a158836e0838e6221682be7f288861fc801a028873e06788c691aa4fa237879a042804900cc3a2034401b0068f8600c877a02987c64888231006c01a0db816500cc75e00c86d600688fd00cc16a31380ce18a87ca216801a3e1863600c8d72060d08a1ca8bb22ed80c100cc16a3138f1200b80ce216862a1f2817e05c9046231833e3c5801a00c838618d817e0cf885a0348f8682186f2906804a3318caa21f925105ecade01240cf00b80ce05a40a700b80a6168416b00681671d782cd029c0a617d415f0a5968e0ad878101ac02e09d866e3e28671006cc4e3e1801a0629e6e0108732071401b313801a01a86d6165862901ac0423e18c4e006802e0518f8a212856e01a93f200b8c4e0518f8a1d7828d01ac01a313864601a802e3e188861f98052161885206a8775051c6561f286bd006cf8600b8b6e006811f083802e3e18b6e313806a02880ba7f288863e28aaa21285a239882be1fc819e231810a012909a0a3410b22b8af502ec7a61b989121ee401b3e1802e313806a2db80a215f801a1cf40a37f2864635ba22e27b806e3788a828128999006c562398804200b88c615885ea0af8c4e191806a00ca46a1bc90aa012909a006a3b640a40931918d6e88b887227b8de23068d6500cc72e02e86463e1823a00c81ca37a403302e8f8608e810a3588d5601d80a21918c4e859811e041806a0248031047c0ba01480a2313846e3b4864622885861dd8041042c6461218de5028c0ba1918f8635c9fca089823a01c8de63b4845e02840bb11e875e02e82cd039ce9226a8dd902ec0ba00b80ca23f80cf3e28125032c0763e1885a4db81723518d8232aa06502ec02e0b384f2049836e1e240a73e285e9028c6223b6402f1d8802d024c34a3bf804247586061a187c101ac63e155804100bcf8639b90ba01a8cc200b406b3308f86024806a358a0d22ca8b0e06d941229c83860da80ca05292cd024cf8601a8d628348b2206d94123b08e4238a8e6e42e83fa024806e18885da28d8de61e5842a01040933e1806a35881b6504a45e10c82d63f082cd01acec239092e23559091018cbd23498a35013c042034403f1b587ca18a40332778aee15640230088bda2f08bd20d3402344181e23488ce633a892a2f68bc22ec879243e802298b8b560da803201a84fa1f8403301da37a2e540230788ce62ec8bc21e48cea43e9106008892a2f48bda00c868200f865e17c84561ab403f44180222f480321a081e23398bb22f0879233a90fa348892a01a86ba13e8bda1f882aa54e814500cc1e23398cea2ec8bc21e490fa4418d2224a8bda011802a0d0863a4cf805293c803e08b82264e9806a1fb81c641280322dd88d220b403f0788ce64418d22008892a17ca15201340232f48bc22ec8bda32c400339f81e2054800201780620088b6200f8e8e0cf93120b3403f078815239f80222d887b664a873a1378d7e393402302880920a58062000a46a54e968e00f8021028c092018800207883ba54e8ab28a6803f96f803d024c0624b0800a01780020348e7e0788152024921a46484f208590fa1f28cf20bc862d024c00201782ce07880924758981024c1e2000805e0b3882a48f4063000881e078405f000925607881521ce92ce0608b5698b8b7200080d20daa1822e5807600292c20858cf20bc87e264a915a38f8f860c0402307881520eea48e13a400339f81e2054a4fa014800204180220068b561ed89fe2f240230008e7e07881522d8992a1ed861e1a9868e017401b00680220184003014a4fa05d81e2054873a3f08b964b38fae0da805e2d5867600681c6000405f93e805207e873a1ab872e024805e0418fa23eb836a2d581f5017c1e200292c2146851e6b68cf2017811e) (ReplayFast.packedGroup 6 0x1084d5018e62e05682760e685a1010c06201041431d784d2109413b100809904be4ba3c741031318099039c6220469f9a058829e4b980ea34480cb01d816e00d816902ac02a0f4404b01284d612480aa409409b0328fb602640c326580ba66e409b195809a030812e1748102039412f79b8099030cf86006901217480c204b409b1948656398809a0ae80d615b8142040862a3e9815a7e685d219387aa007839a04e815647b8735050c972032410302683a6040412f0559535046c19a26340e7007864d032c09a18a83a603940c30e68099020c082032409b18b809a98b8629026c09a18b409702580c1026c09a2dc871a0a686260068fea11fa6c20a5856e19486562308e62193811a274817a98f87161e84103014839e17440e7026862e01481bd026e62e006862a013802a039810204b8146038809a04640e7013802a050813e0a5a62e18a801a54e800a039809a3dd8186046c73619388c2492410345c811a040828204f8055061c17a04b831d024c0924c440c302e8996030418331e8c0202541770cf902d05bc1fa9b2416b07e8639059c1fa07a416307e81ed034c24203440b302c80d102bc0ae034412f04b80d1057c22e034415727f80d1051c236034410704180d1050c176034413f05b80d1040c102034411b04680d1014c052034413b21e833904dc02a07d401700a801504cc02a07140f703d9d1104aca9e16c410f36b810d047c0260a8403f00a803d044ccc20f8410b1c4816103cc4e614c40e700a8555038c02a05540d700a8785033c02a1eb40cb2338899012c92e01240c3247804902ec9e201240af04c804902acac201240a722e8049028cada012409b8ab80d1025ccca012409304a80d1023c02a2d340870e6830101fc63637784e20784007001a1660f5402b00a8e1101ac01a04f406364d88e223b9931010dc0e70088e664e400f249804a01080620039949018c8e223b9945010c9260188049001c926012800a001804201a88e66538512643406b4af9c75001c926012800a001806a23b92b2003406b4ae8009001c8e223a8005018dc8665388e671d40436ce8512721402b1ff802a434801a3e4813d00ac646018815200a915a01f800a010863a851808e01a8dca050406b018815200a8dd2456402b018807e0548ed201a823e00a407f08d881d01ac0623b481523bc907e1679eb21668cee14a83b60f18b6201a8062054802a3b4406b0d2817639c9ef2095989a53e40631918062021a035018c01a024925a00680d202180420258dbe2d4806201f83ce119806a642809a07f80a9025c0d21419a360f3846607f9909024c086010808a1418dbe2d440873708b62374a42501fdc0e75e850e745406311a8b51010c06219180d225686460104063018807319180d101ac46a249a4e2409406307e80620cf8b620da80861c2406307e9f5a26b82ce331813679c8a8643a40477b48d59008c4ce008404380c804201f8d8e16e4043803a0a68038fb6038a62e7e6804201280d219e89221c887b219c84ba07c4043803804a3ed80e20349f9a00ec39a17d884616887a661985dd00cc03208581fe6804033638820a656402b4cb9ef1006c01a061801a384801a397802a3e1801a3b98b623d28e0a89d8d0a191880a0c983be0f1885a20886ea21b89b64e9969a02c402f18d83e6201402b1e1801b006802e049820d006c096006802a188803a00c86463e288fe8328296329403300e80963e2802e006803200a86463e18d6e23f82c60749e662328b0e2fa9fa63dc403b0258f8a00a864624f40332ef8be24038e2d00ac01a00b8f8600a9bfa7f2803200e83be38b80d677d403b00c802a3e19fca35c8c4e011806201c806a3be8f7229b8a8a00e924203c893100ec06201a802a35c8f862f0802e1528916011803a0fd84ce01085fa4b68b2600a902e253406b00b802a1528062245803a3e19fca6fe803203b87f5018c046018899a00c802a3e19fca6fe8c4e349847605781c5018c03a00c802a3e18d727f2809600b8c4e20680623be8f7229b8a8a0518f8a490828d011cf8600a803a7f29bfa00c80ee006802e8a28e5a03586ae0c2a08500ecf8600a9fca6fe803203b854a006802e00ea28a30a8c1e245403b00a854a00b8c2630c891500cc02a3e18d721ef9fca006802e0cf93f22109666567872a0cd8c8639e8e822c38b223be81ce075908a22a80323a381aa4b384aa17e40333e180c100ac02a0298092025804200c402b024801a3e18b6e00aa07200e8ef639e80ba3dc403b00a809201480d200e829601a403b006802e010a0b6034829a01a402b3e180922db802e00683ca028883e7dc80ae8a1868200e804600a82d2032406b02583a601a40cb0108d1a0cf83e6918954e2d7829a3db813a104899e2b0818d02ec3e612040af3bd8f8639e8f7200680922db80a220f848202483e5028c3ca3468a41024c02e22180a203486023e18092488809631381463e2856e12988c602b913e23f40af02b829a0e987e1))))) (q (q (ReplayFast.packedGroup 6 0xcfa086007802e19e8b3a001800227486722aa8b66466918a46580d609d88560058722808a5363858262008866239897523a9871631e86360f9848e127a46212a81e201d83ea13285c225e839100bc02e005829a0b1a0ca0078006000829605d8fea2c2814a1a686c662480324928e0a5d3816a493402f00b801604e8ee2624a45e007829a2cd82c6832800e00180020a581760498b0a00c89d64658e223c982b23ca8e0a4918d16493402f005813a624a45e3c2829a1f28296074802d00cc17a030929100bc75e130401f003801e19b402700480a1008de6e005401f005801e003857e008802605e9e59009c29a00386f2216882e832800200982620a4827e28b909e12e873d009c00e000857e008829a1bc885a20ba0ca0b1a1ba2d8811e04886d6619816a385873e90681de3429e6e03181f5008c29a00386f220b80061c5829686e80222d8817a1b5974a3989e6e15840231c5829a00386f2216882e7e082c68328006463a1ba02d8b0a2d8811e01d86d60df86e2158936e3988d825d280c1007e6c2005c01e003801691781f9005c0020e8802221782aa009802e4658c8e21185de917801617d402f0008846274885e001a0920aa85dd009c02a168800221189d22ce800691785f62aa8b664658e2281e8eb20758801005c1f2005402303585a1007c00e19b80020e88589003c0062dc815a2d5a62e0099fbe0c08b560099fbe000a62e0568b7200180862d580267ef815a17d8aba008801e2d580267ef815a2648abe00340232d580262e0401f009815a7e68006000801e008963625c89ce03a8fa647b99c258f80829444023008801f2d580267efa62e0569f9a2dc800654895a600795b1009e62e0568002160a62e0569f9a000814600b80020668026607815a5a785ae188a62e16280ea0018fc629285de18c887a6578726720402f000819a009981e056a62e1628ab60038abe00080ea79f85a22d2a0167e5402798b815a2dc800600980223ed8301009d14a449819a22ba62e0568002162874a3e9a26617740230e68001006c0020458d6e06f818a06781ce026401718d809e050400f21180021778b4221e84ba28a8e0a95b8801001c0060068f860038016033808e064873a3bb80fe00b40170069f9a00380062d581723e18b8629983e622d8016065819e2cb401700183e6005800e05f801a2d581723e18b862999e4a8999536046a62e00081c600880129188db20d881ea078402300183e60069f9a05680020058162003817e2d581723e18b8629c8a6e29a8a6654d872e00881e2363806d008cf860f181a606881ea3768b96121845a036401735c80060f9800e001817e0068b5605c8f86046a62e00080223768536005a37a05b401788e84a20054023001800e008801a3e195360568cae3258db21ce89de07880ee04040172e5a3420154013127848e02f816d003c636001c01a2d58f862e18a6654d811a98b815a7e68002032800a0018dce3708622003802602287b6039400f006a62e00a8f86792a2662d5816a05381520da80e61a786aa070803a19c40073e1801a2d5811a7928b8600a8006299a62e0008f121f281960da82a605a8036052816e00c80aa1aa805d001c01a0188003013800203e80ae002802a02480520a387ca06b4003000808a03e80ae024805201c9026001801600380b23688dc60578136258801201e8686010887a09a4043014800a04c813604a9d6e68a9f1e15c830d003c09202b80fa0008006409805201c80d204f804a377800e1758041012d02600a8cc202781fa0a3826a34588d625840170019026006805201c84be04d826a2589d7621e80b20808de217580d1001d026022801a002802a01c80e201480f207f80f609a896204c813e21e801602c82020278049000c0fa00680ae002802a024805201c806a0a387ca06b80020438dba8ed800502bc0ae03ec15680c40af00a8092014828e02b87ca01d809201c80e2041812a04f8017065802a01592ce059836a063801603c80f904ac0e2014800201e813e059805502bc02a02480520a38136014809209a80760068072038810602b8b96821896221e812a0d78619080c07202c804e00a813e00691ca107809e37941fb07e85e9038c0e201341ff36e8dae003410f043800107ec01a07e882d025c0a202541fb007857d03bdbfa03b41b70e685e9031c3e600b8bd296f81b5026c0c6026407f1de807d00bc77a00b403f1de803d07dc5a60264017005809904cc77a04c41ef0d5809903bc77a03b41eb1de8f6d079c42e02641db5708099075cfde02641d31de8839073cbba02641cb1c18099071c77a34641bf153809906ec64a02641b71dea28906cdbfe02641af91a809906ac3da02641a71de8ed1068c77a770419f3bf8099065c34a026416719d8099031de8e91380c60594043859927e377400f002800e13f8041064e41202641172608099029c0b6059404b02981161068049063c306026418b20c8099061cfee02641471ec839a1e94043) (ReplayFast.packedGroup 4 0x3b581ee1584033000800a00582e6032402f003802207e882e00a86d600180ba2658d7600b8eb206c91fe030402f000800e185860200881fa15f882e00a86d6345801a3828016001923648e918a4259da615881ca00fa5a9008c00e20b802a1b58d160068e0a0008a4a1bca41a0288111002c00e0058002008802e002803e0e681ba17a402f12b802300380221bc802782581f9008c00e07e857e20b80160b980d61b5802215888da0068e0a001801676992064318e624108876482974a0ae809e13589ae94d83e618d925212783fe1a3853e1b681861df8701008c00e07e81aa0b7803e002401b0038022005800206d800e00880261bc80d61b580160b98006298857e385802e185803279b801a15888da1f982ba3989da685f920609890c60114033035800e00886d620b8d1600986f200582e60019e6e06f8562236803e16f402f035800e00886d600986f2385882e005800620d8562769920a388802e3ac81e500bc00e008885a05f936d009c2ae2d7800e0088ac686e81f9008c0020e98015007c33e1f3855d004c00218d817e0f98011005c01e005800200b867a27480d609d80224ad810a06e85fe19887e6148817e18d83e633081121d88025008c016)) (q (ReplayFast.packedGroup 3 0xc8eea28c80ba098802e4828e2200d80d600789361b54037008817e05c802a003885a0768c0500bc00e15f800a216801a3828016001802d00cc00e216800a0068e0a0058006323920a00bdda600b856100ac00e000801606d800e008817e216936e003885a002802205f817200080a6351401f003882e1bc8b42008800a037885a0068e0a00582e600b856223682ba019826200783e600a402f0b5865e81f402b0cf802205f8172003885a01f81e5009ce460094023003882e0068e0a0058006000802a1b58b4a345802215f81fa00c802e016873e81e893a0dc920a04b9da6) (ReplayFast.packedGroup 2 0x80160e9801a003800600986f1001c00e002800607e400b0068a1e82c802a008800a037800e20b8e0a00582e6000818202587620044007003882e2d08016287802a0068e0a001857e))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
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
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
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
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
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
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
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
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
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
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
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
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  intro h16 h32 h70 h78 h84 h90 h94 h102 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32943 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 3 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z957 u20 20),(zp true [41,59] [32] 0 1 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1601,(zp false [6,20] [40] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk49.1.2.2.2.1,(zp false [20,33,51] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z172,(m.conC 5 (by decide)),Z172,Z172⟩,⟨Z1099,(zp true [7,41,61] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1864,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1864,Z1864⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z359,(m.conC 2 (by decide)),Z359,Z359⟩,⟨Z1204,(zp true [14,22,47] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨(R Z2097 u102 102),(zp false [6,23,57] [] 0 0 (by decide)),(R Z2097 u102 102),(R Z2097 u102 102)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R u16 Z584 16),(zp true [14,61] [32] 0 1 (by decide)),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1408,(zp true [22,47,59] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨(R u45 Z2312 45),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,bk109.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 14 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u84 Z1018 84),(zp true [7,14,38] [] 0 0 (by decide)),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u127 Z1618 127),(zp false [17,53] [40] 1 0 (by decide)),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨Z2574,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z2574,Z2574⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 38 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u70 Z1140 70),(zp true [11,21,41] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R Z2809 u56 56) u63 63),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R Z404 u80 80),(zb 61 5 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u120 (R u84 Z1245 84) 120),(zp true [14,38,47] [] 0 0 (by decide)),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨Z2202,(zp false [6,57,63] [] 0 0 (by decide)),Z2202,Z2202⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1446,(R (zp true [28,31,59] [] 0 0 (by decide)) u32 32),Z1446,Z1446⟩,⟨bk45.2.1.2.2.1,(zp false [17,39,63] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 20 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u84 Z1034 84),(zp true [7,22,35] [] 0 0 (by decide)),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1754,(zp false [23,53] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨(R (R Z2651 u20 20) u56 56),(zp false [23,33,63] [] 0 0 (by decide)),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),(zb 44 0 (by decide)),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1162,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u102 102),Z1162,Z1162⟩,⟨Z2021,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2021,Z2021⟩,⟨(R u127 Z2833 127),(zp false [51,53,57] [] 0 0 (by decide)),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R u90 Z488 90),(zp true [7,59] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1306,(zp true [21,28,47] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u127 bk107.2.2.2.2.2.2 127)⟩,⟨⟨Z767,(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),Z767,Z767⟩,⟨Z1468,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u102 102),Z1468,Z1468⟩,⟨(R (R Z2483 u80 80) u111 111),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,(R u127 (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) 127)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 24 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1068,(R (zp true [7,31,61] [] 0 0 (by decide)) u32 32),Z1068,Z1068⟩,⟨bk107.1.1.2.2.2.1,(zp false [33,63] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 (R u84 Z2672 84) 120),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨Z334,(zb 51 4 (by decide)),Z334,Z334⟩,⟨Z1185,(zp true [11,47,59] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z2056,(zp false [3,39,63] [] 0 0 (by decide)),Z2056,Z2056⟩,(R u120 (zu 55 1 [53,39,23] (by decide)) 120)⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,59] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1360,(zp true [21,47,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.2.1.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zl 59 1 [58,57,63,51,27] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [35,38] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1517 u94 94),(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,27,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zu 63 1 [61,47,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 4 3 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z962,(zp true [59,61] [32] 0 1 (by decide)),Z962,Z962⟩,⟨(R u127 Z1605 127),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨bk49.1.2.2.2.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z176,(zb 33 3 (by decide)),Z176,Z176⟩,⟨Z1106,(zp true [11,14,22] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1876,(zp false [3,17,53] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2744,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z2744,Z2744⟩⟩,⟨⟨Z363,(m.conC 8 (by decide)),Z363,Z363⟩,⟨(R (R (R Z1226 u20 20) u32 32) u56 56),(zp true [14,26,47] [] 0 0 (by decide)),(R (R (R Z1226 u20 20) u32 32) u56 56),(R (R (R Z1226 u20 20) u32 32) u56 56)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 57 0 [59,61,49] (by decide))⟩,⟨⟨Z606,(R (zp true [21,31] [32] 0 1 (by decide)) u32 32),Z606,Z606⟩,⟨Z1412,(R (zp true [26,31,35] [] 0 0 (by decide)) u32 32),Z1412,Z1412⟩,⟨bk109.1.2.2.1.2,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zu 61 0 [63,57,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 17 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u84 Z1022 84),(zp true [7,14,61] [] 0 0 (by decide)),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1673 u94 94),(zp false [20,24] [40] 1 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk49.2.1.2.1.1,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 38 5 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1150,(R (zp true [11,22,31] [] 0 0 (by decide)) u32 32),Z1150,Z1150⟩,⟨Z1949,(zp false [3,23,53] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R Z2813 u63 63),(zp false [30,33,51] [] 0 0 (by decide)),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,21] [16] 1 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1266,(zp true [21,22,26] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(R u90 (zu 57 1 [61,41,25] (by decide)) 90)⟩,⟨⟨bk109.1.1.1.1.2,(zp true [26,47] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (zp true [28,37,61] [] 0 0 (by decide)) u102 102),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨bk109.2.2.1.1.2,(zp false [17,53,63] [] 0 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 21 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u84 Z1038 84),(zp true [7,22,47] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1772,(R (zp false [29,51] [40] 0 0 (by decide)) u94 94),Z1772,Z1772⟩,⟨(R u120 Z2659 120),(zp false [23,51,53] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z308,(zb 47 0 (by decide)),Z308,Z308⟩,⟨Z1166,(R (zp true [11,31,59] [] 0 0 (by decide)) u32 32),Z1166,Z1166⟩,⟨Z2032,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z2032,Z2032⟩,(R u120 (zu 55 1 [54,53,23] (by decide)) 120)⟩,⟨⟨(R u78 Z496 78),(zp true [11,21] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1341 90),(R (zp true [21,31,38] [] 0 0 (by decide)) u32 32),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2242,(zp false [9,39,53] [] 0 0 (by decide)),Z2242,Z2242⟩,(zu 59 0 [58,51,27] (by decide))⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1477,(R (zp true [31,38,61] [] 0 0 (by decide)) u32 32),Z1477,Z1477⟩,⟨bk49.1.1.1.1.2.2,(zp false [18,39,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(R u127 (R u120 (zu 63 1 [62,61,55] (by decide)) 120) 127)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 27 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1076,(zp true [7,35,47] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1838,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1838,Z1838⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z341,(zb 53 2 (by decide)),Z341,Z341⟩,⟨Z1189,(zp true [14,21,26] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z2064,(zp false [3,53,63] [] 0 0 (by decide)),Z2064,Z2064⟩,(R u120 (zu 55 1 [63,39,23] (by decide)) 120)⟩,⟨⟨bk107.1.1.2.1.1,(zp true [14,26] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1371,(R (zp true [22,28,31] [] 0 0 (by decide)) u32 32),Z1371,Z1371⟩,⟨bk107.2.1.2.2.2.2,(zp false [17,20,57] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zl 59 1 [57,63,51,43,27] (by decide))⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R (R Z1541 u26 26) u32 32),(zp true [38,59,61] [] 0 0 (by decide)),(R (R Z1541 u26 26) u32 32),(R (R Z1541 u26 26) u32 32)⟩,⟨bk113.1.2.1.1.1,(zp false [20,27,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(R u120 (zu 63 1 [55,47,31] (by decide)) 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 9 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u84 Z970 84),(R (zp true [7,11,37] [] 0 0 (by decide)) u102 102),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1610,(zp false [6,63] [40] 1 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,51,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u84 Z181 84),(zb 35 1 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1119 u6 6),(zp true [11,14,38] [] 0 0 (by decide)),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1885,(zp false [3,18,53] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u120 Z2762 120),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u16 Z373 16),(m.conC 0 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z2174,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),Z2174,Z2174⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨(R Z614 u80 80),(zp true [21,47] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R Z1435 u20 20) u26 26) u32 32),(R (zp true [26,31,47] [] 0 0 (by decide)) u32 32),(R (R (R Z1435 u20 20) u26 26) u32 32),(R (R (R Z1435 u20 20) u26 26) u32 32)⟩,⟨bk109.1.2.1.2.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 17 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u84 Z1026 84),(zp true [7,21,35] [] 0 0 (by decide)),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1677 u80 80) u94 94),(zp false [20,33] [40] 1 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 41 2 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1154,(zp true [11,22,61] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R Z1966 u6 6),(zp false [3,24,39] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u127 (R u120 Z2818 120) 127),(zp false [33,39,57] [] 0 0 (by decide)),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z459,(zp true [7,28] [32] 0 1 (by decide)),Z459,Z459⟩,⟨(R Z1278 u26 26),(zp true [21,22,41] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2225 43),(zp false [9,20,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u127 (zu 62 1 [63,58,30] (by decide)) 127)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 23 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1042,(R (zp true [7,28,31] [] 0 0 (by decide)) u32 32),Z1042,Z1042⟩,⟨Z1781,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z1781,Z1781⟩,⟨(R u84 Z2664 84),(zp false [23,53,63] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z321,(zb 47 4 (by decide)),Z321,Z321⟩,⟨Z1177,(zp true [11,35,59] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨(R Z2046 u111 111),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u120 (zu 55 1 [54,63,39] (by decide)) 120)⟩,⟨⟨(R u90 Z501 90),(R (zp true [11,31] [16] 1 0 (by decide)) u32 32),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1348 90),(R (zp true [21,31,61] [] 0 0 (by decide)) u32 32),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk43.2.1.2.1.1,(zp false [17,18,23] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨(R u16 Z786 16),(R (zp true [31,47] [16] 1 0 (by decide)) u32 32),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1505,(R (zp true [31,47,59] [] 0 0 (by decide)) u32 32),Z1505,Z1505⟩,⟨bk49.1.1.2.1.2.2,(zp false [20,23,30] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(R u127 (zu 63 1 [62,59,31] (by decide)) 127)⟩⟩,⟨⟨⟨Z146,(zb 28 5 (by decide)),Z146,Z146⟩,⟨Z1089,(R (zp true [7,37,41] [] 0 0 (by decide)) u102 102),Z1089,Z1089⟩,⟨Z1849,(zp false [3,6,57] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.2.1.2.1,(zp false [27,51,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z347,(zb 54 2 (by decide)),Z347,Z347⟩,⟨Z1193,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1193,Z1193⟩,⟨(R u120 Z2081 120),(zp false [6,17,23] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u120 (zl 55 1 [54,53,63,39,23] (by decide)) 120)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1387,(R (zp true [22,31,41] [] 0 0 (by decide)) u32 32),Z1387,Z1387⟩,⟨bk107.2.2.1.1.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,bk45.2.2.2.1.1⟩,⟨⟨(R Z908 u26 26),(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1572,(zp false [20] [40,46] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 11 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z982,(zp true [7,14,21] [] 0 0 (by decide)),Z982,Z982⟩,⟨(R u127 Z1614 127),(zp false [9,63] [40] 1 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,57,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u84 Z186 84),(zb 37 1 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1128,(zp true [11,14,61] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1889,(zp false [3,20,33] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u120 Z2775 120),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z386,(m.conC 7 (by decide)),Z386,Z386⟩,⟨(R u84 Z1238 84),(R (zp true [14,31,61] [] 0 0 (by decide)) u32 32),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2178,(zp false [6,39,53] [] 0 0 (by decide)),Z2178,Z2178⟩,(R u90 (zu 57 1 [56,61,25] (by decide)) 90)⟩,⟨⟨Z618,(R (zp true [22,31] [16] 1 0 (by decide)) u32 32),Z618,Z618⟩,⟨(R u90 Z1442 90),(R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u102 102),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2329,(zp false [17,33,51] [] 0 0 (by decide)),Z2329,Z2329⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 18 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u84 Z1030 84),(zp true [7,21,47] [] 0 0 (by decide)),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [20,54] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.1.2.1,(zp false [23,33,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 42 0 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1158,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z1158,Z1158⟩,⟨Z2006,(zp false [3,27,57] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u127 (R u120 Z2822 120) 127),(zp false [33,53,57] [] 0 0 (by decide)),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R Z483 u26 26),(zp true [7,38] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1284 90),(zp true [21,26,47] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R u16 Z727 16),(zp true [28,61] [32] 0 1 (by decide)),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1458,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u32 32) u102 102),Z1458,Z1458⟩,⟨Z2435,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩,(R u127 (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) 127)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 23 5 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1063,(R (zp true [7,31,38] [] 0 0 (by decide)) u32 32),Z1063,Z1063⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2668,(zp false [24,33,53] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z330,(zb 48 5 (by decide)),Z330,Z330⟩,⟨Z1181,(zp true [11,38,59] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z2050,(zp false [3,39,51] [] 0 0 (by decide)),Z2050,Z2050⟩,(R u120 (zu 55 1 [53,51,39] (by decide)) 120)⟩,⟨⟨(R u90 Z505 90),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk43.2.1.1.2.2.2,(zp false [17,20,27] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [31,59] [32] 0 1 (by decide)) u32 32),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1513 u94 94),(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,23,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R u120 (zu 63 1 [61,59,55] (by decide)) 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 29 3 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1094,(zp true [7,38,59] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1858,(zp false [3,9,53] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.2.2.1.1,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z351,(zb 57 0 (by decide)),Z351,Z351⟩,⟨Z1197,(zp true [14,21,61] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨(R u120 Z2092 120),(zp false [6,18,53] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,bk49.2.2.2.1.1⟩,⟨⟨(R u16 Z576 16),(zp true [14,41] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1400,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z1400,Z1400⟩,⟨bk45.2.1.1.1.1,(zp false [17,23,51] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(zp true [38,47] [32] 0 1 (by decide)),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1589,(zp false [3,39] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 3 3 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R Z958 u20 20),(zp true [41,61] [32] 0 1 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u127 Z1602 127),(zp false [6,20] [40] 1 0 (by decide)),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨bk49.1.2.2.1.2.2,(zp false [20,33,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R u84 Z173 84),(m.conC 11 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1100,(zp true [7,47,59] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1866,(zp false [3,17,33] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2731,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z360,(zb 59 0 (by decide)),Z360,Z360⟩,⟨(R (R Z1222 u20 20) u32 32),(zp true [14,22,59] [] 0 0 (by decide)),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2102,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z2102,Z2102⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z589,(zp true [21,26] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1409,(R (zp true [26,28,31] [] 0 0 (by decide)) u32 32),Z1409,Z1409⟩,⟨bk109.1.2.2.2.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,bk109.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 14 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u84 Z1019 84),(zp true [7,14,41] [] 0 0 (by decide)),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1619,(zp false [18,20] [40] 1 0 (by decide)),Z1619,Z1619⟩,⟨Z2575,(zp false [23,27,39] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R Z218 u6 6),(zb 38 1 (by decide)),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R Z1143 u94 94),(zp true [11,21,47] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1939 u102 102),(zp false [3,23,33] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2810 u56 56),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z406,(m.conC 6 (by decide)),Z406,Z406⟩,⟨(R u120 (R u84 Z1246 84) 120),(zp true [14,38,59] [] 0 0 (by decide)),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨Z2203,(zp false [9,17,20] [] 0 0 (by decide)),Z2203,Z2203⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u84 Z1447 84),(R (zp true [28,31,61] [] 0 0 (by decide)) u32 32),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨bk45.2.1.2.2.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 20 2 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R u84 Z1035 84),(R (zp true [7,22,37] [] 0 0 (by decide)) u102 102),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1755,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1755,Z1755⟩,⟨(R Z2652 u20 20),(zp false [23,39,51] [] 0 0 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z300,(zb 44 1 (by decide)),Z300,Z300⟩,⟨Z1163,(R (zp true [11,31,38] [] 0 0 (by decide)) u32 32),Z1163,Z1163⟩,⟨Z2022,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2022,Z2022⟩,⟨(R u120 Z2867 120),(zp false [51,53,63] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [7,61] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1335 90),(zp true [21,28,59] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u127 bk107.2.2.2.2.2.1 127)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R (zp true [31,37] [16] 1 0 (by decide)) u32 32) u102 102),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1471,(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),Z1471,Z1471⟩,⟨(R (R Z2484 u80 80) u111 111),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,(m.sepC 63 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 26 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1070,(R (zp true [7,35,37] [] 0 0 (by decide)) u102 102),Z1070,Z1070⟩,⟨bk107.1.2.1.1.1,(zp false [39,53] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u120 (R u84 Z2673 84) 120),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨Z335,(zb 51 5 (by decide)),Z335,Z335⟩,⟨Z1186,(zp true [11,47,61] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2058,(zp false [3,51,53] [] 0 0 (by decide)),Z2058,Z2058⟩,(R u120 (zu 55 1 [51,63,39] (by decide)) 120)⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,61] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1361,(zp true [21,47,61] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.2.1.2.2.1.1,(zp false [17,20,51] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zl 59 1 [58,57,63,43,27] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [35,47] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1518,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),Z1518,Z1518⟩,⟨bk113.1.1.2.2.1,(zp false [20,27,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(R u120 (zu 63 1 [59,55,47] (by decide)) 120)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 6 4 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u84 Z967 84),(zp true [7,11,21] [] 0 0 (by decide)),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1606,(zp false [6,53] [40] 1 0 (by decide)),Z1606,Z1606⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,39,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u84 Z177 84),(zb 33 4 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1108,(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),Z1108,Z1108⟩,⟨Z1879,(zp false [3,18,23] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2754,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R u16 Z370 16),(zb 59 3 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R (R Z1227 u20 20) u32 32) u56 56),(R (zp true [14,28,31] [] 0 0 (by decide)) u32 32),(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R Z1227 u20 20) u32 32) u56 56)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨Z607,(zp true [21,41] [16] 1 0 (by decide)),Z607,Z607⟩,⟨Z1413,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u102 102),Z1413,Z1413⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zu 61 0 [63,53,29] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 17 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1023 84),(zp true [7,21,22] [] 0 0 (by decide)),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1674 u80 80) u94 94),(zp false [20,27] [40] 1 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 39 2 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1151,(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),Z1151,Z1151⟩,⟨Z1955,(zp false [3,23,54] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R u127 (R u120 Z2815 120) 127),(zp false [30,33,53] [] 0 0 (by decide)),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,21] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1267,(R (zp true [21,22,31] [] 0 0 (by decide)) u32 32),Z1267,Z1267⟩,⟨bk43.1.2.2.1.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u90 (zu 57 1 [49,41,25] (by decide)) 90)⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [28,31] [16] 1 0 (by decide)) u32 32),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u90 Z1451 90),(zp true [28,41,61] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 21 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u84 Z1039 84),(zp true [7,22,59] [] 0 0 (by decide)),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1778 u102 102),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 (R u84 Z2661 84) 120),(zp false [23,51,57] [] 0 0 (by decide)),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨Z309,(zb 47 1 (by decide)),Z309,Z309⟩,⟨Z1167,(R (zp true [11,31,61] [] 0 0 (by decide)) u32 32),Z1167,Z1167⟩,⟨Z2038,(zp false [3,30,33] [] 0 0 (by decide)),Z2038,Z2038⟩,(R u120 (zu 55 1 [54,51,63] (by decide)) 120)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [11,22] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1342 90),(R (zp true [21,31,41] [] 0 0 (by decide)) u32 32),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.2.1.2.1.2.2,(zp false [9,51,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨(R Z776 u111 111),(R (zp true [31,41] [16] 1 0 (by decide)) u32 32),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1489,(R (zp true [31,41,47] [] 0 0 (by decide)) u32 32),Z1489,Z1489⟩,⟨bk49.1.1.1.2.1,(zp false [18,53,54] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(R u127 (zu 63 1 [62,61,47] (by decide)) 127)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 27 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1077,(zp true [7,35,59] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1840,(zp false [3,6,30] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk49.2.1.2.2.2.2,(zp false [27,33,39] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z343,(zb 53 5 (by decide)),Z343,Z343⟩,⟨Z1190,(zp true [14,21,28] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2067,(zp false [3,57,63] [] 0 0 (by decide)),Z2067,Z2067⟩,(R u120 (zl 55 1 [54,53,51,63,39] (by decide)) 120)⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [14,26] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1383,(R (zp true [22,31,35] [] 0 0 (by decide)) u32 32),Z1383,Z1383⟩,⟨bk107.2.1.2.2.1.2,(zp false [17,20,63] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u32 32),(zp true [41,47,59] [] 0 0 (by decide)),(R (R (R Z1542 u14 14) u26 26) u32 32),(R (R (R Z1542 u14 14) u26 26) u32 32)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 9 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u84 Z971 84),(zp true [7,11,41] [] 0 0 (by decide)),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u127 Z1611 127),(zp false [9,20] [40] 1 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk113.1.2.1.2.2.1,(zp false [20,53,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z182,(zb 35 2 (by decide)),Z182,Z182⟩,⟨(R u70 Z1124 70),(zp true [11,14,41] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1886,(zp false [3,20,23] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u120 Z2764 120),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u70 Z380 70),(m.conC 1 (by decide)),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1235,(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),Z1235,Z1235⟩,⟨Z2175,(zp false [6,33,39] [] 0 0 (by decide)),Z2175,Z2175⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨Z615,(zp true [21,59] [32] 0 1 (by decide)),Z615,Z615⟩,⟨(R (R (R Z1439 u20 20) u26 26) u32 32),(R (zp true [26,31,61] [] 0 0 (by decide)) u32 32),(R (R (R Z1439 u20 20) u26 26) u32 32),(R (R (R Z1439 u20 20) u26 26) u32 32)⟩,⟨bk109.1.2.1.1.2,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 18 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u84 Z1027 84),(R (zp true [7,21,37] [] 0 0 (by decide)) u102 102),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [20,39] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.1.1,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 41 3 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1155,(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),Z1155,Z1155⟩,⟨(R Z1967 u6 6),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u120 Z2819 120),(zp false [33,39,63] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z463,(R (zp true [7,31] [16] 1 0 (by decide)) u32 32),Z463,Z463⟩,⟨(R Z1279 u26 26),(zp true [21,22,59] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk43.2.2.1.2.2.1⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [28,41] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u90 Z1455 90),(R (zp true [31,35,47] [] 0 0 (by decide)) u32 32),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [18,23,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(R u127 (zu 62 1 [63,54,30] (by decide)) 127)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 23 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1044,(zp true [7,28,41] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R Z1782 u102 102),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u120 Z2665 120),(zp false [23,57,63] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z325,(m.conC 10 (by decide)),Z325,Z325⟩,⟨Z1178,(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),Z1178,Z1178⟩,⟨(R Z2047 u111 111),(zp false [3,33,53] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u120 (zu 55 1 [54,63,23] (by decide)) 120)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [11,31] [32] 0 1 (by decide)) u32 32),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1349 90),(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨(R u16 Z795 16),(R (zp true [31,47] [32] 0 0 (by decide)) u32 32),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1506,(R (zp true [31,47,61] [] 0 0 (by decide)) u32 32),Z1506,Z1506⟩,⟨bk49.1.1.2.2.2.2,(zp false [20,23,33] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(R u127 (R u120 (zu 63 1 [62,55,47] (by decide)) 120) 127)⟩⟩,⟨⟨⟨Z152,(zb 29 0 (by decide)),Z152,Z152⟩,⟨Z1090,(R (zp true [7,37,47] [] 0 0 (by decide)) u102 102),Z1090,Z1090⟩,⟨Z1850,(zp false [3,9,20] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.2.1.1.2.2,(zp false [27,53,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z348,(m.conC 3 (by decide)),Z348,Z348⟩,⟨Z1194,(zp true [14,21,41] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2082,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2082,Z2082⟩,(R u120 (zl 55 1 [54,51,63,39,23] (by decide)) 120)⟩,⟨⟨Z565,(zp true [14,35] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1388,(R (zp true [22,31,47] [] 0 0 (by decide)) u32 32),Z1388,Z1388⟩,⟨Z2294,(zp false [17,23,30] [] 0 0 (by decide)),Z2294,Z2294⟩,(R u127 bk109.2.2.2.1.2.2 127)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1583,(zp false [3,20] [40] 1 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.1.1.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 11 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z988,(R (zp true [7,14,31] [] 0 0 (by decide)) u32 32),Z988,Z988⟩,⟨Z1615,(zp false [17,20] [40] 1 0 (by decide)),Z1615,Z1615⟩,⟨bk113.2.1.1.1.1,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u84 Z187 84),(zb 37 2 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u70 Z1131 70),(zp true [11,21,28] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1890,(zp false [3,20,39] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R Z2785 u102 102),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u70 Z391 70),(zb 61 2 (by decide)),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R (zp true [14,37,38] [] 0 0 (by decide)) u102 102),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2179,(zp false [6,39,63] [] 0 0 (by decide)),Z2179,Z2179⟩,(R u90 (zu 57 1 [56,41,25] (by decide)) 90)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [22,31] [32] 0 1 (by decide)) u32 32),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u90 Z1443 90),(R (zp true [28,31,38] [] 0 0 (by decide)) u32 32),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk45.2.2.1.1.2.1,(zp false [17,33,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zu 61 1 [60,57,53] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 18 4 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u84 Z1031 84),(zp true [7,21,59] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1731,(zp false [20,57] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨Z2626,(zp false [23,33,51] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zb 42 1 (by decide)),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1159,(zp true [11,28,47] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2017,(zp false [3,27,63] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u120 Z2823 120),(zp false [33,53,63] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [7,41] [16] 1 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1286 90),(zp true [21,26,59] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,27,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R u16 Z732 16),(R (zp true [31,35] [16] 0 0 (by decide)) u32 32),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u84 Z1459 84),(R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u102 102),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u16 Z2455 16),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u127 (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) 127)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 24 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1064,(R (zp true [7,31,41] [] 0 0 (by decide)) u32 32),Z1064,Z1064⟩,⟨bk107.1.1.2.2.1.2,(zp false [30,53] [40] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u84 Z2669 84),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z331,(zb 51 0 (by decide)),Z331,Z331⟩,⟨Z1182,(zp true [11,41,47] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z2051,(zp false [3,39,53] [] 0 0 (by decide)),Z2051,Z2051⟩,(R u120 (zu 55 1 [53,51,23] (by decide)) 120)⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,38] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [21,37,61] [] 0 0 (by decide)) u102 102),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [31,61] [16] 1 0 (by decide)) u32 32),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1514 u94 94),(R (zp true [35,37,61] [] 0 0 (by decide)) u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,23,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zu 63 1 [61,59,47] (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 30 0 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1095,(zp true [7,38,61] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1859,(zp false [3,9,63] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z352,(zb 57 1 (by decide)),Z352,Z352⟩,⟨Z1198,(R (zp true [14,22,31] [] 0 0 (by decide)) u32 32),Z1198,Z1198⟩,⟨Z2093,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2093,Z2093⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R u16 Z577 16),(zp true [14,47] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1403,(zp true [22,38,47] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk45.1.2.1.2.2.2,(zp false [17,23,53] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(R u127 bk109.2.2.2.2.2.2 127)⟩,⟨⟨(R u90 Z926 90),(zp true [38,59] [32] 0 1 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1593 u32 32),(zp false [3,39] [46] 0 0 (by decide)),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨bk49.1.2.2.1.1,(zp false [20,30,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(zb 3 4 (by decide)),bk1.1.1.1.1.1,bk1.1.1.1.1.1⟩,⟨(R Z959 u20 20),(zp true [47,59] [32] 0 1 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1603,(zp false [6,23] [40] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk49.1.2.2.1.2.1,(zp false [20,33,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z174,(zb 33 1 (by decide)),Z174,Z174⟩,⟨Z1102,(zp true [7,47,61] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1870,(zp false [3,17,39] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2734,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z361 16),(zb 59 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R (R (R Z1223 u20 20) u32 32) u56 56),(zp true [14,22,61] [] 0 0 (by decide)),(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R (R Z1223 u20 20) u32 32) u56 56)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z599,(zp true [21,28] [32] 0 1 (by decide)),Z599,Z599⟩,⟨Z1410,(zp true [26,28,59] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk109.1.2.2.2.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(m.sepC 61 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 15 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u84 Z1020 84),(zp true [7,14,47] [] 0 0 (by decide)),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1656,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1656,Z1656⟩,⟨bk49.2.1.2.1.2.1,(zp false [23,27,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 38 2 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1148,(zp true [11,21,59] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1944,(zp false [3,23,39] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨(R (R Z2811 u56 56) u63 63),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [7,11] [32] 0 1 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨(R u120 Z1247 120),(zp true [14,38,61] [] 0 0 (by decide)),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2204,(zp false [9,17,23] [] 0 0 (by decide)),Z2204,Z2204⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [26,38] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u84 Z1448 84),(zp true [28,35,61] [] 0 0 (by decide)),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨bk45.2.1.2.1.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 20 3 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R u84 Z1036 84),(zp true [7,22,38] [] 0 0 (by decide)),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1756,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z1756,Z1756⟩,⟨(R (R Z2653 u20 20) u56 56),(zp false [23,39,53] [] 0 0 (by decide)),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z302,(zb 44 4 (by decide)),Z302,Z302⟩,⟨Z1164,(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),Z1164,Z1164⟩,⟨Z2025,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2025,Z2025⟩,⟨(R u120 Z2868 120),(zp false [53,57,63] [] 0 0 (by decide)),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [11,14] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1336 90),(R (zp true [21,31,35] [] 0 0 (by decide)) u32 32),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,33,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (zp true [31,37] [32] 0 1 (by decide)) u32 32) u102 102),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1474,(R (zp true [31,38,47] [] 0 0 (by decide)) u32 32),Z1474,Z1474⟩,⟨(R (R Z2485 u80 80) u111 111),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,(zu 63 0 [61,59,47] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 26 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1071,(zp true [7,35,38] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1833,(zp false [53,57] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨(R u84 Z2674 84),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z336,(zb 53 0 (by decide)),Z336,Z336⟩,⟨Z1187,(zp true [11,59,61] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z2060,(zp false [3,53,54] [] 0 0 (by decide)),Z2060,Z2060⟩,(R u120 (zu 55 1 [51,63,23] (by decide)) 120)⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [14,21] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1362,(zp true [21,59,61] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.2.1.2.1.1,(zp false [17,20,53] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [35,47] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1528,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),Z1528,Z1528⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,27,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(R u120 (zu 63 1 [59,55,31] (by decide)) 120)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 9 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u84 Z968 84),(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u127 Z1607 127),(zp false [6,54] [40] 1 0 (by decide)),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨bk113.1.2.2.1.1,(zp false [20,51,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z178,(zb 33 5 (by decide)),Z178,Z178⟩,⟨Z1110,(zp true [11,14,35] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1882,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z1882,Z1882⟩,⟨(R Z2756 u56 56),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u16 Z371 16),(zb 59 4 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u84 Z1232 84),(R (zp true [14,31,35] [] 0 0 (by decide)) u32 32),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26)⟩,⟨⟨(R Z612 u80 80),(zp true [21,41] [32] 0 1 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1423,(R (zp true [26,31,38] [] 0 0 (by decide)) u32 32),Z1423,Z1423⟩,⟨bk109.1.2.2.1.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 61 0 [57,53,29] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 17 3 (by decide)),Z35,Z35⟩,⟨(R u84 Z1024 84),(zp true [7,21,26] [] 0 0 (by decide)),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1675 u80 80) u94 94),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 41 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1152,(zp true [11,22,38] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1964,(zp false [3,23,57] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u120 Z2816 120),(zp false [30,39,51] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,22] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1275 u26 26),(zp true [21,22,35] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk43.1.2.2.1.2.2,(zp false [9,20,27] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [28,31] [32] 0 1 (by decide)) u32 32),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u90 Z1452 90),(R (R (zp true [31,35,37] [] 0 0 (by decide)) u32 32) u102 102),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk109.2.1.2.2.2.1,(zp false [18,20,33] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(R u127 (zu 62 1 [63,60,54] (by decide)) 127)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 21 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u84 Z1040 84),(zp true [7,22,61] [] 0 0 (by decide)),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1779 u102 102),(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2662,(zp false [23,53,54] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z310,(zb 47 2 (by decide)),Z310,Z310⟩,⟨Z1175,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z1175,Z1175⟩,⟨(R Z2043 u111 111),(zp false [3,30,39] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u120 (zu 55 1 [54,51,39] (by decide)) 120)⟩,⟨⟨(R u78 Z498 78),(zp true [11,26] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1343 90),(R (zp true [21,31,47] [] 0 0 (by decide)) u32 32),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk43.2.1.2.1.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨(R u16 Z782 16),(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1490,(R (zp true [31,41,59] [] 0 0 (by decide)) u32 32),Z1490,Z1490⟩,⟨bk49.1.1.1.2.2.1,(zp false [20,23,27] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(R u127 (zu 63 1 [62,61,31] (by decide)) 127)⟩⟩,⟨⟨⟨Z139,(zb 28 0 (by decide)),Z139,Z139⟩,⟨Z1082,(zp true [7,35,61] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1841,(zp false [3,6,33] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk49.2.2.1.2.1,(zp false [27,33,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z344,(zb 54 0 (by decide)),Z344,Z344⟩,⟨Z1191,(R (zp true [14,21,31] [] 0 0 (by decide)) u32 32),Z1191,Z1191⟩,⟨(R Z2072 u56 56),(zp false [6,17,18] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u120 (zl 55 1 [54,53,51,63,23] (by decide)) 120)⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [14,28] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1384,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u102 102),Z1384,Z1384⟩,⟨bk107.2.1.1.2.2.2,(zp false [17,23,24] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,bk45.2.2.2.1.2.2⟩,⟨⟨(R Z906 u20 20),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [41,59,61] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 11 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z979,(zp true [7,11,47] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1612,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1612,Z1612⟩,⟨bk113.1.2.2.2.2.1,(zp false [20,53,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u84 Z184 84),(zb 35 3 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1125,(zp true [11,14,47] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1887,(zp false [3,20,27] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u120 Z2771 120),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u70 Z382 70),(zb 61 0 (by decide)),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u120 Z1236 120),(R (zp true [14,31,47] [] 0 0 (by decide)) u32 32),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2176,(zp false [6,33,53] [] 0 0 (by decide)),Z2176,Z2176⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90)⟩,⟨⟨(R Z616 u80 80),(zp true [21,61] [16] 1 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u90 Z1440 90),(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk109.2.1.2.1.1,(zp false [17,30,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 18 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u84 Z1028 84),(zp true [7,21,38] [] 0 0 (by decide)),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [20,51] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 41 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1156,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z1156,Z1156⟩,⟨(R Z1969 u6 6),(zp false [3,27,39] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u120 Z2820 120),(zp false [33,51,53] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z474,(R (zp true [7,31] [32] 0 1 (by decide)) u32 32),Z474,Z474⟩,⟨(R u90 Z1281 90),(R (zp true [21,26,31] [] 0 0 (by decide)) u32 32),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,23,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [28,47] [32] 0 1 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u84 Z1456 84),(R (zp true [31,35,59] [] 0 0 (by decide)) u32 32),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [18,23,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R u127 (zu 62 1 [60,54,30] (by decide)) 127)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 23 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1051,(R (zp true [7,31,35] [] 0 0 (by decide)) u32 32),Z1051,Z1051⟩,⟨Z1784,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z1784,Z1784⟩,⟨(R u120 Z2666 120),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z328,(zb 48 0 (by decide)),Z328,Z328⟩,⟨Z1179,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1179,Z1179⟩,⟨(R Z2048 u111 111),(zp false [3,33,57] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u120 (zu 55 1 [54,39,23] (by decide)) 120)⟩,⟨⟨(R u78 Z503 78),(zp true [11,35] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1353 90),(zp true [21,35,59] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk43.2.1.2.2.2.2,(zp false [17,18,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨(R (R u16 (R Z801 u14 14) 16) u32 32),(R (zp true [31,47] [32] 0 1 (by decide)) u32 32),(R (R u16 (R Z801 u14 14) 16) u32 32),(R (R u16 (R Z801 u14 14) 16) u32 32)⟩,⟨Z1507,(R (zp true [31,59,61] [] 0 0 (by decide)) u32 32),Z1507,Z1507⟩,⟨(R u49 Z2505 49),(zp false [20,23,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u127 (R u120 (zu 63 1 [62,55,31] (by decide)) 120) 127)⟩⟩,⟨⟨⟨Z159,(zb 29 1 (by decide)),Z159,Z159⟩,⟨Z1091,(zp true [7,38,41] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1853,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z1853,Z1853⟩,⟨bk113.2.2.1.1.2.1,(zp false [27,53,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z349,(zb 54 5 (by decide)),Z349,Z349⟩,⟨Z1195,(zp true [14,21,47] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨(R u120 Z2083 120),(zp false [6,17,53] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u120 (zl 55 1 [53,51,63,39,23] (by decide)) 120)⟩,⟨⟨Z568,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z568,Z568⟩,⟨Z1391,(R (zp true [22,31,59] [] 0 0 (by decide)) u32 32),Z1391,Z1391⟩,⟨bk45.1.2.2.2.2.2,(zp false [17,23,33] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R u84 Z922 84),(zp true [38,41] [32] 0 1 (by decide)),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1584,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1584,Z1584⟩,⟨(R u113 Z2521 113),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 14 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u84 Z1016 84),(zp true [7,14,35] [] 0 0 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u127 Z1616 127),(zp false [17,23] [40] 1 0 (by decide)),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨bk113.1.2.2.2.2.2,(zp false [23,24,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z189,(zb 37 3 (by decide)),Z189,Z189⟩,⟨(R u70 Z1133 70),(R (zp true [11,21,31] [] 0 0 (by decide)) u32 32),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨bk45.1.1.2.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2787,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u70 Z392 70),(zb 61 3 (by decide)),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u120 Z1242 120),(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2195,(zp false [6,53,54] [] 0 0 (by decide)),Z2195,Z2195⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨bk45.1.1.2.1.2.1,(zp true [22,47] [32] 0 1 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨(R u84 Z1444 84),(R (zp true [28,31,41] [] 0 0 (by decide)) u32 32),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨bk45.2.2.1.1.1,(zp false [17,39,51] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zu 61 1 [63,57,53] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 18 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u84 Z1032 84),(zp true [7,21,61] [] 0 0 (by decide)),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1742,(zp false [20,63] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨Z2628,(zp false [23,33,53] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(zb 42 2 (by decide)),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1160,(zp true [11,28,59] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2018,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2018,Z2018⟩,⟨(R u127 Z2828 127),(zp false [39,51,53] [] 0 0 (by decide)),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [7,41] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1287 90),(R (zp true [21,28,31] [] 0 0 (by decide)) u32 32),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u127 bk107.2.2.2.1.1 127)⟩,⟨⟨Z750,(R (zp true [31,35] [16] 1 0 (by decide)) u32 32),Z750,Z750⟩,⟨Z1466,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u102 102),Z1466,Z1466⟩,⟨Z2456,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z2456,Z2456⟩,(R u127 (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) 127)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 24 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1065,(R (zp true [7,31,47] [] 0 0 (by decide)) u32 32),Z1065,Z1065⟩,⟨bk107.1.1.2.2.1.1,(zp false [30,63] [40] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u84 Z2670 84),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z332,(zb 51 1 (by decide)),Z332,Z332⟩,⟨Z1183,(zp true [11,41,59] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z2053,(zp false [3,39,54] [] 0 0 (by decide)),Z2053,Z2053⟩,(R u120 (zu 55 1 [53,63,39] (by decide)) 120)⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,41] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [21,41,47] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk43.2.2.1.1.1,(zp false [17,20,30] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zu 59 1 [57,51,27] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [31,61] [32] 0 1 (by decide)) u32 32),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1515 u94 94),(zp true [35,38,47] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,23,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R u120 (zu 63 1 [61,55,47] (by decide)) 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 30 1 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1096,(zp true [7,41,47] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1862,(zp false [3,17,20] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z353,(zb 57 3 (by decide)),Z353,Z353⟩,⟨Z1199,(zp true [14,22,35] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨(R u120 Z2094 120),(zp false [6,20,53] [] 0 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z579,(zp true [14,59] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1404,(zp true [22,38,59] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R u127 bk109.2.2.2.2.2.1 127)⟩,⟨⟨(R u90 Z927 90),(zp true [38,61] [32] 0 1 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R (R Z1597 u32 32) u63 63),(zp false [6,9] [40] 1 0 (by decide)),(R (R Z1597 u32 32) u63 63),(R (R Z1597 u32 32) u63 63)⟩,⟨bk49.1.2.1.2.2.1,(zp false [20,30,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 3 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z960 u20 20),(zp true [47,61] [32] 0 1 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1604,(zp false [6,23] [40] 1 0 (by decide)),Z1604,Z1604⟩,⟨bk49.1.2.2.2.2.2,(zp false [20,39,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u84 Z175 84),(zb 33 2 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1104,(zp true [11,14,21] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1875,(zp false [3,17,51] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2742,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z2742,Z2742⟩⟩,⟨⟨(R u16 Z362 16),(zb 59 2 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 57 0 [56,59,61] (by decide))⟩,⟨⟨Z605,(R (zp true [21,31] [16] 1 0 (by decide)) u32 32),Z605,Z605⟩,⟨Z1411,(zp true [26,28,61] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk109.2.1.1.1.1,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 61 0 [63,57,53] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 17 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u84 Z1021 84),(zp true [7,14,59] [] 0 0 (by decide)),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1672 u80 80) u94 94),(zp false [20,23] [40] 1 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 38 3 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1149,(zp true [11,21,61] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1946,(zp false [3,23,51] [] 0 0 (by decide)),Z1946,Z1946⟩,⟨(R (R Z2812 u56 56) u63 63),(zp false [30,33,39] [] 0 0 (by decide)),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,14] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1254,(zp true [14,47,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2206,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2206,Z2206⟩,(R u90 (zu 57 1 [61,49,25] (by decide)) 90)⟩,⟨⟨bk109.1.1.1.2.1,(zp true [26,41] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1449,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),Z1449,Z1449⟩,⟨bk109.2.2.1.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 20 5 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u84 Z1037 84),(zp true [7,22,41] [] 0 0 (by decide)),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1771,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1771,Z1771⟩,⟨(R (R Z2654 u20 20) u56 56),(zp false [23,39,63] [] 0 0 (by decide)),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z305,(m.conC 4 (by decide)),Z305,Z305⟩,⟨Z1165,(R (zp true [11,31,47] [] 0 0 (by decide)) u32 32),Z1165,Z1165⟩,⟨Z2026,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2026,Z2026⟩,(R u120 (zu 55 1 [54,53,39] (by decide)) 120)⟩,⟨⟨(R u90 Z495 90),(zp true [11,21] [16] 1 0 (by decide)),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1337 90),(R (R (zp true [21,31,37] [] 0 0 (by decide)) u32 32) u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [9,33,53] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(zu 59 0 [58,63,51] (by decide))⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (zp true [31,38] [16] 1 0 (by decide)) u32 32),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1475,(R (zp true [31,38,59] [] 0 0 (by decide)) u32 32),Z1475,Z1475⟩,⟨(R (R Z2486 u80 80) u111 111),(zp false [18,33,53] [] 0 0 (by decide)),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,(R u127 (zu 63 1 [62,61,59] (by decide)) 127)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 27 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1072,(zp true [7,35,41] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1837,(zp false [57,63] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨Z2681,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z340,(zb 53 1 (by decide)),Z340,Z340⟩,⟨Z1188,(zp true [14,21,22] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2062,(zp false [3,53,57] [] 0 0 (by decide)),Z2062,Z2062⟩,(R u120 (zu 55 1 [51,39,23] (by decide)) 120)⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [14,22] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1365,(R (zp true [22,26,31] [] 0 0 (by decide)) u32 32),Z1365,Z1365⟩,⟨bk107.2.1.2.2.2.1,(zp false [17,20,54] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zl 59 1 [58,63,51,43,27] (by decide))⟩,⟨⟨Z883,(zp true [35,59] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R (R (R Z1540 u14 14) u26 26) u32 32),(R (zp true [37,59,61] [] 0 0 (by decide)) u102 102),(R (R (R Z1540 u14 14) u26 26) u32 32),(R (R (R Z1540 u14 14) u26 26) u32 32)⟩,⟨bk113.1.1.2.1.1,(zp false [20,27,57] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zu 63 1 [59,47,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 9 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z969 84),(zp true [7,11,35] [] 0 0 (by decide)),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u127 Z1608 127),(zp false [6,63] [40] 0 0 (by decide)),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,51,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u84 Z179 84),(zb 35 0 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1113,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),Z1113,Z1113⟩,⟨Z1884,(zp false [3,18,39] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R Z2757 u56 56),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z372,(zb 59 5 (by decide)),Z372,Z372⟩,⟨(R u84 Z1233 84),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u102 102),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2155,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2155,Z2155⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨(R Z613 u80 80),(zp true [21,47] [16] 1 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1434 u20 20) u26 26) u32 32),(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),(R (R (R Z1434 u20 20) u26 26) u32 32),(R (R (R Z1434 u20 20) u26 26) u32 32)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 17 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u84 Z1025 84),(R (zp true [7,21,31] [] 0 0 (by decide)) u32 32),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1676 u80 80),(zp false [20,30] [40] 1 0 (by decide)),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨bk49.2.1.1.1.1,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 41 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1153,(zp true [11,22,59] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R Z1965 u6 6),(zp false [3,23,63] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u120 Z2817 120),(zp false [33,39,53] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z455,(zp true [7,26] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R Z1276 u26 26),(R (zp true [21,22,37] [] 0 0 (by decide)) u102 102),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [28,35] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [18,20,53] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u127 (zu 62 1 [63,60,30] (by decide)) 127)⟩⟩,⟨⟨⟨Z88,(zb 23 0 (by decide)),Z88,Z88⟩,⟨(R u84 Z1041 84),(R (zp true [7,26,31] [] 0 0 (by decide)) u32 32),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1780 u102 102),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u84 Z2663 84),(zp false [23,53,57] [] 0 0 (by decide)),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z320,(zb 47 3 (by decide)),Z320,Z320⟩,⟨Z1176,(zp true [11,35,47] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨(R Z2044 u111 111),(zp false [3,30,51] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u120 (zu 55 1 [54,51,23] (by decide)) 120)⟩,⟨⟨(R u90 Z499 90),(zp true [11,28] [32] 0 1 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1347 90),(R (zp true [21,31,59] [] 0 0 (by decide)) u32 32),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨bk43.2.1.2.2.1.1,(zp false [17,18,20] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R u16 Z784 16),(R (zp true [31,47] [16] 0 0 (by decide)) u32 32),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1503,(R (zp true [31,41,61] [] 0 0 (by decide)) u32 32),Z1503,Z1503⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(R u127 (R u120 (zu 63 1 [62,59,55] (by decide)) 120) 127)⟩⟩,⟨⟨⟨Z141,(zb 28 1 (by decide)),Z141,Z141⟩,⟨Z1083,(R (zp true [7,37,38] [] 0 0 (by decide)) u102 102),Z1083,Z1083⟩,⟨Z1847,(zp false [3,6,39] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk49.2.1.2.2.1,(zp false [27,33,63] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z346,(zb 54 1 (by decide)),Z346,Z346⟩,⟨Z1192,(zp true [14,21,35] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2080,(zp false [6,17,20] [] 0 0 (by decide)),Z2080,Z2080⟩,(R u120 (zl 55 1 [54,53,51,39,23] (by decide)) 120)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [14,31] [16] 1 0 (by decide)) u32 32),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1385,(R (zp true [22,31,38] [] 0 0 (by decide)) u32 32),Z1385,Z1385⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,23,27] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,bk45.2.2.2.1.2.1⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (zp true [37,47] [16] 1 0 (by decide)) u102 102),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u32 32),(zp true [47,59,61] [] 0 0 (by decide)),(R (R (R Z1545 u14 14) u26 26) u32 32),(R (R (R Z1545 u14 14) u26 26) u32 32)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 11 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z981,(zp true [7,11,59] [] 0 0 (by decide)),Z981,Z981⟩,⟨(R u127 Z1613 127),(zp false [9,53] [40] 1 0 (by decide)),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨bk113.1.2.2.2.1,(zp false [20,53,63] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z185,(zb 37 0 (by decide)),Z185,Z185⟩,⟨(R u70 Z1127 70),(zp true [11,14,59] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1888,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z1888,Z1888⟩,⟨(R u120 Z2773 120),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u70 Z383 70),(zb 61 1 (by decide)),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u120 Z1237 120),(R (zp true [14,31,59] [] 0 0 (by decide)) u32 32),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2177,(zp false [6,39,51] [] 0 0 (by decide)),Z2177,Z2177⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R Z617 u80 80),(zp true [21,61] [32] 0 1 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R (zp true [28,31,35] [] 0 0 (by decide)) u32 32),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [17,33,39] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 18 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u84 Z1029 84),(zp true [7,21,41] [] 0 0 (by decide)),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [20,53] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.2.2.2,(zp false [23,30,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zb 41 5 (by decide)),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1157,(R (zp true [11,28,31] [] 0 0 (by decide)) u32 32),Z1157,Z1157⟩,⟨Z1996,(zp false [3,27,53] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u127 (R u120 Z2821 120) 127),(zp false [33,53,54] [] 0 0 (by decide)),(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [7,37] [32] 0 1 (by decide)) u102 102),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1283 90),(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.2.1.1.1.1,(zp false [9,23,53] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u127 bk107.2.2.2.2.1.2 127)⟩,⟨⟨Z724,(zp true [28,59] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R u84 Z1457 84),(R (zp true [31,35,61] [] 0 0 (by decide)) u32 32),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R u127 (zu 62 1 [58,54,30] (by decide)) 127)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 23 4 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1057,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u32 32) u102 102),Z1057,Z1057⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 (R u84 Z2667 84) 120),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨Z329,(zb 48 3 (by decide)),Z329,Z329⟩,⟨Z1180,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1180,Z1180⟩,⟨Z2049,(zp false [3,33,63] [] 0 0 (by decide)),Z2049,Z2049⟩,(R u120 (zu 55 1 [53,51,63] (by decide)) 120)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [11,37] [16] 1 0 (by decide)) u102 102),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [21,37,47] [] 0 0 (by decide)) u102 102),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk43.2.1.2.2.1.2,(zp false [17,20,23] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [31,59] [16] 1 0 (by decide)) u32 32),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1510,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z1510,Z1510⟩,⟨bk113.1.1.1.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R u127 (zu 63 1 [62,47,31] (by decide)) 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 29 2 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1093,(zp true [7,38,47] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1856,(zp false [3,9,39] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.1.1,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z350,(m.conC 9 (by decide)),Z350,Z350⟩,⟨Z1196,(zp true [14,21,59] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨(R u120 Z2085 120),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R u16 Z571 16),(zp true [14,38] [32] 0 1 (by decide)),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1397,(R (zp true [22,31,61] [] 0 0 (by decide)) u32 32),Z1397,Z1397⟩,⟨bk45.1.2.2.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,bk109.2.2.2.1.1⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(zp true [38,47] [16] 1 0 (by decide)),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1586,(zp false [3,39] [40] 0 0 (by decide)),Z1586,Z1586⟩,⟨Z2522,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,(zb 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 14 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u84 Z1017 84),(R (zp true [7,14,37] [] 0 0 (by decide)) u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u127 Z1617 127),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨bk113.1.2.1.2.1,(zp false [23,24,53] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z194,(zb 37 4 (by decide)),Z194,Z194⟩,⟨(R u70 Z1137 70),(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R (R Z2808 u56 56) u63 63),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u70 Z395 70),(zb 61 4 (by decide)),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u84 Z1244 84),(zp true [14,38,41] [] 0 0 (by decide)),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2201,(zp false [6,54,63] [] 0 0 (by decide)),Z2201,Z2201⟩,(R u90 (zu 57 1 [59,61,25] (by decide)) 90)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [26,28] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1445,(R (zp true [28,31,47] [] 0 0 (by decide)) u32 32),Z1445,Z1445⟩,⟨bk45.2.2.1.1.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zu 61 1 [57,53,45] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 20 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u84 Z1033 84),(R (zp true [7,22,31] [] 0 0 (by decide)) u32 32),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1748,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1748,Z1748⟩,⟨(R (R Z2650 u20 20) u56 56),(zp false [23,33,54] [] 0 0 (by decide)),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 42 3 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1161,(R (zp true [11,31,35] [] 0 0 (by decide)) u32 32),Z1161,Z1161⟩,⟨Z2020,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2020,Z2020⟩,⟨(R u127 Z2831 127),(zp false [39,53,57] [] 0 0 (by decide)),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [7,47] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1290 90),(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk107.1.2.2.1.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z764,(R (zp true [31,35] [32] 0 0 (by decide)) u32 32),Z764,Z764⟩,⟨Z1467,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u102 102),Z1467,Z1467⟩,⟨(R Z2482 u111 111),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R Z2482 u111 111),(R Z2482 u111 111)⟩,(R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 24 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1067,(R (zp true [7,31,59] [] 0 0 (by decide)) u32 32),Z1067,Z1067⟩,⟨bk107.1.1.2.2.2.2,(zp false [33,53] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2671 120),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z333,(zb 51 2 (by decide)),Z333,Z333⟩,⟨Z1184,(zp true [11,41,61] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z2054,(zp false [3,39,57] [] 0 0 (by decide)),Z2054,Z2054⟩,(R u120 (zu 55 1 [53,63,23] (by decide)) 120)⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,47] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [21,41,59] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk107.2.1.2.1.2.2,(zp false [17,20,33] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1516 u94 94),(zp true [35,59,61] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(R u120 (zu 63 1 [61,55,31] (by decide)) 120)⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 30 2 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1097,(zp true [7,41,59] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1863,(zp false [3,17,23] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z358 16),(zb 57 4 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1201,(zp true [14,22,41] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R u120 Z2095 120),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u120 Z2095 120),(R u120 Z2095 120)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u16 Z582 16),(zp true [14,61] [16] 1 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1407,(zp true [22,38,61] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk45.1.2.1.2.1,(zp false [17,23,63] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(R u127 bk109.2.2.2.2.1 127)⟩,⟨⟨Z936,(zp true [41,47] [32] 0 1 (by decide)),Z936,Z936⟩,⟨Z1599,(zp false [6,17] [40] 1 0 (by decide)),Z1599,Z1599⟩,⟨bk49.1.2.1.2.1,(zp false [20,33,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 3 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
