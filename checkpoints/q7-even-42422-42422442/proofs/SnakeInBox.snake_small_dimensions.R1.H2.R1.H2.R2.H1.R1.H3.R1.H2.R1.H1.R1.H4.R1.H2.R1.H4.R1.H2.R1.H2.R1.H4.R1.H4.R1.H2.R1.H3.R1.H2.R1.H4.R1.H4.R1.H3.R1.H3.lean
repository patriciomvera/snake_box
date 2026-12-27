import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s36476 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204578824383) (lf 8560027918612425900046) (lf 57349)) (node (lf 1368227) (lf 878296496611885096) (lf 1368227) (lf 1368227)) (node (lf 140200686117051) (lf 7822194193255813709854) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832804045) (lf 1004417075643023374) (lf 14832804045) (lf 14832804045))) (node (node (lf 84122371432583) (lf 3326247) (lf 1044931881311469616) (lf 84122371432583)) (node (lf 792726454291169416) (lf 927847087293972544) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15503794375) (lf 9298023796645367906344) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 116009617293350) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7600770206283894702214) (lf 3408215) (lf 8707800041680603316260) (lf 7600770206283894702214)) (node (lf 35737416605737) (lf 6715326490739862650896) (lf 35737416605737) (lf 35737416605737)) (node (lf 100948774286038799349235726) (lf 7600923349557583544374) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484331) (lf 122609505796152) (lf 16980484331) (lf 16980484331))) (node (node (lf 1253401) (lf 864780748316999696) (lf 8707718984583891894322) (lf 1253401)) (node (lf 135802505322663) (lf 7084306412609045069848) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777875) (lf 8265069196502723313736) (lf 1777875) (lf 1777875)) (node (lf 16980549845) (lf 7674584199774221926408) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1597575) (lf 3227907) (lf 765699907515662356) (lf 1597575)) (node (lf 8412490009117514285188) (lf 878304193461829676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 7600923336363444011038) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 122605479100436) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793767399558) (lf 3227955) (lf 134151156957244) (lf 7379454317793767399558)) (node (lf 8633913990596238000266) (lf 1135017068199903304) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485861384) (lf 8265096200508301541416) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621353597059760200) (lf 122606955495466) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11879456905) (lf 3178857) (lf 1062940778772791334) (lf 11879456905)) (node (lf 1450153) (lf 9371702673355143708688) (lf 1450153) (lf 1450153)) (node (lf 53331750412305) (lf 9371954895824997842998) (lf 53331750412305) (lf 53331750412305)) (node (lf 1648378493627318350) (lf 129749620613180) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1269787) (lf 1144003925214478352) (lf 1062957271447273532) (lf 1269787)) (node (lf 34638710399027) (lf 8264961083723387158552) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288981) (lf 9298167931624653324364) (lf 6510288981) (lf 6510288981)) (node (lf 16577880247) (lf 765686707470549000) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221568645) (lf 3293455) (lf 747687708834709540) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 1135014320024813612) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953567408) (lf 9298167906335885885470) (lf 12953567408) (lf 12953567408)) (node (lf 1876131) (lf 122607493185586) (lf 1876131) (lf 1876131))) (node (node (lf 1679499) (lf 3350935) (lf 765702100364902436) (lf 1679499)) (node (lf 15906218155) (lf 1135020364117164067) (lf 15906218155) (lf 15906218155)) (node (lf 5167996939) (lf 7600923344060025405484) (lf 5167996939) (lf 5167996939)) (node (lf 15638241449) (lf 1004400585250062384) (lf 15638241449) (lf 15638241449))) (node (node (lf 1220629) (lf 3342703) (lf 936842186350592042) (lf 1220629)) (node (lf 12550856883) (lf 7527136352371890192400) (lf 12550856883) (lf 12550856883)) (node (lf 15101206729) (lf 9371873833230728282170) (lf 15101206729) (lf 15101206729)) (node (lf 16040960177) (lf 1071979320820219984) (lf 16040960177) (lf 16040960177))) (node (node (lf 120957017735316) (lf 927831143637172248) (lf 120957017735316) (lf 120957017735316)) (node (lf 102816351084699) (lf 9371810764144247308312) (lf 102816351084699) (lf 102816351084699)) (node (lf 761931) (lf 1004392885984198664) (lf 761931) (lf 761931)) (node (lf 17114833147) (lf 1062924286098341896) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 10134610055) (lf 3408159) (lf 1062940782262845478) (lf 10134610055)) (node (lf 57728185999397) (lf 900822190994817082) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 7600878305864728363048) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 116009483075620) (lf 7852630117) (lf 7852630117))) (node (node (lf 43432789794827) (lf 3342667) (lf 882795691481956388) (lf 43432789794827)) (node (lf 12819194023) (lf 1144037463741677664) (lf 12819194023) (lf 12819194023)) (node (lf 14027432139) (lf 7822347323339725979692) (lf 14027432139) (lf 14027432139)) (node (lf 16846282987) (lf 122607492333618) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295408773) (lf 3506559) (lf 882802288551723056) (lf 14295408773)) (node (lf 16375906452) (lf 8265069165716397735952) (lf 16375906452) (lf 16375906452)) (node (lf 134705007206597) (lf 9298077853035035983936) (lf 134705007206597) (lf 134705007206597)) (node (lf 111830139851395719213236274) (lf 666607515668217864) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 15100813471) (lf 878307491057238046) (lf 15100813471) (lf 15100813471)) (node (lf 1564735) (lf 9371954879332323426328) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 1071979315988381704) (lf 1728667) (lf 1728667)) (node (lf 8389500989) (lf 8707800026287440527368) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 90119) (lf 1148555359906676926) (lf 765690006005432334) (lf 90119)) (node (lf 24741763391493) (lf 878304193193394216) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953575583) (lf 6863008537417445982238) (lf 12953575583) (lf 12953575583)) (node (lf 1810637) (lf 1071979316391034894) (lf 1810637) (lf 1810637))) (node (node (lf 110511187370119) (lf 3260715) (lf 97867272781874) (lf 110511187370119)) (node (lf 1044931881915957384) (lf 1008911880586788928) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15503777927) (lf 7822320299542938452008) (lf 15503777927) (lf 15503777927)) (node (lf 7449927751) (lf 1004417077253636134) (lf 7449927751) (lf 7449927751))) (node (node (lf 44533509398543) (lf 3391835) (lf 765703200144965670) (lf 44533509398543)) (node (lf 11215908654132547092496) (lf 9297870661063897497616) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 131405666967695) (lf 9298059833138968330294) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484325) (lf 130856849883192) (lf 16980484325) (lf 16980484325))) (node (node (lf 10330573028832560988180) (lf 918823943845543952) (lf 127550328635448) (lf 10330573028832560988180)) (node (lf 1107986125593821334) (lf 8264898033328603856920) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777815) (lf 9298113886230101524552) (lf 1777815) (lf 1777815)) (node (lf 2007253) (lf 6272640657369000624136) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1597587) (lf 3293443) (lf 1062937482922655764) (lf 1597587)) (node (lf 10846928731713944436742) (lf 878307491996762156) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 35738356260913) (lf 9371810767442782191646) (lf 35738356260913) (lf 35738356260913)) (node (lf 1013431976714698912) (lf 1044951121959649300) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 2885902347) (lf 3211577) (lf 1062977066146562152) (lf 2885902347)) (node (lf 59926672416811) (lf 927853684363739212) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 9371954888128416448552) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621353597059530792) (lf 1004410480452206634) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 14027202705) (lf 3309929) (lf 8560226090190170095654) (lf 14027202705)) (node (lf 106114751766697) (lf 9371720687753653223440) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750363153) (lf 7822284280641524072506) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943823) (lf 134155384815676) (lf 16040943823) (lf 16040943823))) (node (node (lf 1269907) (lf 878288798956634136) (lf 1071971067906097212) (lf 1269907)) (node (lf 33539064487979) (lf 7379535382582227583000) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288921) (lf 9298113889528636407886) (lf 6510288921) (lf 6510288921)) (node (lf 16577896681) (lf 8707628889501600137224) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 11074183301) (lf 3522833) (lf 90170691387428) (lf 11074183301)) (node (lf 22542605918217) (lf 864791194952532022) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953452704) (lf 6862963506918730334248) (lf 12953452704) (lf 12953452704)) (node (lf 1990891) (lf 122608298491966) (lf 1990891) (lf 1990891))) (node (node (lf 1679505) (lf 3178821) (lf 8560054952304818077732) (lf 1679505)) (node (lf 15906218149) (lf 1144027563506122787) (lf 15906218149) (lf 15906218149)) (node (lf 15772262603) (lf 9371810775139363586092) (lf 15772262603) (lf 15772262603)) (node (lf 15638012073) (lf 122607358148656) (lf 15638012073) (lf 15638012073))) (node (node (lf 10182981044251920580612) (lf 3195253) (lf 855777391849996330) (lf 10182981044251920580612)) (node (lf 16308986035) (lf 9298023783451228373008) (lf 16308986035) (lf 16308986035)) (node (lf 696403) (lf 9298167921729048674362) (lf 696403) (lf 696403)) (node (lf 15906709713) (lf 1099005866588143720) (lf 15906709713) (lf 15906709713))) (node (node (lf 10551960982613777399822) (lf 1008913529116033048) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004372998078618) (lf 9371846792941266337816) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 614427) (lf 950356287525617672) (lf 614427) (lf 614427)) (node (lf 17114816755) (lf 1044909887320457224) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13356032135) (lf 3522847) (lf 93469226270762) (lf 13356032135)) (node (lf 57727649128457) (lf 927848738104918074) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747289221) (lf 7084387486198430908456) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 1004417077119418404) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961593097067841052682) (lf 3457357) (lf 855774093315112996) (lf 9961593097067841052682)) (node (lf 16040583339) (lf 6346364587667236257808) (lf 16040583339) (lf 16040583339)) (node (lf 14832771277) (lf 8265096202707324796972) (lf 14832771277) (lf 14832771277)) (node (lf 15772246187) (lf 950367285460631602) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691192343) (lf 139651063988259) (lf 882802288551755824) (lf 3691192343)) (node (lf 34638441930791) (lf 9298113855443775946768) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406036) (lf 9298086860234290741312) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 792721504474628104) (lf 16577880243) (lf 16577880243))) (node (node (lf 12953329817) (lf 918841536971112478) (lf 12953329817) (lf 12953329817)) (node (lf 35738356211743) (lf 6862945487022662680606) (lf 35738356211743) (lf 35738356211743)) (node (lf 9224371956932425629850) (lf 1004392886386851854) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664527069) (lf 8781695088973470040072) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1106053) (lf 8523849793) (lf 855761998687174670) (lf 1106053)) (node (lf 10773348921001831055364) (lf 900827139132686376) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 105015911309471) (lf 9297978755151535980574) (lf 105015911309471) (lf 105015911309471)) (node (lf 778319) (lf 950352989795991572) (lf 778319) (lf 778319))) (node (node (lf 92919001325701) (lf 3178801) (lf 127554087092280) (lf 92919001325701)) (node (lf 10994736881380184383522) (lf 1144019869408149568) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 57729796874309) (lf 7600977385056530694184) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 1071979318001647654) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389090457605750792) (lf 3408225) (lf 8560081975002093977638) (lf 10035389090457605750792)) (node (lf 1369129474381381648) (lf 6862945479326081286160) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8781650092566125265038) (lf 9298077847537477845046) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484269) (lf 116011630624828) (lf 16980484269) (lf 16980484269))) (node (node (lf 88520954912905) (lf 954852740864573456) (lf 936856480001851448) (lf 88520954912905)) (node (lf 35737953558553) (lf 6862963498122637312024) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827015) (lf 9372081006510169096264) (lf 1827015) (lf 1827015)) (node (lf 2023543) (lf 7010510420318724866056) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 765693304540315668) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 918841537910636588) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592305) (lf 8265060166213724373022) (lf 4362592305) (lf 4362592305)) (node (lf 942181) (lf 1098994317488193556) (lf 942181) (lf 942181))) (node (node (lf 1400971) (lf 3359035) (lf 747687701855387684) (lf 1400971)) (node (lf 33538393350181) (lf 1008918479804039244) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443769540) (lf 9297978762848117375020) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257833) (lf 1044957720505810986) (lf 15638257833) (lf 15638257833))) (node (node (lf 7674638256168252850312) (lf 3244397) (lf 792726996932493354) (lf 7674638256168252850312)) (node (lf 11879653521) (lf 9297978747454954586128) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 8265042167208377647162) (lf 14027448521) (lf 14027448521)) (node (lf 1958119) (lf 1062972120357503038) (lf 1958119) (lf 1958119))) (node (node (lf 12550660251) (lf 878296495538143256) (lf 1099008059235991612) (lf 12550660251)) (node (lf 67624059232299) (lf 9297996766251510611992) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777877) (lf 9372081009808703979598) (lf 1777877) (lf 1777877)) (node (lf 16510779608) (lf 7674638242969750470664) (lf 16510779608) (lf 16510779608)))) (node (node (node (lf 1006706695) (lf 3277077) (lf 1044925284241702948) (lf 1006706695)) (node (lf 57727649128487) (lf 927848737836482614) (lf 57727649128487) (lf 57727649128487)) (node (lf 1614019) (lf 7600833269868454576168) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 134155385176180) (lf 1990819) (lf 1990819))) (node (node (lf 1679533) (lf 3293509) (lf 7010555471708161441828) (lf 1679533)) (node (lf 11879669903) (lf 1008922875703066708) (lf 11879669903) (lf 11879669903)) (node (lf 1679437) (lf 8265042159511796252716) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 1004417077924724784) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876947) (lf 3252619) (lf 1062942977796046890) (lf 10268876947)) (node (lf 16443138213) (lf 8265042144118633463824) (lf 16443138213) (lf 16443138213)) (node (lf 1728659) (lf 7600959383852160712768) (lf 1728659) (lf 1728659)) (node (lf 130857723298000) (lf 1099008066416705644) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 8191075032088930599054) (lf 878294296917508126) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738222026797) (lf 9371864807339775852568) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810635) (lf 122604673794056) (lf 1810635) (lf 1810635)) (node (lf 16846250171) (lf 7231979435594699227144) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 22541666230281) (lf 3260709) (lf 1062942981286101034) (lf 22541666230281)) (node (lf 128104447402149) (lf 1135009371618508858) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 8264979106917989695528) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1071979317867429924) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671497359) (lf 3457359) (lf 1062939679261163556) (lf 10671497359)) (node (lf 16040386703) (lf 7379382255796850196496) (lf 16040386703) (lf 16040386703)) (node (lf 15906611405) (lf 9371954890327439704108) (lf 15906611405) (lf 15906611405)) (node (lf 59930162339885) (lf 1062965522482430002) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10268893319) (lf 878288798419763216) (lf 1071953475719888944) (lf 10268893319)) (node (lf 93694038668630720082395158) (lf 9372080975723843518480) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729159) (lf 9371900858127027437632) (lf 729159) (lf 729159)) (node (lf 1675407238955417700) (lf 1062937482117349384) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 15101075617) (lf 1008893184392323102) (lf 15101075617) (lf 15101075617)) (node (lf 69823216705591) (lf 7600815249972386922526) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389402717) (lf 950356287928270862) (lf 8389402717) (lf 8389402717)) (node (lf 139105000063196) (lf 792721504877281294) (lf 139105000063196) (lf 139105000063196))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1044913185855340558) (lf 1597573)) (node (lf 11342749829) (lf 1134999476013858856) (lf 11342749829) (lf 11342749829)) (node (lf 140200551866527) (lf 9297996769550045495326) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827023) (lf 950357387842568212) (lf 1827023) (lf 1827023))) (node (node (lf 6198790635083801870468) (lf 3309873) (lf 114359947362364) (lf 6198790635083801870468)) (node (lf 12550774955) (lf 927851487487967304) (lf 12550774955) (lf 12550774955)) (node (lf 57729796874249) (lf 9371864816135868874792) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 950357389318963242) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026940559) (lf 3539297) (lf 855775192826740774) (lf 14026940559)) (node (lf 11879686289) (lf 7600815242275805528080) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412365) (lf 9371873831031705026614) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 127557509644348) (lf 1957999) (lf 1957999))) (node (node (lf 972865490711134356) (lf 1008913528579162128) (lf 1062953972912341052) (lf 972865490711134356)) (node (lf 1405158271937331240) (lf 7822194189957278826520) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1630359) (lf 9371873843126332932172) (lf 1630359) (lf 1630359)) (node (lf 2089207) (lf 8707610875103090622472) (lf 2089207) (lf 2089207)))) (node (node (node (lf 4630814725) (lf 3227913) (lf 81367887446036) (lf 4630814725)) (node (lf 100616656707719) (lf 954870334929666092) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362543153) (lf 9371873817837565493278) (lf 4362543153) (lf 4362543153)) (node (lf 106994141370981130044981282) (lf 116009886548010) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 3326269) (lf 8560036937906308562980) (lf 13624500363)) (node (lf 11068316686594672508964) (lf 954876381639639118) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8560262142083443769480) (lf 9297996777246626889772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908965) (lf 1071979318270083114) (lf 1908965) (lf 1908965))) (node (node (lf 3422724115) (lf 3211631) (lf 801734196187250730) (lf 3422724115)) (node (lf 11289668611578869858322) (lf 8264979093723850162192) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123709085556937) (lf 9298077849736501100602) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718443) (lf 1062965523690389572) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269909) (lf 864780748853870616) (lf 1269909) (lf 1269909)) (node (lf 105015911276715) (lf 7600923333064909127704) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272217) (lf 122607358337072) (lf 15101272217) (lf 15101272217)) (node (lf 2056315) (lf 7674647250169005228040) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9597689991) (lf 3424537) (lf 792724804620124198) (lf 9597689991)) (node (lf 31339370061861) (lf 1144014371850010678) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734412161093) (lf 9371720700947792756776) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 950356289404665892) (lf 7315726437) (lf 7315726437))) (node (node (lf 43431850270731) (lf 3408201) (lf 8707655926492527198244) (lf 43431850270731)) (node (lf 16040468647) (lf 1144030866671910996) (lf 16040468647) (lf 16040468647)) (node (lf 12249052440094493458500) (lf 7822338316140471222316) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040960235) (lf 1062972119417978928) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295441557) (lf 3391869) (lf 8707718980185845383210) (lf 14295441557)) (node (lf 16376021156) (lf 8265060158517142978576) (lf 16376021156) (lf 16376021156)) (node (lf 102762974726248130400632900) (lf 9371846814931498893376) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 130857454665904) (lf 639585917903945736) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 8191210140077751713934) (lf 819741998096760862) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1423172670715281452) (lf 8265096191712208519192) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 2056415) (lf 936823495659749384) (lf 2056415) (lf 2056415)) (node (lf 8389615677) (lf 7674728314962298044424) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 79790579942186610048679940) (lf 3211559) (lf 96767761121328) (lf 79790579942186610048679940)) (node (lf 97318121808009) (lf 900825489529700416) (lf 97318121808009) (lf 97318121808009)) (node (lf 6912811079) (lf 7527136365566029725736) (lf 6912811079) (lf 6912811079)) (node (lf 15906676901) (lf 1004399485067329574) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892706443) (lf 3391829) (lf 8707718976887310499876) (lf 13892706443)) (node (lf 1071961176731369614) (lf 8264825971336519286800) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 61028331806735) (lf 8264979114614571089974) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429720636300764741676) (lf 6375833656) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671546503) (lf 878296495001272336) (lf 8707800048277673082928) (lf 10671546503)) (node (lf 93696104730988573316399126) (lf 9297870665461944008728) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778311) (lf 7822338331533634011208) (lf 778311) (lf 778311)) (node (lf 16443662549) (lf 738665109437841416) (lf 16443662549) (lf 16443662549))) (node (node (lf 319523) (lf 1135014319085289502) (lf 319523) (lf 319523)) (node (lf 11732696719620923932726) (lf 7084324430306089467934) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 15101305045) (lf 116008006680590) (lf 15101305045) (lf 15101305045)) (node (lf 8523800687) (lf 1062937482520002574) (lf 8523800687) (lf 8523800687)))))) (node (node (node (node (node (lf 90117) (lf 140204310388927) (lf 8707601871202370748430) (lf 90117)) (node (lf 1400995) (lf 819747502097350696) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 8264916051025648255006) (lf 12953575607) (lf 12953575607)) (node (lf 16980353237) (lf 1044951121556996110) (lf 16980353237) (lf 16980353237))) (node (node (lf 92918464454791) (lf 3162411) (lf 1062946279820984368) (lf 92918464454791)) (node (lf 1044931881915957412) (lf 927848738507571264) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13490512007) (lf 9371810772940340330536) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 122606687060006) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3424599) (lf 8707908128071660404772) (lf 1187857)) (node (lf 26941055115281) (lf 6862900443329807499280) (lf 26941055115281) (lf 26941055115281)) (node (lf 100949364644900102929465358) (lf 9298023804341949300790) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726093) (lf 127557509644344) (lf 15906726093) (lf 15906726093))) (node (node (lf 13745439023113) (lf 864770297789153296) (lf 104457765879864) (lf 13745439023113)) (node (lf 855784546461073558) (lf 7379454317788934766616) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827033) (lf 9298086864632337252424) (lf 1827033) (lf 1827033)) (node (lf 2072821) (lf 8560027915313891016712) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1204363) (lf 3252619) (lf 792721505279934484) (lf 1204363)) (node (lf 1368103) (lf 864785690750451747) (lf 1368103) (lf 1368103)) (node (lf 9371810785588751548574) (lf 7822284265248361283614) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123709622460577) (lf 1004407180440879124) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7379454317793767399556) (lf 3277107) (lf 936856485370658884) (lf 7379454317793767399556)) (node (lf 1417261) (lf 1135017070347386952) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 9298113868637915480104) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621353597059760168) (lf 950363986388828202) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 14026940553) (lf 3211625) (lf 1071947978161750054) (lf 14026940553)) (node (lf 12953460881) (lf 7084324422609508073488) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395977) (lf 9372080996614564446262) (lf 53331750395977) (lf 53331750395977)) (node (lf 1648386740300103758) (lf 129757338239036) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 2080595987) (lf 1143993478645571600) (lf 1071964470836232252) (lf 2080595987)) (node (lf 34638710399019) (lf 9297978751853001097240) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385289) (lf 9371954907919625748556) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 7010528434717234380808) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1220741) (lf 3375377) (lf 765702107344224292) (lf 1220741)) (node (lf 1384489) (lf 1144008874291871788) (lf 1384489) (lf 1384489)) (node (lf 12953567392) (lf 9371954882630858309662) (lf 12953567392) (lf 12953567392)) (node (lf 1925351) (lf 14966587448) (lf 1925351) (lf 1925351))) (node (node (lf 1187973) (lf 3375425) (lf 765702100633337892) (lf 1187973)) (node (lf 11879686309) (lf 1135020366734786638) (lf 11879686309) (lf 11879686309)) (node (lf 7181295691) (lf 7822284272944942678060) (lf 7181295691) (lf 7181295691)) (node (lf 128108474212521) (lf 116010288349232) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46730922074131) (lf 3482023) (lf 1044928579018096682) (lf 46730922074131)) (node (lf 12282388627) (lf 7600923328666862616592) (lf 12282388627) (lf 12282388627)) (node (lf 14027399313) (lf 8265096210403906191418) (lf 14027399313) (lf 14027399313)) (node (lf 16040927441) (lf 1098994321514725456) (lf 16040927441) (lf 16040927441))) (node (node (lf 1302559) (lf 927848735823216664) (lf 1302559) (lf 1302559)) (node (lf 138001260109995) (lf 7822320290746845429784) (lf 138001260109995) (lf 138001260109995)) (node (lf 761883) (lf 1004393985495842824) (lf 761883) (lf 761883)) (node (lf 16980599027) (lf 855758700152324104) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 792727003643379754) (lf 11208351879)) (node (lf 57727112224777) (lf 900827140340645946) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 8264961092519480180776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 122606552842276) (lf 7315693637) (lf 7315693637))) (node (node (lf 43432789794823) (lf 3375437) (lf 936838887815708708) (lf 43432789794823)) (node (lf 11476983951) (lf 1144052854756982908) (lf 11476983951) (lf 11476983951)) (node (lf 13758980293) (lf 8265069181109560524844) (lf 13758980293) (lf 13758980293)) (node (lf 16040943819) (lf 116010422599730) (lf 16040943819) (lf 16040943819))) (node (node (lf 1745045) (lf 3539327) (lf 1044931877552980016) (lf 1745045)) (node (lf 1499191) (lf 9298086833846011674640) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 9371864829330008408128) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332147) (lf 7674512142180183867400) (lf 16846332147) (lf 16846332147))) (node (node (lf 106113677910169) (lf 900809546275553310) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356244535) (lf 9372080980121890029592) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056395) (lf 1098994316682887176) (lf 2056395) (lf 2056395)) (node (lf 68727329366077) (lf 8781587002582412951560) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 155655) (lf 1148553160883421374) (lf 8707628892800135020558) (lf 155655)) (node (lf 10773096719422698307588) (lf 864783498371137576) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 17114341567) (lf 7084369466302363254814) (lf 17114341567) (lf 17114341567)) (node (lf 2072797) (lf 1098994317085540366) (lf 2072797) (lf 2072797))) (node (node (lf 110512261111943) (lf 3309867) (lf 10737909816) (lf 110512261111943)) (node (lf 1044931881915941000) (lf 1008913531800387648) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8486430125394151096454) (lf 8265042157312772997160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 1044951123167608870) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398537) (lf 3440987) (lf 8560054953404329705510) (lf 44533509398537)) (node (lf 1369129474381414440) (lf 9371657637358869921808) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8781650092566125297862) (lf 9371846809433940754486) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676941) (lf 134154579509304) (lf 15906676941) (lf 15906676941))) (node (node (lf 84628054252196339615170568) (lf 918841536031588368) (lf 129749620326456) (lf 84628054252196339615170568)) (node (lf 1107989974220062870) (lf 9297915701458217795608) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728711) (lf 9371900862525073948744) (lf 1728711) (lf 1728711)) (node (lf 16980549861) (lf 6494001586253917896712) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 6125057704176870785044) (lf 7158066364012550996100)) (node (lf 10847144912192706764834) (lf 900814494413422636) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 4362592317) (lf 9298059819944828796958) (lf 4362592317) (lf 4362592317)) (node (lf 1013431976446263456) (lf 1044957719029415956) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 5033517067) (lf 3227961) (lf 1071986464424575084) (lf 5033517067)) (node (lf 33538124898341) (lf 927853686511222860) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455598217) (lf 9372080988917983051816) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621353596925313064) (lf 950373881993625642) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 97317584773257) (lf 3342697) (lf 8707908129171172032550) (lf 97317584773257)) (node (lf 106114751766673) (lf 6863008529720864587792) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396576851988690042896) (lf 8265006138411358617658) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958123) (lf 1004410481794383934) (lf 1958123) (lf 1958123))) (node (node (lf 1269899) (lf 756694357796782104) (lf 1062977062656868412) (lf 1269899)) (node (lf 33539064487963) (lf 7600896311467144855576) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973286937) (lf 9371900865823608832078) (lf 5973286937) (lf 5973286937)) (node (lf 16443580633) (lf 792708304966385672) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 13221666949) (lf 3178773) (lf 855774099891798052) (lf 13221666949)) (node (lf 57727112241189) (lf 878307492667850806) (lf 57727112241189) (lf 57727112241189)) (node (lf 1597507) (lf 7084324435803647606824) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 129756533358700) (lf 1925315) (lf 1925315))) (node (node (lf 13758734481) (lf 3195205) (lf 8707628904894762926116) (lf 13758734481)) (node (lf 1062946280693907620) (lf 1144027565989544014) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772278987) (lf 7527172396562072010796) (lf 15772278987) (lf 15772278987)) (node (lf 15638012073) (lf 1004407182319927344) (lf 15638012073) (lf 15638012073))) (node (node (lf 1243039678052057092) (lf 3228021) (lf 882798990016872490) (lf 1243039678052057092)) (node (lf 133603213631667) (lf 9371810759746200797200) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745107) (lf 9371954898024021098554) (lf 1745107) (lf 1745107)) (node (lf 15906709681) (lf 1099005867393450088) (lf 15906709681) (lf 15906709681))) (node (node (lf 10551960982613777367054) (lf 1135014318682636312) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126004372998013082) (lf 7822338305145354944536) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 104576584825608356753915930) (lf 1004399483054063624) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816747) (lf 1062924286098374664) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7305658333200028598407) (lf 3178789) (lf 882798996190953514) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 954870335869190202) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172896167502018) (lf 7379535391378320605224) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 1044957720103157796) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961593097067841052678) (lf 3359055) (lf 882795691481989156) (lf 9961593097067841052678)) (node (lf 16040419471) (lf 6715299469142098378768) (lf 16040419471) (lf 16040419471)) (node (lf 15906513101) (lf 9298113870836938735660) (lf 15906513101) (lf 15906513101)) (node (lf 9224444023324234301610) (lf 1004410480989077554) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691241495) (lf 734170311808974864) (lf 936845484885508144) (lf 3691241495)) (node (lf 34638441930775) (lf 9371900831738748370960) (lf 34638441930775) (lf 34638441930775)) (node (lf 9002984002601856041108) (lf 9371873836529263165504) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315699) (lf 87970057486344) (lf 16846315699) (lf 16846315699))) (node (node (lf 15100813465) (lf 927848736225869854) (lf 15100813465) (lf 15100813465)) (node (lf 69823350956087) (lf 7084306415907579953182) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810525) (lf 1004393985898496014) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 666610814203101198) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1138821) (lf 8523620417) (lf 855761998687207438) (lf 1138821)) (node (lf 10773348923200854310916) (lf 927848736896958504) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140200551866551) (lf 9371765731446508404766) (lf 140200551866551) (lf 140200551866551)) (node (lf 1040479) (lf 1004396185324437524) (lf 1040479) (lf 1040479))) (node (node (lf 110511187435657) (lf 3211569) (lf 129753110380600) (lf 110511187435657)) (node (lf 10994736873683535806474) (lf 1144021520621748288) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535120437257) (lf 7822338313941447966760) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 1099000915765919782) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023082331250696) (lf 3440993) (lf 91263492096038) (lf 1225023082331250696)) (node (lf 11215908654132547092496) (lf 7084306408210998558736) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8781650092016033906830) (lf 9371864823832450269238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906480301) (lf 122608700391484) (lf 15906480301) (lf 15906480301))) (node (node (lf 119307817394313) (lf 954870333050617872) (lf 882809985133166652) (lf 119307817394313)) (node (lf 31339772715033) (lf 7084324427007554584600) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023647) (lf 7822347340931912024140) (lf 2023647) (lf 2023647)) (node (lf 7986896951) (lf 7231871349203642138632) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 8707628896098669903892) (lf 4630585349)) (node (lf 12282306727) (lf 927836092177694764) (lf 12282306727) (lf 12282306727)) (node (lf 35738222010417) (lf 9298077834343338311710) (lf 35738222010417) (lf 35738222010417)) (node (lf 876647) (lf 116009483894820) (lf 876647) (lf 876647))) (node (node (lf 1663115) (lf 3178813) (lf 747687702123823140) (lf 1663115)) (node (lf 59926672416805) (lf 1135019267223158860) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 9371765739143089799212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257865) (lf 1062965521945559082) (lf 15638257865) (lf 15638257865))) (node (node (lf 1204243) (lf 3260781) (lf 7674638261661448142890) (lf 1204243)) (node (lf 12953460881) (lf 9371765723749927010320) (lf 12953460881) (lf 12953460881)) (node (lf 114912858284177) (lf 9298059835337991585850) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114718415) (lf 1071979319612260414) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627475) (lf 878301993096364056) (lf 8560226103384309628990) (lf 12550627475)) (node (lf 34638576115755) (lf 9371783742546483036184) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 9298167936022699835476) (lf 14564368537) (lf 14564368537)) (node (lf 135256306680024) (lf 8560081958509419560968) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 2617319431) (lf 3293461) (lf 1062939682751217700) (lf 2617319431)) (node (lf 31338833174537) (lf 1008906383028650038) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 7822194198753371848744) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 1004393987374891044) (lf 1597603) (lf 1597603))) (node (node (lf 918828891648376964) (lf 3342661) (lf 7231916400593078714404) (lf 918828891648376964)) (node (lf 16040468651) (lf 1008922877850550356) (lf 16040468651) (lf 16040468651)) (node (lf 44535388921925) (lf 9298059827641410191404) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960523) (lf 1044951123838697520) (lf 7449960523) (lf 7449960523))) (node (node (lf 1220755) (lf 3449251) (lf 1071950177185005610) (lf 1220755)) (node (lf 16443138197) (lf 9298059812248247402512) (lf 16443138197) (lf 16443138197)) (node (lf 1744981) (lf 7822320312737077985344) (lf 1744981) (lf 1744981)) (node (lf 130857723297968) (lf 720654014831771656) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 8191210140627843104918) (lf 774708756708950046) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311931) (lf 8265069170114444247064) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056413) (lf 1004407179635572744) (lf 2056413) (lf 2056413)) (node (lf 9372081034555501134010) (lf 7674701293364533772296) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 40133852274697) (lf 3309861) (lf 1071950180540858410) (lf 40133852274697)) (node (lf 97318121824393) (lf 1135014320964337722) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172895966150788) (lf 9297996775047603634216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 950352991003951142) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892722831) (lf 3539279) (lf 1071946878650122276) (lf 13892722831)) (node (lf 16040583311) (lf 7526956208386795044880) (lf 16040583311) (lf 16040583311)) (node (lf 8707854109071898132676) (lf 9372080991117006307372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 1071979318806954034) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12282175639) (lf 756694357259911184) (lf 1098975073886765104) (lf 12282175639)) (node (lf 93696104730989123407855654) (lf 6346391613663047041048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729111) (lf 9298167925027583557696) (lf 729111) (lf 729111)) (node (lf 1675403390463279188) (lf 6125057697579801018376) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 106113677861009) (lf 1008893184392585246) (lf 106113677861009) (lf 106113677861009)) (node (lf 69823216705567) (lf 8264898036627138740254) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 1004399483456716814) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703836) (lf 87970460139534) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1062927584633257998) (lf 1138823)) (node (lf 15369314469) (lf 1135014319756378152) (lf 15369314469) (lf 15369314469)) (node (lf 12819292319) (lf 9371783745845017919518) (lf 12819292319) (lf 12819292319)) (node (lf 2089183) (lf 116008409301012) (lf 2089183) (lf 2089183))) (node (node (lf 7379382255801213173892) (lf 3326257) (lf 127554087092284) (lf 7379382255801213173892)) (node (lf 15772000427) (lf 954873085252239432) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485877828) (lf 8265069178910537269288) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 116009885696042) (lf 15503777959) (lf 15503777959))) (node (node (lf 88520417992841) (lf 3162467) (lf 882796790993616934) (lf 88520417992841)) (node (lf 1450157) (lf 7822176171160722800656) (lf 1450157) (lf 1450157)) (node (lf 44535523155985) (lf 8265096208204882935862) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438324303) (lf 127558314950716) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 972861642219094152) (lf 1134996725959720976) (lf 1071961172301299772) (lf 972861642219094152)) (node (lf 1405154423445192728) (lf 8264916047727113371672) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 2023575) (lf 8265096220299510841420) (lf 2023575) (lf 2023575)) (node (lf 2023655) (lf 8781397851398063046664) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1122437) (lf 3293449) (lf 882786895388966932) (lf 1122437)) (node (lf 12282290311) (lf 1008900885470511148) (lf 12282290311) (lf 12282290311)) (node (lf 11806208975238779568176) (lf 8265096195010743402526) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 122606956314666) (lf 1892581) (lf 1892581))) (node (node (lf 1187979) (lf 3211583) (lf 8707610890496253411364) (lf 1187979)) (node (lf 11879686315) (lf 954876383787122766) (lf 11879686315) (lf 11879686315)) (node (lf 8560262142083443753096) (lf 9371783753541599313964) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241481) (lf 1098994318964588586) (lf 15638241481) (lf 15638241481))) (node (node (lf 10134659219) (lf 3244399) (lf 8707664936990316838954) (lf 10134659219)) (node (lf 11289920815357227327522) (lf 9297996761853464100880) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14027432137) (lf 9371864826031473524794) (lf 14027432137) (lf 14027432137)) (node (lf 17114718415) (lf 1062972120760156228) (lf 17114718415) (lf 17114718415))) (node (node (lf 1319061) (lf 878307490654584856) (lf 1319061) (lf 1319061)) (node (lf 138001528610995) (lf 7822284261949826400280) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777865) (lf 1004380791356112904) (lf 1777865) (lf 1777865)) (node (lf 8523849851) (lf 74770817679368) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10134560903) (lf 3473689) (lf 91270202982438) (lf 10134560903)) (node (lf 26940786647049) (lf 1144021519950659638) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734143692805) (lf 6863008542915004121128) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852597349) (lf 1004399484933111844) (lf 7852597349) (lf 7852597349))) (node (node (lf 17043571204103) (lf 3424585) (lf 801730897652367396) (lf 17043571204103)) (node (lf 12819243151) (lf 1135030262339436640) (lf 12819243151) (lf 12819243151)) (node (lf 12249124504285802504266) (lf 8265060173910305767468) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846266603) (lf 1071979318672736304) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876933) (lf 3416479) (lf 8707908131370195288106) (lf 10268876933)) (node (lf 16376021140) (lf 9298077826646756917264) (lf 16376021140) (lf 16376021140)) (node (lf 102762089264516544363790356) (lf 7600977398250670227520) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 129757943038128) (lf 7674485120582419595272) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 10805829785) (lf 878301993499017246) (lf 10805829785) (lf 10805829785)) (node (lf 11658900736126696767532) (lf 9298113859841822457880) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1826971) (lf 1004417075240370184) (lf 1826971) (lf 1826971)) (node (lf 8389566573) (lf 8560172030501967134728) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 79791760533807327459983364) (lf 3227943) (lf 96767761154096) (lf 79791760533807327459983364)) (node (lf 128104984289445) (lf 900827140743299136) (lf 128104984289445) (lf 128104984289445)) (node (lf 4899528711) (lf 7600923341861002149928) (lf 4899528711) (lf 4899528711)) (node (lf 16443547845) (lf 950357389050527782) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480967) (lf 3424597) (lf 7674728330355460833316) (lf 10671480967)) (node (lf 1071961176731336846) (lf 9297843639466133225488) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 61028197556295) (lf 9297996782744185028662) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788191944845393964) (lf 14965768248) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 12282224791) (lf 878301992559493136) (lf 8707908134668730171440) (lf 12282224791)) (node (lf 105015642841255) (lf 9371657641756916432920) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 8265060189303468556360) (lf 581655) (lf 581655)) (node (lf 2007283) (lf 738665109706276872) (lf 2007283) (lf 2007283))) (node (node (lf 352291) (lf 1144003926154002462) (lf 352291) (lf 352291)) (node (lf 11732696719620923932702) (lf 7379472335485979164702) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15101305037) (lf 122605076447246) (lf 15101305037) (lf 15101305037)) (node (lf 8523735103) (lf 6125057700878335901710) (lf 8523735103) (lf 8523735103)))))) (node (node (node (node (node (lf 155653) (lf 1148555360443678942) (lf 747675607495917582) (lf 155653)) (node (lf 1466531) (lf 878301994170105896) (lf 1466531) (lf 1466531)) (node (lf 106115691372703) (lf 9297933719155262193694) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810645) (lf 1044957718626762766) (lf 1810645) (lf 1810645))) (node (node (lf 110510650499207) (lf 3195179) (lf 1071953479075741744) (lf 110510650499207)) (node (lf 8560081976655523119240) (lf 954868685058244672) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503843527) (lf 7527172394363048755240) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 1004407181648838694) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854089) (lf 3539287) (lf 8781695104366632828964) (lf 26939175854089)) (node (lf 35737416605713) (lf 7084261372214724771856) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644900102929432590) (lf 9371810780636921724982) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726061) (lf 127558314950712) (lf 15906726061) (lf 15906726061))) (node (node (lf 31337759285257) (lf 878307490117713936) (lf 107756703416376) (lf 31337759285257)) (node (lf 1107989974220161190) (lf 7527028270378879615000) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777863) (lf 9371873840927309676616) (lf 1777863) (lf 1777863)) (node (lf 16443547861) (lf 8707601867903835865096) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335435) (lf 3260675) (lf 87970862825492) (lf 1335435)) (node (lf 30239321546759) (lf 864785697394393132) (lf 30239321546759) (lf 30239321546759)) (node (lf 1581121) (lf 8265006123018195828766) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 1004410478975811604) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1138699) (lf 3359031) (lf 1062957274937262148) (lf 1138699)) (node (lf 26941055131685) (lf 1144024267454660680) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 9371900844932887904296) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 1004407181917274154) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11879587985) (lf 3228009) (lf 8560145025396877279270) (lf 11879587985)) (node (lf 1581233) (lf 8264916043329066860560) (lf 1581233) (lf 1581233)) (node (lf 44535388905489) (lf 7379562422871689527354) (lf 44535388905489) (lf 44535388905489)) (node (lf 1648386740300070990) (lf 130856849883196) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 3959676955) (lf 1144021517400522768) (lf 1044949469739221052) (lf 3959676955)) (node (lf 34638710399003) (lf 9371765728147973521432) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973385241) (lf 9372081008709192351820) (lf 5973385241) (lf 5973385241)) (node (lf 17114783927) (lf 7674611221371986198536) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1351813) (lf 3440913) (lf 792723705108496420) (lf 1351813)) (node (lf 26940786663461) (lf 1144021519279570988) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115624206496) (lf 9372080983420424912926) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990887) (lf 14161281084) (lf 1990887) (lf 1990887))) (node (node (lf 11611021445) (lf 3440961) (lf 7010528450110397169700) (lf 11611021445)) (node (lf 130304007577765) (lf 1135020364117164099) (lf 130304007577765) (lf 130304007577765)) (node (lf 99740291179273090748661770) (lf 8265006130714777223212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908937) (lf 122607358115888) (lf 1908937) (lf 1908937))) (node (node (lf 46730922074117) (lf 3424627) (lf 1062942977796014122) (lf 46730922074117)) (node (lf 16308953267) (lf 7822284257551779889168) (lf 16308953267) (lf 16308953267)) (node (lf 15101206673) (lf 9298113878533520130106) (lf 15101206673) (lf 15101206673)) (node (lf 16040927409) (lf 1062977070374420584) (lf 16040927409) (lf 16040927409))) (node (node (lf 10551960965571011592206) (lf 954870333587488792) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 855786745484361882) (lf 8265042148516679974936) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 680011) (lf 950352988990685192) (lf 680011) (lf 680011)) (node (lf 16980599019) (lf 882780298319200264) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355835527) (lf 3473695) (lf 801734202898137130) (lf 13355835527)) (node (lf 31339370061833) (lf 918841538850160698) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111747322053) (lf 9297978760649094119464) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 1004407181514620964) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961376916589078724614) (lf 3391821) (lf 1044925280483213348) (lf 9961376916589078724614)) (node (lf 16040419495) (lf 1144052856904466556) (lf 16040419495) (lf 16040419495)) (node (lf 15906480331) (lf 9298086849239174463532) (lf 15906480331) (lf 15906480331)) (node (lf 16040943787) (lf 122607492366386) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 3342721) (lf 1062946276330897456) (lf 1237015)) (node (lf 34638441930803) (lf 9371873810140984098832) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002018649834406084) (lf 7822347334334842257472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 738678308946083848) (lf 16443662515) (lf 16443662515))) (node (node (lf 106113677910161) (lf 900827138461597726) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356244511) (lf 6346436652957855711262) (lf 35738356244511) (lf 35738356244511)) (node (lf 1663131) (lf 1099000913752653832) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 9002947931467330224136) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 155659) (lf 9408965512754617893054) (lf 792711603769704462) (lf 155659)) (node (lf 10773348923201055662114) (lf 878307491728326696) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 140200686117023) (lf 7600878300367170224158) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826911) (lf 1004392886789505044) (lf 1826911) (lf 1826911))) (node (node (lf 84122371432581) (lf 3326251) (lf 107762877497400) (lf 84122371432581)) (node (lf 1400875) (lf 1135012670153392192) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 9298059825442386935848) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1044957720237375526) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023080250851336) (lf 3318163) (lf 792724797640802342) (lf 1225023080250851336)) (node (lf 1369121227708629008) (lf 6346436645261274316816) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8191291231262545068174) (lf 7822338321638029361206) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906676909) (lf 134155384815672) (lf 15906676909) (lf 15906676909))) (node (node (lf 10330573028832560988168) (lf 927831143100301328) (lf 130849266171960) (lf 10330573028832560988168)) (node (lf 9076653868811560468630) (lf 9371702677753190219800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 9298167929425630068808) (lf 2023635) (lf 2023635)) (node (lf 16980549845) (lf 747672308692598792) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1089541) (lf 3326211) (lf 738671706776043540) (lf 1089541)) (node (lf 10847144904496058220550) (lf 900827139401121836) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35738356228145) (lf 9371846796239801221150) (lf 35738356228145) (lf 35738356228145)) (node (lf 843877) (lf 1062965520469164052) (lf 843877) (lf 843877))) (node (node (lf 1171595) (lf 3277113) (lf 6272640672762163413028) (lf 1171595)) (node (lf 59926403964965) (lf 954875282128011340) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 7084369473998944649260) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908967) (lf 1004417077522071594) (lf 1908967) (lf 1908967))) (node (node (lf 114909770817673) (lf 3178861) (lf 8781695105466144456742) (lf 114909770817673)) (node (lf 12953460909) (lf 7084369458605781860368) (lf 12953460909) (lf 12953460909)) (node (lf 114912858317001) (lf 9298023806540972556346) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718439) (lf 1004417078864248894) (lf 17114718439) (lf 17114718439))) (node (node (lf 1532059) (lf 878294296514854936) (lf 1071984262045827132) (lf 1532059)) (node (lf 67624059232307) (lf 7822257240352062128152) (lf 67624059232307) (lf 67624059232307)) (node (lf 15101272277) (lf 9298167932724164952142) (lf 15101272277) (lf 15101272277)) (node (lf 135256306680024) (lf 792708305234821128) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 13221798021) (lf 3195157) (lf 882795697656070180) (lf 13221798021)) (node (lf 31339370061863) (lf 900827140072210486) (lf 31339370061863) (lf 31339370061863)) (node (lf 565315) (lf 7379472340983537303592) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 129757338665068) (lf 1925283) (lf 1925283))) (node (node (lf 1417349) (lf 3227973) (lf 792723698129174564) (lf 1417349)) (node (lf 11879669927) (lf 1144027563506122819) (lf 11879669927) (lf 11879669927)) (node (lf 13893197963) (lf 7600959372857044434988) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 950367285326413872) (lf 1925227) (lf 1925227))) (node (node (lf 1243039678253408260) (lf 3277173) (lf 936842186350624810) (lf 1243039678253408260)) (node (lf 8929061901273685835922) (lf 7600959357463881646096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 9372080998813587701818) (lf 1728707) (lf 1728707)) (node (lf 15906513073) (lf 1071986468652433516) (lf 15906513073) (lf 15906513073))) (node (node (lf 86441664369572064459407374) (lf 1144003925751349272) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126002723126591642) (lf 8265060162915189489688) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827037) (lf 122604673761288) (lf 1827037) (lf 1827037)) (node (lf 17114816699) (lf 1071931485487333384) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1122313) (lf 3195173) (lf 936842191719497770) (lf 1122313)) (node (lf 97318121824421) (lf 1008908582051905594) (lf 97318121824421) (lf 97318121824421)) (node (lf 7822338331541218279556) (lf 7527109343968265453608) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 1062965521542905892) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731956875) (lf 3408207) (lf 936838887815741476) (lf 9731956875)) (node (lf 12819161231) (lf 6862873421732043227152) (lf 12819161231) (lf 12819161231)) (node (lf 14832738501) (lf 9371900847131911159852) (lf 14832738501) (lf 14832738501)) (node (lf 1941613) (lf 1044951123972915250) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 878285499884830736) (lf 1044931877553012784) (lf 10268893331)) (node (lf 34638307680295) (lf 9298167898639304491024) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 8265096213702441074752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 87970057519112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12953329809) (lf 954852741804097566) (lf 12953329809) (lf 12953329809)) (node (lf 69823350956063) (lf 7379454321087469649950) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 950352989393338382) (lf 6510321749) (lf 6510321749)) (node (lf 139105000128748) (lf 738678309348737038) (lf 139105000128748) (lf 139105000128748))))) (node (node (node (node (lf 1204357) (lf 8389402689) (lf 882783596854083598) (lf 1204357)) (node (lf 11611218085) (lf 1008898686447255592) (lf 11611218085) (lf 11611218085)) (node (lf 12819325087) (lf 7084387480700872769566) (lf 12819325087) (lf 12819325087)) (node (lf 778271) (lf 950356288330924052) (lf 778271) (lf 778271))) (node (node (lf 110512261177481) (lf 3244337) (lf 104464342564924) (lf 110512261177481)) (node (lf 90068884532266470469812234) (lf 918844288233209928) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48933166948361) (lf 8265060171711282511912) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 950356289807319082) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956873) (lf 3473761) (lf 1044926379994841126) (lf 9731956873)) (node (lf 11879686313) (lf 7379454313390888255504) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 8265069186607118663734) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 116012436029500) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 720660063086346376) (lf 1008895936393117712) (lf 936853181466918972) (lf 720660063086346376)) (node (lf 35737953443865) (lf 7379472332187444281368) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826967) (lf 8265069198701746569292) (lf 1826967) (lf 1826967)) (node (lf 8523800631) (lf 7674593206973476683784) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 792714902304587796) (lf 2483200005)) (node (lf 11342766215) (lf 927848737165393964) (lf 11342766215) (lf 11342766215)) (node (lf 4362575929) (lf 9371864810638310735902) (lf 4362575929) (lf 4362575929)) (node (lf 942183) (lf 122606553661476) (lf 942183) (lf 942183))) (node (node (lf 10403045515) (lf 3244349) (lf 7010510435711887654948) (lf 10403045515)) (node (lf 59927477755949) (lf 1135019269370642508) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560226109437932765320) (lf 7084387488397454164012) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257833) (lf 1062972119015325738) (lf 15638257833) (lf 15638257833))) (node (node (lf 1543675923) (lf 3342701) (lf 8560081977201117233194) (lf 1543675923)) (node (lf 1466419) (lf 7084387473004291375120) (lf 1466419) (lf 1466419)) (node (lf 15101206735) (lf 9371846811632964010042) (lf 15101206735) (lf 15101206735)) (node (lf 2089199) (lf 1099000917376532542) (lf 2089199) (lf 2089199))) (node (node (lf 12550627467) (lf 837759151089598488) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 7379562404179991855128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272265) (lf 9371954912317672259668) (lf 15101272265) (lf 15101272265)) (node (lf 16510681304) (lf 8707655911099364409352) (lf 16510681304) (lf 16510681304)))) (node (node (node (lf 2617368583) (lf 3375385) (lf 1071946882005975076) (lf 2617368583)) (node (lf 57728185999399) (lf 1008913531129298998) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 8264916056523206393896) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 950352990869733412) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3293511) (lf 7674638258362913259556) (lf 1171471)) (node (lf 12819243175) (lf 1135023665269669972) (lf 12819243175) (lf 12819243175)) (node (lf 59928820162629) (lf 9371846803936382615596) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 1044957720908464176) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268876933) (lf 3187075) (lf 1098971775351881770) (lf 10268876933)) (node (lf 16443023509) (lf 9371846788543219826704) (lf 16443023509) (lf 16443023509)) (node (lf 64327672045589) (lf 8265042170506912530496) (lf 64327672045589) (lf 64327672045589)) (node (lf 1071986469257216176) (lf 6051171642093026263048) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 8191210140627843104910) (lf 878296495940796446) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570860077) (lf 9298086838244058185752) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810587) (lf 936823494854443016) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 8560145008904202862600) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40134926016521) (lf 3326245) (lf 1098971778305130538) (lf 40134926016521)) (node (lf 128104984289447) (lf 1144016570873266234) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 9371783751342576058408) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1004396186532397094) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 3244369) (lf 1098968476816998436) (lf 10671480971)) (node (lf 1071961176731369638) (lf 7600743184681767469072) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1695823) (lf 7084387493895012302902) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590604) (lf 5570527288) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10671546515) (lf 878294295977984016) (lf 8707718983484380266544) (lf 10671546515)) (node (lf 93696104730989123407855638) (lf 7084261376612771282968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680007) (lf 9371954901322555981888) (lf 680007) (lf 680007)) (node (lf 1675407238955302996) (lf 6272631650169745866760) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 8265006124671624741008) (lf 1008913529518686238) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 69823216672799) (lf 9297915704756752678942) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369941) (lf 116008006647822) (lf 8389369941) (lf 8389369941)) (node (lf 139104597410012) (lf 87970460172302) (lf 139104597410012) (lf 139104597410012))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 1071934784022216718) (lf 1204359)) (node (lf 11611185285) (lf 1144006675268616232) (lf 11611185285) (lf 11611185285)) (node (lf 17114325175) (lf 7379562407478526738462) (lf 17114325175) (lf 17114325175)) (node (lf 1826975) (lf 122605479067668) (lf 1826975) (lf 1826975))) (node (node (lf 7379454313395251101828) (lf 3162419) (lf 129753110380604) (lf 7379454313395251101828)) (node (lf 12550758539) (lf 1008916278633300040) (lf 12550758539) (lf 12550758539)) (node (lf 99135164195684672269221896) (lf 9298086847040151207976) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 122606955462698) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697059465) (lf 3228003) (lf 936839987327369254) (lf 114908697059465)) (node (lf 12953460905) (lf 8264898028930557345808) (lf 12953460905) (lf 12953460905)) (node (lf 53331750412361) (lf 9298113876334496874550) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291535) (lf 129749620514876) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 972865490711134344) (lf 1134986279256612880) (lf 936856480001851452) (lf 972865490711134344)) (node (lf 1405158271937216536) (lf 9297933715856727310360) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 9076798002143725928598) (lf 9298113888429124780108) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023607) (lf 6494019600652427411464) (lf 2023607) (lf 2023607)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 936830091722719252) (lf 10000343173)) (node (lf 15503646887) (lf 1008913530458210348) (lf 15503646887) (lf 15503646887)) (node (lf 106115691323553) (lf 9298113863140357341214) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925349) (lf 116010289201200) (lf 1925349) (lf 1925349))) (node (node (lf 11611021451) (lf 3244351) (lf 8781397866791225835556) (lf 11611021451)) (node (lf 11611234469) (lf 1008919577168183374) (lf 11611234469) (lf 11611234469)) (node (lf 1663051) (lf 7379562415175108132908) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 1099000916034355242) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013707411) (lf 3285391) (lf 93462515351594) (lf 12013707411)) (node (lf 11289920813158002606098) (lf 9371783738148436525072) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101206733) (lf 8265069188806141919290) (lf 15101206733) (lf 15101206733)) (node (lf 16040960233) (lf 1098994320709419076) (lf 16040960233) (lf 16040960233))) (node (node (lf 1810593) (lf 918823944382414872) (lf 1810593) (lf 1810593)) (node (lf 105015911211163) (lf 8265006119719660945432) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 1004384089891045384) (lf 14564270233) (lf 14564270233)) (node (lf 8389615675) (lf 936823494652919816) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208302727) (lf 3522841) (lf 91270203015206) (lf 11208302727)) (node (lf 57727649128485) (lf 864793393975787578) (lf 57727649128485) (lf 57727649128485)) (node (lf 55531042086981) (lf 7084369471799921393704) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 1004400584444756004) (lf 7047258181) (lf 7047258181))) (node (node (lf 43431850270727) (lf 3457353) (lf 90163980468260) (lf 43431850270727)) (node (lf 16040583345) (lf 1135030264486920288) (lf 16040583345) (lf 16040583345)) (node (lf 12249124504285601153092) (lf 9298077842039919706156) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726091) (lf 1098994319367241776) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295441557) (lf 3359103) (lf 801737494722134064) (lf 14295441557)) (node (lf 134152365310100) (lf 9371864802941729341456) (lf 134152365310100) (lf 134152365310100)) (node (lf 102762974726248130400632852) (lf 7822338327135587500096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 8559928836122088685576) (lf 1990771) (lf 1990771))) (node (node (lf 10805829777) (lf 878304192522305566) (lf 10805829777) (lf 10805829777)) (node (lf 1423205656265465914) (lf 9371900836136794882072) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1728715) (lf 1044957718224109576) (lf 1728715) (lf 1728715)) (node (lf 8389566525) (lf 8781532959386884407304) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 79791760605864921497911300) (lf 3260711) (lf 855780696961564720) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 918839888039215168) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217785703672605851654) (lf 7822284270745919422504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 116009617260582) (lf 16443547813) (lf 16443547813))) (node (node (lf 13892706439) (lf 3473749) (lf 8707745998485074772004) (lf 13892706439)) (node (lf 1071961176328683662) (lf 9371630615761105649680) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 61028197556239) (lf 9371783759039157452854) (lf 61028197556239) (lf 61028197556239)) (node (lf 110016824868412175078228012) (lf 122608297689144) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12282159239) (lf 837759150552727568) (lf 1044932977064640562) (lf 12282159239)) (node (lf 135801968418983) (lf 6346436649659320827928) (lf 135801968418983) (lf 135801968418983)) (node (lf 974871) (lf 9298077857433082495048) (lf 974871) (lf 974871)) (node (lf 16980549875) (lf 7010501413119470108680) (lf 16980549875) (lf 16980549875))) (node (node (lf 417827) (lf 1144021518340046878) (lf 417827) (lf 417827)) (node (lf 12953575611) (lf 7527046288075924013086) (lf 12953575611) (lf 12953575611)) (node (lf 16980386013) (lf 1004407180038225934) (lf 16980386013) (lf 16980386013)) (node (lf 69826975227967) (lf 6272631653468280750094) (lf 69826975227967) (lf 69826975227967)))))) (node (node (node (node (node (lf 286725) (lf 1148555360443547838) (lf 7010510423617259749390) (lf 286725)) (node (lf 1351717) (lf 837761900606865448) (lf 1351717) (lf 1351717)) (node (lf 140200686117047) (lf 9371720695450234617886) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980353229) (lf 1062972117136277518) (lf 16980353229) (lf 16980353229))) (node (node (lf 92919001325703) (lf 3244331) (lf 1098975076840013872) (lf 92919001325703)) (node (lf 1044928033423917192) (lf 954870336271843392) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893165191) (lf 7600959370658021179432) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 1004410480183771174) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 3359067) (lf 8781713118765142343716) (lf 44531361898505)) (node (lf 35737416572945) (lf 8264852992934283558928) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405666967755) (lf 8265042165009354391606) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127639725) (lf 129757338239032) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10330573011789929414664) (lf 900827137522073616) (lf 114354578489400) (lf 10330573011789929414664)) (node (lf 1107989974220161174) (lf 7822176175558769311768) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023641) (lf 8265096218100487585864) (lf 2023641) (lf 2023641)) (node (lf 2007269) (lf 8781388844198808289288) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597579) (lf 3285391) (lf 936836693356052500) (lf 1597579)) (node (lf 56628540153895) (lf 864785690951942188) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356260921) (lf 9298023791147809767454) (lf 35738356260921) (lf 35738356260921)) (node (lf 1013431976714764448) (lf 1004417076045676564) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 2885804043) (lf 3178809) (lf 1062963872007028816) (lf 2885804043)) (node (lf 33538393350187) (lf 1144024269602144328) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311039013061) (lf 9298167911833444024360) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282128667113555558440) (lf 950367284923760682) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14027071633) (lf 3260777) (lf 8707718977986822127654) (lf 14027071633)) (node (lf 1450129) (lf 9297933711458680799248) (lf 1450129) (lf 1450129)) (node (lf 53331750395921) (lf 7600923351756606799930) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718443) (lf 134154579509308) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302683) (lf 734173610880778264) (lf 1062963868517138492) (lf 1302683)) (node (lf 67624193466427) (lf 7084387477402337886232) (lf 67624193466427) (lf 67624193466427)) (node (lf 6510288969) (lf 8265096221399022469198) (lf 6510288969) (lf 6510288969)) (node (lf 16577781943) (lf 8560054936911655288840) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1613957) (lf 3457297) (lf 90170691354660) (lf 1613957)) (node (lf 31338833174565) (lf 878304194132918326) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115624206496) (lf 6715389554328785485864) (lf 106115624206496) (lf 106115624206496)) (node (lf 1892547) (lf 14966587452) (lf 1892547) (lf 1892547))) (node (node (lf 1417361) (lf 3547567) (lf 7674611236765148987428) (lf 1417361)) (node (lf 15906250925) (lf 1135020368882270286) (lf 15906250925) (lf 15906250925)) (node (lf 13893214411) (lf 9298023798844391161900) (lf 13893214411) (lf 13893214411)) (node (lf 1908905) (lf 116010288382000) (lf 1908905) (lf 1908905))) (node (node (lf 1243006692703223812) (lf 3178869) (lf 1071950177184972842) (lf 1243006692703223812)) (node (lf 12550824083) (lf 8265006115321614434320) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 9371900854828492554298) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040730801) (lf 1071984269629177960) (lf 16040730801) (lf 16040730801))) (node (node (lf 10551960982613777399830) (lf 1008895936929988632) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126004372998078634) (lf 9298059816646293913624) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 679963) (lf 1004396184519131144) (lf 679963) (lf 679963)) (node (lf 16980598971) (lf 936823494652952584) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11208417415) (lf 3490079) (lf 93469226237994) (lf 11208417415)) (node (lf 57728186064937) (lf 927843788759089210) (lf 57728186064937) (lf 57728186064937)) (node (lf 125907840344261) (lf 9371765736944066543656) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 1004410480049553444) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961593089371192508422) (lf 3440973) (lf 1062939679261130788) (lf 9961593089371192508422)) (node (lf 12819193999) (lf 5829855753602429288464) (lf 12819193999) (lf 12819193999)) (node (lf 14027432133) (lf 9371873825534146887724) (lf 14027432133) (lf 14027432133)) (node (lf 16846250155) (lf 1004407182454145074) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080579607) (lf 89619861889040) (lf 855780690384879664) (lf 2080579607)) (node (lf 31339772796967) (lf 8265096187314162008080) (lf 31339772796967) (lf 31339772796967)) (node (lf 8117540287063797563540) (lf 8265069192104676802624) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846348531) (lf 765699906710355976) (lf 16846348531) (lf 16846348531))) (node (node (lf 10805780625) (lf 918823944785068062) (lf 10805780625) (lf 10805780625)) (node (lf 69823350956091) (lf 6715371534432717832222) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056347) (lf 122606285078542) (lf 2056347) (lf 2056347)) (node (lf 139105067245805) (lf 8707908112678497615880) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523849825) (lf 78069352562702) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 900812295390167080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325111) (lf 8264961087021922041886) (lf 12819325111) (lf 12819325111)) (node (lf 794719) (lf 1004393986301149204) (lf 794719) (lf 794719))) (node (node (lf 92918464454789) (lf 3391789) (lf 114359947362360) (lf 92918464454789)) (node (lf 10994520700901422022666) (lf 1135014321366990912) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 40136939708425) (lf 9371846801737359360040) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1062972118746890278) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023082331250702) (lf 3375457) (lf 792724797909237798) (lf 1225023082331250702)) (node (lf 1369129474381414416) (lf 6715371526736136437776) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8781650092566125297806) (lf 8265060179407863906358) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484301) (lf 122608297689148) (lf 16980484301) (lf 16980484301))) (node (node (lf 88520954929289) (lf 927848735286345744) (lf 1062953972912341048) (lf 88520954929289)) (node (lf 35737953558569) (lf 6715389545532692463640) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728663) (lf 9371954905720602493000) (lf 1728663) (lf 1728663)) (node (lf 16443547861) (lf 747672308961034248) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 6494019607249497178132) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 918828892922937388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592313) (lf 7822338308443889827870) (lf 4362592313) (lf 4362592313)) (node (lf 876645) (lf 1062972117538930708) (lf 876645) (lf 876645))) (node (node (lf 1269899) (lf 3309881) (lf 6494001601647080685604) (lf 1269899)) (node (lf 59927477723179) (lf 954875284275494988) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035209) (lf 8264961094718503436332) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 1044951123436044330) (lf 15638257865) (lf 15638257865))) (node (node (lf 114910844690577) (lf 3195245) (lf 792726996664057898) (lf 114910844690577)) (node (lf 12953460905) (lf 8264961079325340647440) (lf 12953460905) (lf 12953460905)) (node (lf 14027448525) (lf 9371810782835944980538) (lf 14027448525) (lf 14027448525)) (node (lf 16040911055) (lf 1044957721847988286) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671579283) (lf 774708756306296856) (lf 1071986461069115452) (lf 10671579283)) (node (lf 33539064422427) (lf 8264979098121896673304) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368585) (lf 9371954909019137376334) (lf 14564368585) (lf 14564368585)) (node (lf 16510779624) (lf 7231916385199915925512) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 1105927) (lf 3227925) (lf 936838893184614436) (lf 1105927)) (node (lf 26940786663433) (lf 918841538581725238) (lf 26940786663433) (lf 26940786663433)) (node (lf 614467) (lf 7527046293573482151976) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 130856850292846) (lf 1990851) (lf 1990851))) (node (node (lf 1679493) (lf 3260741) (lf 792723698397610020) (lf 1679493)) (node (lf 12819243179) (lf 1144027568137027662) (lf 12819243179) (lf 12819243179)) (node (lf 8634004080183119200394) (lf 7822320301741961707564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 1004410480854859824) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268876947) (lf 3309941) (lf 1044928579018129450) (lf 10268876947)) (node (lf 12013838485) (lf 7822320286348798918672) (lf 12013838485) (lf 12013838485)) (node (lf 1990867) (lf 7527172407557188288576) (lf 1990867) (lf 1990867)) (node (lf 15638077617) (lf 1099008065611399276) (lf 15638077617) (lf 15638077617))) (node (node (lf 105014166282383) (lf 1144021517937393688) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227823600260169882) (lf 9298077831044803428376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810643) (lf 116007604027400) (lf 1810643) (lf 1810643)) (node (lf 16846315707) (lf 1098953083654209544) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 40133315338247) (lf 3227941) (lf 1044928582776586282) (lf 40133315338247)) (node (lf 92919941079177) (lf 1008913531397734458) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 7600896320263237877800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 1062972118612672548) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956871) (lf 3440975) (lf 1044925280483246116) (lf 9731956871)) (node (lf 16040583335) (lf 7084234350616960499728) (lf 16040583335) (lf 16040583335)) (node (lf 15906480325) (lf 9298167914032467279916) (lf 15906480325) (lf 15906480325)) (node (lf 59930564993069) (lf 1044957721042681906) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10671562903) (lf 734173610343907344) (lf 1062946276330930224) (lf 10671562903)) (node (lf 65425170161703) (lf 9371954874934276915216) (lf 65425170161703) (lf 65425170161703)) (node (lf 729171) (lf 9298113881832055013440) (lf 729171) (lf 729171)) (node (lf 2007157) (lf 936836692550746120) (lf 2007157) (lf 2007157))) (node (node (lf 15100813457) (lf 954870333990141982) (lf 15100813457) (lf 15100813457)) (node (lf 34638576148511) (lf 7527028273677414498334) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 1004396184921784334) (lf 6510321741) (lf 6510321741)) (node (lf 139105000128732) (lf 765699907113009166) (lf 139105000128732) (lf 139105000128732))))) (node (node (node (node (lf 1335429) (lf 211114554818624) (lf 936826793187835918) (lf 1335429)) (node (lf 125905692598437) (lf 1008913530189774888) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 8264979101420431556638) (lf 17114325179) (lf 17114325179)) (node (lf 1843423) (lf 1004399483859370004) (lf 1843423) (lf 1843423))) (node (node (lf 110512261243017) (lf 3260721) (lf 107762877497404) (lf 110512261243017)) (node (lf 10994736881380117200906) (lf 927851485340483656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729259970569) (lf 9298077839840896450600) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1004399485335765034) (lf 16040911015) (lf 16040911015))) (node (node (lf 10805715087) (lf 3514795) (lf 1062940778772758566) (lf 10805715087)) (node (lf 12953460909) (lf 7527028265980833103888) (lf 12953460909) (lf 12953460909)) (node (lf 44535523156041) (lf 9298086854736732602422) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298226494919463764140) (lf 122609505796156) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7969714099905612644488) (lf 1008885487811190800) (lf 1044939574134423612) (lf 7969714099905612644488)) (node (lf 11511056563710617518104) (lf 7600833261072361553944) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2023623) (lf 9298086866831360507980) (lf 2023623) (lf 2023623)) (node (lf 2023667) (lf 8560036922513145774088) (lf 2023667) (lf 2023667)))) (node (node (node (lf 4630683653) (lf 3211529) (lf 8707655917696434176020) (lf 4630683653)) (node (lf 15503532199) (lf 954857689941966892) (lf 15503532199) (lf 15503532199)) (node (lf 4362575921) (lf 9298086841542593069086) (lf 4362575921) (lf 4362575921)) (node (lf 942187) (lf 122606687879206) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3277117) (lf 7674593222366639472676) (lf 11476787339)) (node (lf 59927477723173) (lf 1144026468625399884) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262138234951729288) (lf 8264979109117012951084) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608430249) (lf 1071972721200316458) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1812111379) (lf 3162479) (lf 8707655929791062081578) (lf 1812111379)) (node (lf 63225878470707) (lf 7379535378184181071888) (lf 63225878470707) (lf 63225878470707)) (node (lf 14027448465) (lf 8265060181606887161914) (lf 14027448465) (lf 14027448465)) (node (lf 1958095) (lf 1004417079266902084) (lf 1958095) (lf 1958095))) (node (node (lf 1319067) (lf 878304192119652376) (lf 1319067) (lf 1319067)) (node (lf 94905178124557991190806554) (lf 7527136356769936703512) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843417) (lf 9372081013107238862932) (lf 1843417) (lf 1843417)) (node (lf 16376463576) (lf 801715504489578504) (lf 16376463576) (lf 16376463576)))) (node (node (node (lf 4765048839) (lf 3408153) (lf 765703206855852070) (lf 4765048839)) (node (lf 57727112241161) (lf 1135014320695902262) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 9297933724652820332584) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1004396186398179364) (lf 1876069) (lf 1876069))) (node (node (lf 17043571204107) (lf 3375433) (lf 8560081973902582349860) (lf 17043571204107)) (node (lf 11879637135) (lf 1135023667417153620) (lf 11879637135) (lf 11879637135)) (node (lf 100344827939109294114947140) (lf 7600977387255553949740) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7181262891) (lf 1062965522348212272) (lf 7181262891) (lf 7181262891))) (node (node (lf 1253525) (lf 3219847) (lf 8560145027595900534826) (lf 1253525)) (node (lf 11946721428) (lf 7822338300747308433424) (lf 11946721428) (lf 11946721428)) (node (lf 64327135043605) (lf 9298059838636526469184) (lf 64327135043605) (lf 64327135043605)) (node (lf 130857723101360) (lf 6124958618387998687240) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 8191210140627843072142) (lf 819744752982736926) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723839311917) (lf 9371873814539030609944) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827019) (lf 950373879711924232) (lf 1827019) (lf 1827019)) (node (lf 8389615725) (lf 8707718961494147710984) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 40134926082057) (lf 3162407) (lf 801737501433020464) (lf 40134926082057)) (node (lf 128104447402121) (lf 1144021520219095098) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302198343) (lf 7379562412976084877352) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 950356289538883622) (lf 15906676933) (lf 15906676933))) (node (node (lf 113810124955787) (lf 3375445) (lf 8560145024297365651492) (lf 113810124955787)) (node (lf 1071953479747289230) (lf 7822104113566684741648) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535523139655) (lf 7600896327959819272246) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788191944845590572) (lf 14160461880) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12282159251) (lf 774708755769425936) (lf 8707746005082144538672) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 8264852997332330070040) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679959) (lf 9372081002112122585152) (lf 679959) (lf 679959)) (node (lf 16980549875) (lf 6493992579054663139336) (lf 16980549875) (lf 16980549875))) (node (node (lf 303139) (lf 1134996726899245086) (lf 303139) (lf 303139)) (node (lf 11732417495893935570974) (lf 9371702681051725103134) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 8389369933) (lf 122605076414478) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 936836692953399310) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 7674728318260832927758) (lf 1335431)) (node (lf 15369347237) (lf 1144021519011135528) (lf 15369347237) (lf 15369347237)) (node (lf 140200551833759) (lf 7527136360068471586846) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 116008409333780) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793297612932) (lf 3195187) (lf 130852622024764) (lf 7379454317793297612932)) (node (lf 15772115115) (lf 1008916280780783688) (lf 15772115115) (lf 15772115115)) (node (lf 99135754527527676485877768) (lf 9371873823335123632168) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 116009885728810) (lf 1908841) (lf 1908841))) (node (node (lf 10805715081) (lf 3309923) (lf 1044926379994873894) (lf 10805715081)) (node (lf 11879653521) (lf 9297915697060171284496) (lf 11879653521) (lf 11879653521)) (node (lf 44535523123217) (lf 9298167919530025418806) (lf 44535523123217) (lf 44535523123217)) (node (lf 1648386740300103782) (lf 129756532932668) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 972865490711117960) (lf 1135014318145765392) (lf 1044942872669356092) (lf 972865490711117960)) (node (lf 1531963) (lf 9371720692151699734552) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 9371900864724097204300) (lf 1777753) (lf 1777753)) (node (lf 17114783987) (lf 765686707202113544) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 1062930883168141332) (lf 11074084997)) (node (lf 15503515783) (lf 1135001675037114412) (lf 15503515783) (lf 15503515783)) (node (lf 106115624206496) (lf 9371900839435329765406) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876163) (lf 122607358967856) (lf 1876163) (lf 1876163))) (node (node (lf 1417355) (lf 3277119) (lf 6494019616045590200356) (lf 1417355)) (node (lf 130303739125925) (lf 1008919579315667022) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231115) (lf 7527136367765052981292) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 950357389721616432) (lf 15638241481) (lf 15638241481))) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 882798990016839722) (lf 7748434236364146507923)) (node (lf 11289920815357025861650) (lf 7379562399781945344016) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14027432081) (lf 9298086856935755857978) (lf 14027432081) (lf 14027432081)) (node (lf 16040960209) (lf 1099000917779185732) (lf 16040960209) (lf 16040960209))) (node (node (lf 1810581) (lf 918841536568459288) (lf 1810581) (lf 1810581)) (node (lf 138001528610987) (lf 9298023787849274884120) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777817) (lf 122606285029384) (lf 1777817) (lf 1777817)) (node (lf 8523833403) (lf 1044909887320424456) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 1044926383753330726) (lf 13355786375)) (node (lf 31338833158153) (lf 878307492936286266) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 7527091329569755938856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 122606552809508) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789811215) (lf 3539273) (lf 855774093315080228) (lf 43432789811215)) (node (lf 16040468623) (lf 1144037461594194016) (lf 16040468623) (lf 16040468623)) (node (lf 12249124504285802504260) (lf 9371864818334892130348) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15906726059) (lf 1099000916437008432) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220741) (lf 3383707) (lf 96761050234928) (lf 1220741)) (node (lf 134152365310100) (lf 7822347307946563190800) (lf 134152365310100) (lf 134152365310100)) (node (lf 134704738771141) (lf 8265060184905422045248) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679219) (lf 6051198663690790535176) (lf 7852679219) (lf 7852679219))) (node (node (lf 12953329823) (lf 864780749256523806) (lf 12953329823) (lf 12953329823)) (node (lf 1423205656265465900) (lf 9298167903037351002136) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 2056403) (lf 1062972116733624328) (lf 2056403) (lf 2056403)) (node (lf 8389501021) (lf 8560226073697495678984) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 79791760605869319544422404) (lf 3309863) (lf 882802294725836848) (lf 79791760605869319544422404)) (node (lf 128104984289417) (lf 918841539252813888) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893181639) (lf 8265006128515753967656) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 122606687027238) (lf 15369543845) (lf 15369543845))) (node (node (lf 13892837519) (lf 3359063) (lf 8560226089090658467876) (lf 13892837519)) (node (lf 1450033) (lf 6198817656675055681552) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 7379562420672666271798) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944442740780) (lf 122608700391480) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 6715326495144419672198) (lf 878304191582781456) (lf 1062947375842558002) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 6862945483724127797272) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038938879508502) (lf 9371864833728054919240) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980549861) (lf 7231862342004387381256) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351843) (lf 774711505823563816) (lf 1351843) (lf 1351843)) (node (lf 106115691405471) (lf 7600833264370896437278) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843421) (lf 1004410478573158414) (lf 1843421) (lf 1843421)) (node (lf 115457101795695841518534718) (lf 738668408241160206) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))))
set_option maxRecDepth 524288 in
private def p36476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f1a413c1b3079120760fc836706750f7692b80551fa60f741164473903a003a1fbc7651fc90f060fc822b045a0db402a8fd305ce3d6a003c8bd1f62252c15183af048622f47d881ff1bae3f1c15382b51f4a3f8405886df05420e7c2398fd9000e11341e08fe506aa0d447b18fbd1f7210cc0fe8139129a3e5417082e31fa63d6c1b28339113a227c451881b103e209c44888bb104a0c441fb80d701b6003a4a6c1fd075e090c1b38339113e207c43c925704563f4c1eec68b05d23f8a1e0c2a31f8e22f47d882b51fc20a9c7d28fbd1bae02c436f84731fb2199c0ff82a1073e01141d782431bb60f7440d8877113a25347dc834f07860f041a383b91ec63f4c90e92571f2a08d4929802b1246115440f85e9129213c43ba87d50e2d495e0fc8369045608a434580551fc60bac7ad5253875e090c13882e51fbe3f8c34286a2929b07f43af925306750f7645e8fb1086602c436f81ff05420e7c45987dd07b9001e0028007006e3d8c1aa834f1fca3ee4333875f067e227440d89470fba1dc2239c04508a213bc239871702c61e344a6525386ca0d9c7e9923f85c23e52916d245062148762a985571fb237662288dd589de11ca231c44d0cce155c231494d88a211cc38b92290c0616bc2b443af83fe0ebc151921d075e22f47d8894b8cf23f8415a8fc690bb255444e4831831a20c442e43af875e3ef249ac8a112a2221a3f6c7ed0ba61fd2419c7dd07bd0196032859c9047114423946fd80d216722aac8cf076324f44a643af917a3ec47e38433126a3f940229253057a0b247d28fe103f61f8c1d78f63069e3ee41d4923f245a0f6a1d7c8bd1f623f1c219804524a60b2449a8fe51fc21f8c10f8661057a3e9436881fb1bb2375441185530aae15547ec845108e6134437e892d125e206c40f8883112648fc14983af076202ac05385cb120e20cc421810d061d208e45e8fb11f8e10cc0229253059224d47f28fc71fc21f8c33087751296208c45a83dea4ab1bdc1859251125d494e45e81ff044219cc33c875a8ee7233c413894d0ee524d649a82bd246549464ab8892a45707fc90e49358cfa07fc90e8fa503f622f47d88fc7126a48fc441881b1f7a22cc21983d8926b3e941d4922a905f20bc49a524f92aa21da926c82310f5492e3688290a4931b6c36e85e8a47f0a8c91f52478616491643b89551121490e0be838aa48310dc185523f85221b441648fe0a47b1234354523b88720c2a91cc8792427255c44248bd917a484c16a8fd2a42722f49099223246f0e8c7e35213a4260b0c45e826d24123f6491b8fe503fe011411086791fc23f1c7b185570cce3ef421387e30eea252c41188b507b948de45e826d246b0b0c919c1ff0cfa4872911c2cd1f4922f645e8fc6a3f704e419c48bda4463f4c8fd8fe5117a0e84915c3511f7122f67ca92231fa648ac7d28fbd084e0da40fc82d305a23f8c7ad868b00aa08c443d8823117a48c63fd83f8a45f209c451522b85863ef49118fd31f2a0da48fd8fe50cfa07e49098f6303fe0e8c0228221048609ec1a88fdf1f721a1c09c922aa45b486c459522b8672227c40f88790455488e7e391fb1fca19f47ca81f924263d8c1618fbd03fe0b3c7d28045044209ec1a88fdf1f721a1c09c836707520ce444f881f10f2090c90082db1eb5487e1908325189547ee7ca82c303fe47ec9118fdf04f6487a911cfc70fba3ef432d82550d0e488c351522988a2013433f846ea44b1144026867f08e1488e7de865b06d23f4c9098f631246207c49789490eea1dc42a985570c6e3f64228804d0cfe11cc2688fc709de3f8437e82af059e3e928fdcf9524263d8c7de9223048609ec7ef865b0d0e48942a985571fb21144026867f08e212343538927104e22b48fd8398a44b3e54911827b1fbe3ef432d82431f8e47ec1cc88a9103e25243ee8774a4470b0c7de92091fb2199c9118fdf0d0e0954912922790ee206c49086a2a44b3ef412a868710a707e4115482b9056214a911c2c3244307fc90fc673243b0114110521b92aa220a90cc87912ae227a90bc1fd0016013c19e8363048148460fe825506ce484290ac1251edd484e0dd8f6ea42312ec005833ca41f0b347ca520d8b5e482e3028568919b2544466520983fe013433f8220a40f24c4902c95110dd480e37480b905412476411891d0c7148060fd8055045947fe42191fd92be217a8d9d1b3085646928fdcfc7086a3ef28fcc0530d0e08b28fbc0b90bd147d630b8623100a178c28548dd928623728f9c251048a3e0a8f8c61723df16dc31341d1834e07428e8c61923a147b60fc81f703f642b28f5cecf1d9a16728f4c7d10f9e195225dc687045d12d625d85850969479e22885630cf611ca8f2c45109ce19fc0b18472a3c71b8c37085e8a3c316f40cd51df835206ac01551dd92221aae4ad88f88d531aac31686a8a3b712fc26c51d9899a144a8ebc7c50ca90a1e0ff8201050d47560ae819aa3a7186423f84c70a5a14328e8c47f0a21473e3e68808a39b131c27951cb831a472642f895f10a9471e2df819c878f219c48b8960833f1ba42f44195833e16240ca43c5878e179c1e251c58d0a1b54390471582ea06bc0ec47078e0e1c5432a51c38362074a8e0c097096d46fe1f491baa37b069c0e951bb82d6071a8dcc0af016617a28dbc1fb07460a428dac1f7041d) (ReplayFast.packedGroup 6 0x3e046eb8ddb035a3f1c15b82ab1fc23e941e19279242a084c7de80071f0207dc05880d3005a011c7ec866b059a495c7ca8877048e4a22034c069084a1da41cf82751f8e253445e4275873e3ef40038f81048e3e541668fa5241e220c4aa88b3084a2272034cfd304263ef410280071f02375c6ed8275236e3f1c2138cad18960e4c1b4826117263e547ef85bf0d2a090416c806900ce3f8c2ce87990ff63322911c5bf0335483e7de80071f0207dc1238f9505ae3d6c053828ea36f0d043b442758ed20e7c0038f8103ee090c94a8fa504ea3e5491191e684eb090c94a8fa50ed20e7c0038f8103ee09d47ef865f05b246dc7f147699fa6084c7de82050ed2090c7e3842724d622f4435895510ee0c7465a83a3250d22ee36d92788ed31da47e982131f7a08140038f8103ee49a4123920f1f2a3e9416b8f5b014e3f1c213926b07462e441478393110a0b644ab8fe3117648c2934cfd3042608149348fa51f8e49ac1d18c48a4d3081494a92691f8d488e4aa886b11791da67e982051f8e49ac91187691f4a4a54907cfbd000e3e04123920e8ed308149358fbd084e084c0038f8103ee375c6ed83a31892091c1308f951fbe1a5416b8f5b014e0a3c16c88851fc6255c45d876906c648c23b4c205048200740348067069a16fc3b4859ca4470c741028fc724d63ef47e98427042632d41d18fa52446090c94ac8bd10d6255443b9294a4473ef41098205244649ae003926b1f01488e21380071f02312c65a82470746488c7ca5267a4ce3d6a94ad2571f794a1e92b8fa487370d8c1cd525f8daa497a91fcfe31eb60fde36a926684274a1c7ca82d71eb60aec7d280a7250e3e547e3821305aa0fda45ec0071f0207dc91f43f78546001c7c081f71fa60e8c147888712a221bc1068665058e3f82109cfbd000e3e047e392871f2a084c15d8fa5054608140fb82611fbe1a5416a8fd3084e0e8c1478887110625444aa886f116622f41ed8039058e3f647f084510ce21f8c1fb8654a50f0aec7d282a31f7a001c7c08247250e0b6c7ad929380aa07dc949822d0c5a18cc106928324cd4a4e0fb887710f225544ab886b110a08343179266a50f001c7c08247054607dc7e983691f8e4a1c4aa886b247f083491b820b0cca3f946ea8fe0a3eb16142c391f4916f24f445b421385763e941518fbd000e3e040fb86cd058e3f847e3866504263e54123820d10d6255443b8883247e3f4c92f82dd1fc5499e0538292a4bf1a2c92f523f86d2499a109cfbd000e3e047e382c71fc2199436682bb1f4a0a8c0fb92930426000c16a8fd3084e0e8c91f8294a5270a8c435895511064a4c05382d71eb54a4e36680071f0207dc14948bd85463ef40038f8103ee084c105865f048e3f7c45e8f94a52317e42b4528f8b761b2c3d9528d83ee091c1155257800e3e0416682cf1f2a3f4c1239256a517182c3f7528992aa21ac108528790ee220c93352858c6608c2941d21b10d5234648688d0a503493c435527f90d6255444180071f0207dc16e927da4a60a4293dc1f7042549e627284f10bd149de24084b8a4eb092c7ca52738ff635da938c4e30bd149be3fd871ea4db1a1c3535269800e3e0415b9268a4d70aac15b8fa524d33f8405886df24c9499e1d18291051e18cc0048230a4cb0aec15052638fc61bda241c48300554986226855708c149760fb82a5014e0a3c443895110de084a8dbc6d5236e0a424a5c0a7129546de443895110de08327b1c6d5236d375633a80071f0200b401c80351fb23d8c22885631ba948de0fb86690419479e441887705220a3c3198009045925364378951116a0f624a5c1f7054a0a3a45ec6950402001c7c081f70426195c33286690cd63f847f28fd90eca1144419c7050ca9206e0348240875f012c8f340079f8e22f47d88fbd0866206c41986330c5e0ebc1388fdf000e090c45e921d1f6120ce1d7881b04e23f7c4a586851fc63f1c419894d1fa51ebe3d785870f6d252e7e383af103609c47ef8fbd000e090c45e8fb10866252c1a88fe50cb6487618586a3112a24964a88924929b0bbc40d4833929a3e9491b8832929725347d28fb9075220ce1d788bd1f623ef4219894d1f4a07ec00382430522207e4a58882836b06d40d9802a903725347ca8fa503f6001c1d782431f7a20cc40d8fb906ce08ac43c881f110a227c7e383a9103a18dc148481b917a3ef47d8921d106625347ca8fa5000e0ebc1218fc706a23f9492e8fe10da21f8c92f881b11660f7a92ec3af117a0a2439e8fe3117a3ec44a68fbd075e497400382431f4a3e5441986d51296497e0fd8877110608b40048292a4bb22f421c8fb0a4b310cc18548339f8e3e543458fe30c6625347d281fb000e20cc1488293246e029c92c8fd2906722f47d88fbd086620cc1d782431106206c4538398906725347de86331f2a1a2c7f183691fa63e940fd80071066206c4418293014e4962419cfbd1f2a0d9c7dc8fc706a23f9445988bd1f6210cc0038832a4b73f8c92cc2f31eb5494e36a8fe2a47f220c40d88b307b1206640c800e929b22f47d88fbd129a48762198fc6929b25347e9923f03f225347e98fbd000e0ebc12188bd1f620b9c7ad924707b9252e40d894a929b253440d88771f7a0ebc12188bd24ae3e5413882e50eb1253600383af048622f47d8894b91220c2a44ec39f07b2)) (q (ReplayFast.packedGroup 6 0x243c2f885a90c4214543ac866f1f29314e25d8c5303be2f92629c15518b2100462484bb13fe280430a8fe103d207b462a8b7d161a059c629885f12be243c39687330e4e22f46288c570a4217c443d4c53834a18540e280df0e76314225dc15518b2186c25d91e718a912ee0aa8c590c36314c1f0929f17ca4a8462583e507d2312425d8c46a5470d041e252a198a60f842214c5398a62f9494fd29f1fa73f4c625529f82aa316494ec40d0885314e3c18c570be2055462c8fd31896100462481a50c1e1e644ff8a010f121dec3c38c53088611242d08407188e46ec42f895f121e18847ca83330f6a2c342dd852918994a6e30587f0a5330d041e45297900a4a56393872d0ca94a362df81989fa720547e9528992be243a943c61d080a05ec0e9528583d617fc0e04fbd83d647ba0aacfd31f7a055293fc79d24fb16ec36287b4a4d705b40b8802a9f7b3f847de8c549fc3185c2db8fe092bb257c4ae52698d8a1d6a933c7c724bf181c38787f0a4b71e740bd925786820e1a929c1570381494614f86549fc307c47f0523f8f12314a918c6c50eb1104e20984ba82ab2044625414f82aa053c0154fb18c2e3ec290ac6171fc147be30b91e78bfe47ba7f2c81518ad25664ad89589fc718541f281a5038d3f862ff862691f323e446cc95b11b13f4e3c18c5691f7254c47d4fbd8f06203c62b4fb991f2256c42b44018f9a1e6430d8401100d3ec62db88b29f4b05bc0cc4f958f32186c35686550f961c9c4024f5b82e606626eac54b0f0a478c32a49178c361f043cc8735100922f63bb877f0ca9219e48b8866916717f431348a380da044244fc799110b1e24441c5b10f6121ee2d48620841f00e410748778c0211942b3486f80fa206e43b895510691a6634d86990b3912ee3e683dd8f4a201a1e0c65b0d4508ae100869b1035084e0038f8104563ec4459822b1f62084c7e980691f72001c7c08fbd06ca096421688bd10da255c454839884eb18b4317871e8457084c7e980691f72001c7c081f704563f94334875f04ea0ecc7d282d1059a0b4c7ad8f951fc601541b6868b046221dc43c895512ae21ac44f833d000a0f04108427580d23ee41158fe50ebe001c7c082131fa607dc25d8fa504ea3e5416b83dd1eb6029c14b888712a22284437833a84eb12ec7d280691f7208ac7f2875f000e3e041098fd303ee0db419d88a3127a21f4444887b1eb60b7c7f186d50d1609d243dc0a700aa4a1414b44bb80d23ee41158fe50ebe001c7c082131fa607dc16882cd05a63d6c7ca8fe306da0154345833b243208c2115c0071f0212ec11586650cbe3f843a58fde897718cc43d8fe309761d047f0487b80d23ee41098fd310f60e847e3487b800e3e040fb83dd1f2a18cc0348fb904263f4c1b686d51f4a0b447ad8055046221e44ab889f0c6e0cea1eec2cd05b2494c7d2422b84263f4c0348fb904560f74437c3651f790f761098fd300d23ee40038f8103ee0f747f182d305b20b7c7d28f951eb60ecc02a80a7052e221c4a8887b078208a21eec63504263f4c0348fb9000e3e040fb868b1f2a0b3416b8fa51eb60ecc0538297110e2544450833a845708ac7f084bb07ba3f8a25dc2131fa601a47dc80071f0207dc16982d905be3e947ca8f5b09760db402a8887249a08c21eec22b1fc2084c7e980691f72001c7c081f707ba255c44284bb1f4a0b441668f5b1f2a01541b68769046112ee0fb83b3055a492a1eec21307ba3f4a115c2131fa601a47dc80071f0207dc3a58fdf09763e941d9822b1f2a0b6416b8fe31eb6029c14b888512ae0f7649c926e8457084c7e980691f721d2c7ef8dd5000e3e040fb836d04960f7411544bb84263f4c0348fb9000e3e040fb82d1059a0b4c7ad8f951fc601541b6824b09761da643d87fb12a224ec38f43dda502084213ac23100120a5a109c275000e3e041098fb104b23ef2109c21304e90f061238fbc84eb001c7c081f704ea3e5416a82e105de0bb47d88fa51fc63d6c15283f7110e254443788bc84eb3f1c13a8fa5000e3e0415582751f4a001c7c088bd252621ac7ad895505e6497c7f1427580d23ee40038f81059e0ba47d88fe30d160f0443b895510d622cc45e4069800e3e040fb8fbd00d23ec412c91e70ed221ac4aa887711063e5413a8fd3242a3e9417383dd1eb5485613a8fd311063e548f3876910d625547de80071f0201a47d8825924be4a4c92d520f808600aa441c2751fa6479c3b4886b12aa220c0038f8103ee0b8417782ed247e3e928f3c0691f62001c7c088b385623f1a13acfbd00d23ec42168275000e3e0412c820503ee22cc7d291b71fc21994159830b129a08328dbc6df01620b0415048b39f7a01a47d8842d000e3e0412c82a50ed222cc436494da4a221b213acfbd000e3e040348fb1073e09d47e9842d1f8e0ac44a687689baf0da4345928c9167255c44ec89306151da67de80071f0201a47d88259117909d61cf8fbd000e3e040348fb104b207dc1dc8fa5054a22f44358955110649f47de80071f0201a47d882591f4a0a9445e886b12aa07dc17791e71f2901a6102876900d249ac7e3406980d20b3c7d28275117a21ac4aa888300d20b7492980071f0207dc16d92668ed309d403480071f020e7c1dc8fa51f8e0aac93f88bc84eb01a4109cfbd000e3e0412382d51f2901a63b48069000e) (q (ReplayFast.packedGroup 6 0x2c348dd87ae82c333145c98155164601c45128a29268e32f405085291ed637340fa81610f3a1e643cd8797195a33240b4880f0aca331c2f585ed19861e049574161a68e32f42d4860f144a28a40b0856510f615ec0b48913195a254c46d849f0d3e1ebc95b87870ef6331c4078cc9083e4a544054161944a28a42f685f11986331c2d88160a68f289451485bb0d8a1ed43cc8cc9101e4d1c66353458836076630e81d88f6f33140aa8a2514521edc99dc393195a4adc663880f19922f963ce861b0e6a107440547b7944a28a43db8cbd00ee2f9466185b10c0a4c9466381610f021e6c3cb92afa55e1eba5f2c7b7197a289451485ed17ca33244078cc7256f182c3c192b70f5d2f965f293448f6f289451485bb0d8a150c3da87b70b1a164c2cb87990f361e5c25884b9199219ec0208085101e19548ef8cc70e02182c99d534982ce2fe22b4c5b10ad14d1e30585bb0f061ec43d787ef0f361afc98745698c0a152c0b1856898af186c62b53458aca4d0e2919341819232fa5f2c16702d22fe45f28caca67f12042ce533d8a6e14fc6608cbf08ee116424e52a5838a1724280453388fe14cc25c45698f1215a2948c76f0f591fae0b485658b52183c0c692a510f50586305854b0f024a442b287ad25a60584338930f0fd611ba99dd1e30ea14ce62dd93378d8a1eb299ac7830feb4b4c3f787f5261d2f9630d841f17c94cce01d8098a6631fd43f8932f8e024ae23fac7090f161fd2996d1c302a6057c995c0bb00554ca63cc9327901e3322992c5b1144a28a44078cc90f321ec43da877916194c8e12b90b2a64312942ce531f8aae3b7298ec76f0f5d17ee30b85fa91b311dc8ed849d11b2239298dc17303354c663cc93178f621ed498ac77b16194c4e30a8167038d4c4642c818ca61f1f143e18654a61b179c3f9530b92a6236a971d2e30f5d4c2632a88bd260f1e5c3d653058e124c12966c78325994c163808654a60717f494353018a2e336a97fc421259d22ce30b88b29143254445052fd8f3a4bee3c187b0a5f31e743da52f78f061eba97ac53b0ea128062d98a0087bb187420f83dca5e74b7446b455b8a92156a978c11111b6254c42252ef88ee127a976d2dd10854bae2d89290a5d307fc1ac52e78f321ec2944c35925120d6a414c00f121a20a2500c78d14014b963368654a5c71cf43f644138c36104a970c5490282157262bc5150a42149c6608c57197d4a260248220918f11fc9444849918e212296fc85910893e6e7f48f8704963e6a96ec95f11d54b6e3e387830fdd4b6603880751729231642c88c4a523152c94848778a9621da96bc5890b361ec296ac6070fd71c3c3f552d38f361ab43d652d184923eaa967c61b0f32201a966c7ed259a1ec2948c781252128062a5860314014b3638487012541474629891d0a5970c942204385898e17a21c1c3830b360e12964c5d30baa0f22963c48701394b160778130a58705cc0ab8198811b0234040802aa5830ccc224520d8a96483295fc54908b2156295ec03b01a522964af88a48e731ce495c52bb88ee23fe4af88ff0afd4ae63cf87a30ca9482e2a5920aa50f185c2a085b50c4949460ab91c38c160702478c94311e13166039818c98af1ccc23f84c70a1531562a286289897187420c91c2940305742b4434ba3d20d2a4ffc1a7250d12ee2a785e88697103c1e483cb069649420aacc4b1fc231540aa87af097631644ff8a01101e315c30592b78d5a4abc95ac7c30fdd4ace29b8510a5631e743d845fb8bf614f431252af8d724aac32a52ad80e6061a851c45921454aae38087c50fd54a9e30e92a6a553169c2948620a54f0ffc8e152918c0615a28ebc54b252121a646388689897312c0aa87af097631644ff8a011022204c62b8c550bfa185c2db86b90d5a18943d887490f2e475c3f552a5922621664a98858a5431e6c3cb8654a53f182c94bc7c70fdd4a26399850a98a305a41f78c5090bf4a2442f4c518b52183c0d28c51038d48fe3e587c90ca947262a787c90ed912ee25d8c4b01471e6430d840b01453f9630d87cd083220327e9c54b0c0215a2626c54b0ad12f960bd8c4c96fb152c2b244bb8f3205545f287ad0c362df440284bb0e7a1d0c7e98c57102a31540f7862a9fa7182c3f54b7d8f322df27cac1ef0c4d2f960aa85b718aa2f9440a8c570f821fba628d1c90311313e0b38fe2989b07748de4be598aa182c7f244bb89762f94624c7990c361084051c7351015028605080110145311e2fe87ee89771e6425d8b7d8f82312462b4b0d8d723e5225dcb0d188e2df425d8c570f3231260aa88150f6216dc62a44bb82ce18543cc861b02aa201c40283e10976217c4af890f18921fac39e87ae989317ac2fe860718aa313c293887a897718547f181cb09763122623c5bf0f3205543d844bb8c36037c62884170e7620320aad23f0f06315c0aa8c591fa631542db8c47189612ec3cc861b13fe28042a985ff03c207bc3bd87870c4a2f9458692951f2a14f42a08535101620146278c4d08d631443e687cb08b2037c624871707a61d4c16d9014a3cf1c9c8ddc77b0f0e1952629c7990c36314a7e9cc471fa5314e3bb877f0f824a5a623c4bb02aa31643cc861b13fe28042008c4918a6202c40283e1087a103420387630f822f946238c570c2a06948dd885f1fc207a44af8c5516fa) (ReplayFast.packedGroup 6 0x32f422c931d0ab142360478b23197e149c0b086c7172616ec2f885a90c42244435587af0ede156422b9027a49612c27caccc5198e023c5918f9518af14a465e8c57264d3e5604781f5196a330c6629325198d32d66628cc70c12069c65a4f6f88ee140265ac1610d8e17c45c985a90c42023c5918a25145232d465e80730f5e084c3bd8787101e33243cc9295262e1d64402858504e61a7491f4cb582c21b1c48886ab0be218745c985a9264e16ec5128a290f321ecc3b7855908ae12c42c584810f0e46ec91f895b899217a2047c8db011d05f60be895a926f16dc31245338e1e1d6a04ac90f23fa0712047ccc502c2023c3638937198202549a18cbc812b02542dd8532926f023c28c934091fb23a447e47b791ca476a047c8db011d18ae2ff893682eb05d4015408f998a18ac047812323222e4c2d481610bda188448886ab0aba156c3b784570f6e32f422c93408f6f16ec3659265096d18ae6629191172618ac0c285a9011e17b431089132616150c99e8cbc8c5746440478f95172617b43158f6b0aca04740b2816703a22fe2315c55300da023c7ca816101921b1c2a18331212232f48f28497211906860d081ad034e32d45fc83ef038d023e7ca9353011d16d62da862a811f023c7ca90270f6e4d42481c343027d023e0b08f951726240c0c281411ede025404787b7198616c43028567189a0324847c67b08dd1ede662908f214617b45c985a91f2a05847b78621012a24444898cbd0d564c2c42c855d030e1dbc2bd87b6a11f33142f68b930b5218840b0806d211e428e2a989031f2a05845c981851ede023c04a8cbd0192428a9aac4c70a15428e65f846d21454d4e2ff8628a6a3058c661534fa36a2534189534d897e14029a5c5c90a014d260ba813ea3f323e424e508f92221aac2ad91f92681240e7ca908e875b0eb4460406980d2001c1ac447d88fa240a9a3c5b50c494cee338846ea5f33ee40c3524384660e2a11cc23924854ace2fc85ad0c494aa639992a58f82201227fc4bf09fd49be1a08382a4cb165c3d9524b8b2e1ed290bc04b08dd47ee40c88a68f6f1edc24f51f988ae116465e86cb09693e560938f94a3e71bb43a951e582c2479414586cb0ce211aa8f2c21b0432208a7cacf95023e084a7cac1ef198a07745fc81610d8e0cc47ca91918ad2330a7cac06d172616a40b085ed2406243c48891fd25ba1aac7ca80c9197a32fc22c855b030a4644914828a9f2b01b45c98167020605841218a27144612342dd86cb0a6612e425a8cc108ea115c4a9855b01c2038c017814300fa11cc41b4dd588fe12c24b2c5f90c4d1fae1c987ea92bf017c2ce495b82ee00aa4abc4d709fe4b7447149558ef237524a9c611254925462df93189293080490b49458d0a49ba4a1c04523c9231e29888c692831864959493d8c1e4aa2107c66b041d24de30b8f94925f080c932492b849e47ca0fec1fd23f5247e12b91f8923707ec92541c98c2a0722114c1f904510cf60fe833c867707f419d433f83fa0cfa19cc1fd067108b60fc822c846307e4118429383f60a4a147c1fb051d0a560fd8294852307ec148429783f60a5a22fc44d08bd11862268460841b07dc10645018c2214022aec5490ab915662a48558839b18540e641c58c2a07120e5c61503951ffe30987fe8a0b184428244ff8c2213fa281c6110a0508460fb8210841707dc105482192a22082427c951109d20e64a8883891572544455447392ae11ca486c9571291232e4ab88ca909b255c426486d92ae21b2480c957125d23a64a188e8908f250c423476192a61d8246ac95311a923864ad88e091cb256c472488f92b6223a460c95f120122c64af88b0898b2304262490b91822592484c8c11281241e460892a91a72304469447d921a11f2420c90d108120ee486883a917f24f445f48ad927a22b2428c93d10a118e64aa86389033255440c490592aa24da41fc955107d1d864a287608c73246c31c4903923e18e22e5c90b0b95240648385ca91c324242e5457f920a15fa46ac9030afd20b6480857e898b2384262447d91aa11f2007c82d001d2096412800e9043208400752cf8d0e08be0fc822ea55f05ac0e3c615038d480e2d486218c1e18828ecc1a703b605bc0e951bf8c2a46fa8e7c5bf25f1118e01b846287ef07ec1fb41d18c3a07428e4c61b239d471e30c91d888d71144235447188a211c23b6c54f0ed904fe2a8813e844307fc110424184020902314c6170c51189e30b86268c4b185c312456d8a9615b22b3c54b0acd15ae2a5856a899f1154267446d88a211b2237c45108dd143630c850c8c57185c315448b88a6122a150c2030541143e30c850e8a17186428545118c321442289c6190a25203630d880c900b186c40248098c3620227c0c0071f010d36102834ca37b05cc8e341d78c3a075a8dbc61d2379074e30e81d283ab18740ea48078c36201a405c61b101527fe0ef89fe995b1f049674c558f3e4722475c203236d21ee10192028e2b187438a41978056053c0b6819682c321ec0b048db8bfe185c0f78c5490f717fc30b8b9302aa16dc7ca86270c4a2c8c0f0851500e22fe430a92870bf614d465e8cbf198216ac23b84bf01be1404475895f11ae210c42a849f0222099c0f0934903191ede34f87ae82c333145c98155144a28a43db933b02c117ae3e587c90e5a)))) (q (q (ReplayFast.packedGroup 6 0x1044114ae988aa17a2007c907001d219e39a91c8880f023c0ef921510ce2e645cd8b9d15d22dcc203880f173d26be03a8110880f17b43cc8401172206943de8caf278226bc5c785bb080e2e544058529127a1c64399890f172e4b7423b80df0a0932be30d85ed0c1e152443091fd11c2243c25e93c7127a14845ca88c7172d219e90a93cb1966219c0478b25864a2586201844090cf023c0ef921f19da059c30a808f03da15245928cb919de32bc6688cf10bea01cc3dd879507ea32ec65b8a23034a2184431886711c21aac42c88d512c212f40c6847508ee1ffc1c98ce30e32055428586c70a5e1ebc66d876f257d32e62f693bd127a243c9d493d123fa2fe465c53a99976023a659d27f2796023c0ef8cb3243f300c602880f275132ce9e58cb319db33ac674880f19d932ce0b386150b764f2c04792150a9232cc6778caf19e21b142fa87bb0f2a0fd465d8cb724fa1ebc51181a50b2e1dbc430886310ce1aac47088d512c215643ff845709f612c42988ce299770c949d04cb38b76023c2f686c51976145490f927d0f5e165c3b784b108ae156447b91fd1972288c5fc8cb2a43f1b142dd81ed035a49f43d7858d0b26165c3cd84b10972114433d80411046182427784e30eb617a419791e9003e026265dc6c50bda16ec9e3927d0f5e243c48885970ede47f4355855908ae12dc03693d117f2487c65cccbb101e32e29e8ccb1101e32ca90fc08f0fd6487c9d0c3fd08812c965928b27101e4e829e7c799279b1cd44054ccd8e6633329e5c0a3011d4f262058440a78f17b431053c58e66142a9e1c79924f91b0636087aea783203c5fc8b9f08022e429dfc45923394ef6669880f19a926c6205873b101526be4d889af0f3210045c88bf9171e101c9ddc80710164b9c3da87cb0f921a3c3378654a77348fc40253b787de069448791fd255d4ed630592da8d87086c14146b78d6e1b0c32a53b38cea4ec636c8654a75f0c7422053ad8f9a0f225c9c0df1726140a9d5c6cb0f694ea60ef8c06a74f0a7c1e553a581be07129d1c6090bd1288e0d28a22a74307b45944ae983da2ba245dc4c90c1213cc0db88baa42b48545cc85a919d148562d285a117352c960f68b24944b01c43f545b991a621d2047ca25011e16e490a808f03d628929cfc67708dd122e245859ca73b037c7b7539b8ab223f426f53998be6476c47e8558a72f1ef44604cbf997e07129cad1fd03914e4e0b8809ca7231f34406538f88fe142a997c709265d4e3625f88c0a62f1e5c3b64a25a62e28929c5c04708d94e262cd8198a70f4c2c48986209993033c0154cc7808e331633d84709453037c0e44a25998a023c5128a29198e203c4a88cc8a70b11dc27f53838b7e4e0636387b481f7076407ac0f501f600aa8e6c52f23994dfe3cc87b4a6fb1f049bdc79910094dde2c2859903354d863608654a64f19fc41152f98a4e18828fcc0df021946462f685a10c422464424810c9f2b23c448a4cc199821572661c55b19831aac4888620997f15ec2804cbd808e208a65ac1570329315e36284b897f30fbc0d292ae832f05c40cb4b938b9207124b2c5ad12c92c8e02e8282944f165c289408fa62e023a511c3f326250586023846e811f331c0b085151f2a023c9a98cc4811f023c62b8b2282c33e545c981610b3e16942d48cc312ca33120b0c161232116d60b380df030e116e42c9326834302b40694161998e4d842fa8f9526f616d465e81610bfe18a429e8535197e330422c847723f215620b0ccc70b6a32f49b081a117f24dec2fa808f164605841218b93144e288c66286211222246435588490ab2157422d8459028632fc9bb8cb48b6b3e542da50a38b36074a0d0cf95034247bc66241a1972617d49b0816726f64be40a281430282188448886ab0ab22464424890f23fa2e4c0b385f50aca428c65e8459197e18240d0537b82c21dbc9bac6c70f5d4d867ca808f16462e4c0398cbd0b6b16d48518cc48b6b15042da52f9a5f215728fdd30b093906865c981671f2a023c59181610486289c51181c1034204341cc80d701b647ea7cad317198e3e548c853298af606327cacf9526ea33127cac1610d8e15245c99361197a16ac7ca8515011e2c8c311853503c21ed46608bf90f22184423b80df02ce4ca29bac1610d8e17d45c99361197a16ac0478b2300e63e5428a8243144e288c3108911122624643d786ab26ea21243b78143028a156422c8cbf26ef14bc9bb8cc0a6c34d849bd50a382c21b242dd90a2a6f7331c2dd8f950a8233140b086c921454de6020809aa6ef043408980dd01b20c2c4148898a6eb2e4c2d288fb263a15729b9c05901354dc60b3936f81be254a9b6c41926d14dae3c487b0a6d31f344035367900e20141f087190396140c9b2c8f110c94d8e98785e8a6c3058436592f6a6bf13ac06952e18ede4b829aed24b096d4d6e20d92428f431e841a2876ca6b317f449b5357853a0f2a9a8d1b901a54d1626587290a153e569928f94a68717fc94353418362076299ec4570961240e25088f991f215620bbc17712054ca646a932790c623bc4a953258bfe24da7cacf95262f289451492b6a5a700ec069801b0135499606a9344a3cb4b4c846d30f0fdd3e566628cc71f2a42349928cc2a1474ca43da508d82c21b1c2f88b930b52023c5918cbf0a4e188448886ab211a) (ReplayFast.packedGroup 6 0x1bac50d875328e71ec435691baa8cf17642e6880f0fe23192a19c5d90b9a204c40787f112c23202772c1a50c32186c30b85950b0632a464f852123aa319ca19890f123247f442481c9038a04341d183b302ce01b47728b8d069e066aa19c61b0c2e32a42ec85cd278e3294a3385a9171a1e24a1951d58c36185c6548619193e14842ca858317f221948fe8847121e043403693c7194a51cc2d491d5171951ce30d86171952186464f85210bb21734a33c6210be21fc465553c78b424f1a504c2150c32176c2ec861b0c2e17342c18a091952327c63a8521079a0f2c1a0834f06a20f846338c4d02d6519c6524a09842a176c2ec85930c2e160c5048c71079a51c61a887b094130b2410a821f03fe176c2ec85d70b261654a3583e107ea0f2c5048c5b070e0e2c1a2823d0caa51be39586eaa8db0d041e6546ba8d651b44078c72a8db17642e687f0a8d718642ed85d90b9a160c1e68341069e0d443f98c4d101e32746328ca30a4205aca33c5a1278e217c0e54f4d842a0b24a34481f86260b24a288215103e047c7a6946728d3187430b8bf30c362fdc2ec85cd101e1fc45fa54678c32176430d86170b9a037c64f8c9b101e1fc464e54638c3218745f480df18dd514e5fb8bf3101e2fd27a6c2c90c36185c5908b1d28a6204c589481f8626029c16494510546518c212881f0206511c18486330da21b5444a88911e463d34926921b24020a3c74783a305de3cc240fd4510626518c21280a7059208541519453020a377c368881f0525514e21280a70546176c2ec944706124f8c31986d10daa22545888f23249a0e8c90094531e6151965908b1d101e2c7aa31c6170b2a18742c180c703ea51860ab819a862751441899454a8b731fc63d851918f151261b38c6486270c4c75082150c32185c2ca861d0b0607a40f380bf01a2055ca2d8ead0a8e3a740cd843301122fac63d8b130202037c6f7431385923ad410a821d0546186430b861d0376384c06880c7017e07d4212945b1d5a151c24694491b8e00bca308def020a0144189807d10722252a30c6190c3a0404031804f1cea0c2c0fc8895249a08b448f868b1d621d0c75c54498c2e18642a3848d01325124257804f00ba3aa47588e750cc61a1ca2fc22d28bb1a944838880a8b7186430e94570212042c6f78dc728b3016408054578c32185c58e8b190a322c5aa2ac2bd05863a5aa29cf4d05de3a3aa23d4470611514615182bd05920b0c71d8e4d1c8e38fc72184330da20c2c44888932436240414883a91c820d44728866124c50dce1b98f051d8a097472f544f8b7e1ed21b9c3731daa098472d437384b2099c735437186e615f41b8544d8b7616fc04f544b806246d2903d2070df151262559228a88f4f7c1495445a48a08b2a20c4092881510e23b851d0a0151060f293fca87f16c4301878116f950f639784850a154d8e3039362a87712b4338804108e150ce2df815d1fa650cc2b554398a3647e29cdc5a3273550de33686750f5950d62b8857b0c42217c0e354338f3a05cc3d9819b2863010433884ad08dd44560ac85669f7f3efc87290b904a63e0a7dfcfbf048e097c7cb4fbf9f7e092488a43338666501a857c6770cf61fb27c5cf8b04ba09441348f729f1742bc131824b1f1542be8578f76a85f50bc8a790ef054a45b2a17d42f054e0ac4864542fa1ae0aac89a403d807a027aa16c361027a0d32a15c24b041950a61258251219d45d63e0929aa1a343448ba90f9056a43a28bac2b105664662868d0d122ea0adc8b354278cf20882a12c329088133062d08cc0a847044ca10c84912314f462d093d0a15f095c857541f8a0617062e08620a83b077c22247a39012202c3d1923ea83718145be45338a7614ca9f5d3eb1221171643288f110c6185406f847711aa17142805419846e1a7243bc4cd005516be2d78876a82f16bc25c54158086011c2b34807a572202a076c0ed01de00aa39cc8070e7220229f6c52927d9504e3529411920e21d2a07c1a70c120702a06c1b103a9502e2c48599096d4cae061932aa8131e541ba5349819a00aa2dcc5b908bd06be0d79348a80f07b42225405907624a2a01c7110fe1500614c83c4a7ff178c404417582f205d29fec0f103a94fee20480f103ad428e2ea85d3081a428c9fcc40d100d4aee30892baa7ef06a426785e897232e440e6539b8be611649cd45b588ee16d29fac2a105d61f2c40653f3854a0acc1589150a7e30aac156916ea7df012c41153ed80e615922dac0730b691a4634986910b394fae47284da8abb17cc26d88fd0ab94fa6387871101a54f9e0b481889a3b347461e83f51b6d156e22c855aa7cb029c14746298a6a18a29f1c3fd27c30a641e553dfa426224a9eec47f0a6212e29d6c1ad27594f6e362927d16e71ebc2cb878709722dcc258478b8f161fb29ecc70f23994b261a092c8a7af1ccc9aa53d58e321d4a9e9c6ad0f5d4f4642f93c6a783181c38784f2a77b16ec9d4c6c5096117ae3cc88070bd6202a96cc0b70055487e07f8512880f023c0f88406a42b1d343124b91a6ca1412203c08f1722101a676c7830882338e5cd87ec97232e4466dca3b147a4ada5c8c1ed172132e639b8cb38a5e143a657c05d26652e6e3a587ae97231e0c3d787ed0d8e1b143a4870f02aa02845c892d900d2149c2948cca972325dc4bc92b696e7)) (q (ReplayFast.packedGroup 6 0x2bfe367861d04822bfc341871f07e20fcc5f34be99db21b3c764801d047608d457f83a11d820d343b292631dbd2bfe30d861d17d22bfc63a428f86320c4c151831b1d920b2c74b83a31bbe21ac927921b1ec63b6c148828f0c660024053822d1be60bc473c4ddf83ee16442c985950b06083c105923723d600d476f84ef075e385a636cc6917d20fb463a4c5f9bbe38bc7a88f3b0ac650ea5f8ce0d1d05225e02a822c86330c4c2ed85d917e2395c44b8c5f1ce231b472d831506320b7416f8e63079639946f483a328c62c42636c73d05fe0b2a62fce5705461b5462f8425062e398c1658e5b18da399491e8de9014e4804a23523d884a1b5430c861d015a0bb4729868b247a040c080804f248e08b291ed44706120024a224c6d8e32186430e83e11ec60be417a921b015a018c448810102060c2262fcc6d18be0c6c72d4c5f8e32186430e82ff05f20bd4056806318be0402636ce570546186c30e8c6d1cb65094731923d073e0ea4211837b1cb950961518e5718da394c3458e5b0546186c30e8e63247a0e7c21b842306c6491c4294c6d85aa31b43458e52a47b395c36a82a30522486c44892411cc5480608487491cd13836345822c912f031c44b83131cd60a8c2ed85d924020c5c9f180cd1c19480644b83130c2e1874a12489797e20c4c44b92010dda0c6c165489783020a8c21283171cb6225c72f4e0d9c6a06ec7068e5b1cbe0d841ab876508821094201834d003a225c1858185112a3704492923d0135225e44b839ca4030c4c9008e6ea84b07d471a5201858e396c73186190c2e165430e85831cbe10cc06680c7017e03449008beb18fe31ec5898c790a32037c71a8e691bd207d40dd8547020202240cd52019cb6398c72f84331cd6186430b861d05060a2c11a81011bd238d40fa8191012e0d842a386751cd211bc08492011ccd49560568100a403124459f4897861622b444b4c6d85aa0b7416d8e531ce237a4900923907ed2fc618982a305820aec7318e6f1cb631b45f851d5818e07d2772c05519231a1c1164c6d98da394c17282e11ce21fec7324c6d992237a47728e7105d239942148c6d0c5a18cc3f092549dcb1a2c6364c918162186430e82e705d6399473884290d160c2c44a924d045a013c0298101022a3702636c055045a493c448924098bf045c71a4bf186260aec72d82c11cde02c415185930c36165430e829917e2317c73882e905ca3994729838b1cbe0da46094c5f8c3618745fb8e6305461b3c6368e5305c239942148c5ba84a30a25f8ce5b1cde02c430c861b17e2350463a8c5f1ce21b3c6368e5305c637a406f84f91c6a316c59e4c6d8c3218746364c5f8c32186c6a082eb05ca37a406f8e35167a047c1404bf19cde398c30c85930c3616545f88c5f1ce20ba417582e51cca37a472983ef08520154114924f11220c2406f838b1a31317e05886190c3a1b3c62f8e5318db1a2c38f893b120a4934448822d061a013c02a8103020237a262fc6190c360b8417182331cca37a41f78d191c6a037c27c8b3318b7049c7344bf19cde186430d8c9f18b639c43678bf11ca60b8c6f480df09f22c8473481271c69316e2c9861b0b2a0ba41728c5b1cc90c4e15e831298b70fbc1c58c6697e3186c30c8c9f0c3a2fdc345871f127624149268891045a214c18680e323a92bfe1fa8c5a9237186430b8c9b0a36325240fc71328ad0c4ea2882150bb6176430b82c905860c4c40f8ec912362fc457f83cd1d820ea46384bf18c3a185c5f986191936047c58e80df1be602b4a2c491b85920b0c40f8ed91d920c4ca2882150c32176430e85cd12362fc41a88aff0fe63b7c08f87e317ea2c7c06f8c9c97e33b2430c85db0bb20f3476083a928c631bc588812701963b4428c8c6c95ff372c76c8ec90bb216542e68583069e0d4470b87f31dbe3b140cd87e317dd246e16482c3103e3b64764831328a2085415186190c2e165430e85831be6045c0568101009e01640318e7915fe51a45048c9118be0d8c114887924262fc448d4c918c363b9463a4a098bb6176430b85950c3a160c1e693e31411317e76485db0bb2317c1f083a307ea0f2c62d4c5f9b963b242ec85950b9a160ca3583a9101e3b041a78ec503361fc470b8bef830a2e2a57fc2c31be602b430e8619022e040402c821515fe2fbc6488c5f01a205ac1fa9457039615a48fe8b1b1e9b243c9e34c919d92185c2ca861d0b06315c5888bf187e60ea47658ec1080628261a7819b03e9207e16182c928a2085440f8a091e9a2fbc5f8943318bd315e2ed85d928d92fc65f78aff0c3216442c1816b07ea072c43291fd11e2243c0688bf11632324408f8127022e38042918c57190d2fc65f88b1728ae17bc25f86210ae214025f8c5910b06047c09381171c02147428c8c5719092fbe30c861b193e2c8409380cb022e519c64c4aff8c3218745f88aff024e032c08b946717dd317e30c8b0f18c2049c065811718be519e28c8e009e9b282410a8617018e2c72504c81f06260b0c164821503fe185c0818f4d1412069477283f3039221a44b1946728ea51dc63154798b26160ca39d4730f6951de2ec86170b9a1fc4653881112c231faa3ac6190c2e1efc3ca87ff0e321d4c3ab80d10d8a151aa33c1a507e6072443489630f7e17642eb85930b9a160ca1994670f2a203c3ff87190fe2) (q (ReplayFast.packedGroup 6 0x320240fcefb08723b223fecc71102631d238ec61b0c3a31b430d861d0e3a2fac1f98c828e3b186c30e83e507ce2fda344c5930c36165430e842305da0e2231cc3f507e23052318c61b0c2e329c4088ca88b973204641880f18fd0e9e5898b1d10262c8218cc0531c190c4e1f78d2e8613108c16a8388851f0da442940a9814e0a4a016c31306320a3c01680a9054600c4105886b249e486c4368893074e0c22214c053045d0e9e1868105074e0bac1738f251e6610a418543a7a48237ea184c2ff03ee0a8c16583a70612172c39e8631061a0414702891f1bd518c6151830d02160bcc39f830b1e5a10a478b45cb8c3618747928e9100a608a411683630c660a441cf83a30d123cca184c6190c3a172c05680630202040c17882ed06123c942148f328b97186c30e85cb1e4a3824082894b06120e7c1d483a3084a3bcc799837b0845172e39f830d020a042c70043a79d423ae439e8eb1123e39d417782f11d4a37bc2148105061102a6016828f05fe0c6418980a905960a8c2e58eb91e4a37841d382a3015638249498e910076186c30e86311e8e197c106886b10da486c449894b073e0ea41d18ef31e660dec344463180ba09dc04e84af1e82042440f40ab8c32187405545cb8c32187439e85cb1d62377431880ab1c0918c639e8f1b25263a3417786311e5e22441d1921b1295172e32f820d10d621b490d88930b96371c6e886391b764a4c4a58dc307460bbc6e94639861610a41798dd28b97186430e873f0b9602ae05680aa8b97197c106886d11260c2c32f820d10da224c2e5463185e21cfc18585cb8c620c32054c2c1005a0a3c18c82a30b9621b444980a8874f047c72740a985460c2c1d784250546186c30e82990152172c219886b12363bf492782e708460ba47048363074d02a679282e91e1d00b614783190546186430e871d005a02c4054863906161ff408082e700b2374c2148dd08ffb0c64147871d054600b416080a906160a643fe83af06162744219891a93a33a0c1708f0e8ffb1ff494085ca92373bf41708e7e8ffb1c6417f861b0c3a088c345885305f60d8c344c423084a0c2a2e5c1f7041e082c1069237006a197c33285ca8c6318c46fd81091e2d18c62198f01021237da1d7c429085a3bea054c2a301621c7431c8031041621ac92786190c3a0c2c1868105086e37ec08082e3009e2fc2016c319051e1c7417f831305460b2c016886b10e6493c90d890511a20ebc05486310c321874344830d020604140858e01015a040402780631c1a3a223b0c6d505251a263b0863982060c32318c06d0b22160c2598749096d02a61518631007219ac376871d01520a8c31c845f054618e430c8617061a040c3b086890a3e14a43898d948ec3186430b84eb0a8d1a2630c861d0d1118e630c86170c3a134418681030a8e18e4344cead1bb61b541fb82931c020294a2c46398c32185c306c5270a3614946c040ab822a5162054c631091a118422f85490be6134431c86d507ee0a4414980ab015218342c88583061a1a2428a876109611a2626d88e325ba23043df87230e3e1a2428047618a4e1b2448d46399d420c2c2198e9c8c631ff436a8ea8875f00b402384ef0cee3764237848d075e2bfc318402d841600b410646318cee011c277846f0c621b546ec886b10e2486c4288293000618e40b18760875f123457f86310daa00c41d79283041518c675889d10c612bfe32f8685282608321d7c48d0062082c438887310ea214441d8907075e197c4ecc6850d490ebe1d78eb113a312a4756810b06190ebe246855305260ebc004807d0216058c71584a91c4d1ff67548f1307ee0a4c7b18dff00123cac70682ed1d0d18e602384ef1bb211bc2a983af0c63371c2568eb0875f0a4c006814a805b19a432f866b0c6218bc32b802d0006001401880350c720a4c44388a1075e3c4c7128f3f06a63bac1d4833e875f13bc2378761075e3d2ca188de48ec336f42568e2a8e3b07dc15188951122481490d820f041608340018031006a195c317865f0cd219942e582c1052618e67548e131d7a13bc2b193ee8b97317c7a2428f86360a3c18c831305463b2c2e582cb1d2e377c435924f243618e476d82ef05e639e49498df28c731b541fb82931be600241768e0d1cf1172e1478ecb06320a8c1608ed90cca0834435924f05ce0b841748df31cf23b6c1d2c0551c190a3e2ed85d907c24f8414782bb07490e9e02a8228874b0a3c18c82a305823b64332820d10d6493c1d28e79074e0da476243a790a608a434580551db60bac6f943a585460b0476c8665041a21ac43a882f120a02c410181f70c32186c30e82e505c63b6c6f98be913a208cc57f83a5074e30e41f88c0c874f186430d83f307de34621d2c61b09f213f476883a507e60fbc06f8e3f024e2cca1d2cdb91d920f84151861b0c3a0e9460983e318b50e961d383a1074a1b3c306861d07e21ff438e89d90c721be437b85f70fc61d842e54aff8cca083443a882f10e620ec30d861d15fe1fec60d4aff8c3638fc57f8be701be2cac1fa8b3c97cf186430d8d4107ea33da57fc6cf0cca186430b8103023e049c6e58ed10062014403e84f90df2148c69e49d18c322bfc4e8946318de2c4427c8e3f024e3b424e8cec90c32186c1d08ec1068627441f98c9f143e037c01580c51641274630e89d12691) (ReplayFast.packedGroup 6 0x10ac2178efa97cf20ec4394a098b26160c3d8402d863600b249ace351c6e091c72146899ba2096c73143af875e377412d8e6a875f097477942918d2e090210ecf2d18d9064605582fa805b164c2c187b5126a07fc0c885930b0600b412185d90bae2824201821d0d2a0b84177824100420b2437591bb0f61087610e8e79032228242018ec5126a164c2c187b106a23b041b3802d0522064497d85d90bb64f8c16494551b720ea467d421d926a0b2401681911412100c14883af0fc200b41d78689032224d410e81ff0b26160c97d824308921ec43c4943b1bd649f45f38d2b0e8604b404e8021238a0a6ca3c4d2b9d1209347804be78c32175c30b85cd0a2a13542798d971b4214746be4a0988820642344c6891d8a372c1298e7893bf203c5d94935832200b412183731e7e1a5449a805d12c2090249ac93513be396c12f8dca93bf099412c8dc0926b3b1472f825b1b992226257809c8d131a24126824f1b991a2673f82651b850ebe783824d1d1d0a461218ec91df6099c132824d1e3637447968e8283230a4430e861b075e1a2476584231d9206444a5802d0546185c4ef8f3f05c20bb4177837b1d2e37cc76d88891d811a2614883af005a1a244ef89348d13186c30e84230d1228224efc19112960ebc5f389df1c912f9e0c88eeb0059277e2c98583047a0b8417787b103fe17642eb881f23760b2437549358322252c14883af005a0dcc79f8689040224d417082ed06f60b2c1ac86750f122f9c1ab80431bb2277c7334be79cc6397472b83a914be1c14a3c49df84b219ac01c8efb1d3a37dc77083a924b924d677e82591cc906460c88de0903f186c30b85831bc906460c8834397ce207a0c8c02d075e0a4415189350d1216542c1834328c2187430c8c210c2e30944f089df0bb617342c1819102ee047c582803b01a214847a89431183e02242b385471e8e3cda344c2430c3618742118d2b1d950d0e151802d075e0a4449a82430c3618743448343084634ae77e824d04ca3cca1a1c02d0b2616547028205068634ac77e838b04b2099411d8e651ba608746378351069e3d44a1d8a871e6a388c2ab8f2a9c0b16542c194610b2a164c1c4823b0402176c30d86170b0606441ab8177043a3d446f2ca931516203c97e8a8e9a5700b42ca858306f63cec6378351069e39d40cd8e0f287637ac2ab8de5015634aa6f5ceff049a3a1a6f2c6191aca037c08f8b449a5737ac1268df68d130a8c01683af052224d430c861b0b2a18742c18ec91d96108c344837b1e7e31bc1a8834f1dbe066c70b943b1d9e155c6b2811f168a02ac06f8df28d13187430d8ecb0846164c30b859507121a2476082e105de37cc74b8edb111322241d48d2b101e34ba49ac61b0c3a37947648ecb1d8a3b54211825504d60d8c73c8dcb05da0b84177837b032237cc74b8edb1d8224d470b4de58c3618746f281911412108c1b18f6305da0b84177837b1e1238741338f1b1dde3ac471589351c09387677d8e1d1bee3a74770893582720fdc1d4893506713d8e7b18e7f04a23c127b1c24d04ce3a32504cefd04ce3cba148c5db0bb2164c2c18299079a0a441a887b30bb2176c14c83cd05220d3c1a8821f043a47541a38349040a173416487f3038202fc0638a091ec6371c01586550d1e47127b1c5d90bae51ba775ceeb1c7d371e30d861718af2a4c547880f15150a462ec85db05320f341a4820518ae0e7c01682430546164c2c1837305963cfc7b1866d24021a5412080110042195436687b10f1237646f08e671c6a19ac01c927b10d6486c1488e9704b6371a900c0ab240148f6323823f005548de72d8dcb04c63b52900c73d238a0bdc8f5c695048147562ec85db05320f342c9858312963784a388f62a38b017402c82f69ec717642ed8299079a315c01682430b2616542c183731e7e1a54120805d03360d4c3d843af8bb617641f093e1075e2fa41f085930b2a3d2c1c58387040208ec1a180cd1ea302fc0154f4b8c36187452f8a9307e627827a3cc2308b23072733c5910b2616542c18e6723d6096477f4f4596160f9459e4f4181be379a5f4c61b0c3a2fa47a0863906270c4c6144f4197d2186c30e8c0b1a0a33d61f98cf49e7f3cec7628e5b048e39e279dcf3b1ca6096473f4f3b849a091472f4f339d0a374c796c6951e1b01741204e0f9c3a09347074f099e8e099c7844ef384d23702444c3f7111222dc1ed83a307523b2c1bd8ec09d233a4478482471ce13bae71b824d1c853a4e2c98595071539d6786824d1d25379673a8de51bb939d613482651e0938be7178e791b96092472d4e2f9c5e09141278dc09c5f370c12d8e529c4f2d2c4078b469c4b1b3c37c4dff89f247126f2c26704d237326f0c6170c3a47526efc5db0bb24a626edce631d9209147414dbb9b763ca43ed8f229b7336e41268dbd8fc23c1a6ddc7e10fba3d426dcc7e11db136566ca8db91ca609747464db984a209147354d959cb63b541258e7899ef0c5c2204c6f8b9a160c1a78351189931b639e82fa98bf4a041d243af875e3b242138ec498b708dc14143ad87560eb2606c5a71aa530263af877097d318745f48bf187da0fac1f38c0897d3186c30e8be919fa0f946094be98c3618741f183e918352f9e21a84371d892bfe30b861d02ae07d24e8ce47086a390a4a5ce471c7e10cc721491b901e))))) (q (q (q (ReplayFast.packedGroup 6 0x108c4e881771ccd0646613802d0686207457f80b105421b94475812b0c2e165430e858318da07d40cd826f032131b608b812705f609c43aa4c278686207457f80b10432086c0ff83090bb617642c886170b2a18742c18e89184e0f246ef835118de31b40cd81f5022e049c0648823096636ec746802a9b77186c30e8a9313c2292c5438a7f14f60fd422c8f2a98db00b42c985831b9a1eca613c343103a2bfc10c81ff07720d6c74483090162274401587831b8d274630b85950c3a160c4e881f5010e066a4e8c11f022e3a3249ac5d90bb60f340168309011e04ac2c9861b0b2a187449a89d10712108a57fc1bb103b0d0c121802d0612023c0958e3f1c8e0a9c15a8e3b1c9a23ac1cf8e431cba0d3c1aa8e41126a394417082e905ce1d7c71b8e4f1bce207490c83a4926b176c2ec83c9126927460168309011e04ac2ed85d90c3618741e689350466108a49ac5930b2a0e1c5f48ecb1c0a3c3a2e6ce211e52155c7894343805a011411081ff0c7a18fca3c412b864e0c9430e8309025600b419089350bb2173402282210cf219f43f98dbb184d04ae016812b059e0b6c1908309011e274449a83430c32176430b85cd15fe037c6b38045044219e433e87f3184b203c6b44aff868604ac30b8309168e203c6f28b48926b04ac16d82cf05aa2bfc21e8e0f02562bfc21e82d512692bfe016812b059e0b6c1908309011e27446e98c6d05ba2bfc16a86190e9a1d2c6128ead05563c5a4e8c9d11bdd374e09582cf05ba00b4184808f15fe0c8416d82d50c32395c7318de9055e39bc3a6874b1cd2309627c8e2b18f52bfe7928eb9055639c2095c12b1dfa00b41848325011e04ac30e8321064e30946e982d1059a37f47428aff17d6037c5894dd3805a0c24192808f025618646128c7b059a2bfc7424c259e1e176c2ec83cb1c390d0e192834295ff095412382531e5e39946e68dd2868704ac184834315fe0b3c6fe8e9d024a392257fc343005a0c2404783271d3a37bc19089d0868700b4184808f0256176c2ec861b0b9a0b6c1688ea51e1e0f2c1558d2f1cca0ea41ea8ee71aee0d443f7412b8612176c2ec85930b2a0f841a183250256309457f82d107960e2c5f44aff8612186c1928619025635ac30b8d750c3a30a41a182ff005a17342c18e071c123a4c5a585211d62380457f80b1021e211c48a93c71ae250542b384e701a53a4e70481251bcd3826184832502560c9c74e4e0786120d0c192812b1bde3a740928e3a984b186c30c8d6b05b20b5c1668def1d723a7427c8e3b025e3ab2095c3431d8a0c941f083090bb6176430e8e091d262fa460583cb053a04ac193861d0c2e07d4703412b82ae187430b8309184a186461082ff005a16542c1819b033201b40958b050076148408980d3108e24549e38c230f123f4a749c3e11d25382619283e10612164c2ca838b07ea0f8430c85db0bb22fa468083cb05a60b441938b2d01be1fec7044ec585b20b343fd8eb89d832cf41f78b329d633d041688e3a9c0f390c1b48e3686870c942ed85d907c20a341e585930b2a2fa41c5802d0612023c2ed85d907c20a341e5834305b20b5c4e88e0707463c9419387fb1d3b186430d861d185235ac06f8b4a9c0f186430e8c15982a349c06f8327166927466fd82ab055e37a47118e0686870f842c98595063a490c5f4430993a20c241a14e9185de0a22729c5db0bb236f6102820307990c2621286170b2a18742c1812503ea2bfc0cd8e53061131b66368ea1055a3c8a636c2ab056e3ad2184c309005a31b416e82d5059e02ac6de4e8f848e398a71ac6eb0ca9247e71f8e47056238d20fcc1f9123d3a362c88595046a01aa744c5db0b2a0d1c09f4e87a5020842657c121195d39fe02e8098875f0ebc91b4e758bb617641e482e1079939ae76882b11e2d18c6a0886a286130c242e692db0c61399e10182a10c9600aa72fc2a51cc50c261848343063e394c4e84e0f9c8e379c71b8e3b1c1e38d2729c4250b26185c2ca861d0b062bfc0fa819b04fe1ed2707c2ab25250c26184834292973c8c76482b31cc50c264a585d90b9a383c3a5861d0c361094636842306120d1416e82d5129616442c9869d1ca618c4102802d084a176430b85950c3a17342c187ef06a619d472e812503ea066c38787010076034c01386549cbb176c2e681c09ca7252c2ec85cd1c1f1fc4318494b884a31b42c985831ca6252c18482d51c1e38ac1a887b29c1f31b42128e5312960c241f0802d2442383a729c3430c3a1094636802d0c2e16542c182db05aa0b3c16e812503ea2bfc0cd8dbd807639746de8efb1d06394c1238dcd1cc539763a594271c5536f601686190bb217343f88e531b9a1d3c74884351bee3a747838f011b7a0abc27c8ce49ca7164ca274e2b9c56394c73582471d19394e12a82611ca538ae73f8f050496397a70ece1d1e6223ac75282ab1cca388e02294269c3b0abc15b8ea51cca02c415080450c7a0882702c2b5054e38125f3cbe70421383e30d861d1c9238d47218423048e0dec71b4e059e6223ac7524deb8ebe0cfa6f2c61b0c3a17342c192fd25b6108a679ccef102633ca318c61b0c62204c40a8caa9bc32bfc0cd4ddd834a4c4a6e6c67304fa370e01f82209b8309dc79643098b26186c2ca861d061136e648289209a57213441b4c6d98da3c3c21a8efc98db) (ReplayFast.packedGroup 6 0xaac8054f059e0a45648c083a923313c167829151074244ea782c3b3074645fa780c4530a9a1672062c0230aa24fda05ec0bd018a00aa406c2d905aa20320cbc589032d3bfe16782cd07153bf61a38ef382da04fa777d16921a60adc8bb4eeb8b02163c0cc4ee78b0e4e22770c20504020e2276fd1691db745cc2ab90349db346648c984d523290f8e1f283e29dab12e4259867110453b4602c8ecf80760272765ce1d0c0a16cc756867b282a11ba762c7c11d7b1cd44024df7835208141a6864f23bd37d66fb8df50b3923e62a485f311c1126e47c849a9d731cdc9c74eb5834a4e5a4edc36106ae1d941a649d793ae276c01549f793ee27e40154eb1835a494a756c15924153aa60b181c0989b17fc6264ea582f6106c0eb4c4d8b5a058c626455b82f6106c8db41798be6156a09dc179027600aa1f1c3e307ce304a750c0b727e93a76100923c8c730fac31c4cc18bda330274bc65f2855131615293f0889f113c2624e798c3639e22b1c67b0ac532be1398cae9d2707949fd48c78c36231a107c1f7041d330e2d085ed19853a360b78e8c929716b44a54c558692315243bc5110a1e121c43b4e8d83c64a9a4abc1db1f4923a625f895689bf149c26f88e9278d3a260d8861d0f8e181c2f44e85897e510a73cc54d08a616fc3cc859c9ceb2a1c40a8ad69ce307740d393fc9cdf069ca204e6b83da4b02734c7830fd9399e2d485a515a539960f68157032a0484224432b83da0caa72fc5b1283538763028e1c9cbb16b42fc8b7c86570cac2244e099c123e6c12b82632179396e3e985e89caf18646e94e5384f20882728c5e70fe138267f4912d04924412049c543012524ae7c58e09125642e412d8f969c9f114422985bd096d393618b89609c930cbc36382889c870cbc22443bd877a17a2720c5bd08a2114c36491c09bbf1e946ef4dd38c1611542a68dd294530fcc5144e378a5e3882717c5151c0e3884715ce2b0a32148c54c4e2b9556147454a4e2188a211549e04e1d8b66445270bc7c10c3611542a6860b034e17a2709c5ef0a3212fc9f593c691d323a448a409388a2114c04985bd0965383e22a8453278938267c58fb321ae09248884e0788a2114c9de4e058b7e4bf26fec27b251137ce13d92209bdf1144a1f4de98b62379e30285669bcb16c42b34de18b7e1534229879d1bbf05cc2ce4dd9a7a2071a6eac17b0715374e3e381ad0bd1372e2dd93aa9b8f1e0c2df92e69b770ff42224d95956e2a9c22c8ad898df0acc156915f227a24be058892e95ff14c46ea494b8bf2159a2b1c56308e124d620b936892371ad49b0481d8d1e1b8432a46898b6e1e649dd43af81de04ac22483af025603bc2e6c1e908910ebe01683af0612164c2c1936b080d0ebe077812b03220dcc1bdc34308810dce1b9837b1d420ac472b437b854e397a1b9cec91cb60aac74b434387fa23aa11cc6891d910876008801b01a506464a5819105620adc76c41919cb60ad473740ef82560c24016808f03222bfc40e837b1ca603bc10e8239123e047c71783af0d1239d434a82a705620ad41a482411cae39bc010829f25c908e6184861b005a023c077821d06062d2c57f8617168e26140958191103a394c2c192cd101e2d2210ec12b005a0c24047819115fe2074729837b0c36185c2c18c83141a31fc966891a81df04ac0168309011e06441bd86191d92396c15582b71d2e3b6407782e105ce0ba473c8df31db61a2c02a821d1b9638bc0188c7b045a13e443c823910da1d24108865f1da90876095802d0612023c0c88e5b1d920aac74b80ef05d23b6c1738df306f6186430e821d17d631ec06f84f91626048c11c421d825600b4184808f0322396c76482ab1d2e03bc1708f3e81df04ac0168309011e064472d8ec905563a5c05882b71db22bfc40e829f1ca60dec2ed85d907920d0c1a383490b9a0dcc49a80c3005603bc637821d00ba3652637ce2f246e48f497249358c36187440fcc6f19050dce095802d0612023c0c8834315fe396c76482b71db20dec30e881f126a02ac10e8df306e63a74637cbeb07ea3172636c0470cee376257fc12b005a0c24047819118da3b2472d82ab056e3a5c57f8ed898db00b4184808f032231b473182a7056a395c57f8e6e98db04ac0168309011e064415882a512963a8457fc8eb081e377a1bdc12b005a0c24047819106f6207c2c9938293a314946aa49358b2a160c6f0819c903f185c30e81f5123d207630d861d08462fa41a1437b861204ac016808f03220dec3d0c6c70515173630d861d152627841fa8a4a86f7047c48f43439cca3c3c1588eca847339ac7344191903a0d0c10c821b03fe00b4184808f0256164c2c18aff032224d41a88c6f04723a244e887a11d923a841548f231bb217341bd47a183fe164c2c1881f1d2e3af470982b51d6a37643d08ea8903f07fc2c98583054e0abc70b8edf1db2376476787a18aae0dee543802b0f6602b4138873d05ed08e61a18191103a2bfc0168309011e04ac1bd823917d23c3c75282a71d9508e610c81ff0612176c2c986170b2a18742c1838b047205dc40f826f0056066c05d81f486f70d0c0c8893506a2207457f8219043607fc184812b0bb6176430d861d084627441bd81770f42207c01580ad05ee309e398872b0ca906461a1881d15fe086401685db0c3618740588c270322)) (q (ReplayFast.packedGroup 6 0x2a3c5c98d6891af228ca4881e903ce204c5a480df0a424d54681879d239e4e0c93e869f1902528403a85a708ee127c46b92dd294a4dbe3fd8504a6ab148406f881302d61e541fa81cb2926243c9e38d6f271252842d385c4914752440f481e70be220544078a9316962a445c98d6b0a42228c2b9816b0c423414489879d239e4c2c9c1927d0d3e320c6ac807525dd2e4e0d68609098e14bc9aa94330d721c2c39b8750914716fc06f8521293e356429d93890d8a35c49e3890f123247f496e884917264dbc38c84750eb212e417f88a2a94b1484a45546f8e3251baa51ca8d10262b8aa50cd5710263642a18c7192861527e29080df0b4e24f423b890f0b824b744a9549d927a14846c254998d5a52629c8c4172721526e39a937aa9331e6c3da4c8995f614a45e34b1b963601cc64454978d5a1952a48c0c9292152564078bbea92714848fe92dd29161fec5c9533d8f5e165c3b7933ca923070c30f8cbb03e95236038948c9fa716c47e9548f80ee1faaa46c3930319061e0b389191092244c42c818703194d563e8872926a9522e96e91fd01be4d2e0e581c90af64d2a9b5c16703954d5630c84c70a5e4dac9aa5467881e519c1a554858b320e2a35dc6bb290952260229330a90f16f4a05819aa90b1abc32a4ae98a9a2ba2a41c73319655206182810ea8ff2cfca3ec5211aa145568d89155055245caa3dc5290a3a2d0a99ed33d28ed3cb61028f2ca8f3214446754778bda1562a3ac5510a9e0d32a38c5211ad53d46182830702a9025e04b91e09e7f3d4479f520f853a483aa37c0d51967131c65943858c320e128fcc52123f151b60d28bf9038a035406f8d191973131c65c40fd89d6139428540f981f203f2a35c4ef0fd951a62cb806aa8cf08f417d54639196248a5c9c5211725518606f8c1aa8af0414807545582fa0e2a0bbc15302ed306e5c9857b0a09061e60d8186a8a301d424f538f898e14b49c7544798da12c2a22c0730221510e305870f098e14bc8e6943d24be42bc98745c190ca47f4478890f0b821402a19c619287a12eaa18c3250eb132fe29085ef0c42243c8fe92dd197d4be62f792f8897719548f484ba8b87170c3104cbf897e037c65f542d838a4b6e06a92daa857131c75c5427a5ba243c901541f90ca47f4478890f283d4f16263852f27894b165d88afb17b62f540d285211bb144a629b93c4a1ff1bb47094fe98f1a058c7f487ec9fbf3f7c87f824922510f1e18f92c4839b0f1c0e64379866a0de29abc1b526ae00aaa12c677104536f60d68dbca8370ab483454138062504633282108ac7012c2b14f97921222020d9c40f1f2d05460a881b2a80705ac1f481caa80321b41084bf187da2fc29cbc341272d4ff612783189e57030c79553fb81aa474a9fbc20504060f1296ac7c125a92506079873712814fd623b851709394fc620b91c8a7df018c12053eb91e621a40e253e380b200aa9f0c16702d62e8a77ecb6916a611645ad41b383663bf20adc15b03294f46273938aa3ff47fc08851f5a3ea0722758c6091d613aa63028ea8a78317fc75853bd834a28a29ddc5ff273b06b40e05397881e5002314c6290e6614d42e885d30a16165c40253858a2e4e129cac2330f4a10741c5538988ca38729b5c58b0bd147ee8fd8912a6cb1954381936189920a7c37548c3a72a230a9a4c477252533d61fa8cf4a46f1f0491b4f319e6217a299fc40f04660c8417d533b8f4e4cfa949c0df097e4a4a998c2bd1f654cb6151935088d719dc23552df8a6a4aca96dc7370a1d4a4e0e5936525253cc63e68f3107964b0637484cea54f146c8ed529981be12fc2fb8615034a0f943de81c91e5221842bb88e0a527146c28052838a4a12fc9ce527b8b1a2012937c41710cd475e2d691d68907114c24152638a4a044a47ec8430221137647e84dca4bb115c4a5508f8b5a505484751f5a3fe043a314c7330a6a18a48fa86249e53185425f80df0a363ca40e2857524a723844305241897e23e291ec3ed07d2348291bc60b26623b1290cc82910fd4836244869c91831f04a0144ff897e4b74460857509fd480634c82409cb7193c32584551cb5133622a84cd029d47de1928448a3ab09e491a4af7970e01d457b51c1809a4c9a8c0d0af08d545de96f8110a27750b41ac4fe98c0a15b49068fe902c1423e2d691d7211e252a89bc1b90bd144b636f82a0a22b12a499d5111865a1122882c7630fa53b0606f850096573b041f983f51655434e02c8098a1272f7422c8bc8a053424c81481851ee142f615d8fb2997b19ec65e50b982ce4e92805c7a51015400e2c185e89fd319d433b856c9d6b185475a4fb38162034a797c605241a3cba243c4870a253e963e087f09f3718142f44f9785320be27c5c0b705f503f607e802a95e3148c2938af096472c8c1454f6389021a72591cb23013505de0d481769ea30d041e282bd06ad3cfe1a083c506ae02c402280d29e770c9422244db8de6136a75cc5311d7104ee0d391b703aa02b409d4f3583d232d221fc5bd007610fc1c5812104e63cce02e809c9e63186c3e691f707953cbe914856c9e5b07fc1ab4ead8b663ab2795d1df2659306e0c2810c97e30fa41f28cfc87c72fc41f18c1a9e5312fc06f81c526ca1402792c40f24dd3c4e6038ce701be2ca235ec6b10d7a48fa784d0d9098a44da783d01b2006) (q (ReplayFast.packedGroup 6 0x15cc0d283e50392522c4da8505121e1c649e38815100a1f042e093891cea2b544a845c18f3220143e085691b1115ce0e280df04661e6446b849f0b82522c48793c7039620544da85050e3220143e085728b8308cc2bdc79907c24f322b9cd33271235120e2c0df04661e6446b85bf03d217040d281c52916072448789b50a0a4f1c38c88050ad22a1c5428d530af61ed20e2c5c1034a037c119879911ae07a41f08cad0d7e4f1c40587190a0a07142b986210be215a46b745c191ae07a424f86bf278e34a450093891a5a170469246bf84661e6460d890e8af71afc359923e8467235c0f482330af64f1c5f888131b5628049c48db10b8236125f8cd6514024e246b485c11aa115ee24f88d703d208cc2e1890f122647f49858bf1034a2fe40e385730af6362c4098d19239e1a7c36386c5193e51446c2444f889e22341494d8ba3fa2fe468091cf0d3e1b1c3628c7b28a235425f8c49f11ae07a41198d27102635022e1c5c307e60f946b545c39a4e0fb46a0423391ae07a424f80df0b86280411993c71b6e2fc40e589b50a0a1c646c58f4d8a761b1438787509b17362c4098d529b6f351c4098d288b87037c46b81e904664f1c2e18bf1039626d46fb93891ae335c440988151b6d35c66b7880f1ae137dea50880f102a35625f8c3f307ca15a46b845c384664f1c06f88d703d2127c5f88df7039626d48e786c50b8537de2b48d4707da34a25f8d3c701be07a424f8bf1039626d42e193891a8e34a44088d448b8734d440794a08397072c0e485730b8508ce06f88d703d2243c48c91fd291621241f08f4d034a2fe49de83e5038a34140b2879d070e0e2c1198c831bee32246ac4f4d921e522c1f089191092235c2df81e9093e2fc40b9879d070e1ec41a9819b00da47e2768d2dd23fa51826fbc5bf0d8a1ecc1a9819b00da04324d7c307135d342648c8849191231a25f8cbf119ea34ba282c865283e23c42b885049837037c8fe92dd29160f8440587191835322603a810c9767060446b4bad835a37da1f1cbf107c52eae2d09476945307ac9e041798b4605e2513c1151da127362dd93da8b8b147c2e249038b46240a46cc51711b1235e08181c30c3e07d405180688b8317c449e457d944e202a232d423278d0d162428512830f0284109406980d2061c0d281c30c3e040c0fa8569068a273c4e68bdd0b4215f4a2188d717ae2f2406f8465259607222bec56900d20d145ee85ed0b4227344e78187020615f4514893d0a2a14845e48bd70b761b14a51457d8386187c0fa890f23fa2fe45928ba4868b52442d481670ad201a40c381c30c3e040c0fa83450a7649fca36886123fa1aac4878a290a4250ac36285bb1b564cf493e43458b52059c2be84c70a5e50f45d585c110c647f442c890f145214a45538aa5037646ec1ad87af0d8e1ae4647865500e20d140c683931a1528a69e386210be236da2e0c167034a50b22bec5a925e247f42be890f0be25274901457d9b2211946d8453387e6069406f85210a6501a6a4880688a6728a4a1a85c080d3203c0c383f30f7e040c24f80690ad22f6c299927f17464f845fc8795258a21a49c789630e321ffa299c5ed07e61efc0d28103178e3224299893d1bb22f54487857d23fa25743ff946f039114ce2d381a508ca28a2034c187144621a44b183f30f7e070c30f810303ea15a40348533271e1c643ff879124f914ce29d8e0724fe1b14511886912c616a440783f30f7e14cc2908ac31a2e1e543ff871924fa1ebc3a8879b0e0646ea299d1fd121e203c9e38da901be50c4a0f40698386187c08181f5030e15a451191fd121e16a44078533098e14bca1e8bab175a14a403993c715ae2b548dd87af27d601a25d6c5a9144614cc5d584c70a5e50f4431885902ce06ec5d68aa115460d6c3d786c70d72323432a8071068a06341c98d08975b2a8455191ba8a6747f448785330a5211949e38da88a67360c2998d88975714bc3818729064a1d5a4dac5a708c914ce29093c688cb14a406f9354830f127c23281870a6634d246bc5bb24be1c3c2ef85d90bc6179c3f694990efe4d8a299c1c30c3e040c0fa853b0d8a29d453b83250eb21ebc398872b2375061e24f84651766059c24f8a7514ee061c7a694431a8e235c6a0418780e614a42d48167093e35342f8893d293e3504263852f25b6061a232c49f101e11944db89b51762510c7a68bab175a037c29093c7121e4b74a4994a50af64dba232c49f0206070c30f81f52866059c23286c527f60c9429953fba4fe14ec70386c50b76203c6a28a7119f60fd49fd890f278e148469f94a3898e50f49c78aff0e52119c32a879724f94fee40791fd2926072c9fd8d3ea867070c30f810303ea127c2b4880f286652463878e68a867059c0818d331a8a14a403985ed293e34fc29783250e6e084c3ac93eb8d8e0282635c07118d54bc66ee92cb87c24b2a925c585249511962d8853b0d8a11948134f4d8e1e1e043f64d77a20a1f4c5c9c76b06b5235e2f6949e893f499c24f48a38a4252947a6450381be4fac281449fa4de52440f481e71146235c5718ae516e235dc5c98db101be1484a198d230f3a473c9c1927d0d3e32aca50830700ea169c23b92f1093d50ce29080df1aee05ac1f481cb294a243c9e38db7271252842d3935588ee170246bc8a3292207a446b94a31026) (ReplayFast.packedGroup 6 0x3ec60f78fb0a51b01cc62c843902212d160ed94208dc71b8c267419782ce0e548e540bb8b761ed2046c1df168902062df80bb0186065c040808d029e05b49464197832e0672a53c7630bd1528e2dd84b8a94308141008382876b19741da549d83621f3420c83caa4871a2c36a9242a16f527485b82571fbd527610382631fbd524e0ed81d0a44f489c116548387da059c94950fb84c6125c87d5477a0c641ec1559044a8df50b43a8546d8a464f1a9abce7915252da61338b6884330a2c1448219046a4d5aa30c78326e910fe0f4843ea8a3081410183ce9e9b05bc7a654458bee136a03dc8d3107a01ea6efc61b1bbd510e0b8895e816b02d40d381009d973b2c23654338402080c17b52c38e664dea92dc1410b56474a208c41124b5425621890949e6b4e142d385ef2885131679a93f3098a44c279ad0cf21e20aa4861443f82e64b0c79a8587087d508e3a2942ca39701c42d291cb1bb9507600a834c9ed702847b5440587fe10141a6531784be094c85950a38b36507a481c45912051e2e384878a972311dc28f80df17213cee3a1942c96d719548f4877b06924c5a5b4c4330d460e74456892696cf00bc32d84970aae1184a3186a688870ffc0ef8442968b102479d499193222d9c5a78fe11689264e20681df034e428c0e0813b82be04ea4c8c99116d62d3c0518b449323264c4c8880f256e2da2a00c4092839314e0f8844496bf4cbc3a092a496af16fc9664b4fa866508ca008b67132626444098b6b0f324a949548c530b821c645af933916ae14645a785a7270a510e7ca8620a86b1c447345433a84650045b385ef29222d5aa00d40128472da44088b6b0e6a508a92bc79d24ad189e2ff8626a86317fc2db862783c2189aa11c991132650b43cc92a516d2508c2db937ea85b2c343e4937aa84720545b3526b83d2507c06680bf24d550860b7941f82ae4a32798c41b1e6139463058e50a80317f44c989910b6e4cd29fdc52f239a4d14a1e93eb8e1619528fdc5a708ee14748fd8620a7cf1e1c33687aea7b70c2c44a924d074938d61fe82a097871e644054b1b8a9a153c2ee85df1c691556333855495ef2bdc58d807700e22d3a57bcaf717854f36338847081531b4405453c189aa124c22f45558aae49842aa87748ee7155c3b99260a72713e496a452b89f214aa9c6c7db0ee14e26368829480cf08ac12080670b39317e62f821093a327445a3536f9aaa147c6b353638036004c04e5355a0f6091482e533d8036004c04c503ba67a00d401c903aa67b40b401b90eaa63b434c02c91d902014bc609c8148a5b71d7c19e46698cd200d410852d5814e0fdc965c0e71082222a963c65f042134261b38d08a58b091c108525191022234921c22d00120a4a8fcc5e703b1474e1c893e698b316ac62c50938bde149c9014f8b91ca34027a6c1dd03a13cc60bd80ff1dc3069c0ec4e7583324e4c0ca4db78272051a6c5c481096d3516013801901a534be012801701a534b633d81608997132c2894d298456090434a84b69a4f50840874d09a49e217421486350679340622c84d8827706ec09d4ce38cb21a1c24c86a4991319740fc845f119621e25f8c66b28012b5682482a520d12b2e20c81b10f9a186c7984a819f160a82524c1b10f9a3f9417583ca851f093414749b18dce0a8246bc78319c5231e0f4860b0f061fbc2f39250916318740d38ae88f831ccc9be46d78bfe189235fc5bf0f611a660d381d489171a6424543778f2a0dda2bdc60b0f8e1fc22bbc31b184e1d4a2bac6110bde4e32287d09317a11416294944489f715d427d88e088d31484a528505089f243c0e543b78bfe07c431343b5892e117a0e4c799270505667f08811011d01a60e2806902b2280426386090ae61c3c3208017239a3ae4238415980d207140e485bf03d2186408183b502e61e749c1927d1bee14a49e38d710a9638740ac859d08d24b1c0cd43b5838a01a40f4849f076a07242df844f17f2218435583b71bee4e243628d7115fe115c98e8baa876f14a49e385691ae10ed652e8d2f101e15cc69641c9838a243c8fe83b7034a0ed43cc87332906202c06a83e103910ed646b81e9121e47f41db8bf90a1e246442481c5076a15ce71b9442876b2fe422783b50f3a14a493e8df68a1f29240b9879d1dc10ed65fc81a5098e14bc22781730f3a0ed41f992db0391113e682880f1a050ed61da8d59098e14bc39b850f01aa32240e48c8307c2490a1dbc8d703d2071424f83b70f32131ca4188c72706035469285291a110ede24f88d703d2297452f81c51a5e203ca218d2c876b474c9c782f105e60e2a119c7991361071646b81c50a4214a41198813102a0ed46e3879924fa360a1dac5210b7e2b2c56792cd1b6108ce0f4849f1506349c5408d510d8a473c11989511ad508ce6808bf910d2258c1f787bf101e1e546b487ff0e323d320e2c8d7046607141da83b7278e20542278a0115762ae42e0444f95862b1c4a843b78ae60ed40e28233121e47f45fc8815122e2f9468b43b58ae6071411988d703d213442bd83b5121e4f1c5f843b5834a1e648fe88b117f207240e38d0101ae05942bb841d195a0e1c6b483350be21ef475a83b7076a1b5c1ea844e8ae7127c0e28a6714d208cc2b98d3f0b83314c96a4573893e071446b81e9102a349a0e2c2330f32235c0f480df038a)))) (q (q (ReplayFast.packedGroup 6 0x4c02665ccd10a32332a604c5ef0c41253ea139384928f05ac949435da20a1f4c3b5835c92871974248845f28c61a82494c4e72229001679780050dda3fba468c67102c10ec605384f925960a5a002c3b1000a0aa415782a3212e41ec845867f241238fc121827b04da3db484d905d0d0e014c46890990932338c4908929249e20ec117836721120d3c812890d830a00bc03f48d1808a04a4273932701a6250c30280af038107e634281f88ee7011c938935080f70144019866309264f04083807a8ee33b9ca27442984ae10a23afc03b024202b451382df20fa4e3c06943b1800a0aa41578f2f0dda3fbc83d83b1048609e413d826d1eda426c82e84298d0e125c33181f9a8ba07e21d8c6ed1e5e3fbc0228005055e0aa483d82a3244248d484d83b1204a42843af848d092e3db409084288ebf00dc33190810ee6234431a89290d4110a604e80a100b6507a1d8c2af055241ec91a90a10546488484d834f211642241d8848d092e3db4090815701410ec615782a920f6198c1d886a90d420954342905d05b2427a1d8c75f0cc6248c486938c800b419c7979043085212347e9906b0cc630248dc9075054641a40229221056a1f8c110906f20c618ec9309021069e41943af8771128e253c927885d11a2484482b83b108be001401992db1ece0d8c78643b19e5e410c214848d1fa641ac3318c09237241d4151922120de41a43f18045056a418c9309021069e41943af87710762249c26884d520da1aa4094826b01a63d9c0ab933ca4c300dc9b151b9854648ca604cfd320d610a42468f2f2086090c83482b520c609e41368f6720ae00cc02994771e5e410c83482b520c609ec837826d20ae1a1c7e9906b04f23d9c1218c0920e9420601b92609fa73cbc82182a30cfe3f4c7b38e3f23713f4e8338f2f20860a8c9048243085212347e9907506aa0d44810906920ca00bc0c282b50272418c136905700a6517a7e9cf2f20860a8c9048fd320ae09b48dc4fd38cc23cbc82182a32412090c214848d00a63f4c810802f030a01fc41e890720d20ad4831827b24da41ba684c1391a113f4e3308f2f20860a8c9048243085212341a7906920ca0ad41b3906304f641bc343945d259d10a6797904321023d9c8dc941b048609ec136906f20ae419c32c868728f241ac33f804d08e2154c97890751fa60d3c83490650fc60d9c3ba84292963493c4a34fd3809a19fc97884711fa648a2978c04d0cfe11c42a9856306a24084832802f030a04e49788d09109551e68dc8f2f2086506c13d906f04da415c34390811ece014c83382430066125c8348c0920ea51de1aa8351204241940c2813928bf01fc68488349813125c32c87e316ce1a9c8108923069e24346049064a8373cbc82182a328364884837541ba1023d9c79790430546482483586ed092e506c1aa907520d2419c3f1826b0fda3232a0dd0811ece3cbc82182a3241241ac24b8033237240849b1d20920d6198c91a90750aae498446783b120d21f8c3ba5081a10246e683182b520d142067979043054600fc71f82790cfa19fc83a906b02424d8c05080d30302055c268902116d3118c01b855716d141f616d931c9d5b092c343805528bd09fea1d827f095a3ab4050507389563b2c04d5071891a139c0b04deb827237aa7f8c00b028d3fbe8219053055e4122729ce531e5f0adca0d4e53a0e20aac84e4bf197e2248a723c687244d38fe01f8e529c77248c43692c695ab1a9ca02807e874742a424b90a4866b0cd41d19477054e2b525b4d47902991a0e246809a87470cd48319043056241a219ac2a3295e011433c80d303560e8c19a906b1d52208a19ac3a3054652bc022867901a641a40568fef20c606ac7118243066a0d5481091c320ce1c5c36c90730d8e41bc32e86850d462da44908185249e3d9c1d2826f20ad0cd61d190750546011406980ad1fde418c0d594af0cf2388c6a28d2f066a41941a7902123863cbc2ab871713221b640828f6704de0bda19ad0750cce38e471d80b3035619e41518e23066a1d7c34187170db617a40df835a8d0738e471d82430cf21f5430591b9261e1a0c358877120de0ec449383c087470a8c02280d3295e19e46a28d2f074606fc72382a71c7e38f47f84e478cf20a8c7228e471fe346e436d92b70e2d0e8e0fd82a3008a034c05681ab014a52bc71182430cf2470c38b86cd0db20e8c1a881c10c0a32f43638ff1089a41f48128ff5213e422484d80370272197434286a31242493c40c83a500a241741378f6ca0fb0a9c842907721020ea432e8685052e1a8c4928886874752bc1518679008a034c0d591c30e2e1b6436686491e5e4c9c1d18ff1a0fe0a9c84b43a38356470c05680a500460a8c71194b107460a9c8128ff52142155c4c881051eda37343d743a39fe2408c842908720ee00dc2ab907b20f252cc4438297073e0f441d183d5069a41f42018d6ea967090c926884f074a053482c818504de3da2a58c33506b552bea5794b120e20a9c84e54b1856a0aa483454afa0c6420c157907a8ad748242b548c5918a10ea9a5c8ed10c24d2a9aec5bb26b951ae01d809a9d4b03c475253ff80e6147c0864fe9897e136a460c60b11811e363558baa8adb021499541638c161e340b1856d28d63fa22bed3ff0af952b63c48fd2a9571b2ca5154a98f324db2383c7071cd1) (ReplayFast.packedGroup 6 0x9c01081030a42037c22781c502024f1c7fb853b15352aae0c08725004e008456e85a915762ad40648101133e037c5554abb8a323022555cadd0206148465f844f03ea2ad4551853b1fed2a665418c4f10ca211c43188590e4a16dc2ff93250c56145454c899f14d24a1c5514a999506008401385b70c5604041f28725142610941cf8917134a037c97e842314b60e448084a838e4a284c4fc8a43922e27f2509c81310220f9c3df87f7073e18445098c4f034a2184431886510b2211c5218add13861e0c3f6870f24822ac2521c5b70bfe4c9431585151022184422892870bf6290c534898b133e12fca1f88f9169d29a60b380df2519290e308845115462a54a1f84bf11f22a6a509c181084a114400c802113f227d4a1f85b71f622c9c98189ef12e2026c4f489e500e611647e892fd084517ee2db85fa93d7150c70349d388a22b64a1f8ae49387114456e943f15a52566228845512b1263e30b85ff035a2ba24a7c79d129d1c963928a83131e290c55f498f93a6270c3928a8308a2006401086170bfe2dcc5678811158e236c94391f1164e374ca1f898f1532026c0f08aab14d22aec03989eb07ce065c22c8a131fa225dc2114b738bfe185c4e989c30e4a2a0c01480210b6e1e647808b730c4e18ac0b28a6913d605fc4c78c4f10c6216494389771532284c1ca8c5896e7104c9b68cd6964f14f47104a51835a108a4e9c9d30e4a2a0c521c813102a2b3c48b8ac69467185c6e949d39f7a2afa4a7c6170b6e3c02392c7251576193c01486531fc22afc5198ac70f06245c9da8acf14d2253c528834d22760d6c0ab89c302d2290c4f581df08920b0c4e94a4387e20694518494f94662b1c3c1928b0bb24ed45348e6b131e245c5678fe1157e1c9455d89ff1bc24bf44f589c30b7606941f98167129e2a6251ace531fdd28ce7f08abf101e028c5674a319c5e3762392c451287e16c456387891cba4b9c3928abe945f1e7430e817b1e011c964078ace8e47349c31046338e4618cc39248338e1a20ca0c5c5a3031605e2280c47708b212fc9fa92f30a0117ae6f785ea945b1b1c3a947b78a2e11dc2a485f308b21edc4164a2ba5d24a224eacf7b049e42ca4e9c7831cd21ebc9f38a35089125e62f484e126a125de3ce86fc8feb0574a5646fd8b6e4e021e7c16f292505561e781548b8317cc66543cfa8620f3a0acc17b0f3a4d6a0aac1550dfa0f3c2e08159180917060aa83cf0b6e17ec5b98bfb17fa27544e993590bfa1fd42f585150a6a1dbc6008bff08b20ede2d1939882ab1bf41e785b702aa17ec5188a2f0b82023c40883b719b905560aa86fd079e16dc5c78811148625e44bb8b27076f17f499a415582aa1bf41e785b7264a0edc0478811145628b429a8ce4945b0f3c2db93250a6a28ca515c6fd079e16dc1db808f102217fc2688b29172a2e5c5168a2b25992e5e5b983ce972b0f3c9438cd282ab13441e7815516e716dc94385410d8a49f42fc8b7282ab0f3c0aa8fbd172905560aa83cf264a3ef429a8b9682ab149494188f310d221240aa8b8f8b82023a0aac0df079e16dca0189af02aa2e3c603c79d27012e3e1e78fbd171d2e7e2d592ac973b16ac2da4b2988ee520a521c8db079d28ee20f900a88b7037c28f847702ce116c62c4a37840207fc141457f8a9215fa37ec6fd079e16dc31383cf0b6e18ac9928fbd0f321ed430b85350e861d3c5f28cd71e76009600f8025020250ca37ec5c1011e0f3c2db93251f7a17fc3158627173e301c0b385fb0a8214d466f842f1651122e37e848a8937168c22c851708ee126a2e0cfe1079f101c5218a3b146e17020cfc19f079d28ee51e8a3b256e1702521c8c70b81181e30393d88b83101c2e08cd1011e07a42e08cd1011e0c945214b99a0be09848204a438b823344224808e936b100c223444f81be26d4a52844e94831e6c3cb875b27661d6251fc6c526b928e60f194208fcb07b422444078fca1704668808f0ad2101c8fb47e58fca336a51bc08f0b8228da3f2c5c10fca023c51bc8131486291495b47e5884a1f948fb4a359bfa0d623f2c163080d17ae30185b10f021fd22e0c9170fca170451f8a410f5e1cd4a1645c18fca28fc52093150fca17042f5879924fa28fc52085530f6a513c2c28b9d0ef61e1c65b92950d3a107411b8cb102a917ae51f8a410bd5253e2948dd88b831f946668ce90f324df438c878311061afc9738a39146e2e642dd8ccf0b824aa466c8a35129e33821dac033076933a63f2891719dd335e010802902fe3c02462c391118a316265bc787247e479c9bd4c03a62e3e3a4acc60909e51f964ac87e5147628f44a847e597ca1f944acc81527951f966248c0324de32dc3de8735147a28ec3cc80a326f62f0ca1687b5011e1f2c3d785850b620f4c3b78ce919ae17d48dd88610d3a256416a91f30fc9335e6278bf9171d33362b48cea9997116446c4cb199de32c46698ceb0bda523c28a851d0a4633949eb8cdc929f17bc4a74a35999633342918cd6946728d451992cc99cf0ff419941d782d252320eac1d703aa166c2f393f899c70c946dd48c38a4e289221dc8c3087533560b28e9283173ee40c54b29973e059c0478cd5038617ec312862b0a2a14d45948cdf1e2610c46714cdf9652335466f934919cd338e039917718b133466798815102233c2665cccb0a3a)) (q (ReplayFast.packedGroup 6 0x101c4708a8a86470c8c735808d12e10c8e1f884070e4a0c8c21f88e1133215fc54c85f70be6270a2bfc79502ce0fcc0d287bf0c22288c430886912c61ffc27d85691cce15fc569443f880e238452a4323887e0fc420388e113320c8c4da48e182ce0fcc0d281c30e4a16a4407931323fa243c55d8a31133e032455a443f87e2059c1f981a5080e07b44cc880f158e267a1f8c09312da0c8c73789a907e210fc4d943f187e2024c20389c9034a05ac4078451139629a4a1f8dd9138910fe201940687df1824458419d881633da0cac80f13f9024e049843f02ae07a41cf80290c9e0d8c1a6819506ae0d6c8ea844882df166ca274093887e024c20381dd0e4a00640138a8b130a0fbc4f0816f2926076c8ec82db05e6253c547819d27d21d4a0cec5bf0032008436386c5013a06721f7ca8b0a4211440d2816b07de376470e8a86887f024c2df840703ba0e7c392854d08a6009c010843f1516261452581731bbe378451793571e96278408087bf1e8215bc0348a7e887f024c20388e1087e100c52a897b0e4a14841f080190052009c0108e41149a113c20489d6887f238404984070e4a00640148027004210fc52a897b0a4207247208a3914b629344eb83f3089d238604985bf003200844708a3913a605cc3ce927f25620e1c04e83530335274e3238021140a09044bd840714aa1c9400c8029004e008408089d713a60fcc0518a5a93a7037c2909011200e5294129824d11f9238604984070e4a0064014802700420f842018a5512f61484470859b02de49f44eb844f14992386049840312f6101c52a83e10e4a00640148027004239e452d87bf13a60274703853b149e15bc51c89d68adf17bc25f85210c22069406f934b197e15bc47049d38a4216fc00c8029004e00840ce81e313ae113c52686c51c9d024e20381dd0e4a3994049457588a200640148027004227bca1f89f68a07006401480270042203c4fb409381262a2c28e84510a062a3ca1f8a870bda032453f84bf0aea238c680457588a250fc543854925ba4e14742871901aa4df47a68a9313c21efc0d285748a07140c0648a7e8127024c53d494f82de203c9ab4503897e2a2c28c84511c3a2a1c407935702de024c4f08b4f14f5101e7de81dd080e3f84a1889e0880f07743928407129e4d6428a8fe11376140c7d889848a071144a1f8a870be6059c25f81a50876140c3dc87bf0e324dec54948f9897e069430885f311f210ec4308a231349253e7f0894e937f145c5a7494f951e06944dd87bd0bee10ec46d89848877059c794440783ba17ec7f08a7e83bb1c9422881dd1486274c20385b7147a2dcc21d89cb136650fc9ac879d129e271428a81651fc62184315896d01be2e3c59389be971f069430884bf11f21ee43df9367139d2dce39281dd1486274c2038a3d1f7a0d8c2db8617034a184422889cb19ae50fc3cc89c5139e2fe43df88610bf649044df4a3d880e16dc30b8a4303ba10ec51e8cd70f3220444e74a3d90222f944e7443b9f7a101e52189d3080e07743928451139210ec25f8a3d15c2245c56e92991332024c54f8517169e38745694b4f8bee152422c85a31d6a238c47b84d7168b1f6c2ac4a3d947a20444e14a3d8f7e12fc0d286110be623e443091bf277a29544cc879d239e024c35f869f153e1dbc24d443b83ba101c4e48a4313a606941f28725156203244cc80df08762b844088add1c42034428a91f5060a28f221dc5bf034a0f942a684530392245c6ef8a1715ba29541c7830707a610ea574c81115c1290e20381dd168a290a567d43502a92aae4088adc952b1efc3de8ae4948750c44e449d3880e27d40ee8fbd1351101e203881513a627e44098a4293a72a5440a83e5034a204c5348acf1556274a567cdd902ca05ac73c8a5b1c0a2b92555c79908a23b1470e8ad6952b20540ee8407135206941f28451139629a4a1f8813138a273c6ec8cad02d610744d94407902a07742038e171396262e0b78e78880f204c0ee8b45139d0776228898b080e16a44098815152a2b944e9943f1c5e4f1c489885903ba330466191d30ede296c3ce93391b2a1c3c3f641dd834e006401381410f06470c3f681dd27d12a56624898a880f262ca188407150715a45694407931650c42a485a515062b7454a8725153e11dc70b8ae107ce0604308801900422aac52a8abf1332026c28f80730836084c2a380d1080e0f447e14abf83ba3a92555ce1715c2069c0b483910f2a23fc42a818918b205044cc81dd23852a5636292f69507262ca18881118922b82534c7250a3a14547178e071545284e2a08e0693171c945098a83102a262c4fe89f50f32060430d85b71529262e54188150e4a262c53485151c0e2a7c28f851713322a660648ab094d32a0c40a87251316284c5708c4f10ca211c431885910c206943de8181084a009c0108a9915620324080899903ea037c5348ff70a762a7a54cc7990c36184425f88f915a616c454acbe519ad262e6278865108e218c42c8861034a1ef430885b70bfe4c943158515131612fc47c8a989317262c53485fb250e2a524c5c5fb13152a6694c856913212a0e5418c4f23fa243c0d283e502ce1c94509842508a22a64555943f1cce2afc55d8a30957f245c5704a3188a250fc55f8a31155d2afe228943f157e0324563c451287e28c44c84abf8e4a) (q (ReplayFast.packedGroup 6 0x26dc0b3833307c2100c9898a470b8e1e5447f41df93d6077c9f88cbb07de2a9c4098a7a87df3cd41ff881314fd0dae4f580930e4a1c640ef836b01260ffc4098ce714fd0dae4f58e2b0e4a339c2b4871913d60dac1f792dd121e2aec9e385a707e10fbe38c89eb270a1cd44098aa686d729ec54393851f2a4f1a0efca6514c607162d3938525ba10fa0cac16501261c940138021038a077c080836b032a0fbc2008a6514e627742f7880f08c9100638c87250a0610043cc936907c211a441643ef87de29cc9f88503997614721f7c80f07de27749f889fc88cb14845328a770f32306c4879093127a26dc53186c5289d0fbe29083ef14ee1e640518c1b14be243c2da43efa4de119428e8019064a0fbc17c849f85463eca232c3fd0a390ffe532926f156d0fbe19280a305f229dc14c8a44832b037c4ee89f924de06521b5c021004e04040e2861f01261c94228845306d6151c2dd86c5096e01b41f793b513b90fbe228943f276a14845328a6b278e2464424943886d71144a1f85211c0e0dac06f901f1c02374c5328a6b08b2298a1b5c7d508a227a44ee857513ca116479b8dd283bf0594232836b03be127c55a836b1d1a077c24f89cb07fe07142f7841114ae230c1f78a1a893f0ffc676446586d618746e9851d29520dae0ef809309b629ca0efc7d503be024c3f5836a888716ec25b436b902a297a0efc4430126077c94e880f14ed07160e28093197625fa0e2c09312fe26141b58019004e4fa42bd4165819205940e2846524ce267a232c0c908ca20544c2446581920594200880f13490dae40a899e838b05940e28465093e0dac0b2850324de27f2281c80f24ce27e227fc81313c111960b2926f02ca499c671851c86d705944c584550a9a3a24746851c838b07140b280c90e4a11542a6802700420dac7448dd3020226a424f8f4086d7059427f857f139d07160b284ff08aa15340e28e89088614720e2c0210192009c080872502ca006427f88f9013607141b580df1e823d4c6e980731546203c553436b93fa27940398dbf1ba6140a0e2c0c902ca13fc30f849f03ea27f42129267101e17120b2c0c9012625fc39280190c961534013802111f2298c30480d114420a840b28a5f06d626dc04d8073038a18740d381df253a001472d870f1ee10716049897f0e4a009c010810113ba037c0e28f5286d71c94049897f0a4211440138021147238740f4810113ba29ac7a080df089e17b46f08ff3293e0dac523416581a2288447c8a6308a20c14282814108ca18044db8a6b0b7e17b40b2895713b914162da886914d617b428289b702ca27744c588e1902629da0b2d49f1026059473c8a768a0b243c96e91fd08ee14849b88505034e2772434c45111c116d62908451102a4f1c43445058b4e14842da89dd1226246442c8849173e474c282816524ca291a232c8f914c601cc0688a21060a148422881410c02119453548f98a76381a470d43f11632054539486994e650fc53546018c023792416c9f9102a27823f5d4a90a3b1474409881515c91476547880f152513fe3e6861b08aa15340d693a2888f059c8e54405a29a44cc15890c687df077c18e844687bb0e4462c4329880e26b2191c94b06aa39720eecfbd1375056620f83dd02f647e2049c1dd01260c8c194840509fe0fbc54785f10a3a26ec39285212406243c8fe815914962fe462489e082b34e540ac816513c206949d2451d93761c942908a0d00e21fac5f28a4a89ff028c194440780e601c45084405880e0ca40ee80a315150fbe48b83298646024c20381dd0e4a0ca420284ff0a3a0fba2e2c06913f10fbe1cf85c5139616a41f7856913f22b5c2f685328b8b040c26d43ef8c96193c3e983ef156914763928323080a07742038093101e0ca227fc725064610140ee840701260ca422884ff101e2a3ca1f8a870f0643fc3f644ff8e4a0c8c20281dd080e024c194810309b614743d7869f0d8a15fc2f785210b52480c489930b101e2a8c27f92ee8a3b0774049832302061c9420284db0bde101c19487890a3a203c55184ff15ae11648fd457f901e272a28ec725080e024c19181dd0652101408184db08a2006422980210b761b1425b8099065e11240ef87bf275e0f842b7850289ff272c0398aa289b7006401393e91cd1101639281dd080e024c19183290c9e00a431f8a8b1392136c4e18add1cd21e0c27f89f519da50d49ba8405145513fe3df810311f21c3c55844db880e136c0ee8a8b012627243928323065215a4733808d0126101c4e483230e4a27d40d283f302ce4ef42bf8a5524fe2a7c5c887f90b89136e2fa8a8286532a4c4e78ae10a420e7c325864f0ad22b649e3890f23fa13fc54a87d315ca0ca455b8609116227f40d290b8865314849e3891111ca17b408184bf11f2136c4fe8a4513fe296c5128a1f0652500227fcae10ad22b6473486ed0e1e384c55b43f193d62a6a191c3f1064613fc05189a489ff39ac1f8c32303ba261454980c9122e101c0ee8a8b14fe17bc39289eb14f6147404989bb0c222a3c3de8c4913c20694901890f23fa13fc989871907c22f0a191c093080e07741918a8b137626142d483f113c22afc52581690f2a2a2c39280c914fe27ac715861108a212fc2f7880f151e50fc543854913d629ec23b8f8b105910fe4878aba87e3024c0ee83231376) (ReplayFast.packedGroup 6 0x125c280412f825e3a6a106c5cf0b024852097ce9f025e3a541588259041a21b4449862c8f27153c2a6866d276118b674a92591d3d08a6081810502123714755803b00ba09dc444420d825e3a5412c8e9f0562082c10682290cca3aca114c54b007208a22e1c18106d108a66368ea6825f0c9474f82291ce60b5475184270bc2177c1e5858f05ae07646f6858b0bba0b642898eb70b1a203460a812f0ff630a2097c5c307e638e427c80df1d5604bc5a54625891a125c24c8ea727a23aaa1ecc051020a01f21b4c439073908a62a5879306d2189416d862d04520d9c74c854f06c615441a68e9f073e21c445b83d88c4b18b411483671d32153c1b18551069a3a7c1cf8871116e18941ecce9508660ac41ec4625848e18b43128ea7007237b462f8eb705ba0da2114c62d10d6493c1b4824710a608a434580551d6e0bcc6f6462590ea241c439883b048e152c02387b71d5e50ec9e68dc5091a00c4029833f0c491fae24686a68f6f1a1c351462d8c5a152c3c943698a960da43c9c66b0cca3a9c6368eb286d30da443c886d0c5b4b1401a86259c2218860dd8e3886d33a8c1b482470a96188442e886b0c4a4b3c1178eaf0c5a4b1401c80311d4e1c96a1d8dc48c4b091c2a5800100a64b149638dc50cd63abca1d8ea68c433a8c1b4824710a63a8c1b482470c6a188474c833d001608a2310cea306d2091c102822900aa014c6f68dc50c0300ec2a68551015a4f8a2fcc5f91cda0abc72a45f9856e0aac75945c79c3e06146e745c59c2a06146e445b98b02400a2dac2490b4d11ce08384d508e5169e34583a50aff3e5c390457d9a1220d22bcc54b1f3515d62d192be8acf165c401850a8aab20446ce41cb8396043a295cd5708b235ba1dfc20f03be4682149c6d5063248e414943bd877e0ef2239c4730926233447a852a88c3125c2304505806e155227dc57909f5140e20c8a488a0300cc644430980720c220d1c243034506ce2fb81b289ff07c4888449b8be6126a26fc5ef1185113e28f844e88e7198c9e04469886e4252054c2a901511196333908088970b0c6f944178592388a05cc0b92581104e7078092881b38dc0494407a866519a1ffc2b718dd0f1e2f784de8107020c1e343f58bf2423a1f8c3ed19e90fbe2018dc086e31e6c34a944e8397210c42391fd122a072a1b5c43106150cfe0c2807e865318243028822861319ac2dc820e83cb011c63684ef282e4e7a0efc665236907768728257216107565788af90a4a2f120e2c665289506ce28d8fe882cb312c2cd8fe481e3108439d80ff0af9038e2cb94a281c32df41aa8566812703847f080e3012605944ee80e101e227f44f086171ba620444fc416581c217fc0b241a3880e01dc4c34195865225d20b2c0e10b6e18ac0ca80e10b6e189428a81a30e4a05944c280df150e03842fd8a1314fe29ec2d1850100e607720d1c16501c216dc3928451129605047de862b137626145098b9d14f506567f080e082cb024c0b2819503462f9453b41a3832a03840b287250c2e378422880190042104c4e785fb142625dc55b8aa7143e027c28b839500ee116c4d28545256636547ec419581c2059404987251022065430b8de10b6e18ac50985fb1466267c4e58ab516522a8a0cac5b725fa29ca0b2c0e101261c940b28a47032a03c452d41958bf6293c5098a4d11b625ec23b94831f7a26ca0b2c0e101c6024c392816b07d205940ca81a314e64d642fd8a130a8a2994531934912fd068e4088a76832b16dc30b87991f7a335a0b2d26f01c21c940b281951f7a03820cac5b71466272c0ca862b133d06561c8845b14262a8a0b2c0e10b6e1c944088fbd139e059431589a482cb0e4422d8a13154d03c63e6898e81c303840498a6f01e22b8420b80e1012629bc078886715c103c607080f11516024c65d8a6e81e303840498a6f15560c246e940e381c60384a18809314de18746e98add29522ba2071d43101c2023454540e182ca065407080e30366068c049872514ee071452f840d03ca03c40ea41c5838a27ac53141c58a323cd438c937d116106ce3928165032a03840718093036618442288813101e297c53989eb287e298c53585a7038a1fe466a87b68367065407081a3882a39c2071c09314ca038ca548ab681c7024c53281b11026510453f40e1832a0594049836b01c227749f889fd197613fa070c725012605940ca89eb1c560dac0ef861107de0fc49f881b301c229ec53f8a93149611dc2d3816b07ea1e5455d890f23fa23fc2e392ae81c305940ca89eb1c56024c39286110896204c55b8969154e296c2f784770b4e05ac1f48621121e244c8fe88a525ba21644a992af01c603842e381a311fe1e4c1ff89cf291e0e448e9818d005e11cc4128879245e383419f837087ff2a9c2d38ab70bde188448888e508a238746ca91da83674fc44f583ff0b52059c0d9846510262adc5538abb08ee243c8fe92dd12a6035499f446582ce204c55b8aa7143e17bc03b83950ac906ce0b385a90302006431f802114f629fc23b85ef1576243c48991fd25ba4c2c193895301aa4cfc0d98a0d013e088403b92ef0aca10fe13382611eed0ffe1ff89bb080305cc207925687ff4fc4409851d1c0a273a1f8ca5f11c21e6476288b087df028c4f583ef19ce298a1f7c61108ee169c6738a6514ee2aec48791fd1cca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c415045758be615d24b1c96321ba44f4152915e92c7258c89782b12181258e15582a72199255e3ab868f0eb50ec636a83b09233114c48c809292a71cdc0498c26929f184492049338f064f4a498c5e3287a4c3a48cc5370a1924562938c9891f349f405048f58d5a22f205dc799017523864708b9920b523864709091048e4142470c24b04aa411a461c19902da276a45bc35713b6070400e8bac81ef03dc8e348078c76190c40348b1970a11645c348af868208ec1c148a98bc6200428948a7914e097c13290d6914f458c12d90e4912f205462e41cd8a16143438c80d5039a1ffa434d27d0d8a038a04ad09302ce0252433c5bb0f324cda429c8bd261e4a2a415c58d23c64a82197d375065e29043da481b9cba485c8eb47f38b7e4bea3f5c5ab26162164994849c8f972d546c280df18591e4e03c881b06311dde32f826323691dd66a78d7b102635fa3b6c7770ed91c96154810501524f7c18646ff9f9e1f6c7e546a78f921f2c94a88068d131a1c32f922687b70f6c7c74667802a0272330c6590d9e196e3518db90e3d189602a8e468c4319f491f43db87b6447a2e1c431230515f616584c502a90fbe7d6825722d90f6e13190b28743395c0494399883a1a221cbc5bf25610e1e20a80fa86d3015490c4365857e055219ec7db0ded08be101854f0a9a08ba14dc2030a9e153436f86790ca909b614d8154845f1b7c972422984a23b920f9d281112d078e2a5858b0b0250942358041097104be2ef927a811f087c0aa40498c423a7c0248e95011e10cc74d408f9d3e07cc0f1812f1caa08a410a808f07aa38442f085df0b1e160474d822f1d5e37346e2819b030a0cf41368ba6845f3a6c2a580491d2a3a7c0f1812f1caa08a410a808f056a3acc6368ea7048607fc32e822f0c0209bc6f68e730d0e3b9444089070fd608a412180491d2a04bc72a81ff0c0237b41378e731dca21f445688791196152c74f81e3042a023c15a8eb318da3a9c1b284911d56048c27585c325a50d962a580491d2a3a7c0f1812f1caa08a410a808f056a3acc6368ea703e60f5470885e10bbe3494232826d879a0d4475d422f8d3e3a6c708812f1caa163c2c08dc5033609b40c28625176908a61c381f383c63a7c0248e95025e39542ef85cf03e63acc15a8e9b0866023c10a87f100923a540978e5503fe15342a88c8104ce09341328eaf1ce6371402e8601017a37b41148b4883e704bc72a841703c63a7c0248e950b1a163c74d843303e60d4474c822f04de39cc1c483670f06340a117ce1103e6078c74f80491d2a3a6c219858f0b0237140cd81850f062efa0f9ce9f00923a5474d84330a9631b4753812f1caa105c16481e31c22163c2c08ebb06d2155c3338bbb03e6066a0f1ce11025e39542ef854b0b1e173c2c084251d3608bc1a88ebb06ca0da41cb8ea70aae199c0f182c9082e07cc0cd87ef17b507ce121812f1caa07fc3008dcd04de37b47578e731dca52c43ba41e39c2204bc72a822f06a23aec2128e9b06ca0da41cb8ea70aae3a7c0248e9503fe177c2ee854f0a9a152c2c5858f0b9e160475987f3056a2f6c0aa819b1dd6078c0f9821f0c0230f44c88ded01be36a46138512872f04bc72a83511d763a7c0248e950a9e152c2a891c118da134475982b50cc21bfc4988933115622dc1ed839f069a0d8c1cb826704ca1c9475743699d36152c2c68581030a37141b48ea728761eca1b4ce39030a371408f81811d7604bc72a80451d3e012474a85df0a96173c2ab83691d661fcc15a8155042a0264651805d049a39ca1b4c0491d2a04bc72a81ff030a37143008ded1c72047c2a58557132204247558181059213ac969848d0a090d9675d833d8fba3a7a117ce111d320d9411782431d3610940978e5503fe06146e2860104de09f46f68e731d5e0d9c772887d115a0e62117c3650486384474c81391d3610941b48e7306ce0e5c45388a9249e2174426833d1b6e18d4000822e86d30d941218e991c223a6c0248e95025e39541378dc5005e36dc41588af06d10d961b283879d3e04bc72a84170fc23aca1b2c12f1caa177c2e784170fe2177c2f083cd1c223a6c74f80491d2a16342c7858106ca1ed41c383ef1b8a066c1328bee870f3a6474d80491d2a16342c78e7307120934a2443659d323a6c2c6858f1d460e1c1b283a119f50d3e10a8154867f046c869426d8a96162c2c084b70972139c8e04049825e3954161812f1caa012491a88531b8a04bc72a804906aa3844017824304da09ec7398e9b1d5e014c343834f1d4e125c19f8835249e08bc1b383511d310d3e029812f1caa0d54708802f0a9648942468351067e15f474c404990a604bc72a854b0b16160475d87930092090c136827b1ce63a6c757865b069e470491284e709710d3e75786871b8a014c0978e551d4e125c3538921249e08bc1b3834f1d3101260978e55009216342c082210ce61eca3c9ce9b10a63714708802f025e39542a5858f0b0206140cd8793048609b413d8e731d5e014c343865b16ce3a9c912848d15a91e4e4298dc5030a04bc72a81ff0a9648247538557170e094c1358e731d5e19cc34a879290a704bc72a82c3025e39542c685811c7e373433e87b2905b0104a12480d8cbe092c936480388c6149423247b7891a02823c9c74b0e8a2c6a316c68f0f2518962a586248a03) (ReplayFast.packedGroup 6 0x4034159901a984f443c1599120867b0a8c3638cb1067a309a614d015203a406c3358e24984f443c8599121200a30a40e2433d85460a042be820305c2324c6658c270cd6083c43a882f185e0cf4337844122be45c48b387fb085e28343538c829997405480690131987083c4a6836a997f2c845898811163d0cf68b7917122e61b3c19e4873841e21cc41d803107b232de637807e99630a8c2be82e3221e42cc89081c510da224c1b582e72231328e807923b2019324e86790eb21ba3ffc082803317c60144644c895107201e40c2902d03764122613c031234246148b490150cca10e46134c6fa2be0614627d07b189706ec81a4c2f841e30a6436889317c5309e082934e95c70b8c2be40e780a2041c0734923893207e2349c9211246493c465822d0002117a203c4f109ca23ac1de86df040602c401d84ef0cda101c17d8059022a06d493c84bb0f9e1a4c57186b12639101e336820300ba3704171803b11d606d42034c1b8cfa254a5e5c0591795305602e8277111130261da8c05a8c62762254c4a92451300600091b497ff00cc32e83d9280a2762444c03b024622225fec60b0af625c25fdc6870d4a241c92849a983fe018c4d48bf182ee00aa5f7d3fd1f2e2bc25f1c10506192f7e33c82c51c7d2f2e08e809c977f19dc0b0468d8a6a4c9202bc68d00ae08b25d6c6ab0ae92e7e6af8d6d08b23552405c4210e6a202a5cec2a301a52e560388b94973300ec8694b3796c2145c5a84b11966e01dc5884b9795de2ed403a8b80972b01cc6454b0395f201d45e243e787ce2c0a5c8c1a524a52e3e32c8e46970f1b9c3e94b839e8e307a002c00521392c8e01d8b2296fb2df45898077167d2df6039807118ed2dce7d6916b092645a24c9c31b13250e1e0d8838696cf1b540298b5f8d1608b47cb871e91e319ac108486591e221925a7c07300ea2e32593c07300ea2dfa578c68b0e4121de4ba887695d31f449b049ff8f3a27fa239c03308e5118632e846094af0b9c750492988a6295a3bbc0310eed1db63cb876c8503011c494421985020862571c4c727f52b6601a8bf083f3095c0fc41e792ea51ba040c1e701012b5e32f8eac95ab01b485b43e5893243ea0cbc3e5032d12e624184b8954f47a461393648b4f13e42d348f191e22a9a3cfc79f1d79180e0ba8602958f0d1c0d74aa7897e2a9a55fc7190ead295e31f864f14ad2aee5af874d08252ade22984551409067e8f4819f0ca92abe40a881316e1293e5278b6e955b20545714aab812614dc4ba4aa78a2e3dba361ca3712a60bbc3614aa398aa2a6e39d9390953346ec9ba4a9395322a4a516c071072a0632301c1b1082a51441c3404ba87e114497587810c064aac0258a2c92b71e6c95091e912b52a664088d711b652a56291948e952735c46da450d8a1a024a541c6ad0eb122163ce888481db024c0764a3994720d62535c439230529a6950947294cb1e6c3cb883294c70fac1f68c0e94af254c22a921f0125293e4088b6c949b293440888131b4129366d188151b49292e065815494931b1457f4a478d8a16ec57f4a459022204c5ef4a4397c620545f04a3d87220e3c5c641d3883605ec0e94a39a5c20d5a140c20103fe0a02519c4770a2e4b749a647a592222aea20fc7a5083e3752518d025212e155c850480b901620242cd91f8945f049c259407b9f76462c8c2918700f6403a262ca2f21150b2e16584c4945f10e483d4943902a2722198c68512850a1e00f8201002e07fc14382830662026a39dc73b01264a5246fd23f26f50c5618a8154822301cc28f8110908f091487648319062237a086c865108e0432512c237106528862e885e30fdd07360d287bf07e6073239cd18b05664372353c6a70e71284e5fc8c3a94231c4c9344a0f8e064faa502c513012527e652087ae93271c4c3a948fd81fe144c2cc934091674a842ce45558aaa366c4598d9f101e36745578aad256d22ce4598c2f11fa028c6ae48b3916635745578aad13250cbe363832e8aab50c461785551fc23572459c9f9185e281450788b31b3d283e4fc8c2f10262816a188d9a93ff05cc77f49f98aaa366c47e88131b3d23f62aa8d9b116720544fc4555955e2ab42db85551b3e1e649928f3b0f6915562aa8fbd179616dc47e88b326b24c0c68681ef0a6a35e41c8899108b6364a4fcc9171b3923f647e8fb1132123f6a188c2f11fa0c1c4bb8c9291fb0fb49ac8515260625dc29a8d791926364c03a80df291623f2457c40f02ee22bc79f920f254521a629d8868916322c45c149ef84963e32245c0b907790dfe1bf83810915038691480e093d702e42f449e992e6283c2948a1493cb4c8c7bd49dd8496444a4ebc8bd0fd927164e285ca93a7204c63349c5938a32ac4098ca6938b204440a8ca893872f04a4a8bbc931735c46b64987943a204c50a4405880a262c15589869317262c876404b8e121c3ca1f92a100964ce49cf49b7822e11220f6c1ed026126d67d682ab1f3926ce2c285870d39246622a8918935b1f0c1a649a984e21a549f7498f92a60bd24c5c405054e43524c3d14d054a45aa4bfc97b12fe0aac158906292ff4114153904292f7412483482a520f525d622984550a16024a262c155098a25d44bd82a7056a432a4bdd0d9055e42fa4bac4c527e60adc7844827868e209a4b8c0b112db23ac4d887f092d3)) (q (ReplayFast.packedGroup 6 0xacc8d5430980020c241fd84952166093486e449586120fec00083bd21de099c86e43fb8002096412291130002096412e9189077b30543ab436b86d63dec13490ee86d7097412d8fc8861300041848f7b04ca4372184c00104b609647dd407d93aa096c1228f8e800301f40008fad06121d5c151836b22de45c486786650afa139c8b48039077a0fec60a82e1098645b21ded0cf007245bc33286cf0afa0b8c173910f21a21a2c3fd871f196224ea1b5c03b0afa3ecc08f907a86131d5c03e80011f5a45c4867836b201a1d4c1408c1522d20c24887436b800201f47d680590ea61b1c444400180021d5a0fbd1a70212406a0e2c2e72331000600081c5000213a4270807d0afa07dc1518191092a43c47bd836b077a305417090ef0987434434287fb0cc10ef673080b105f60ef44d88cd92091125627382b31f96468401c866b06d60fec60a875287f730bc62f8c2686d715f4058812300760b9c1b5436f8cd600e422f946310190dae02c852f0a7604048ec937283ef0364000c00119ba43cc3a982812346083c0fb918c800301f4000812702463db2000c07d0afa00040efc1551f6600ec7bd82b31f95000603e82a3000243c47bd81df1ffe0dac877865906de43721b5cc1521664f6c21c90dc83bf000487886cf054615f417190b30d160b9c87487fb06d61c7c484889a80030a8c03e857d0002077c3a9436f8d0a10e490e42759ec206ec7b641df850209d41b781df20364684184c3a52502083a0efc68b05021994184820f03be40ec0dd909686df446c107886d11260c2c21c911284eb0a0460a8fc5041e21b4449836b05c23f0a000c2a30afa0004571912105ce46643fd836b112a2244902924d120a383413a8c0083ef21b421c889c800315f403e80cd05461b3c33282e305ce07dc22b836f0d160c240ef800119a238320fbc66503ed0dbe88d8f8f09563b2c9b941f783ee1a2c184820f03be464c000836b248a3832184c6cf10d621d44368905105e224c66641f7a236330c88c407d80fa1d5a0e2ccdd01b303440aa407d80fa13442738309219e45bc8b891690cca03648b6849718110366184807d22e21344867916f0d9e07141b7900d0cca00c406c8c5f221d03661848ccf00fa1384274830909a2433c8b791710d9e07141b7848f201a139c8b4844d0d2a1344867916f22e21b3c0e282a31d8e3b242be80b1019e2ff417090d10ff603641fd81f6891f114c50243fb8c7a19bc150917323921f6c5b841f785c2080c66b86a70bd22c8411a91de81b3014401881f71d8e3b24058907b0376336481a89b10786457409c941310d6241440c80d90c650dbe8b786cf0afa0b8c3b4910e838b199490381c4861301f427384d107f60c240aa836f19ba123c87790eb17fe3ffa247c2b3185e46ac5ff91a08613139c26882a30df246b487991a3092e0c221fdc07d09ce1344496815519ba0dbc1fd90f121d63ffc3678663020a123c859868b27fa21e4440924f1202242444886f50e3e2044188448fa1e2139c875866309c21344064869521e21b3c7308155032215f4058820305c243443fd8431062222444498905120218cc37a84f50fb6024c87a866f19ae1a9c66c844516950fee0aa84e700620acc61791a10cd60fec62f912087f7139c0aa82b3234219ac0828155006215f417090d10862332a1b7c15519ba14542be836f21e20fe617186cf0ed242ca1b7c15519ba15f401882b31e423c748d0866b05c644849fe8cd510f2232c22f848f092a4ff443e88bf01aa055405882e70ed2434436684c30e3610c41508f6f073e23bc1fd83f902d60dbc46a492d81a201f237cc2a30afa30a487890eb0d9e198c37c892d105e493c44d93fd17c642cc1718ffe98530a8c2be8031077e21ac43a886d249e20bc44993fd17c630a46698cdb85c64482669c6651c49322671d89d888df12342374bff892e2ffa03ec07d0ea5253626a9168867b042c082901680fb1d5c03e833d219e45bc8b880310cca322466d8c5f20190cf603e8281129a334c19e4cdda35e0acc8794cd3850225342be81191f66010c00880b119aa13d43628cd299b745bc8b886cf02aa15f43b4c68b05ce0c643b490d08aff1a2c2bf831899b306f40db85e899af080c8f489b099ab05542be8cd5235e4ff444089090c660b9c3fd90d099ab0acc87986cf17dd334e2a38101016a17fc0f081c09913014c14082a3129a433c8b88031077e21ac9278e0c929b0a8c6698c8919aa40748798be3006225341df4cd5a7fa21e4927886d112207145f18ffe99a746bc87893fd00624a041df4c898546322487590f30cc61b3c34593fd19a321e4440924f120224244488ccd8dee1c7c408830a99130a8c2be8031077e21ac436924f11264ff41b582e723350cf664490eb1ffe4374019833c991305546668c2e984f309c8594c53830a36da41cd30f253501f603e90b3050243ac01990cf0afa0b8c7ff90dd067b0144082843919120c4203ec33d02aa15f461386c70d2a01f48b7917105c243443fd8ccf1f662ff4008824117ca32ac3798c9880fb05542be82e3185e01440188105056646bc17090d10ff610c41888895112220e4482807d0c66123427a8c53024e4272629cb1318a6151a667c12720f533360188155020a0acc8c591a1087219ac665c311112a32c69028210992740fc0dd909c985f) (q (ReplayFast.packedGroup 6 0x6f40db882b24f9100e0aa84a919b2100c8829374880706f402280d3015e07fc20141df82ea07420d1c51d15c22b744088c56818b15f410186e501621cdc39882e9012602e406293250eb604dc36386b90d8a254c0b092a10a9e3b6421881a3018e05541508cd703221f7c0d68579173e262c22c8df6834710c42be82eb05ca02c40ef8885019a0a6419e80a1013a16fca218ddb0e39031639b857d05d20b9439880b10e8622340d185410506077c06284690a1e172a0efc57d05d21b940aa82a121a2077c2188884818b06dc0de809305d60ba405886e50406033414c888b03ea473c44d8893011200ac3d791050189226e5f48f0e912706dc0de80930f5e4d744aa8cbc911b236c0918127050a0dac23485ca83471d0c2be873701720bac17280b10dca151c30b85ff1f7a16dc1bf91f1271606ec81d828301420dac65f81df05420a8c0d18cd9170e4414983488b82ea0762442ce27169120be2c687b4901b15f417484408fbf43ac15991a08def0fec87741f783ee0acc87681091ffd143e84d825120b9132e748844089533c7c15480488807086c25d41df8afa0bac14c815503be04141dfcc2f1ffd0cf619e8fc702123d6206ec0dd1fe90dfe4b281f383760fd20d1ce611e323a046fc83bf0d0e07ca032cb230515001e01f8e7e800300043a986f50002001c3a986c70d8a18143ab84a922d21ab40ff915f0346019422481e90c0a1f940508fad15ee11048af8ec71d9206ec81a81850aae22c48b982530f561ea4887840300cd068e8af87530d5a1b14363875722e2236c29a8fbd0bfe16dc8f88093014250b47d68af718963b1c76481850aae22c4287917304a61fec3d4910f22ce0dfc0334137949a1f7a032c7530d8a1b1c339875722de45c40ff8045244239a415180bf018e0af426591311f5a04dc3fb942d1786115424782ed00ca443a09bc6c50a8e13d40ff86730d8e132c7d68605095245a433186ad22e204dc12981a3221d04de09b8885101a32520d1cec90dee40349f789a91bc2068c28e89c88def1b3c1fb805125aa223403a882f121237dc37b863310223552442c137152611646fb8c8a91030344910406584a62d9a030c10100c2019243ec5692449001e00380010ea61bd606886f490bf11648d04839818e055220ec41d2015161e2c285870d3a4ee2414cdf71aa9132e5e58ab7013a028402f8fbd0b7e151c2658a68901b20544098da48fbf35846b1880f1abd18162d8860501c11f5e21c8b128ed310c45354007800e1d4a392c8bd25421c6e3da85850d39001e00380011b9a0af413e871b0ead1c8604e80a10b7e510a38dd1c51111001e00387528dff088437dc67d0f5d1be611b923e800f001c00080c70deb1b1c910413584d2093c88f40078002001c366813480c3018408046cd8d9a3e3c1268fba8d9b093c1329112826b0114998813505ed18d6085909884eb16143d641c780e632320cac1cf03e904de63c8275190104d63a98045015a034c1519331038e04dc18481350329170e42f9092832b112473481e903e207fc3628195285a519427e8c8d00e62e2a27ec39d172a01cc262c80f191d0e765c4880f17190c367938f110aae387a09ac045015a04d2184cfa11f9a3e3c18588951122493490d9242826f011499880d30546071c0ff813718f21d5c14082751cd2320213aca0d0d8a50b42b48c77190631f4407845918fe3f147de8b7d1701071e21c8fbb231a462c889913d16ce1b3c34593fd24a220445f7924f105e1bdc44886fb0cc60c3428d9185222a461a09bc045026b085406940e5a48e4ff2003c309000e000206ec1051ed9001e0229331073a090c24a922101ca0a8c21281352436224418785c301ba3d6488a8006826b1be4132918d227a0fdc80740dd8486125491082a30d2a170c7d08fcb1f9a09d47ac86f91f8a07ec36880a7110e22342268663006e228441789090dee1bfc1a88fb70272208406e89490c6a1c82072c04526620e74121922105461b341838431087213147dd918d23163be489e8ef5201e06ec36783f703f6014405392d52072222c44684f909fa00bc420882f230e03941409185089a198c41486f7026a04dc3ef87d724a6071a366c39d03fe2adc34a867310721d5c12181ff008a2adc91080bf098647ac027828104864884151804526621b143668569061e2d044c88b3f1122116490d91a1202a02a48a546cd8b863e8413a8f590df23f140fd80a71116113401b86cd10520d4409c8fb68d9b3f1472f8fcf0dfe155c6b745c384ca515a261c23b17e10e7602280ad01a60ef41ce8495892a3f241329188892b09a41338fba873b018c12191eb05da26a48059397012603fc049802d0d1a50d44428de10a3a272454589f515a629bc0cb8998861300043a983090ead001e08480068613125491080bf008a4cc41ce830905da170c261439d892a488405f82a3008a4cc40ff843909860c2c448921b0df210e4151830b112a22ac14086cd089207a427f81bb0d8a39a41ce81950dea50b4a3246f99f423f2c0548f588deb04140c28fea8d9b31e41ce86c50ad231dc5be8c7d0cc311647e244c385da26a42208a0c892b09c43a943bd85da1102184cfbb201e462c392913c80030c248678001077a443c123915e877b0c2424a90cf00020ef48b6826122bd125618490cf00023eb412f915e87f7) (ReplayFast.packedGroup 6 0x1c5477086991e6216242cc859b037a090407b87ad1d3a34b4a0a82ba8def04dc0aa82d7015a1d7c0698043008e37a415d86f5891a07e407086f3071a0db61b6824b04ae3dea0fcd1af235643c47e591210cbe07e2318c56919790e761ce8b8a8c5f174480d46178ba2038430b80550c5e19645af91ac8c2f174407080551c8e46b47e48b67229d0aee09b82bb23563f2c8d084970c2e0f266fb83c91022363a15dc4a90de60aea2e8cfff055a40222dac65f04c618c43bb45a79f420fdc7ac44f589ea1b3403b8df716a113d603a80711bee2c0a1c6cca71956204c640436da1de3f24124911e85771b9c1e442b9a33e3f1412b911a851b447c8598261222500b600083250059087e32f849715b21a9205cc5130886151a016c0390ea204a485e80470076010c15d80b105fe0b4416782cd0642039c05c91ab21e23f2c8d0901b005a448205cc1371a8a055405886ef0de60a3410f85d1017237948e884f4851b04dc0aa86f10de61bbc14685150ba626c42d38de507861a043b784f5091a14c42dd84b72816165c23a8ee1071a0db46b893c705721e34488436d96da36b46b98d1f188248f44a342b99ae24f1c6608911111e0ae42da836d1f922b5c7ac436d885209248be919706da31922dad11f22463e3c34286a104c62b6227ac1370a8e13d41e486e71f8a405487591a30b6a446a373c61708b22a4a10fc6f50a8e12342dd84b7043e1b9a37ac6190a261b9e2c58cd92136417484b84291ed9169e10186e719ae15f6950869d090212142a340e7a4de26c44044039864e00e48d790f10afa454436a874f234e0c6c190821d01ce448437a901b0b4e091c8c546f58ebe0b6c7e591990492014c2e5c7fb16bd039e190874f234e0b5c16a901b2332029c27c87fb0d8a18cc49f884101ce3b3c7e5457d80721d3c8d390bd0076011c7e591a109263f2c878874f234e0b4416683212036448408382490d8a2c5201cc57d00724dec3a7853d0d8a23422bec3250af916b688e8f8f020e40122bed0bd008e00ec15d815500721d3c16882cf059a0c8440481370dde1bcc76c86f70afa135487591a31f8a405427c85b48afb46a410990ed0ff6092465540398d8a00e418d8d2e807300e43a78975284500e6468874f12ea00e429ec31b064a055409b834b09aa12a687582ad22950d2e8a682ad21d908b6293851b1b01038685982ad221100e6373892f0f9e1ae4a4b402d892e2b5a000c29906961d6c29a80930a7a15042a2802d22da00042ff8fbd23e21cc43958039245245a411680a101c23eb457b84a903763b6a116c29906961d6c000872b0e6214d404986f480733ef48b786590afa433c17282eb06fe4e2c887900d22d250a4343805515ae00e4116849710f23eb443692d3054646d2070c5ad01c10d2e14c80010e864c9214cc001005a0a6439887370e56172c1a580010e561cc441587370126275c01682990d721b1c394895286970004395873110561cdc04989d70e6a00b414c834b0b97024c2e5434b853245bc3a186c5069645ac43e894c8deb20ac54c43c99bee36321a5c6f5026d0a662be82e5221e0bac806805505d245bc86786650dca20ac39887370126275c1a5916d08820a621a5d4291c8d0a6639b80930e6a1cc417582e901621b9435c87430d8a19548b5888d0c120324067829901a20a8214cd16701623b1c76481ad05320d2c8f483c90eca45cc3ed8773111645a472f8d1d0aae313a446c13711a22532440c2491f591ca639587350e6e3b1c7649221110202fc3718cbb089233640dd87289107041c806482b83fe080c2be480d8ef2220a016ce6900591f7e3ef824504a243ba3efd0b304ba447a397c1ff18351ca68828b928dff488437f46f7a23a135488d41f7a34a44748ce865d1c8d00b6000802d0e6a07da1dfc1f5000907de37b87370e621cac04983bf01a21cac0fb80c10afa32ec15041f781a2032437b85fb03461cc439581f7077f22042e541f782aa15f417582e921a210c444281f706061d0c27383be8def1b1c3ad852f01a2090c27383bf03fe024c398872b15310efe0aa857d0dee1f7c17282eb0cba309c31283be8e3b205457c46cd95fa2bec4078af88c2f20a422c898a8c0b30946b545798e622a62062c885155e293a016c0010e6a00040628fe10fca00b43ad92690d8e110422481e901420bbc17986cd067a5192016c001018a20343a185790a6216ec0499499005a172e3d784a983fe46ea016c5cb008a18f4110802d095211222e5c1ff1c86372c0de81b70f5e164c33e882a8af31f947f08743101a151c39787290af211247f081e9014207fc3d784952376285c50d880f143d15e60ff82151a8a2a62287d2a10caa1eb42a794a6843f398c78d8e8315ae37ea062c001018a07fc10f93250eb6255c09b81a30ce61b1c36281610c0a4884063840308623b6439582ef05e64a848dd850f0d7e0282287c33d0d9a32fa201c885131620a429293be843f000406280450e861cdc398872b043e031c37f80930a1d087e000873701261cac3988743018a0114201821f0dfe143e0ff8a98843f16ec062873701261cac398874303fe46ec3d6821f2541100e00080c529121cdc049872b0e621d0c02285470c2e17fc8f8850f01a602cc20186fe8a1f17fc8f881b70b6e185c39b80930e561cc40ff91bb0f5a087c41544a983fe)))) (q (q (ReplayFast.packedGroup 6 0x125c8b645b1867a16c47d646a184e212bc01f8f328c63169c1cb462f8b3651a2310d01b0552402230bd22d27f9171e35e88048b6b01cc7b645b1910645aa06ec0dd20f5016e02d895e8b4f1ea43d593210e410fbe1f78251049e3f22279c07d1102433a264ce3f1b9a1bea262d04920ba091c84544a98b6216ec912442f8c3600fc9e1872087931b140fc43bf8ff635d21d9d44f11f10a6616c82d517850a362e38ef684ff37446e78cd8848344f48c582ad21b9063e0c78c032225063e0c78249262e43720c7cf7b048e3eea0b8cbc31389000614c8325000101ee6458039898a3232000c29900f60b640b88001053201ec3a3874501a200e40c782790463492ca55418f8b764824813403980f61cd414c807b0e8a00e4190818e81c306ec51a4039800201ec92f87ed0f861cbc00081710c120a6403d874724be178c27984670f86499c16980d102aa0324070874507b61d1c01c848d05be3ae416e89530c5e15f41028ad721b6430c1d9897d14ce1484536417185320c840b8402d800a00b20fcc3c9105105c614c807b0e8a090403d82990e6a0b643a2818f05321d1c00080cf0c12497c3f685e309e61e04662407b800201ec0b0c53b0d8a1d4203dc299064201ea073c1ff046101ee000807b0ea2139c06881550192033c268829902c2060407382d5059a0b5c79982410afa18bc1ed84a9071a00cc0288497076a23244698905107a01fc13190f321e21b3c4a240e782c2000414c80c900f6033c073809d144e05c412085bf031e186c09787992885063e4e28125851a04948c4824721dd05c61e7800101a2499c8ba8bfd05fa473c21140e78002034414c807b0ea2139c0aa80e704820a6405289c517860b3c0fc41618002034414c80c900f61d44297809302aa0304067816104020b5416682d7077e069c44541618002032405080d1053201ec3a884e701ce058412080a482c300040688299019205544e28bc318920b3c1df40e782aa2ff43f6923503f101ee14c832100020a643a78959089603440aa80c9019e05c42d380e704fe058410082d705aa0b342be80390c5e041ca168885085e01ec2b493cc80f7060403d416180020a643a780e704fe034406481710b4e25642258155099249bc0b084c9285a080c32680e1007218bc0c7810704a625ca264c9c5262e4374124911284ff033c304925f0bc613cc50093cc81cf039c000860905321d3c06880cf019203040b885a704fe13cc9e682db02c62f0c09440e78002034414c80c902e2169c0aa80c1099204a440583bf059e039a264c001019e182414c874f01a2032406081710b4e09fc2798163279909fe0aa85e309924a6c094926f05424bfc1df417180020a64064874f12b2112c067809d0142007c02e817100be16d49e6827f0a96157c3c0942d0f5227142ce8efb1d1e3a0a2dac00105321d3c4ac860909e617742eb84c90d7216fc45945a78532112c3a7800101a205540608fcd04260e3416782d117fa3f0c0738f5919721fec27c8d6b1b6220546d7453d962e32140398b8483f307e425444f587ee3ffa1a5c5a71f9907e61ed80e1069607e424b8fca869710a41a58f7a895312a48d043ff800a467c016c4991f89001624884931f9100060008321000a00b400092350e8a1eba002c001064a0004002802c87b718c48d540058e6a001215dd1a521da098c7e3400585b200143a287af05be0b4c18d81550c5e0c9c69781370e8a1d1c1ed89530ef232f415d43db826e19ec3c282bb8a7a0e7c42f82ba871b3dec7e5834b855a3e82002c31b000904961ed828c800b0b4c0aa834b024a00121a5c60b0fe21b843f68d451a5e1cc445e402d80020c9401640398696469a016c001064200b4000831b0071064e0c990ef1ef609ac86e41938326097c1308fc8832746241318fba80730c9c30587f10f8a1fb46a28d2f11ea00e20c7d0dd07fe462a01cc75109ea182c16a82d70fe2178c3f68039079e3b8465785990a26151c2da940a80730554305857b12e234bc10e8d450fe21f142f185d90bbe1fb472883bf071a07042da8039007602740c7819324024cec45e45b582c632f201cd48726ee00e22bed14921d20ab48cc44f59a5e351430587f10f8a1fb43bf857d13ad0f6e12a824b21b90e7e549898a871b06ec002402d805a0004190836d8896090691a87ae84631e649bd87af24961a74310412989ea519427e838c81ef1a142da40a586da0f6a01cc5130a8d00b600080390ea204a4016831b064205546a28d2f043a03dc3fb841d24de0584317824123da03841cf8055007641cc069809d0046029424682bb095218c432c844d0d0e2b5c87990c30d9e1c7c49d8939249a247490982310eba0a5c19b834d21b5090620e82d5100e09021cfc62f01c201541b6861723561a24878416185b62f0a070c0e1224103de01c875102520c6c10e8155064a0c8409b86f70c5e03dc17e81610076034c04e8099014a12348e783cf08460e7c15d80e10de61bbc378838d0c621a1c350824b1242430c90d82968c6343bc156914e857746ac8788ad72241058609b86f50ad24e2c15d40f780721d44094831b06420c9437b821d05aa03dc2668cae81ef087469781550ea203dc0b083bf099b473c1b8824082c316ec770859b281618c43d640f78a8e03dc1df91cf048208ac31d851302c213346f482ba81ef) (ReplayFast.packedGroup 6 0x400280390e2204b405b912d253e1b7c101870925421f1c3f488bd0d3a06b424289ea82431c446a28120825b000455b81218e220bf2073d461064a00040028039040617ac168874d0e22039c63682cf064e029432d86f508fe16b47e3805303ed039e09080ba807300e415c80008073001400082c100021d2c0738039000a04b436487e500021b7c3a58055888238d4009801b00a904b6000874b01ce00e400288eb068600ec67182fb03d20cfa08ec2c10009039e01c8001000a1d244ba811d0582039c000874b1bb61b7c33687170d5a08bc3a5874912ea101a073c0010dbe080c336874912ea073a05dc0b1257900e600080050582001405d807d00021d244ba811d00720014000874912ea047435686c70cda1b7c101812d0e1e51941a18445150213948f480e6825b1d244ba866d039e1c5a08ec6c500021d24363866d0dbe080c4e2870f0bd6087c63c842108d631f49df8c7681771d2c000403991d60d0c671811705f5001605d8039000200141628bdf0eb20474721812d007e1bdc17b411d97be00fc33c81ff0442112409683b314ca008404985310139039e27581b704fe171c0858f151e2e49e205dc001007200147248416800b00e437781ff000a02ec555942d01cd02ee9bd85e30f3204bc01f842f04fa072407380bb26e6123a002c0390dde00fc354800503fe00040d182f700b21c5408e87590d8e1b143568dcd013e20cc532877b0d7d1c5602c803f0de21d6437bc2c9015a4d7a378c6c70d8a0272377c00500720004162863487df19e43889461044104d61f78135221d1aa697b82c5800200e415cc6c7082d001601c8001000a1d2c3a6897501cd0016190803900022f7c16282070e9648243a684b511ae07e44e282b9000a3e0424b91a48c6b0a2420b413587de04d22e3cec91d8e49e209ac1351f1d15be08c87588acf19e40ff84fd8e02214a279c50b0ace12149dc440b82461d62065c0cb08151316063840a887b355428b8d66881725ec0aa439d822e25ea184d2b90b8d01562e6809a8073015401c86c7050509d613a869c80ab0c8401cc039087a01544db82f6858f398476382a5009104069f38716812b4cbc9524039887a0b1c02a82f7020200e401d84f280730bd420580010e22519415183fd08120bdc06a84250072285c6538a1514ca173493e84fd06123eb201cc0010e261c44151842500721d241ce880f143628645fa8c73012a325a1cec7130e22287c50e8bf718ea326404aca65034a513c04a839c80731d64362803922d6084c88e80e5235104060008055058e10f417a82f7015a102420583fd098a0e1401d8a27238a034c9c78100870b51940aa8373000215bc31a870309d613c4434875912ea10143568039142a322c507851f037606dc2a78c9b06ba0e1201cc529007118d600093e70e2e17340de81bb036e4924146839c8adf000419a8f6d20f613ac31a44c58e1e1c043848d2f1a8a182c35482fc887b0c9402a42fd8f5e19d438787011a5e1c92163c2c700fa1bbc163807d0ade0152163c00100aa0b1c0c7875f05fa10f426246ef823e4d54824456f80760bdc279c5cd21a5108610f86c518fe31e42918c76839f182c354405580aa000417b84f3039e2aac07981190eb210844e2942d1432282c40a8a1488431d64336870f0e021c440aa840528b64df410fc60b130e1aa20e7c05509e60bd41f082f70002073c4e287f724de10849bd87990f721b6c10f86ef0e261c3437886f70ade285c58e8ca7142a32546388bf311be4a6434e8485193515be3cc8815163e286c50c8c9718e62fd446f856f0d3a121464e46f78f3231fc5058c79141a2c4c6348beb11be15bc34e848518f51bc63a486c5235244748a68a2716ce3f1a377c155080a1d2427583c78e2e19d43d7421fa6f61f2428a875912ea1b144f48b0c839f015417b84f3015a035417a80010dda1c3c38087110e124fa46a28d2f043a055402380430076182c91b85eb0d521d64a178515039e0f1c58e8f51221e433c8b891691f5a40d4345821e878f204c5908c99194a3d442f785a10e45073e28a80d518fe31e45898c7d066a073c8c883c70202125c2988c768d531ab447a908c89e7015400086a30e9213cc8b5884722391a8e3ef910f285245b2279c05500fa0bdc5138515246101f6279807d221d1a262938c78874b22f4846405580aa0b6c000874b0e9a0c6c19383a502e21c3c656865b0dea11fc8d2911d21da197c723875f00a63f1a23fc70f0d12285464a85eb0a4a146c6458c9b08fe528c2dd882d15fd1a2640989148cb731fc5898c791906149c8ca87fb23510e9618d80010e961d7c0524055956e00043a5874d06360c9c02a8dfb200a37e4804901d1ffe405c80c868b0daa197c12583a50dea1a2450a89231eb200ec32d87f7138a391c38787010c161c2402792a126a251343f387ac8d13204c29086331b721a8a1d2cc7f0dde2c4a02ac32700021d343a581250de21bd41d29123235a015487943a58d1213e41d28c9b1972474464a852519150e9627c88130a5218cc49d8925249a1aa41d2911e8deb25cc58e881510262c7c55d8b208de331fc58986ef0d13447487691a500ab015434446ef8a4e148463c8cb318f50496000874b02491b868b89131201a4e4c8b54495892a45b48af826b1f590dae1b590cf1f5a098c8b646bda2d2)) (q (ReplayFast.packedGroup 6 0x1969c1927d00c904763d7823504021cfc08e8a41270649f4a3540c58dba1b6c66c404b8002012c33a937480cf1b9c0fc404b8022001411b80670262000410080810eb213ac0f680c501ba012c11c8717037606f40db86dd0db616e441792490c3a165491181f48473004400082c90515031600080050402020402580c483db2adca4d88df0bc619dc01680b880971d6455b87090e1e1c040258333261216142dd846b017104c60338005046e020410080010e7e1cd408e85b1018a1b6418f4067800a08dc00880810402000426593e70f5e492c1458ab70eb2019c27582c90e2e1e2436e8c6d0171019e9f384fc80230014040801100ba00ec378401180021d2c3a485b1000a080439e8ab7285a0044040813101890046098842500021cf455b87490e961b1c33680050d2a0204100942d12c247ac6e080110036013c2d89465082e0bcc11c80d30e06283c950854f00ce1eac22481cf83760d82098c0010e7a19b40028ab7039d031e19f8fac81030c9c15c8919000209fc20b800504020204937942d11d61d6409384c481030ae448c800104fe105c002820101021d64091812706d6031c4e287090e02182c1d2823f1e55031e000827f082e0ae43ac8127088a0d0c26240819232000413f8417000a0804362833d03da2714187823b018e00ec040809e818f08ec3a4866d1232080409882390186032406381bd2656477c38b855124910c3e36281f90e9219b420b8dc10262032406381bb11a21c5c09b81551bd21b7c373812083db00144b08dc100021d240f642f385460b04370830f1122486c1a5825b05e50cf633681cf84021c040e74333917a288215cc00505ca1cd4000873d0db209fc20b833d066627141b5805d0076047c148944d0f3a50dc15c4333800a0bbc199433d800a000434b86d91232080418fc70910a50c261b78d5e857f190c38b427f863e09fa07bd1a321d6467c07b8fc484ff0afc002833d000200141008919057e0c24363828b0eb2145429f8543008a049c22486790dda0fbc9ba87890e2e1dbc321827f026e07e49cd839e86df10f429185191aa10cfe7d082a51ef50486875812122d10c2615f800506120cf613b840a8613000416487a085fb2254448920524360bcc10791a3202a0fdc8a542f3a1e613d486142c58066118215fc001000a1a5c36c891904022a6215cc0cb018e1c5a13fd3e711bd04d609a932a805b16142cb9436800b001439a802c845f1e0c510421f858202ea09ac60b035217a2080c5bb1b1502d68d2807b9f8e125c8ce402d80f6000401680050e7a1d04164828280f7000401682c9000200b438880050e7a1d04351807b0e1a02be3d7877b12a501ee50c8a1d101e2852016c0b5000200143a0844105e6000400286d900f619e4016803f044207fc39f811d0af101ee03d8001000a1d0439e828280f7000400286d90e821cf439f80b5005a01ec1e384ef02aa02bc08f8445068625ea057c5cd00bf028499985bb00be12c203dc02d00760014000874102aa02d4384870f1cd64fa405d8d2f016602bc1b982c70c1617a43e18952805b00b400080050e821cf431a402d843e0014000873d0e820a1409a81550e7e040427784b5005a000427784d1000a1cf43a08285026a1cfc03d80c928c901ee19e85ad219e45b45b9836f22d100b6175942f080a00b403d4101800a000410f86d90201087e05a8e6b00021c3c0028d451a5e182c00087090db21cc41d240e798ee323c4098c8a816b000405a82c901cd02d6002873701261cc410f82eb05e6000439e87410db208bc05a81ff0cf209fa05ac05902aa024c0008373058e02b408a803b28b202d406993e923b21c2c27284f124f2026c2dd850f0ca24fdc3e9422f82aa001439b80930e62000439e87410db204d415c81ff045e07fc45e92e28573000400287410e7a04d439b821f05d61cfc2028285138a1c3ca2d847f073a0e9a10fc00101ce0b2400080e70cf207fc002873f023a1b64398821f04ff00fc54c8220843f087c00280010e7a039c0ff86d90e7e04743988741026a08be54c89c4843f039c00080050e7e047439885670001039e00080050e7a1d0414180e683ef203c546412d834e2942090c2a52295047622984550a19039e00280010e7a1d0435180e70e6e024c00089c50e121b64101873110a5039e00080050e7a1d0435189c50e22055438787090e7e1b6420287370e62024ca2d860b130e0e9201cc66d06110016000811d0002001401c80b124de44b202ac2d1156e080c16787a2807300e409080550eb2048c000803901ce048431a4055807204843ac8001000a1b7c07382bf0cf204b40fb821f0e2e14ec02a8288843f001410f800083ef04b401c80050002039c33c86df040608bc0d192a103ed08be002800101ce087e3879488825b0484002800101ce0afc33c86df0442004c0968e35088104b6090803901ce001400082bf0cf2088401f8135002644b400c80ef138a1c3c3c192970b9e04b2090c321024107de38d8a988243000420b80e7807200040738121025f13ac3ac41258b321a72090c321064a0004073870f0241039e00280010582039c00080050dbe0402090c1251389039e01c80e70002001409086df04061c2455592a10eb214dc47581190f8e0bec1dc876d260a1a742c2858b0b221eb43f4848a824300e40908000825b) (q (ReplayFast.packedGroup 6 0x218c17788d50a2a12f423a84f7039a2d8a1f8cd4d07fa36921f1c34b062e067421285f10ad20f9c1f88001101e1f74220844907c201a41f19203121e47f4a528bf90806351a1f1c5150a4e14a41f18d7e880729d453b8d3b1a820f041e38d3487e317c40b58b2b1322203c1f885490f7a06945fc82ef00021f746ec88610d562eac26980d116b90d2e18b81c3033a10941f3840b0ad210241a5844908062f6c03491fd0b422f3c48792f888170f9c0ce84250ad244441a589df17f2203c8fe8afd17ba243c03485a125f22f42204cafb1336267c935434b83d216fc0ab844905860d2a203c3172801100e5d88b7917f22e8a177c6151722377210bc7970d8e28dc53285770ea6085c177828286f30de451c413d86c204f41ac409da38a02721ffc5ef0bda15521d9cc1316f60ecc5fb43fda76e424a1fbc1670a36522c94988550ae206321f8c80f16790fbe5d88c191676352426f8bb31a71071e0e38b1e876730d426f8b0a82bb05742d9878907660fbc04b859b251d0fbe2b5836082df05bc0cd435b803a199a1a6ce050f061fcc3cb913b0f364b5c0fb835b24460d346e680290e0d0f9e1fe8cf6878f14c41e343e3942227321e3d27d0d8a27e21e0d46d23ba15d21dec6b90d010ece0ae87891c3a1fd49148360876351eca3f41f7840a4ba20b2c1f7152104060b28101293908e62f989028197146c11c40c78196031a072c24f01c90e9e0209072874b011437f43438b1a0d0a0ecc51703b1004608380108233046437b400784de001a08ac11517310e762778bbe870b194c494437b8b1a256a1b8d39d116d0dbe19086c286973d6c46143438b021ed207fc2510c4903d607f809301e90cf63e893a684631b2c118422b88b208aa19ac523167d0cce5c385e8863f1e1c36041718f324dd4363817086272d4c03b8b1e861f1684606430b8f322a6c3bd8aa285fb155c83f4159883e28ec178815882e31ed43bd87870e7605c49bd42f3846e0a12163c5290a4e353a15fca131a35076622c85f303b10aee51988e284771dbc11d42b987262cb213fc4bf08ee145c47f88e309ad09de1ca822b80ee08aa139c02f18a508f62d185c0847723dc2ba423981be522c4219480845f4b74760422d8d3e1dbc24d422b8b5620c49fa421f8d5607b69ba876f0ae9076623b88e8834712fc4df417f80e6498a007c5ab0be605e422c85750286051426c849d0942130423c847b001e0f020b8c6f90b0d053e0b383e9118904d606f81310269039e1f180e6826b210c08841319da21feca4540b38bea02ca04fc05d013d04a616a82d703b104860c28f6881cf039c1898d04823b2d2c063c0c71609039e1f880e6822f2e9c1f98b7482030baca0640e78c72302a065c3ed07cd031e1f98b34816717dc2aa40ab9eba3d5c1258f5480cb2d3c647401180a20ec2002cb1523a22c62000c00500220b5c00080050022019408a8b990402180401d80ab016605cc31891ce816704545cc837127dd000608e80050022019417880630402000417182ed082e02b4059841d01ce05c40d1836b0d8a032c0808155018e04a42df814f263504060008011023a001417182ed00ca105c05982f1083a039c0b880cb06d61b140fc87490f3a068c11e82010e2620cc09b8bbf16e61da4406840281970dac36281f90e92045c07991bd019604dc5df8b7308d20dbc4e180771f8d039e00280b3047a0004032841700220b8c178806304021c3c38887010e1205540738d4510a5039e1b982c7015a03cc55584cf261e04d2059c00100ca105c002801105da0b8c08e806304024fbc8f5863b0c8e0dac35389c50bd61c44636815501660404073411d80220ef400240f78bde2a5205cc067026d02d61ff80b480cb0044002820100020bc41768237017203dc13b826f088200ec0568bc300ca1d649f4879709d6068c41980d281ef1e8405c8011000a0bc400082710eb2011437b40b9800a004417886c70add020631d82be80f706b41e5404b8a9e3362008c0050022012c03d8273017232ba03dc01100f600040258321082e03dc00282d505b2064c0b8407b8002012c040870f0c161c04384800504022aec19084170e9a03dc16c8ab705aa00442f583a518da1a6c25a851100f60aec1ff877506de08b45aa881316a101ee25a80010e1e0e9c32d80e708fe01ec8d940f7864a012a05cc05d099902369f392a124f9012e00280810022012c046805d099a4cca046c04b002202040028001023a1d64046841709d60dac07b89c502e22f94a4d822b0bc622a405c854718da1e2443340f78022000408e875909d62adc040800504021c2438085eb18da182c1d2869b045e02e2059c0c7285e125c090408d80020dec02580a301020044000841706d60234a32811d0eb213ac2128ab7000a080417c83fd08120e14a2987af0546299493e8d2d01ee0bf4651830b01b63eb486786bd10e5023600880010096105c1b5811d0eb213ac00289610456145404082010dda1c4438085eb02aa0874636808d0c16231c05c85dd0bae12f42f180b3099e28849a891d10ede00540bf92010b3e110417080c70242258c29e8af7116206142ae411d80960044040800500020bbc39f87350b6211041d3841706d5012e0088081000a0804000804b04de4f9c08e8ab70eb213ac10f80650b1a164c53292a102aa1b7436d8cd90669) (ReplayFast.packedGroup 6 0x114e00c893088a300645074447803222ba222c01910a510f600c92a081f7006407d438780320e1a217c0190d4d109600c88328843006498242198032086220fc0190ad905d600c8174883b00645ab441380324ada206c0191e75102e00c8b6a881300642bb440780321aea201c01926550ffe00c84ba87fb006491b413b803204ea05ec019017905f600c817c87f7006440e43f18032246a0dac01903690fbe00c86b687cf00644a843e380324c3a1efc01925990f1e00c9318876700648dd43b1803222f21d6c01916190eae00c923e874300648ef4385803247a21bcc0190ca900ae00c802a86ef3dd4856825321810dd615b83751f82091c7cc437584be092488b436f86de440c155915a86df0adc15790c886970d2c13089dc869742cc12a90dc866f0cdc87783fb22d90cde19b82b1056e45ea19bd103056a435a196c2a71ee90c5e8f5875284673b3498f8e1483970064a4c8832832b06bc07a41878f9a36f2086c7c71b7902fe05f815481ab037c08690b88127059c9b5818710c610e498840298032080c96c4027a27628aca0e8220804300643f693e70bfa16dc8f2401988a6024c4a0831701aa0cb40148233066e2a2c1b78a9f03960064010809b0126193c329863f004e0d2c57092c30e761f3455b8bc314de06541e985b4804f00a419b8019004e0ddc56e434b866e00a4119881115150cde346809281ab00a4049868d133100a611980290faa147401485f1065a08cc32786530c7e104c39d8515156e2f0c06a83e12406243c8fe936b102a0d2a014c093066e00a44d287c1133d00a619b8375065a16a400c864f0052194c013863f00420de45728ab50e764be455b8bc3121e03541f091fd26d60e144fb4379866e0dd400c802706ef50d40694375812611442298607278a2b9219bc813066d0dbe0498451148d0cde19b823306970e144f04337865a16a41198813130a2a3c2068a7f25f2243c8fe8a230742297a196c2330396024c4dd868d13920cdc4e587c106590cde0e582331376024c3468942865b204c4e742338466015c6a286090126114422991cd0e8203f2119d3a109b6024c30c84550c96193c2a682330fa6336422442338466024a195c437000105be2df816e862f024c29783168397024c0e583178e6e25d20e5c0930a5e3ef41958317156e03544ba8515004e006406984511c3a16fc0148021065a072c4fa8815286a27da0e5c5bf08a2387419680930c3237840e58a5515622b4ca018a49286a00044308a9f15ba1aac3ee8574839720544098001039626946e3899e839710ac21b81ca865b015c049845115162a1c53f8a49286a000453d8a8f0fba0f02195c0190052194c07a83ce862f1cdc049430982a2030466442bfa38232f41b04227853a180a080c4190201089689582491fcd085e56a8fdf24ea3e0210ac3b1061107b61578ffc839b073415882b72105073682282b520a503ce39c915e80cb019459040578656015a076c0f301d9015ea1a8056833b4ad489d4187a3fe4daa034d4a100d103460c0824300e2061a034c4c328a9015e72684ff080e015c0ce80d11a3e2cc460880691a2233dc88883e103d22e8c849890f23fa37741f38cfa80d31094034911081a3015c0ce81cd1a42294c6078a55165e1eec18b834b174233dc1f383e119f206946ee88610d56034468785f7087634541e38d070ad2346c2ba87dd000107364078057033a10946098b33039a2e9467b911107ce0f840348cfd1a26170c6ee41cd94b2296c93540b3828a050c410405780ae02cc151842500020f7c45c890b102d02ce20381cd02d2015c0ce8569065a33dc1f083e703da184c3ca87bb01a202cc1bc8215042e27cc4f88c3b18622fcc60b85490b4a0e4c0eb80010fba215442b88a512ba23fc355837706ea1ffc2ba8559044a089c19b83ad07561b4c27d845d08f9085e1bc80b302d2085c6a18ca115a62b442aa82bf072601c41fb88631b4e21641e38c591b0d085e10b83b2842b0cb49ba86c7042a1dec1b78a3705061d4c17682370e0a2adc54c43b38a921eec6388c95034a0bbc5fc843b00021f7425e886119363ae435585751915085e2d2839300e2075c223800110ae29bc5368d370d560fdc3ee8d3d0aea085a1bcc0b30f762c1c5ac899116722fe42a481a505de21844a780010fba12f43558b610aea3ae45a841ed87ce33dc1f0856918862dbc6da8d4b17f215242fa85a501a21ef40d282ef10c2218c6d1843b097a1aac42c8daf1d72075c6c781ed1951085e1e38d30839b101c02b819d065a44440f48be1138e27245bb87bb0ad22f641f38baf034a2fe400087dd10c21aac0688bcd0aea253c5e283c717a5015e20383b302d216a410b81cd0c1e06741518425188a2c243ca8cf707c215a461e85490bda00041ef88b5249a0344619909309be243c4888bf5114a23fc355821500ae0de21d9c407042e07345bc834b83d2444210bc80f080e15a40e6819d13f627f461f926b065a33dc00087dd01a230d41d983c1042e49f461641cd833a10940e18317069606042d483e30ad20f9c0e683f1089201a41ff83ef144614cc8fe890f212624f455a8ab31b2e0f1c6be43ef862e112453883ef14e631cc10a831f26ea1b1c141877b144a15da1f8c3f1176611220e6c5a902d6183c5b88b2b167626443ca81a50f7e288c2a485ed1bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x11d623a82af055643e223ad0c5056e45620adc03b02b511ce239905288433d9c1558f64881b254c3a944098fde10843f6438b8f3217fc2db8937081a1ed20f3c1c10086127a016d2c30bc61ccc0f3802d0a15051696185e30e6614dc89481e7005b00b40a2437b886a0002184c21d266505e62d5817884eb1e6c13a42efa9420c2215dc1f70985089e101822681a3040c068427f874a015a11dc76b0b8108b61008598843f080c1c54119808a0462102c2050eca0de210cc7830fda24cc0efc1f703bd065e308827e831b209c10c41358a3e04d20c5c20108f505fe1288bfa828b11fc23a41438b260dea06dc20108f9035e28d8459047a041415d91da812721949b5401782fe13c40b388110bfe4a1c46d86130bf61a342db801701262d6c5b18b530b5611dc2b4822d13223bf4598854904ee1e5458f88ff04764dd2049c0170b6e236c2fd809313120f7a049c5fb11b617fc943817f09e21a342db8017099a2644049854907da17cc25f82ef276a25f41ef4093931a0f7a00bc5ff126e14542db868d09e205fc1f68811250e17ec00b80d7099a15540498aa907bd024e2d280df012601cc03894611909035e6be8d97026a10e422d40178bfe24dc28a868d02fe13c41f6881111b617ec20485710b5601cc04980db01ae005c5618ac1158a01cc2d581670ad236a40cb8d3f088e345c1c8818d0316215442b8145028622943558825098a15d49178dea832f065c5118c9d043e218200bc0730d1a17fc9438fbd11b617ec26691810982007c00b810d14ce2ae404d8acf07a21982210c7c3084115c62db868d0bfe4a1c6c18a9707bd10262ff89370a2a05fc278816707da2ca4a41948b019615c442a8a2d159e20442ff928708123232278c17f07da20442ff928711b63ef42fd84f115f62f3c5e3868d0b6e14945ea847701be4a4ca4593e11086301c4d78b8a89e32b3c346817f07da3ef446d85fb098226f44b580cb138105fe40894311f7a05fc5bc89a7098105fe278816309e205fca1889ed098113c60bf8811286215a461e417f8c06204446d94310bf605fc5848c3300e61a3411e8c3682ff154c30185ff250e236ca188fbd0bf6460456785ef00e60c14303852508b205fc42287eb086a13c47e246078bf6279c2604603902217fc94394311856278c26045f588420f8c3f845ef92de1302204cfbd0bfe4a1c2db81558d8e0c7c9ba877b050e0554204422d8f3a15a44c887b1045a1ed22f6c9b51eed175e02485cd8b9a0a9c1578ed68b9b3b1c1548f1e8b8f092c7c845c396fa2e5a120c2410b86430415b91448b870aac15790e68b830f0c5c345b5881e4a8a233c4671cb239b415a8e6088cf119c15882b71dad119e78f82b31d8d0ab62fc80491e3e0ab473043ff89c6119c1ff45b388d6143a2d0c5a122f116b60af815300550d2e7df834b0b5a0dd412b826b216116b61ba8fbf1ef209547b9459f8b5a16cc2cf8f768b670acc15a8f7a8b5b3ed47c282b11f95168615b90d48b3f0adc7d6452f82a6057c014433ba24e43e41248fd6867314bc1b24295a436217419c833b001a18dc14a42978daa029c14b4599815a018c015459580a621bc9fe41b5836a0f321c5c68f0715161e1a083568a0f141c371457793222cfc22c8b40850b0a142bb40398e7a00e22bcc5230a322d322b7c8a70ade098c8664577925627122b7c269114d0cd64e88527066911ce82a904d1fda3d94239904e8adb0b4416786988ad71d2c8e74567a49219dc269455da70a076447687db175915662d0894f0f49155e37282a08a9b094c88744c18f0600821a6d3b502ae0d3497b42a3854613022a1c2a312d9072e151896881a70a8c06940278546009a0aac1cb02a90576151815c80af015c0aa4081854602020d0c2a30341132615184c8843b0a8c10e40bb854602ea29fc2a31b8514ce151922a874b0a8c1d2446b854611aa298c99302a914be151912c884b10940aa451d854625e228bc2a31c7d1446151875e8a1f0a8c3b9450d9182055227fc2a313611026204815489fb0a8c69744fba72e055205ec0bd02a913de1518dcc89eb0a8c91044f38546295a278c2a325a5137e1518a2a89b70a8c90444d9854621ea164c2c902a90af615e815485870b0c0aa42c185820552066c0cd02a90886151822089af1c140aa431b86360552269c2a30e2d0a8615182a0899f1c340aa44cd8f0250fc857881a85df1efc1774183840a07fc0ab835682f3145c22c85f30a9208f48ed88e311ce4aec47d818302f1132e131915683bf4f9c3c183e3251503d607a81de898b0faca0444c3887a1eca152c04909860a9c1528e6089873b1c1558e588983010c0dc927926a112ee1a08358862f015c9198316893b2bb45bf807517510c5e20b87ec82470c5c091917a862f0a9c15a915a82470abc89a40d382464cf4069429185220c5a24dc1bf226d123e8d390ed056645aa245c18504be2f9c03f41cd839a427482482b320f50e2e372837886131e740be838a8033006418442278032089a034c01900d103e600c80f882e300640b84039803200e2046c019011911fe00c84f2812b006404a447d8032130a23dc0190df111e600c858688eb00643d1446b8032335a0efc01903bd11a600c88de88c30064534445d80322a620cfc019033d115600c8aa686f700641bd432f80320cba1ccc0190731) (ReplayFast.packedGroup 6 0x468213fc0b1059e20248e484fe84f306ec4ed423381460e541c88b0e84531dec3c3873a833b067424e420da19a4b4488641fd8572028a0f4cfad0a9a457a0efd1691f5a45b4280910e8347028c0b38169160106765888b2718d5065e2ff91f1071606ec796416b962a2fb406f8c8682b700845b840a381462bbc0ad8afb0e3a008457e926f15da028c57785b70c4e2b9c0d2815b15f61ef44b585690732264457591bf10c218a42fd8af5129e2bca051c02101462bf20adc021122e2bf20a5c0590055008601080a9102620445b68001276a2ce4069c3d1159d02a605489810fee0084442841d0f0651843c585eb0fda2884589870f0e022d0421e9339066a02842e1857723023f642a387490e9a1cfc3d68fdb1f5e3f742c282510ff6144c7c982ed1fa100862b493251322005c0548021169217ec5a085350a822d0c59f85770aba1fe408c80d328622c12069c9911692068c0698b348233168c2a485f72576065c47b8b4481a705ac0b38b2d08022bba010c017015217ec5a0898126b24c0c01085eb0a2a14d459f876f132215dc1db8b42817b17cc2fe8453287a311c3f884bd0ede1bb426e8574815302a430580bd062e1e0c9da8b25033902f605480bd0d6a39a43c181de817b4bdc054cfe10fee0c948fb80a90d9a2c9405e8cbb01a61b1c9ba8a37063e492c3bd89530ea6164c3818451087a5062069cfe100ae51941c9827f075e258c26c80b1037613fc4ed855119b102a60f48e4303d202a4851927c8153055c05440bd965e203c59840a983d216fc0ad8e74812f02a44d18097017a267440a80a3130502f60548917134502a604b8967101e104c4ce4097932e025c4c18967002e0e2c4d140979fc2265a043c08700550216106857c8017152c00583432381002e00583550b1a4ce2024c27109e9002e2c58581001619f405e84b700921b2c2994049810a025c1a780570016163c05e91e1010a0d442f085df083e48d402483cd1d86385475f8dc90b8a0ea45d38b7f071e02a413940bd817a0b2400580bd17be19f40ff858b0b1a160429f84f704de12c439f869d0536180417b40bd801619f405e8517083e175a05ec0bd083e012205ec00b010a0d3c04b803f06a207fc2a881fb246a180470a8ecd1d7e3b5c6f88139006e11341d480a72712221c410804f017d02a614a884a812f0b0c763408580160d4424681ff0bc2177c2a882ff012e107c02483cd017a17341a78085015207fc2ef85dd0a9e101c39786ea81530bfc05e85cd00ae07fc30080a9023238a470d8e190752034a08cc1ff0c0204640a58ee91dda3bc473d865d0da205fa0a5c0570b1616342c785810752052c70180d31be9052e1d4805727ca221c450924d03fa052c06982291cf9052e78183671d1504660ff803f0aa2017405fc0bf0055034e219826718d102a617f85cd1c3e3c4478c8ee31bf23c7c01b865901521b440bf88871d02213c00381811b6d02f60ff860103f60b2420b82a709ee09bc70f8f111e323b8c6fc8e81006e113409c80a706d208a204bc41f001616042c584b3096e0bfc33e81ff012e02f42eb85330c5a046413882f6817b373c77b8265051a163c8f08057069e10e45c0409780920a9c00585810b1612cc25b867d03fe0b24307400b812e002c20f80491dba3c9c153834f00ae38c42c780bd1bc647847858265030a10cc5c040bd812e002c79e841f00923b7479382a705923d3c3318e31006e12340ff86011c1602a4443921b119a224422f84d51e8612bc7a48f0b04ce496204bc41f009201141a1848d0bc2162c2c0844b058612dc2588bdf04f2034c9428001055e181a005c41f091a025c1198e151d9a119401b88c9119e493c42880bd1c2a175c20b8243029a052c0058ec30b8a13dc1378ed3192239da05ece151d8e0b2476b87e30a09025e20f8049012e02f47884097891a173c70f830d08ca00dc46488d3243620f404b83d9024e39121ecc1ff0aa2162c2c084b3096213dc042409783fe152c2c585811322025c2598f150c0204246fc40978a96264420f8045068612342c786110bae068418184170e7e37e41ec809705ee001c6e74611809207fc2c585810592023c78f80a90c1e37e430084b68b9f107c02480bd854e02f220fc34303fe17842a8858b0b9e1604a4481c1083e28ba05ec1ff0a9e0b2415e808f0c2202f4257840c817b162c2c093a8810b021405e46118b16160425b84b30c1f1d0c3578b1a8687036430183428c0f3ce47a78e2d0fba1412301c6cb09e909ee13d87b48ba31934269432d8bda0ac41968f768b27164c2e885efa6ea105a2e8c59306c206ec8fb45938f06164a2e0c7a7290a1a722c9c67500ae134c36d86dd0dbe015c7f0857d0b0633648fb45838b06164c1d787b50b331b1c27a457d8b02163400080490f6a0a9c155874b0d8e105c72c457187aa2cd221fc26b087d0f6e1ed909a8a6f392c71982b71c89142e7cc8f8f055e3e22278d06d21320aac82744cd80b60262013c2a10c7a192401344c5a09e429c15b9098898713fc2f4406b8b0a1624035447582b642f21bbc4750af907b678385d1056e07b2129c241031e0dd423f837704a60abc85d447f9eea0abc7c241ed83da3c1a23ec2631f3d0f6e83782ab082e41421b7d14323120aac20b90e486970dbc1ed4023859a0d2a00ac023002a2e7223dc5bf2931)) (q (ReplayFast.packedGroup 6 0x52445108e690e020f7c222874d0b7650f41c54099864a0c8418d8c8107aa0264634408d86360c9419083d107ae02346398099a4de2712046c783122e4a7c3fe405b87aa31a202aca0b00020f441eb8a07021a2862008c32706360c8409e80010022055c0af805b0e96015400f8201040602640dd83db0286108202ac05b0e821d2c008812b064e0c6c0b78055053211e202ac12b0022016c192831b064e04f4000874b0e9a055c0af815300aa0c842b4808d02de06fc0dd8589015e1d041098783276a524420481a104ea074416a80e72095084e82783db084212640fc416f8f6a163421e86db037e0a8a057d24b2945023699e80a10b76120ca2340558e9a1d043a58327064a0c8416886df00aa21dc057808d014102be1668129042e382421587fb1aea51c45a5405b8022055c03d813d00020c9c19283211cd2016c3a286c50142094c16790df04663de202dc05b0046095c3a8405b82be055c19383210132007c01bc3270642028418d8193015d004609e805b04ae01ec00080230ad20c9c18d8325006e00441f0842b178622140b782131f0e0d0c1df416f88560f845e18885046601d41e4816e84af0b643a2829a806f1e0c9da949125160d7c00a89ac8023008c193831b064a0c8415f874b0e8204a418582d505b6085c704816f00223d7c7c18f551eea37fc49c921318da0a5c25a8f7f07a200dc04bc3350661004610b8097219240046368011096a02ce1e885c2812f47b412b902b215a3fec0838051014e37fc04b8991014602cc49d430b978643dc7be8c6d07ca12d40fc4129859e0b3409442bf84a60b3c86f427980ee028a129c241063508ce1f0842b1786270c0388884842b0c9410182cf059a10bc14a8e0902521f842159272825304a487b40238e9e1d3428a831b004603d202dc13d00f60c9c18d805b06c2085428a874d03fb03d40fe80ba842b016c79685bf0ad2118410a943b008202bc3818822842b01ec09e805b08f60d843bd85bf1e5a0f1c46b8569064e0c9419090e103d60d6c05c845513b507ae2df86c5204d016e193832101421b1409e80010ad204ac02d83270642028418d81938a760c2202dc05f064e0c8405086c50b760c6c0208099003e31b43a882d30e5617e421e805a82d70b3c1688ee08287095c8204129a16a095c7be4125864e0c941908c7f16261484294830d18f650ac63b40f584821d348c390e305564502062c5fb000101ee094807b03d603d403d934306fe4e2c2db8129018a0c9c18d83250642028409282cf05aa0b6c09e825303da06ec36b94310d1a0d8428a874f02d61dbc3da834b0f22050c21a8b8118f231f40bc8c7a828702841c68af700a214f424b939b171e446a092c13d01ea01ec2db8129064e0c6c27e8015037606dc230833d13b501ee18d832701ea04a4192814303ea04f410a8c49034e15a419084fd002a06ec15f830906c2276c51f877b067a254c21e83b30d5a01ec16882cd024a3b8203dc0c506360ddc03d85e311fa235c1938325064227142a3838b084e064a10ac415002a09e20a1c31b064214cc0a1419f9a92204c6a64143825203d4193831b002a06ec4ed81571e5a0f9c09480f50256235c062832706360c9419081ad02860b3c16a813d06ae0ab40de83bb265a00ec12989c482873cb419e83a8815f02bc3a84129825204f61908533063504a607a80c5064e0c6c0948043093e28d2094c0f5064e0c6c27e801513b60d841ab876506164eec0628a35064e0c6c27e8953018a235c1928321059a11d414f8379087a1ab434e848111c212142a384c50466085207ac31b064214cc30480cf01ea06dc0dc837081eb031409e80c1019e18240fe831b064214cc3bd85fb0256235c19383250286312407a81bb1e5a05d40cf801d0aa22b1c9998333138a04a4129423384660d4c631852118c10d4e1c88a3d10222e2a0cfcf2d070e276a07ac0c1019e503c2b6815301ea007c100933304a6280c1cc8a0a82870304067860903fa0c6c19085330ef617ec09588d7064e0c940fa8371146a14dc1a9815304060b4c16782cd005610bc199819f02860da2199c4d9066507f618d83210a661dec09588d7064a18240ab82b9019e0304796835706e20f9c0db81fd01ce108c1bb84d9170e51d42f441fd92a618241a384550032050c74e8368827b0c8418d84df03ee031429981fd06c204f416982cd0162010c013802b15d20d2421e837906d31ab490641fd86420c6c29980e106c103160628203059a1b7c3a0874b17364f9c07ed24b087a1a741d940c586420c9418d832711ae1d2c1b48b9b0f1231b492593e702560edc3a68741264a15f4062805f29460d9c1e684d301fa0c7c0fe8b12879b1c0c9a28214818b4f9c0ab83a9018a1dc21dbc74d264a0dea1d4c5bf08c10da63a687410e96235c193831b064a0c84320864d1e5a134c2fd84ef02ae017c25a924b01fa0dec1b44399872226aa1b4c36913010e4e305857b0a850e3e8c1918f056e437a1c5c21506cd004e009822086d30c7c1b3c0a10b86084a1a1c5290a42149c0fc8605285604da18fd36f0a5251f2186c68918fd0b0e0108b4a8573476416d83ce853724ac18d874105a60d2c14d82630496142a14dc2950536095c23f8f7a853742b4157829a84ab09541358f7285372794131824b1f1d0a5685d910304ae3e12146d1ab0a02) (q (ReplayFast.packedGroup 6 0x5cc8e7839701de169a042c00500f605cc2df91bd0376066a03dc0050022016c32083e6806f00dc4ff8004806f0c6c169827f00b5001604c832706360c94190808503ea01ec51a82d3000a0c240b080a0800b0c9404c8327010a0c6c0fa807b146a02c416682d1059e0b4c0558001064203f401b874f098a001402382ee800b11cc15b90ab20c242940028ff8806f1d4401b80b3020e0adc1d140b3a0a641448268429208101ee055832501320c9c04281f5063601ec16788eb016606b496481e6816702ac03d82cd0e962f941928099064e02140fa83210e1e23844e2407b8e9a1d2c193831b0642017c03d84ef0e9a1d2c055832501320c9c04281f500020c6c21084b5016501ee190832506360c9c04c808503ea02ac5f2874b0e9a01ec00084fd043a0c2421080b3096a078c0f280470b2212041d083290a1e0f8c2b340b3864e0c6c19283210b860f442da819c80f713c4384870b0cee0c2425a807a81570c9404c8327010a07d4000831b0642004402d873527e209fc51a874b0e9a1c2c33b8309084212d4059819c810b03840d38321063605ec1928099064e106c770816b010a0ddc055808d24fe170a042c61d02f6106c0b58ee103a606f40dd831b05be0b5c3a583610b820e0c33a808524920812055c2d10a2202aa083c2b71ff2418456b90a881fb3d947b682b71ee102660cb8321064e0c6c2fd8fbd043a4ccc2ff9431064a4a1c992874d0a6a495404c81ed0156170c00b80a50f9502ae1c6847f056e0aac7d440a580ca2d3c13c409986360c9c2fd85ff264a1d3407e87f1059a0874a18853524aa1d3c943837f2716065c1908fbd26660c9417f81070586170c04c80a50156043407a82951efe1f8429540998132320a083d3250a6a1d3c3a6831b064e17ec2ff928706fe065c1908fbd043a4ccc00b81071932323c6528c9f00ca08f2083c2cd014a0434215812881fb0c9c18d85fb0162065c02d84fd088e13fa07acd5b01be307a073cd4f0a363542070cc4900b50236215800080b7004402d86730df5016e046805b002218f4193831b01ce0d8402180e1125e127c0dd860902560ef40d68359047614dc28740e78022190431e863b076502a61d987ae812f06f428e408da7ce004203dc309026e00044e281f903aa01dc210405b8f16004202ac055063e15c45a4405587a20f5c59d8d3f0a423522002c107092613e41248004806f139c02390bc80470f441eb8a70802301ec008805500b600dc01140678b7604f2011c207064e0c6c19080010556019c10182d3059a008c046875106ea1b14050408d84061d2c36f80fd1735019e10380f5048214543a5805f08fa0dba01bc0110636016c104803700aa081c03d8327064a0c840ae80a900020aac03380f504821d2c3a08c6d06de451c0f58097227d019e03d8011040e0c6c1928203059e0ea41f3829f0dbe0e3c15c80e680b700dc02a8011040e01ec192832118ba0c841928a0b024a019c6408327162631fc18d808d17020ea400080f5053e016a046c5f10b5205a490193ed0aca24444898c7700da239435588590b761b149ee818918f605040d98c790a7616bc25a94a318fa115c2cb92911755019e193832506421e0c7348701083a1d3421e933906cd00de02a8037011a000201bc06701521d3c3a6805500220c9c18d8321000204340c980a080471d3c3a68037004502a63a7874d0a2a0044103807b064e0c6c3d781fd0045019e008831b0412015403d80a911ae16fc18d815d040e0c941908001055604d412080f50e961d04636937f06de451c0f5913f00ce0cc209ac31b00020f5c1e8847b04060b4c1d48469053e067a054c011040e01ec18d80a9056e04d40a1814f059e0b34215833a829f081c120414386360aac3a581430856053c16a84cb1f45053e0a7910b04923e9a0a7c26304963e220a1c2cf059a10ac0a1912504923f520a1c2630b8d04d618d82b705560c9c19080a10d8a017c09a413d8f5a3d8c1d9405f861213bc02f41358ea20b4c16e842b22b1043615b810d059a0894131824b1f31043615b82ab040e0d2c1318fa88153000402ac011040e01ec2db8055015217ec09e40a9863602a41eb8fbd032e0c9c19082ff264a1504a18801717ee2c846478c67029e2e3202ac1350b6e17ec03d831b064a0c840a18c79021a320437980552315050e2db85fb0022081c03d813d864e0c6c02a82410dae02ec01140558e9a1b5a008c31b0642004402a813d0a660c84192831b064e050c09a85b70bf60c9c18d832506421b5c10e8fbd0e9a1d1c3a785412666170c10a847e828716dc7de85330286150436b41438b8602847bd413d80aa004403d832706360c8405483d7002e065c2fd85691f7a4c9434694310e9a150409e899101462d940d18b5504562d7209ec13d1afe2f4461a845b1b3104f6379853321e102a609a81970bf60c9c18d80171b4a2dc4691868d286236c462283e901950156008832706360c9419080a900a904d69ac874d1cd104360cb8a0b18ba320c3ca810d09823202086c5fb18f20f546348a290ad24c943468b8118fa150463d817918ed02a62db81970bf60bfc36b84fd1f7a1a34a18854107be02a4057cc8307ae32aa054c0170152026663b8c7b170204d45f5405580f60c6c190853321b90046190832506360c9c00880550002023404c8783069a) (ReplayFast.packedGroup 6 0x4484006800301c900360df84db09ea00ac02d400380b23f2c002916f012e041480d82e722a24274060912127fa21e44268029060a0a4c001800d03a6051c0c2918a8183427402c8fcb018206ec81f81dd0052462c0c280151701030602c8fcb000a45bc04b810520360bb42189198812f0774002916f005206fc8c587d700b23f2c002916f0052002438c807f0ea609c430b912080ff462c002843922dd01660ee8009012e06fc01f8059002a4dca02cc0050012016413e91ab0182448404b916f00fe454436a8029037e1234255811480b30304890809700b200148b7807f22a21b54004803f005206fc5e58889091a12ac8d58115a34219740c9817f09a2016a060c00903fe001403f80970296016401f916f005206fc78f8f2304de001c79985bd02da128c8c592010b3a0bb41be9199078a3c142168c68812f001403f9151001200fc01481bf2036029c04b912104de001c79986a10302123425591ab2316468432e89d91242249c90d88ad0ec20e6c05240978e32088c17b407f80120af4002800909ee4f52015c4d1051900a6002918b001201148b7802904861c640df8f1f1e46099c132824d23563f2c89081d5000e370479982f90b7a05cc25283810b3900a600480291f9600ac031c00522dd00ae022824304d2093c8d5912100c647ac0bb822c8053090c00481bf007e434c00acfbd000100268788009002a00ac0148fcb00b2090c44491ab04c2462a014c25b049200a2015cf231e3e06fc0048015000a0b2c056909d00563f2c063814b012e0164173919900fe4484345916f21e203641d391a1041e21ac927828f2315025e01d81bb017606dc07b8097078606bc77994590a5a046a015c07f22420024002916f002a43c40df803127fa00ac43c804110da079a05bccd9078603da03fc009000a0b8c165402b800a45bc00a90f127fa4a04015404189ce00d602381a0802b0024878918b002a09641238029a2de0b5c8904015801200547e5918b00b243c40df8f1f1e46030481f8035028602dc08a81330cd201fc10891b10cae19ac8d084ad287601049bc85610abe00a40b68691033206dc2d9413380120b8c89090f110d6493c6eb81c4822b050c87880c1207e00d400480151f9601648d381bf2356197c34292c710e221d41b08851120e1a9424684912342010433d847126f200a42a9818102660522060c009002a3f2c02c81bb02ae14bc08a80c1059501fe10590f0802b00548b791a700120b44878800905ae4484124803122a2078c03cc31910fe20ec36a805300fe01e428f857e802b1c6417f875500120bfc1658cdb21e2096c8d3810b006216542468493234219c402381b308e10026878800522de0b2c00a8fcb0062096c0f2916f2036078c8d384f9020a01440e38079224220d441d883f120a2264004863306220fb4170919883cb406c002916f002a3f2c08290f104b600c402882cb037e07940c08079106e21b4015816103cf23c48d041e5a03600148b780151f9604140df80a303c7462c0c28c9280571ddc10791ab0502468200ac00522de43c40f18015009e017489082451c1a21e4436802b041e46841408e97235500ae01d82cb016206fc0628b9c802b078c01d8005059602c480d916f018e1c6401587531112305412180012242462c00a843927b5078e0028abe83bb00040f8909c83ab13d415e41d3837640fa0e8c66f0409071e12780530f2506fe84e81ef000106ce95980008167236c00040a5807e02cc137863b0441028605080a51f9506c620c858f0b1a140c9a0411b80b2046ca35419d8a9e0a9410186df06f103a63c18355033a19d436f84d309d613940748731150503a60dd80b106aa11ac07441a38e7e0d142a3419f99b225fa090d023024241e20cec1bb12fd066e310900c83271a1c34986a4804f009c3d7418d81ee07320bdc1c71715009e50486c709ea0d8400282cb08ce02c401381b9037e12ec07540278d8e13d400282cb0d5a1ae4058846b08ce28241b081f7004e0d641a483790dd2126a086c10d02f5062618a828a82f73efc0bd89ef1ef105ee13181dc829700ec056814a82f3270c5228a4282df1384283416b92a610f4a0c837882c3139c023849e802b17ec46d801482bb0a2411b828b04360e140c641538baa4c320a7c72d0849050e00282ca827b29741ea8a8c81d7136426140e9923e126c7198e3d05623912004c0e9001203aa09ac84d1b6d04ae31e853282530ad4157902e824b0a9c7d4408ba0660a9c81b404d809a12a4a56922501161b2c25c4101a36e1a64080859b09e504762aa86f317b504367df826104a9041e8b09163092e3eaa07ec1b1082a209c11383ca81f310fc2b740f78162136427f8cd881c3038415982b521e503868d782b1220d036e002840c818f07fc10182ca818328d418a40b384de3c32055c48f0b420ad4158910081332d1c04c8b410ad2264405980ab167d02ce161898107ce028c59683c101ee1dbc9ba8b1281574f0c161409980020b0c04c926f166902661ea80d8810b10548ec407b81f2121c015406580ca02945aa807117910016190836d0009016e02281a0806f031c7a2811c8023033c06080da800b0014008856b00f50046002832706360c8404280370022016c39a93f102ae0d844ed866f002a4bd41ad40378636001401b808500760ab419383250642)))) (q (q (ReplayFast.packedGroup 6 0x196008806500ea008208ac0250509039e3b18b928183030425a801081970f04008402d83920a1a008c0e7002200b2034c18307cd00460cb812900d2049408d85fb1afe004469a8aa501ce47bc2db868d03de0f7c08a8b5525323642034c125023604a408c401181ce00b4034812901ce17ec9378d7f23de1a340f081ef022a30b45aa80cb07d20044685406981ce00b403481231072060409480e70bf6001c0cb85b70d1a30b46bf811509f605546858a3d00ca0fa41fb41238252048c7de8197179101a607394310059004620793f700d23c9400884468253039c00b802c824b039c30f802c824700b40734119a86230b2073c02501ce355c53c841281cf009408c8d5901ce203c08d411998920464937802501ce07e49da8119804a349409180e702322cfc60e811b14f22f9467f8bf910c621642b483e702e20c3c5da81d718ed048e01280e7183a069408c8b3f023629e46ac8df707e617ac6a988a3022a15cc1638dd902ce0d345da4119804a0464073811b043237da034c79d081e4a8c14e80c300d104660128c1d01ce29e4000879907fa05142b48d57022a1f6408c89351a4904660128d5301ce046c0d283d50ab2292c6a740e7804a16dc073862b167d039e01281971ab216dc2fd8d4f0d1a045425f8fbd176a50c460e8a790206039c2b483df1aa6355c2d285f30f7610ec0d28d250232111c42a88e319fe51140eb815518ed0466012868d0bf6039c0cb8d59022a50c40988c1c81a7023c340408d8d8e0d3c0c4402d82360004016808d0232046c000802d2952023662480251026034a016c0250236204c04688150002048c01680d39bee034c69a402d824a34cc6158aa107a20f9c0d28569178e36240b38dd90a2a03640168d7d0a320452092c50d07a229841fe4123a4de046208dc11b1a62046408d926f1a61046e0128d55023602546c6411b8236363c54e83fc823700946aa87f7004a000406981f8817f033405f4119804a4ed40fc4115804a354408a8d81032e005c6c24115804a354440a8d83004a2a5c6a8881307fa3612084c60d0af2183459b40ff82d20f72072d08705fa408a060c405285e126419680b4817b122411f869c8143028401d809e815b00944e240a18582289c17b4097a7e208a4433409587a60002045c0d30001021e012808b18c631744e9808718ca280c1fe408b804a022a043c025010e318c045cc5d002e065c6334087804a225a031d0351dbe04e41a8915c80af19042e8404b9f7a17ec5e7403982ce3162014c4950052048c1358062804b32ec012402b8596119c0c8818c804b00e418e8025082e00aa01cc0250072518418b4039888200ac012841700560094224867903fe164c02b861b09d6139438180390eb21cec400804a80af00ac0128449037606dc2c986090b2613ac27281ff0e060cbc6bb85b8804b021c00280570056164c27284ef054a005401283af089211040dd88bb19b23cb41b0835d0ec620041d68758810f23ac015406180c2000c81882a9206901fe89e82a922bd018e03181251f69018e15782b51f390186094808a80b309cc695890c806f04ac0e5402b800a00ac22093c9006e015c735844900b21d4c3ad82e90e56175c02281bb036e06f46bb85830a3901662cc8056806f07fc3f683170c161e2c3be80db0d6217d2014c029055e0a9c8b2402b875e050c00280570892119c07b4029a25e0ad48a2402581b21e0c1b081bb000a25fa00ac4eb0595001e7f08006801b1f243cf4007832e001c2ff92871f7a028ca1885fb0586005c5aa8b7116ba2c2c0b385690d1a26445b2845904ee2c8437e87910231001e2ff92871f7a028ca1885fb001a1fb47d2857b0ede0b0c01b801716aa2d745858b3d1bba21843558006801b17fc9438fbd014617ec3808709001a0b0c00b8b5516ba268400a853525be114c4c88c4708b202f41d84015a862005c58581670bfe4a1c5aa85fb16ba2d940b1899108b209dca308b20801b50c43148735012a0014012400982a2021a003c57506fe2642001c003235e1cd40048001001a005c0df8fbd014617ec5ae8007164217fc001928716aa1a344bb8b6516664e140ec88ef1322216492d83f4801b000400481bf001a3f841614007801a001c02b8243000200240df82c3002e3ef42ff928701422d52003c063001a00040048003235e06fc18082c3002a07c49a980070e8646aa006c0030e6a46ba003c1bf04ba09a41288fcb2242001c878400980020024002916f000646bc0df8fbd0bfe003480d81051f96427401d81bb0e8617ec94391ab07ea4e2c04d91a100ba197407f9120801b00340f0909c801b002400191af0a1200148b780c7037e3c7c79182f1224202b492a816f28b2013c7e5824f213a188c66c80610ece254c3a186571c8e46aa004c00522de000c8d781bf234e0424085901b1f964274056800103c21cdca2c4003800a2afc0048003069e0024001800d224209c48d580591f9600148b78097020a406c01481bf00b6010426891a1076a197424b8c04801b01647e5800522de025c082901b001242740df93fd10f22134465800d00b601040dd84d1234240fc23191b123160d44139917e801b00148b780591f9601fc072400380b23f2c002916f012e041480d80090e320304890800d00060af417a4003801201647e5800522de025c082901b0182) (ReplayFast.packedGroup 6 0x36dc039807c812b1a5400381d10dd202dc04a40a3800e06ec04ac2e301b901f68678031206a01e443888510006433c332803101e631bc7f8848a80f3000ca0890ce80df000c165804305ca45c400580b302c2433c332859f006201ec19b836b1911010e00580b305960584021801100f6167c887805300fa001c001806f0376037417582e7014501be003801100e640d486780310596000ca09886b10e2493c428814d1b6e3b7c8ae866f0eca087c18c91708087167c88780530006433c332803101660b2c058848d00de2e740219035091603ca037c00b006b14e4000400b8166001c2d8806f01a606ec001800b0b3e0b2c08582eb206a433c8b882e3005e199403e910f1d0e0c62005c0b3000e01bc06981b7037a06ec01a848d0006031c00580ef018a02d4030810b005e44c404a84f504e201348af807f221e014c03c8059121a45c41a8883723c645cc46583ef1006039c2879168812b025405980070b62038c02d40d39eda042c83d40c5806a02cc00385b100b60bac0db82e30c12002c0638021053e180c04a812507fd01be01a848d0166001c2d8800322d63f1c84c8303055206ec8a6903d05d646a4171911d00a64ff443f883b121a461a01ac0b3000e16c40018011006a0c0c15480c51f8e453403782eb23520b8c17386cf223a172c8ca40c5800602cc01a82a9000e16c4085851f1f420bac7e682e305ce1b3c7c78fc30d162bc449d924d051e3eea01ac0070b622dcc08d803480ff000c05a8061030a01fa05acfad05523e82051d17122ce1b3c2e54059a06a457402c915e804302c407580f700410266001859f055252247d04097864639744a580e90b3d020e1828103012a020c0008fc50bf61a342a09431043a004492a80dd1eb207cc07a81af08b2037c0b34083820a0c140818095018a0874000868d0a823ef4a18801106fe4954039816d202a11640a8407b8d7a3eb2027c04f00f63eb412f90ce80f7099412c8f7a809f3eec86e825b22bd01360f4844b031d008602280c70baa17842ed85e7035606a40d683a1054218f42998097004206e41408083009a4cb2010c1b9035606b4150863d0a66011406383a1046a090c02785570042048482c907f20463da48428e0d006621e44268db7029a41dc1a880e480d7443c8b88e0d10f221346db814d22ba0d4476f4021835606b4150863d0a66025c01086c9002100860d581ad054218f42998097008a32d42ed80c7074208d432485e50352155c03d81a70bce17842ea80990fee01ac81480a301da020c17d862f025a05f401081530a8a05e2051c007265a0c1408b813102c617ec227813c80d7031c02285d50bc2176c2f381a9035a0e840d58557054218f43248533196a025c04c87f7056a02d40638045074208d40d481ab019203b403582fb0c5e379c096817d0042054c84590251eda28c40c2811c8133028c15a80b50132422c81281851ed902d6062932c814740a404c8007060a0eb409c4099846a03b4041862f0a8a20143f88178812f06ac02281ad054218f429980c7074208d41444095896a02d4008402186a20e22003c021276a001a045c0f103622b2a010c021122e001a010c021012a2cf40df808b000d025601089a10982001e04b8007013205040cb8095102a2ce204bc0070f32061c0d693910452025a003c0070131025e051818102b2025c7548c4d0325028e0518fbd0132050440a8007132a0f9a04bc099028220540038799032e025459c89950002315404b939115460f5c06c83ad2716053c0694099837e065c0a08be5013105660ad81bf032e05641b180990281056e00381970282056c0e494a9000f05044088815000e2dba0aec6c702b90566a18814102b205cc40a8b2e82b305a40ac81be82d3050440a855b03c205a42088b3882d3156c0f0816f012a05020adc8150283056c0a08c49161105060348799028224d459d4141832e2db40b88b3102d2070c0c980a3072231440a0949b0ba6179c0e0417182b205a40cb8171163e01a40518193072a49fc1898f6a82e3266c0b841c9812a2ce20e3d347002105b60b6807302850096012881e815f009405740f5804a03d20e2c025063d06fe01282c280ab009402a4099804a02620d9c0250b8505960128164822f009408b40b9804a02e2096c025025906be0128b82834b00941cf4179804a05e2077c02501dd06860128a0a833300945444193804a07d20c6c025137106260128d5a8307009460f417f804a29f20b9c025165905be0128b4682db00945a04169804a2d220b3c0251ac9058e0128bb882ab00946104151804a2eea0a5c025150905260128d68828f00946b94145804a35820a1c025176d04f60128bbc827300945e04137804a2e02099c025184504c60128b748257009421141298bda0cb419f411b89de0014071811b035a00aa071c4db09ce038a011c025004604f2092c9b324ed038e36384a926ea1d6c13d87890992038c912411b823613bc27384ed024a07fc33f84db025204ac1f18385075604c4225851702661e241188cc682671ecc071887c826317642ef875723c6441436382ba82571cc409284db0d62139c2778750825312a4092c11b09de139c013867b000a009c3b180c7059602c423589530d5a1d5208dc4ef0236048c00284668247152c00592248237009427184ed01de17a208cc025026d)) (q (ReplayFast.packedGroup 6 0x49f4008889f0002006400f820103fe008c0fb8f2d033206340a5876f003a00b40d0803d0219007634f86c7034201dc06c817f0a4608e200cc009001a0024009872d26f6178c1e389b30f5e1e1c3bd879924fa4f3c00282ed01b61d6427581a3010220e2009c7af0f0e02a43938468801b00341d6400b80d2002600587af0012002c00980190f0e1dec4a985310232007421e8789034a1dbc93e80ca803305944098aac802700640058009000a004c160875280270064004826d0026002c01440198026002c00480050032007421e83a902f2009422e83b3015a1eb42dd80210e6e002406c88390232001c084854701a10086004800b0026001400c801d004a117405683a902f210f41d987ad0b76004403b8569034a1d643a985310a2a04649c580b900420b240508faf04ba3dfa012c00500120064004800b0e6214c408c80050eb21454009864501b61bb400e843d017a0ea40bc80010ad20694066883918da02fc003855102ee009400880b901364e6c03987dd1f5e10dc0a3402581de16ec9d58067099a34a200ec64909ae036a00cc08f099e0b2a00ac7e10029004e56d819910222b7a005c009000a1a7c3628011001604642b481a5271602e400c801d0042149400940218022000411c87dd028e0cac1bd9160803b168c2f98523270e128200cc6c7015a1b14008800900ea004e41c800680170364004c00b0406002436f8013003a072a00ac7dd2735004e009800b00121b7c10180a8802700240028731025e0202004c00b000a002401280130dca1cc400c80208017001400580c70596005410d86c726ea1dec06d4015874a0b2a005c00b0bde0014074802680170014005856918da00ac01785bb0062005406480c1096207ac2cb93ab00bd00be0158005001600bc018c057010202a2017c011000a002c000870b002a03242028759000e1cc439b85290a3e015455e840a80570014005866d0d8a1b1c39e84d3002202b406780c9000e01d404e8128804f16643bd872f0dda009c3c481a50ede00143ac851500561b6c3818119238200bc9cd8010805f492c3bd872f06a207fc3c3800524fe110c01f80a5238a0bdc4c781b5032a04aa015c0050ef61cbc3ac878709d6134a013c77b0f0e00141018953004a1b7c26983b30d5a04ba012c0050012009c3a94013804a004c013c6c703a90096047821b006d004e0ff8005004e0094009875300531cc405440138672004c1b240258c920092013d37524961dec0b580258dbe036a00cc1ff0ce60062010c1ff0151007633680198d5a102a005c2cb0c921934321842505961b6c36e86430c7a06741b9819e80130b2c05883930016055c01582cb0032009c14f81db0b0e00242cf8003018e0f9c1d987a106ae1ab41dc833721a203e4057808707d6009200cc00b001232d2005c02b018e0b2c00e802100160064004829f082a00a41a0803102ba00ba018c415020206f4045402f803a087401080270012031c14881150f561e1c2304029803a0084004859f000e4eb40bc87a100e202b200cc1a70162033c00c40098042007416580b1018e00ec01581ad0012002c00cc175082a03f407d813b078604fa005c1930399002601581ad08ce0b2c05880ef003a02ec01d8021000e031c0428eb1001200640ab80890b0e289c799801106ae02dc1dc800b098e434417d80ab0a52147c0e28a630e6a36ba010c1cd059602c41c981bb06c2065c010859f000603bc165846701ee0a7c7de801d018e1e1c1d9877b005200bc35981b300ca0f5c0bd402f818e036a014c3f105e5008607782cb08ce03dc14f8fbd003a031c01d85b7039e1e1c1d9877b087a13341f88c5a803b00ac063801d08060b2c05885ad068e0d5a00ec0c3019200740e6811f024e000c2cf80ab0ad200a4008938b09263bbc15a802080530b2c05880c7090616ec76a40219dde0ac487e400981220022005c4e909c202dc0e04003800a00a4001802100160e72010c0b3004200a699280008043000c3a48007010601ec008800b8a820002001c0b3001600c4077802100060124017804100f600440198029006a5222019c02f006203bc01080030092010403d8011001602cc01a805a805300bc898819b014e3eb402880b3000e03740fd8041006203bc0108003009206ec0218029005e3eb4028804122d200cc01880ef0042000c024807b196d010e7d69169006611348b68835106e20644658063058901060178fad0062002c05980070082139c0b084db01ba066c91491c1048606ec028848d094e482c1a88058805f00c407780210006012400580b3000e020c02084e702c2066c0828098804300c405980071d8e048c2cc808280070084a5780210062011400580b3037606f40db851d008600bc001828909b5000e8b6910f000602d42149168805f000c05a8043221e014c030802f0062002c06382810ce6013403f80e707f601aa021c003016a01840178031001602cc00380c705520414884819b0082016c8a5808309a219cc03f80e707f62da48a9915527fa0d4443c8135227100860188045001602cc00380c702c25224268860900420a7c0d6851d0f9e010c1f884f48087020c0ef40318166001c001859f059600c418182b3020a3ffc17583f901c100c602780b308ce06441658043014640d4037859f219e00c4003807910e22144013809522ba) (q (ReplayFast.packedGroup 5 0x1a3410c8149001a065c6d84005804e06ec00085ff002200244a580031f7a001c28f800501be002c015928300e623cc424810f003e08645ed400b8026001400180010bfe00440038219009600a40a240058026000c00085ff00223ef4a1880050016060c619800d122e30d2005c007047a01cc10c8b78800b009c0dd80010bfe0044004894b000650c4002800d187e245c61e40098026011c00e846f0cf6475a002c027037600042ff8011286204cc01692b28007004c01381bb000217fc00894310d1a001c00b80730b5600240018155030608f42fb813324ba2362001c013001200042ff8011000e005c03994310d1a000c07a818927fe147c06a8477108617241174003801200042ff8011000e005c0398005004e06ec7de868d0a4a00ac005801b00061bcc3ee939b02ce025c95991d70f1e41c2005c007000217fc008801700e600ac06680010bfe004400385250012005c0398005004e06ec7de868d126e008c4a5816708b2002c00a8fc48017001c01086c7069e0092004c013000217fc0088007002e01cc002802703763ef4a18868d001a0064005802f005236645668ac90a4a002449b80210046090c4bb894b1a3236ac07f885710b6239435588dd001d00a603980288013001c039868d001224dc011894b1b5611640468faf060e327a017c0130d1a30d461c823d126e30fc016c023129500a628f80d508ee00a42e48ec0805301cc47788f310b2212401c84390225005e01381bb000217fc0088fbd28621a340038029001a005c005802c8033006c00c402d80262f445bd8bd700574a0c9769438802f01b400c80168053004c0a1813102c617dc94188ed11ca4a9c22b84591296054200bc007000217fc008801700da023200bc001032e00047de807500e62d3c00b8136804b0a2c141805d0049006e009801a800f001c000402389ce011c237801d0cf6313200dc03b004a006c0114027a3de0002008c011038d001e00391ee804b040c341402382062e72010c1030f6d001e0f78006803f17cc06b401d891a11b200cc3d7000500462a08010802717ec000400d802e0002005c1970001002606f928308b6024c479842d10920442000c219003200240058001078e00343d780130f0e1cb44d9937b0316004c39683c713661ebc1bd832b0f3249f4008801d02be158c04f8005020d00769bd85e70ba6070400e8005024e1d6200ecc4903250036004800d000300641bd832b0012002c937879924fa000400f820103fe3cb400e86c7007a0084002820c8043281c1e98a18803b3cb40ff8201003e0064004800b0f3249f4016803d021a285440a8a1880330024005926f0f32) (ReplayFast.packedGroup 0 0x280010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36476 : (runProg 6 (evenMask 217) (s36476,get4 s36476 0) p36476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h87 h90 h92 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36476 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3252,Z7077,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4256,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1602,Z5216,Z1602,Z1602⟩,⟨(R u109 Z2360 109),Z6148,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z172,Z3506,(R Z7338 u16 16),Z172⟩,⟨(R Z1036 u92 92),Z4562,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1818 107),Z5380,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2574,(R Z6366 u94 94),Z2574,Z2574⟩⟩,⟨⟨Z348,Z3718,Z7475,Z348⟩,⟨Z1212,Z4772,Z1212,Z1212⟩,⟨Z2018,Z5665,Z2018,Z2018⟩,⟨(R u120 Z2762 120),(R Z6548 u92 92),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z565,Z4010,Z7708,Z565⟩,⟨Z1404,Z4942,Z1404,Z1404⟩,⟨(R u107 Z2226 107),Z5797,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2984 124),Z6787,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3321,(R Z7175 u16 16),(R u65 Z27 65)⟩,⟨Z932,Z4328,Z932,Z932⟩,⟨(R u87 Z1618 87),Z5270,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),(R Z6200 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z192,Z3557,(R (R Z7368 u16 16) u94 94),Z192⟩,⟨Z1093,Z4614,Z1093,Z1093⟩,⟨Z1863,Z5403,Z1863,Z1863⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6416 u94 94),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u70 Z391 70),Z3793,(R Z7535 u94 94),(R u70 Z391 70)⟩,⟨(R u120 (R u87 Z1234 87) 120),Z4798,(R u120 (R u87 Z1234 87) 120),(R u120 (R u87 Z1234 87) 120)⟩,⟨Z2058,Z5701,Z2058,Z2058⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z6587 u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z618,Z4046,(R Z7778 u94 94),Z618⟩,⟨Z1467,Z4997,Z1467,Z1467⟩,⟨(R u43 Z2243 43),Z5830,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3041 107),(R Z6809 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3388,(R Z7293 u16 16),(R u65 Z65 65)⟩,⟨Z986,Z4364,Z986,Z986⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5305,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2510 113),(R Z6252 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3613,(R Z7413 u92 92),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u70 Z1131 70),Z4665,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u45 Z1899 45),Z5466,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u124 Z2669 124),Z6452,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z459,Z3825,(R Z7591 u92 92),Z459⟩,⟨(R u90 Z1281 90),Z4860,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u120 Z2092 120),Z5737,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2870 120),Z6664,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4094,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1509,Z5020,Z1509,Z1509⟩,⟨(R u45 Z2299 45),Z5972,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3134 109),(R Z6844 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3462,(R Z7316 u16 16),(R u65 Z125 65)⟩,⟨Z1004,Z4518,Z1004,Z1004⟩,⟨Z1755,Z5356,Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R Z6314 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z315,Z3670,(R Z7446 u92 92),Z315⟩,⟨(R u87 Z1185 87),Z4708,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u70 Z1973 70),Z5488,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2718 113),(R Z6496 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3885,(R Z7645 u92 92),(R u78 Z503 78)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z4884,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨Z2198,Z5766,Z2198,Z2198⟩,⟨Z2916,(R Z6755 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u78 Z807 78),Z4216,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1572,Z5050,Z1572,Z1572⟩,⟨(R u109 Z2324 109),Z6020,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3173 64),Z6870,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3261 u128 128),(R Z7098 u94 94),(R u1 Z8 1)⟩,⟨Z895,Z4272,Z895,Z895⟩,⟨(R u87 Z1606 87),Z5247,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6160,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z176,Z3522,(R (R Z7344 u16 16) u94 94),Z176⟩,⟨(R Z1040 u92 92),Z4570,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u107 Z1830 107),Z5384,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2587 49),Z6380,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z363,Z3735,(R Z7492 u94 94),Z363⟩,⟨(R Z1222 u23 23),Z4782,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2032,Z5678,Z2032,Z2032⟩,⟨(R u120 Z2771 120),(R Z6560 u92 92),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z588 u16 16),Z4018,(R (R Z7736 u92 92) u94 94),(R Z588 u16 16)⟩,⟨(R Z1410 u92 92),Z4947,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2230 107),Z5805,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 (R u90 Z2988 90) 124),Z6793,(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3325,(R Z7184 u16 16),(R u65 Z32 65)⟩,⟨(R Z957 u23 23),Z4332,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1627,Z5276,Z1627,Z1627⟩,⟨(R Z2485 u128 128),Z6214,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u1 Z211 1),Z3582,(R Z7388 u16 16),(R u1 Z211 1)⟩,⟨Z1099,Z4622,Z1099,Z1099⟩,⟨Z1875,Z5411,Z1875,Z1875⟩,⟨(R (R Z2653 u56 56) u60 60),Z6424,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u70 Z395 70),Z3799,Z7552,(R u70 Z395 70)⟩,⟨Z1238,Z4812,Z1238,Z1238⟩,⟨Z2067,Z5711,Z2067,Z2067⟩,⟨(R u120 Z2816 120),(R Z6596 u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4056,(R Z7784 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1471,Z5003,Z1471,Z1471⟩,⟨(R u43 Z2249 43),Z5841,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3080 124),Z6814,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3399,(R (R Z7298 u16 16) u94 94),(R u65 Z69 65)⟩,⟨Z992,Z4474,Z992,Z992⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5316,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2515 113),(R Z6264 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3632,Z7418,(R u78 (R u70 Z288 70) 78)⟩,⟨(R u70 Z1140 70),Z4669,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1924 109),Z5472,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2673 120),(R Z6460 u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z483 u26 26),Z3843,(R Z7597 u94 94),(R Z483 u26 26)⟩,⟨(R u90 Z1287 90),Z4866,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5745,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u120 Z2878 120),Z6682,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z748 u16 16),Z4104,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1515 u94 94),Z5028,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2310 45),Z5982,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3143 109),(R Z6851 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,(R (R Z7323 u16 16) u94 94),(R u65 Z130 65)⟩,⟨Z1008,Z4528,Z1008,Z1008⟩,⟨Z1775,Z5363,Z1775,Z1775⟩,⟨(R u49 Z2531 49),Z6328,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3675,(R Z7453 u94 94),(R Z324 u23 23)⟩,⟨(R u87 Z1189 87),Z4736,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u70 Z1984 70),Z5494,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u113 Z2726 113),Z6506,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3970,(R Z7653 u94 94),(R u43 Z522 43)⟩,⟨Z1365,Z4892,Z1365,Z1365⟩,⟨Z2204,Z5772,Z2204,Z2204⟩,⟨(R u113 Z2934 113),(R Z6767 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z815 78),Z4224,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1578,Z5197,Z1578,Z1578⟩,⟨(R u109 Z2328 109),Z6112,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3201,Z6875,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3268 64),(R Z7129 u92 92),(R u65 Z19 65)⟩,⟨(R Z907 u26 26),Z4280,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1610,Z5256,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6182,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z181,Z3545,(R (R Z7357 u16 16) u92 92),Z181⟩,⟨(R Z1064 u23 23),Z4586,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1849,Z5390,Z1849,Z1849⟩,⟨(R u113 Z2603 113),Z6392,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3759,Z7507,(R Z378 u16 16)⟩,⟨(R (R Z1226 u23 23) u56 56),Z4788,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2047,Z5685,Z2047,Z2047⟩,⟨(R u120 Z2775 120),(R Z6574 u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z602,Z4026,(R Z7748 u92 92),Z602⟩,⟨Z1419,Z4955,Z1419,Z1419⟩,⟨(R u107 Z2235 107),Z5816,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2999,Z6798,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,(R Z7218 u94 94),(R u1 Z38 1)⟩,⟨(R Z962 u23 23),Z4340,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u64 Z1634 64),Z5287,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2492 49),Z6226,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3589,(R Z7401 u92 92),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1106,Z4632,Z1106,Z1106⟩,⟨Z1884,Z5452,Z1884,Z1884⟩,⟨(R u120 Z2661 120),Z6432,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z404,Z3813,(R Z7569 u94 94),Z404⟩,⟨(R u120 Z1246 120),Z4847,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u120 Z2081 120),Z5720,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 (R u87 Z2820 87) 120),Z6616,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u109 Z660 109),Z4064,(R Z7792 u94 94),(R u109 Z660 109)⟩,⟨Z1475,Z5010,Z1475,Z1475⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5852,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),Z6823,(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3417,(R Z7302 u16 16),(R u1 Z89 1)⟩,⟨Z996,Z4488,Z996,Z996⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5320,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6288 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3639,Z7426,(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1177 87),Z4674,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1943,Z5476,Z1943,Z1943⟩,⟨(R u49 Z2688 49),Z6472,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3854,(R Z7601 u94 94),(R u90 Z488 90)⟩,⟨(R u90 Z1342 90),Z4871,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5754,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6696,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z772,Z4192,Z772,Z772⟩,⟨Z1521,Z5035,Z1521,Z1521⟩,⟨(R u109 Z2315 109),(R Z5996 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3151 109),Z6856,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z158,Z3493,(R Z7328 u16 16),Z158⟩,⟨Z1019,Z4546,Z1019,Z1019⟩,⟨Z1781,Z5368,Z1781,Z1781⟩,⟨(R u113 Z2551 113),Z6340,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3684,(R Z7457 u94 94),(R u87 Z334 87)⟩,⟨(R u87 Z1193 87),Z4742,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u70 Z1989 70),Z5502,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2753,Z6518,Z2753,Z2753⟩⟩,⟨⟨(R u107 Z547 107),Z3984,(R Z7657 u94 94),(R u107 Z547 107)⟩,⟨Z1381,Z4903,Z1381,Z1381⟩,⟨(R u43 Z2212 43),Z5778,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z6775 u16 16),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u78 Z819 78),Z4233,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1585,Z5201,Z1585,Z1585⟩,⟨(R u45 Z2332 45),Z6122,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7056 u16 16),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R Z7140 u94 94),(R u65 Z23 65)⟩,⟨(R u90 Z923 90),Z4306,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1614,Z5266,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6190,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z188,Z3550,(R (R Z7364 u16 16) u94 94),Z188⟩,⟨(R u87 Z1070 87),Z4596,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1856,Z5396,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z6406,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u70 Z383 70),Z3764,(R Z7531 u94 94),(R u70 Z383 70)⟩,⟨(R u87 Z1230 87),Z4792,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2051,Z5692,Z2051,Z2051⟩,⟨Z2787,(R Z6582 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z614 u92 92),Z4032,(R Z7772 u94 94),(R Z614 u92 92)⟩,⟨(R (R Z1435 u26 26) u60 60),Z4960,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u107 Z2239 107),Z5822,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6802,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3353,(R (R Z7248 u92 92) u94 94),(R u1 Z45 1)⟩,⟨Z970,Z4348,Z970,Z970⟩,⟨(R u64 Z1643 64),Z5297,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2505 49),(R Z6242 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3604,Z7406,(R u65 Z239 65)⟩,⟨(R Z1116 u6 6),Z4650,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1888,Z5462,Z1888,Z1888⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6440,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3820,(R Z7579 u94 94),(R u1 Z414 1)⟩,⟨(R Z1275 u26 26),Z4854,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2086,Z5730,Z2086,Z2086⟩,⟨(R u87 Z2828 87),Z6638,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4082,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1503,Z5014,Z1503,Z1503⟩,⟨(R u107 Z2275 107),Z5906,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3105,Z6833,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3434,(R Z7308 u16 16),(R u65 Z115 65)⟩,⟨Z1000,Z4510,Z1000,Z1000⟩,⟨Z1742,Z5326,Z1742,Z1742⟩,⟨(R u49 Z2523 49),Z6302,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z304,Z3653,Z7430,Z304⟩,⟨(R u87 Z1181 87),Z4692,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1965 u6 6),Z5482,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2708 113),Z6480,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3874,Z7608,(R u78 Z498 78)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z4878,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨Z2176,Z5760,Z2176,Z2176⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z6739 u94 94),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z776,Z4207,Z776,Z776⟩,⟨(R (R Z1540 u14 14) u26 26),Z5042,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2320 109),Z6007,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3162 64),Z6863,(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨Z162,Z3500,(R (R Z7333 u16 16) u92 92),Z162⟩,⟨Z1027,Z4554,Z1027,Z1027⟩,⟨(R u43 Z1792 43),Z5374,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2555 113),Z6356,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3708,Z7464,(R u87 Z342 87)⟩,⟨(R u87 Z1198 87),Z4746,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2006,Z5658,Z2006,Z2006⟩,⟨(R Z2757 u56 56),(R (R Z6535 u92 92) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z556 107),Z3992,Z7674,(R u107 Z556 107)⟩,⟨Z1386,Z4935,Z1386,Z1386⟩,⟨(R u43 Z2219 43),Z5790,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u124 Z2975 124),(R Z6783 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4248,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1594 u23 23),Z5212,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2356 109),(R Z6134 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3216 64),(R Z7064 u16 16),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3255,Z7078,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4266,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1603 87),Z5217,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2361 109),Z6150,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z173,Z3517,(R Z7339 u16 16),Z173⟩,⟨(R Z1037 u92 92),Z4564,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1819 107),Z5381,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,(R Z6368 u94 94),Z2575,Z2575⟩⟩,⟨⟨Z353,Z3719,Z7479,Z353⟩,⟨Z1213,Z4773,Z1213,Z1213⟩,⟨Z2020,Z5670,Z2020,Z2020⟩,⟨(R u120 Z2763 120),(R Z6550 u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z567,Z4011,(R (R Z7733 u92 92) u94 94),Z567⟩,⟨(R Z1407 u92 92),Z4943,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2227 107),Z5800,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u90 Z2985 90) 124),Z6788,(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3322,(R Z7176 u16 16),(R u65 Z28 65)⟩,⟨Z936,Z4329,Z936,Z936⟩,⟨Z1621,Z5271,Z1621,Z1621⟩,⟨Z2479,Z6204,Z2479,Z2479⟩⟩,⟨⟨Z193,Z3559,(R Z7377 u16 16),Z193⟩,⟨Z1095,Z4616,Z1095,Z1095⟩,⟨Z1870,Z5406,Z1870,Z1870⟩,⟨(R (R Z2650 u56 56) u60 60),Z6418,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u70 Z392 70),Z3794,(R Z7536 u94 94),(R u70 Z392 70)⟩,⟨(R u87 Z1235 87),Z4803,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2060,Z5707,Z2060,Z2060⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z6588 u94 94),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u45 Z631 45),Z4047,(R Z7779 u94 94),(R u45 Z631 45)⟩,⟨Z1468,Z5000,Z1468,Z1468⟩,⟨(R u43 Z2244 43),Z5831,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3042 107),Z6810,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3392,(R Z7294 u16 16),(R u70 (R u65 Z66 65) 70)⟩,⟨Z989,Z4366,Z989,Z989⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z5306,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2511 113),(R (R Z6256 u16 16) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3614,(R Z7414 u94 94),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u70 Z1133 70),Z4666,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u45 Z1904 45),Z5467,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2670,(R Z6454 u92 92),Z2670,Z2670⟩⟩,⟨⟨Z463,Z3830,(R Z7592 u92 92),Z463⟩,⟨(R u90 Z1283 90),Z4861,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u120 Z2094 120),Z5738,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u120 Z2872 120),Z6666,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z724,Z4096,Z724,Z724⟩,⟨Z1510,Z5023,Z1510,Z1510⟩,⟨(R u45 Z2301 45),Z5976,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3137 109),(R Z6848 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,(R Z7320 u16 16),(R u65 Z126 65)⟩,⟨Z1005,Z4520,Z1005,Z1005⟩,⟨Z1756,Z5358,Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R Z6316 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z318,Z3671,(R Z7447 u92 92),Z318⟩,⟨(R u87 Z1186 87),Z4730,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u70 Z1976 70),Z5489,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2719 113),(R Z6498 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3886,(R Z7647 u92 92),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1360,Z4887,Z1360,Z1360⟩,⟨Z2201,Z5767,Z2201,Z2201⟩,⟨(R u113 Z2924 113),Z6758,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z809,Z4218,Z809,Z809⟩,⟨Z1573,Z5056,Z1573,Z1573⟩,⟨(R u109 Z2325 109),Z6022,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3176,Z6871,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3262 u128 128),Z7103,(R u1 Z9 1)⟩,⟨(R Z904 u26 26),Z4274,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u87 Z1607 87),Z5248,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6162,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z177,Z3524,(R (R (R Z7353 u16 16) u92 92) u94 94),Z177⟩,⟨(R Z1041 u92 92),Z4572,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1833,Z5385,Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6382,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z372,Z3737,Z7496,Z372⟩,⟨(R (R Z1223 u23 23) u56 56),Z4783,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2043,Z5679,Z2043,Z2043⟩,⟨(R u120 Z2772 120),(R Z6562 u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z589,Z4020,(R (R Z7737 u92 92) u94 94),Z589⟩,⟨(R Z1411 u92 92),Z4950,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2232 107),Z5806,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2990 90),Z6794,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3326,Z7188,(R u65 Z34 65)⟩,⟨(R Z958 u23 23),Z4334,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u64 Z1629 64),Z5283,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2486 u128 128),Z6216,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u1 Z213 1),Z3583,(R Z7392 u16 16),(R u1 Z213 1)⟩,⟨Z1100,Z4624,Z1100,Z1100⟩,⟨Z1876,Z5417,Z1876,Z1876⟩,⟨(R (R Z2654 u56 56) u60 60),Z6426,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z396,Z3800,Z7557,Z396⟩,⟨Z1241,Z4838,Z1241,Z1241⟩,⟨(R Z2072 u56 56),Z5712,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 (R u87 Z2817 87) 120),Z6604,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4058,(R Z7787 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1472,Z5005,Z1472,Z1472⟩,⟨(R u43 Z2251 43),Z5842,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3092 124),(R Z6819 u92 92),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3412,(R Z7299 u16 16),(R u65 Z70 65)⟩,⟨Z993,Z4476,Z993,Z993⟩,⟨Z1678,Z5317,Z1678,Z1678⟩,⟨(R u113 Z2516 113),(R Z6278 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u70 Z289 70),Z3633,Z7419,(R u70 Z289 70)⟩,⟨(R Z1143 u94 94),Z4670,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1930 109),Z5473,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2674 124),Z6464,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3845,(R Z7598 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1293,Z4867,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5746,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u120 Z2879 120),Z6684,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z749 u16 16),Z4116,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1516 u94 94),Z5030,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2312 45),Z5984,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3145 109),(R Z6852 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z139,Z3488,(R Z7325 u16 16),Z139⟩,⟨Z1009,Z4532,Z1009,Z1009⟩,⟨Z1778,Z5364,Z1778,Z1778⟩,⟨(R u49 Z2532 49),Z6332,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z325 u23 23),Z3680,(R Z7454 u94 94),(R Z325 u23 23)⟩,⟨(R u87 Z1190 87),Z4739,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u70 Z1985 70),Z5497,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2731,Z6508,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z531 43),Z3974,(R Z7654 u94 94),(R u43 Z531 43)⟩,⟨Z1366,Z4893,Z1366,Z1366⟩,⟨Z2205,Z5773,Z2205,Z2205⟩,⟨(R u113 Z2937 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z816 78),Z4228,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1579,Z5198,Z1579,Z1579⟩,⟨Z2329,Z6116,Z2329,Z2329⟩,⟨(R Z3205 u128 128),(R Z7044 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3274 64),(R Z7137 u94 94),(R u65 Z20 65)⟩,⟨(R Z908 u26 26),Z4288,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1611,Z5257,Z1611,Z1611⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6184,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z185,Z3546,(R (R Z7358 u16 16) u92 92),Z185⟩,⟨(R Z1065 u23 23),Z4588,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1850,Z5391,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6396,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3760,(R (R Z7522 u92 92) u94 94),(R (R Z379 u6 6) u16 16)⟩,⟨(R Z1227 u56 56),Z4789,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2048,Z5686,Z2048,Z2048⟩,⟨(R u120 Z2776 120),(R Z6576 u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z609,Z4028,(R Z7769 u94 94),Z609⟩,⟨Z1421,Z4956,Z1421,Z1421⟩,⟨(R u107 Z2236 107),Z5817,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3015 43),Z6799,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3341,Z7223,(R u1 Z39 1)⟩,⟨(R u87 Z967 87),Z4342,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1636,Z5290,Z1636,Z1636⟩,⟨(R u49 Z2495 49),(R Z6234 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3598,(R Z7402 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1108,Z4642,Z1108,Z1108⟩,⟨Z1885,Z5453,Z1885,Z1885⟩,⟨(R u124 Z2662 124),Z6434,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z406,Z3814,Z7572,Z406⟩,⟨(R u120 Z1247 120),Z4848,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2082,Z5723,Z2082,Z2082⟩,⟨(R u120 Z2821 120),Z6620,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u109 Z663 109),Z4076,Z7803,(R u109 Z663 109)⟩,⟨Z1477,Z5011,Z1477,Z1477⟩,⟨(R u107 Z2272 107),Z5855,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z6824,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3418,(R Z7303 u16 16),(R u1 Z91 1)⟩,⟨Z997,Z4494,Z997,Z997⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5321,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2520 113),Z6296,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u70 Z296 70),Z3641,Z7427,(R u70 Z296 70)⟩,⟨(R u87 Z1178 87),Z4676,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1944,Z5479,Z1944,Z1944⟩,⟨(R u49 Z2693 49),Z6474,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3861,(R Z7602 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1343 90),Z4874,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2155,Z5755,Z2155,Z2155⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z6732 u16 16),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z773,Z4194,Z773,Z773⟩,⟨Z1523,Z5037,Z1523,Z1523⟩,⟨(R u109 Z2316 109),Z6000,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3153,Z6857,Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z159,Z3495,(R Z7329 u16 16),Z159⟩,⟨Z1021,Z4548,Z1021,Z1021⟩,⟨Z1782,Z5371,Z1782,Z1782⟩,⟨(R u113 Z2552 113),Z6350,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3688,(R Z7458 u94 94),(R u87 Z336 87)⟩,⟨(R u87 Z1194 87),Z4743,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1990,Z5508,Z1990,Z1990⟩,⟨Z2754,Z6524,Z2754,Z2754⟩⟩,⟨⟨(R u107 Z548 107),Z3986,(R Z7658 u94 94),(R u107 Z548 107)⟩,⟨Z1382,Z4922,Z1382,Z1382⟩,⟨(R u43 Z2214 43),Z5781,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2970 u26 26) u60 60),Z6779,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨Z820,Z4235,Z820,Z820⟩,⟨Z1588,Z5203,Z1588,Z1588⟩,⟨(R u45 Z2334 45),Z6124,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3209 u94 94),(R (R Z7058 u16 16) u92 92),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R Z7141 u94 94),(R u65 Z24 65)⟩,⟨(R u90 Z924 90),Z4308,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u87 Z1615 87),Z5267,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6194 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z189,Z3551,(R (R Z7365 u16 16) u94 94),Z189⟩,⟨(R u87 Z1072 87),Z4600,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1858,Z5398,Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z6410 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z384,Z3765,(R Z7532 u94 94),Z384⟩,⟨(R u120 (R u87 Z1231 87) 120),Z4793,(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨Z2053,Z5693,Z2053,Z2053⟩,⟨Z2801,(R Z6584 u94 94),Z2801,Z2801⟩⟩,⟨⟨(R Z615 u92 92),Z4042,(R Z7773 u94 94),(R Z615 u92 92)⟩,⟨(R (R Z1437 u26 26) u60 60),Z4961,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u107 Z2240 107),Z5823,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6803,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3357,(R Z7258 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z979 87),Z4350,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1646 u16 16),Z5298,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2506 113),(R Z6244 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3608,Z7407,(R u78 (R u70 Z275 70) 78)⟩,⟨(R u70 Z1124 70),Z4652,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1889,Z5463,Z1889,Z1889⟩,⟨(R u120 Z2666 120),Z6442,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3821,Z7584,(R u65 Z434 65)⟩,⟨(R Z1276 u26 26),Z4857,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u120 Z2087 120),Z5731,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u87 Z2833 87),Z6640,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4084,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1505,Z5015,Z1505,Z1505⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5960,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u45 Z3108 45),(R (R Z6839 u92 92) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3436,(R (R Z7310 u16 16) u92 92),(R u65 Z116 65)⟩,⟨Z1001,Z4512,Z1001,Z1001⟩,⟨Z1746,Z5352,Z1746,Z1746⟩,⟨(R u49 Z2524 49),Z6304,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z305,Z3654,(R Z7435 u94 94),Z305⟩,⟨(R u87 Z1182 87),Z4702,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z1967 u6 6),Z5483,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2712 113),Z6484,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3875,Z7623,(R u90 Z499 90)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z4881,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨Z2177,Z5761,Z2177,Z2177⟩,⟨(R (R u120 Z2892 120) u128 128),Z6742,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u78 Z804 78),Z4208,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R Z1541 u26 26),Z5045,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2321 109),Z6008,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3169 64),Z6864,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z163,Z3501,(R (R Z7334 u16 16) u94 94),Z163⟩,⟨Z1028,Z4556,Z1028,Z1028⟩,⟨(R u43 Z1793 43),Z5375,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2556 113),Z6358,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3710,Z7468,(R u87 Z343 87)⟩,⟨(R u87 Z1199 87),Z4749,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2008,Z5661,Z2008,Z2008⟩,⟨(R Z2758 u56 56),(R (R Z6536 u92 92) u94 94),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4004,Z7678,(R u107 Z557 107)⟩,⟨Z1397,Z4936,Z1397,Z1397⟩,⟨(R u43 Z2223 43),Z5791,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u90 Z2976 90) 124),(R Z6784 u94 94),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4250,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1596 u23 23),Z5213,(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u109 Z2357 109),(R Z6136 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3220 64),Z7068,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3258 u128 128),(R Z7086 u94 94),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4268,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,Z5220,Z1604,Z1604⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6152,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z174,Z3519,(R Z7340 u16 16),Z174⟩,⟨Z1038,Z4566,Z1038,Z1038⟩,⟨(R u107 Z1827 107),Z5382,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),Z6372,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z359,Z3724,Z7480,Z359⟩,⟨Z1215,Z4774,Z1215,Z1215⟩,⟨Z2021,Z5671,Z2021,Z2021⟩,⟨(R u120 Z2764 120),(R Z6552 u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z579,Z4012,(R (R Z7734 u92 92) u94 94),Z579⟩,⟨(R Z1408 u92 92),Z4944,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2228 107),Z5801,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z2986 124),Z6789,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3323,(R (R Z7179 u16 16) u94 94),(R u65 Z29 65)⟩,⟨Z944,Z4330,Z944,Z944⟩,⟨Z1625,Z5272,Z1625,Z1625⟩,⟨(R Z2482 u128 128),Z6208,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z194,Z3572,(R Z7379 u16 16),Z194⟩,⟨Z1096,Z4618,Z1096,Z1096⟩,⟨Z1873,Z5407,Z1873,Z1873⟩,⟨(R Z2651 u56 56),Z6420,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u70 Z393 70),Z3795,Z7541,(R u70 Z393 70)⟩,⟨(R u120 (R u87 Z1236 87) 120),Z4808,(R u120 (R u87 Z1236 87) 120),(R u120 (R u87 Z1236 87) 120)⟩,⟨Z2062,Z5708,Z2062,Z2062⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z6592 u94 94),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u45 Z634 45),Z4048,(R Z7782 u94 94),(R u45 Z634 45)⟩,⟨Z1469,Z5001,Z1469,Z1469⟩,⟨(R u43 Z2246 43),Z5837,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3044 107),Z6812,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3394,(R Z7295 u16 16),(R u70 (R u65 Z67 65) 70)⟩,⟨Z990,Z4368,Z990,Z990⟩,⟨(R (R Z1675 u94 94) u128 128),Z5312,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2512 113),(R (R Z6258 u16 16) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3616,Z7415,(R u70 Z285 70)⟩,⟨Z1134,Z4667,Z1134,Z1134⟩,⟨Z1913,Z5468,Z1913,Z1913⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z6456 u92 92),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z474,Z3837,(R Z7593 u92 92),Z474⟩,⟨(R u90 Z1284 90),Z4862,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u120 Z2095 120),Z5741,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u120 Z2873 120),Z6676,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z746 u16 16),Z4100,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1513 u94 94),Z5024,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2306 45),Z5978,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3139 109),(R Z6849 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3464,(R Z7321 u16 16),(R u65 Z127 65)⟩,⟨Z1006,Z4524,Z1006,Z1006⟩,⟨Z1768,Z5361,Z1768,Z1768⟩,⟨(R u49 Z2529 49),Z6320,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3672,(R Z7448 u92 92),(R Z321 u23 23)⟩,⟨(R u87 Z1187 87),Z4732,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u70 Z1979 70),Z5492,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2720 113),(R Z6500 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,Z3892,(R Z7648 u92 92),Z512⟩,⟨Z1361,Z4888,Z1361,Z1361⟩,⟨Z2202,Z5768,Z2202,Z2202⟩,⟨(R u113 Z2928 113),(R Z6764 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z811,Z4220,Z811,Z811⟩,⟨Z1575,Z5193,Z1575,Z1575⟩,⟨(R u109 Z2326 109),Z6024,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,Z6872,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3263,(R Z7109 u94 94),(R u1 Z12 1)⟩,⟨(R Z905 u26 26),Z4276,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1608,Z5251,Z1608,Z1608⟩,⟨Z2382,Z6176,Z2382,Z2382⟩⟩,⟨⟨Z178,Z3525,(R (R Z7355 u16 16) u92 92),Z178⟩,⟨Z1042,Z4582,Z1042,Z1042⟩,⟨Z1837,Z5388,Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6384,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3756,(R Z7502 u92 92),(R (R Z375 u6 6) u16 16)⟩,⟨(R (R Z1224 u23 23) u56 56),Z4784,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2044,Z5681,Z2044,Z2044⟩,⟨(R u120 Z2773 120),(R Z6564 u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4022,(R (R Z7738 u92 92) u94 94),(R Z590 u16 16)⟩,⟨Z1412,Z4951,Z1412,Z1412⟩,⟨(R u107 Z2233 107),Z5809,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2991 90),(R Z6796 u92 92),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨Z35,Z3327,(R Z7193 u94 94),Z35⟩,⟨(R Z959 u23 23),Z4336,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1630,Z5284,Z1630,Z1630⟩,⟨(R u49 Z2490 49),Z6218,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3585,Z7398,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1102,Z4626,Z1102,Z1102⟩,⟨Z1879,Z5444,Z1879,Z1879⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6428,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z397,Z3810,Z7558,Z397⟩,⟨(R u120 Z1242 120),Z4839,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2076,Z5715,Z2076,Z2076⟩,⟨(R u120 Z2818 120),Z6608,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4060,(R Z7788 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1473,Z5006,Z1473,Z1473⟩,⟨(R u107 Z2269 107),Z5845,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6820 u94 94),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,(R Z7300 u16 16),(R u65 Z71 65)⟩,⟨Z994,Z4480,Z994,Z994⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5318,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6280 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3635,(R Z7424 u92 92),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1175 87),Z4671,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 Z1931 109),Z5474,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,Z6466,Z2681,Z2681⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3847,(R Z7599 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1306,Z4869,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5752,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u120 Z2882 120),Z6692,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z750,Z4118,Z750,Z750⟩,⟨(R Z1517 u94 94),Z5031,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2313 109),(R Z5992 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3147 109),(R Z6853 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z141,Z3489,(R Z7326 u16 16),Z141⟩,⟨Z1016,Z4534,Z1016,Z1016⟩,⟨Z1779,Z5365,Z1779,Z1779⟩,⟨(R u113 Z2549 113),Z6334,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3682,(R Z7455 u94 94),(R u87 Z329 87)⟩,⟨(R u87 Z1191 87),Z4740,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u70 Z1987 70),Z5498,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2734,Z6514,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z542 107),Z3976,(R Z7655 u94 94),(R u107 Z542 107)⟩,⟨Z1371,Z4896,Z1371,Z1371⟩,⟨Z2206,Z5774,Z2206,Z2206⟩,⟨Z2942,(R (R Z6770 u16 16) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z817 78),Z4230,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1582,Z5199,Z1582,Z1582⟩,⟨(R u45 Z2330 45),Z6118,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7053 u16 16),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3280 64),(R Z7138 u94 94),(R u65 Z21 65)⟩,⟨(R u90 Z920 90),Z4294,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u87 Z1612 87),Z5258,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6186,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z186,Z3547,(R (R Z7362 u16 16) u94 94),Z186⟩,⟨Z1067,Z4592,Z1067,Z1067⟩,⟨Z1852,Z5392,Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z6402,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3761,(R Z7526 u92 92),(R u70 Z380 70)⟩,⟨(R u87 Z1228 87),Z4790,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2049,Z5688,Z2049,Z2049⟩,⟨Z2778,(R Z6578 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R Z612 u92 92),Z4030,(R Z7770 u94 94),(R Z612 u92 92)⟩,⟨Z1430,Z4957,Z1430,Z1430⟩,⟨(R u107 Z2237 107),Z5818,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3018 43),Z6800,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,(R Z7229 u94 94),(R u1 Z43 1)⟩,⟨(R u87 Z968 87),Z4344,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u64 Z1638 64),Z5291,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2496 49),(R Z6236 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3601,Z7403,(R u65 Z231 65)⟩,⟨Z1110,Z4644,Z1110,Z1110⟩,⟨Z1886,Z5454,Z1886,Z1886⟩,⟨(R u124 Z2663 124),Z6436,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3817,Z7573,(R u1 Z408 1)⟩,⟨Z1254,Z4849,Z1254,Z1254⟩,⟨(R u120 Z2083 120),Z5724,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 (R u87 Z2822 87) 120),Z6624,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u109 Z664 109),Z4078,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1489,Z5012,Z1489,Z1489⟩,⟨(R u107 Z2273 107),Z5856,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),Z6825,(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3432,(R Z7304 u16 16),(R u1 Z100 1)⟩,⟨Z998,Z4496,Z998,Z998⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5322,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),Z6298,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3649,Z7428,Z300⟩,⟨(R u87 Z1179 87),Z4686,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1955,Z5480,Z1955,Z1955⟩,⟨(R u49 Z2694 49),Z6476,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3866,(R Z7603 u94 94),(R u78 Z496 78)⟩,⟨(R u90 Z1353 90),Z4875,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2174,Z5756,Z2174,Z2174⟩,⟨(R u120 Z2889 120),Z6733,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z774,Z4196,Z774,Z774⟩,⟨Z1528,Z5040,Z1528,Z1528⟩,⟨(R u109 Z2317 109),Z6005,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,Z6858,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z160,Z3496,(R Z7330 u16 16),Z160⟩,⟨Z1022,Z4550,Z1022,Z1022⟩,⟨Z1784,Z5372,Z1784,Z1784⟩,⟨(R u113 Z2553 113),Z6352,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3691,(R Z7459 u94 94),(R u87 Z340 87)⟩,⟨(R u87 Z1196 87),Z4744,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1996,Z5653,Z1996,Z1996⟩,⟨(R Z2755 u56 56),(R (R Z6533 u92 92) u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u107 Z551 107),Z3988,Z7663,(R u107 Z551 107)⟩,⟨Z1383,Z4927,Z1383,Z1383⟩,⟨(R u43 Z2216 43),Z5782,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2972 u26 26) u60 60),Z6780,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z828,Z4236,Z828,Z828⟩,⟨Z1591,Z5206,Z1591,Z1591⟩,⟨(R u45 Z2335 45),(R Z6130 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R Z7059 u16 16) u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R Z7142 u94 94),(R u65 Z25 65)⟩,⟨(R u90 Z926 90),Z4310,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u87 Z1616 87),Z5268,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6196 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z190,Z3553,(R (R Z7366 u16 16) u94 94),Z190⟩,⟨(R u87 Z1082 87),Z4602,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1859,Z5401,Z1859,Z1859⟩,⟨Z2626,(R Z6412 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z386,Z3769,(R Z7533 u94 94),Z386⟩,⟨(R u87 Z1232 87),Z4794,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2054,Z5696,Z2054,Z2054⟩,⟨Z2804,(R Z6585 u94 94),Z2804,Z2804⟩⟩,⟨⟨(R Z616 u92 92),Z4043,(R Z7776 u94 94),(R Z616 u92 92)⟩,⟨(R (R Z1439 u26 26) u60 60),Z4964,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u107 Z2241 107),Z5826,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z6806,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,(R Z7259 u94 94),(R u65 Z63 65)⟩,⟨(R u87 Z980 87),Z4352,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1659,Z5301,Z1659,Z1659⟩,⟨(R u113 Z2507 113),(R Z6246 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3609,Z7408,(R u70 Z276 70)⟩,⟨(R u70 Z1127 70),Z4654,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1890,Z5464,Z1890,Z1890⟩,⟨(R u120 Z2667 120),Z6444,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R (R Z7588 u92 92) u94 94),(R u65 Z440 65)⟩,⟨(R Z1278 u26 26),Z4858,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u120 Z2089 120),Z5733,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2867 120),Z6646,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4090,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1506,Z5016,Z1506,Z1506⟩,⟨(R u107 Z2277 107),Z5964,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3115 45),(R Z6842 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3439,(R (R Z7311 u16 16) u94 94),(R u65 Z117 65)⟩,⟨Z1002,Z4514,Z1002,Z1002⟩,⟨Z1748,Z5353,Z1748,Z1748⟩,⟨(R u49 Z2525 49),Z6308,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z307,Z3656,(R (R Z7444 u92 92) u94 94),Z307⟩,⟨(R u87 Z1183 87),Z4704,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1968 u6 6),Z5486,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u113 Z2713 113),Z6486,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3880,(R Z7634 u94 94),(R u90 Z501 90)⟩,⟨(R (R u90 Z1357 90) u92 92),Z4882,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨Z2178,Z5762,Z2178,Z2178⟩,⟨Z2893,Z6743,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z805 78),Z4212,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5046,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2322 109),Z6012,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3171 64),Z6866,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨Z164,Z3503,(R Z7335 u16 16),Z164⟩,⟨Z1031,Z4558,Z1031,Z1031⟩,⟨Z1807,Z5376,Z1807,Z1807⟩,⟨(R u113 Z2557 113),(R Z6362 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3712,Z7470,(R u87 Z345 87)⟩,⟨(R u87 Z1200 87),Z4750,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2012,Z5662,Z2012,Z2012⟩,⟨Z2759,(R Z6540 u92 92),Z2759,Z2759⟩⟩,⟨⟨(R u107 Z558 107),Z4006,(R Z7700 u94 94),(R u107 Z558 107)⟩,⟨Z1401,Z4937,Z1401,Z1401⟩,⟨(R u43 Z2224 43),Z5794,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2979 90),Z6785,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4252,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1600 87),Z5214,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2358 109),Z6140,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3229,Z7069,Z3229,Z3229⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3260 u128 128),Z7087,(R u1 Z6 1)⟩,⟨Z883,Z4270,Z883,Z883⟩,⟨Z1605,Z5221,Z1605,Z1605⟩,⟨(R u109 Z2363 109),Z6156,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z175,Z3521,(R Z7341 u16 16),Z175⟩,⟨(R Z1039 u92 92),Z4568,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z1828 107),Z5383,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),Z6376,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,Z3733,Z7483,Z360⟩,⟨Z1218,Z4779,Z1218,Z1218⟩,⟨Z2025,Z5675,Z2025,Z2025⟩,⟨Z2769,(R Z6556 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R Z587 u16 16),Z4016,(R (R Z7735 u92 92) u94 94),(R Z587 u16 16)⟩,⟨(R Z1409 u92 92),Z4946,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2229 107),Z5802,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u90 Z2987 90) 124),Z6790,(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,(R Z7182 u16 16),(R u65 Z30 65)⟩,⟨Z945,Z4331,Z945,Z945⟩,⟨Z1626,Z5275,Z1626,Z1626⟩,⟨(R Z2484 u128 128),Z6212,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u1 Z206 1),Z3581,(R Z7384 u16 16),(R u1 Z206 1)⟩,⟨Z1097,Z4620,Z1097,Z1097⟩,⟨Z1874,Z5410,Z1874,Z1874⟩,⟨(R Z2652 u60 60),Z6422,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u70 Z394 70),Z3797,Z7542,(R u70 Z394 70)⟩,⟨(R u120 (R u87 Z1237 87) 120),Z4811,(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨Z2064,Z5710,Z2064,Z2064⟩,⟨(R u120 Z2815 120),(R Z6594 u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4054,(R Z7783 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1470,Z5002,Z1470,Z1470⟩,⟨(R u43 Z2247 43),Z5838,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3045 107),Z6813,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3395,(R (R Z7297 u16 16) u92 92),(R u70 (R u65 Z68 65) 70)⟩,⟨Z991,Z4472,Z991,Z991⟩,⟨(R (R Z1676 u92 92) u128 128),Z5315,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2513 113),(R (R Z6260 u16 16) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3620,Z7417,(R u78 (R u70 Z287 70) 78)⟩,⟨(R u70 Z1137 70),Z4668,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 Z1918 109),Z5471,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R Z6458 u94 94),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3842,(R Z7594 u92 92),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1286 90),Z4863,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2097,Z5742,Z2097,Z2097⟩,⟨(R u120 Z2876 120),Z6680,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4102,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1514 u94 94),Z5027,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2308 45),Z5980,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3141 109),(R Z6850 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,(R (R Z7322 u16 16) u92 92),(R u65 Z128 65)⟩,⟨Z1007,Z4526,Z1007,Z1007⟩,⟨Z1769,Z5362,Z1769,Z1769⟩,⟨(R u49 Z2530 49),Z6324,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3674,(R Z7449 u92 92),(R Z323 u23 23)⟩,⟨(R u87 Z1188 87),Z4734,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u70 Z1982 70),Z5493,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2725 113),Z6504,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3895,(R Z7652 u94 94),(R u43 Z519 43)⟩,⟨Z1362,Z4889,Z1362,Z1362⟩,⟨Z2203,Z5769,Z2203,Z2203⟩,⟨(R u113 Z2930 113),(R Z6766 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 Z814 78),Z4222,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1576,Z5196,Z1576,Z1576⟩,⟨(R u109 Z2327 109),(R Z6108 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3189,Z6874,Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3267 64),(R (R Z7128 u92 92) u94 94),(R u1 Z18 1)⟩,⟨Z906,Z4278,Z906,Z906⟩,⟨(R u87 Z1609 87),Z5253,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6180,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z179,Z3528,(R (R Z7356 u16 16) u92 92),Z179⟩,⟨(R Z1063 u23 23),Z4584,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1841,Z5389,Z1841,Z1841⟩,⟨(R u113 Z2602 113),Z6388,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3758,(R Z7503 u94 94),(R (R Z377 u6 6) u16 16)⟩,⟨(R (R Z1225 u23 23) u56 56),Z4787,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2046,Z5682,Z2046,Z2046⟩,⟨(R u120 Z2774 120),(R Z6572 u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z596,Z4024,(R Z7744 u92 92),Z596⟩,⟨Z1418,Z4954,Z1418,Z1418⟩,⟨(R u107 Z2234 107),Z5810,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2992 90),(R Z6797 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3328,Z7215,(R u1 Z37 1)⟩,⟨Z960,Z4338,Z960,Z960⟩,⟨(R u64 Z1632 64),Z5286,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2491 49),Z6220,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3586,Z7399,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1104,Z4628,Z1104,Z1104⟩,⟨Z1882,Z5449,Z1882,Z1882⟩,⟨(R u120 Z2660 120),Z6430,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z399,Z3811,(R Z7568 u92 92),Z399⟩,⟨(R u120 Z1245 120),Z4844,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u120 Z2078 120),Z5716,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2819 120),Z6612,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4062,(R Z7791 u94 94),(R u109 Z657 109)⟩,⟨Z1474,Z5007,Z1474,Z1474⟩,⟨(R u107 Z2270 107),Z5846,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),Z6822,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3415,(R Z7301 u16 16),Z88⟩,⟨Z995,Z4484,Z995,Z995⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5319,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6284 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3637,(R Z7425 u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1176 87),Z4672,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1939,Z5475,Z1939,Z1939⟩,⟨(R u49 Z2682 49),Z6468,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3848,(R Z7600 u94 94),(R u78 Z486 78)⟩,⟨(R u90 Z1341 90),Z4870,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5753,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u120 Z2885 120),Z6694,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z758,Z4120,Z758,Z758⟩,⟨Z1518,Z5034,Z1518,Z1518⟩,⟨(R u109 Z2314 109),(R Z5994 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3150 109),(R Z6854 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z148,Z3491,(R Z7327 u16 16),Z148⟩,⟨Z1018,Z4536,Z1018,Z1018⟩,⟨Z1780,Z5366,Z1780,Z1780⟩,⟨(R u113 Z2550 113),Z6336,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3683,(R Z7456 u94 94),(R u87 Z332 87)⟩,⟨(R u87 Z1192 87),Z4741,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u70 Z1988 70),Z5501,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2744,Z6516,Z2744,Z2744⟩⟩,⟨⟨(R u107 Z545 107),Z3982,(R Z7656 u94 94),(R u107 Z545 107)⟩,⟨Z1378,Z4897,Z1378,Z1378⟩,⟨(R u43 Z2210 43),Z5777,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2946,(R Z6773 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z818 78),Z4232,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1584,Z5200,Z1584,Z1584⟩,⟨(R u45 Z2331 45),Z6120,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7055 u16 16),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R (R Z3290 u56 56) u60 60) 64),(R Z7139 u94 94),(R u65 Z22 65)⟩,⟨Z922,Z4296,Z922,Z922⟩,⟨(R u87 Z1613 87),Z5263,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6188,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z187,Z3548,(R (R Z7363 u16 16) u94 94),Z187⟩,⟨(R Z1068 u23 23),Z4594,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1853,Z5395,Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6404,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 Z381 70),Z3763,(R Z7527 u92 92),(R u70 Z381 70)⟩,⟨(R u87 Z1229 87),Z4791,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2050,Z5691,Z2050,Z2050⟩,⟨Z2785,(R Z6580 u94 94),Z2785,Z2785⟩⟩,⟨⟨Z613,Z4031,(R Z7771 u94 94),Z613⟩,⟨(R Z1434 u26 26),Z4959,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2238 107),Z5821,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6801,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,Z7234,(R u1 Z44 1)⟩,⟨(R u87 Z969 87),Z4346,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u64 Z1640 64),Z5296,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2499 49),(R Z6240 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3602,Z7405,(R u65 Z232 65)⟩,⟨Z1113,Z4648,Z1113,Z1113⟩,⟨Z1887,Z5459,Z1887,Z1887⟩,⟨Z2664,Z6438,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z411 1),Z3818,Z7574,(R u1 Z411 1)⟩,⟨Z1267,Z4850,Z1267,Z1267⟩,⟨(R u120 Z2085 120),Z5727,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 (R u87 Z2823 87) 120),Z6632,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4080,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1492,Z5013,Z1492,Z1492⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5862,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R Z6830 u94 94),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3433,(R Z7307 u16 16),(R u1 Z104 1)⟩,⟨Z999,Z4508,Z999,Z999⟩,⟨Z1731,Z5325,Z1731,Z1731⟩,⟨Z2522,Z6300,Z2522,Z2522⟩⟩,⟨⟨Z302,Z3652,Z7429,Z302⟩,⟨(R u87 Z1180 87),Z4688,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1964,Z5481,Z1964,Z1964⟩,⟨(R u49 Z2700 49),Z6478,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3868,Z7607,(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z4877,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨Z2175,Z5759,Z2175,Z2175⟩,⟨(R (R u120 Z2890 120) u128 128),Z6734,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z775,Z4206,Z775,Z775⟩,⟨Z1534,Z5041,Z1534,Z1534⟩,⟨(R u109 Z2319 109),Z6006,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3160 64),Z6859,(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩,⟨⟨⟨Z161,Z3498,(R Z7332 u16 16),Z161⟩,⟨Z1025,Z4552,Z1025,Z1025⟩,⟨(R u43 Z1789 43),Z5373,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),Z6354,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z341,Z3707,Z7463,Z341⟩,⟨(R u87 Z1197 87),Z4745,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1997,Z5656,Z1997,Z1997⟩,⟨(R Z2756 u56 56),(R (R Z6534 u92 92) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u107 Z554 107),Z3990,Z7669,(R u107 Z554 107)⟩,⟨Z1385,Z4932,Z1385,Z1385⟩,⟨(R u43 Z2218 43),Z5788,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z2973 124),Z6781,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4246,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1593 u23 23),Z5207,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2337 45),(R Z6132 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,(R Z7062 u16 16),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3320,Z7152,(R u65 Z26 65)⟩,⟨(R u90 Z927 90),Z4312,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1617,Z5269,Z1617,Z1617⟩,⟨Z2435,(R Z6198 u94 94),Z2435,Z2435⟩⟩,⟨⟨Z191,Z3555,(R (R Z7367 u16 16) u94 94),Z191⟩,⟨(R u87 Z1083 87),Z4604,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1862,Z5402,Z1862,Z1862⟩,⟨Z2628,(R Z6414 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u70 Z390 70),Z3773,(R Z7534 u94 94),(R u70 Z390 70)⟩,⟨(R u87 Z1233 87),Z4797,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2056,Z5700,Z2056,Z2056⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6586 u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R Z617 u92 92),Z4044,(R Z7777 u94 94),(R Z617 u92 92)⟩,⟨Z1466,Z4965,Z1466,Z1466⟩,⟨Z2242,Z5827,Z2242,Z2242⟩,⟨(R u107 Z3037 107),(R Z6808 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,(R Z7261 u94 94),(R u65 Z64 65)⟩,⟨(R u87 Z981 87),Z4362,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R (R Z1672 u92 92) u94 94),Z5302,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2509 113),(R Z6248 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3610,Z7411,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1128,Z4656,Z1128,Z1128⟩,⟨(R u45 Z1892 45),Z5465,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2668 124),Z6450,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z455,Z3824,(R Z7590 u92 92),Z455⟩,⟨(R Z1279 u26 26),Z4859,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u120 Z2091 120),Z5736,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 Z2869 120),Z6648,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4092,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1507,Z5019,Z1507,Z1507⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5968 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u45 Z3121 45),(R Z6843 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,(R Z7315 u16 16),(R u65 Z118 65)⟩,⟨Z1003,Z4516,Z1003,Z1003⟩,⟨Z1754,Z5355,Z1754,Z1754⟩,⟨(R u49 Z2526 49),(R Z6312 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z309,Z3660,(R Z7445 u92 92),Z309⟩,⟨(R u87 Z1184 87),Z4706,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z1969 u6 6),Z5487,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2714 113),Z6488,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3881,(R (R Z7643 u92 92) u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1358 90) u94 94),Z4883,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2195,Z5763,Z2195,Z2195⟩,⟨(R u49 Z2902 49),Z6749,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z806 78),Z4214,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5049,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2323 109),Z6016,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3172 64),Z6869,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨Z165,Z3505,(R Z7336 u16 16),Z165⟩,⟨Z1034,Z4560,Z1034,Z1034⟩,⟨(R u107 Z1815 107),Z5377,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),(R Z6364 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3716,Z7474,(R u87 Z346 87)⟩,⟨Z1201,Z4768,Z1201,Z1201⟩,⟨Z2017,Z5663,Z2017,Z2017⟩,⟨(R Z2760 u56 56),(R Z6544 u92 92),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z559,Z4008,(R Z7701 u94 94),Z559⟩,⟨Z1403,Z4941,Z1403,Z1403⟩,⟨(R u43 Z2225 43),Z5795,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2983 124),Z6786,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4254,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1601,Z5215,Z1601,Z1601⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6144,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3237,(R Z7073 u94 94),Z3237,Z3237⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36476 ok36476)
