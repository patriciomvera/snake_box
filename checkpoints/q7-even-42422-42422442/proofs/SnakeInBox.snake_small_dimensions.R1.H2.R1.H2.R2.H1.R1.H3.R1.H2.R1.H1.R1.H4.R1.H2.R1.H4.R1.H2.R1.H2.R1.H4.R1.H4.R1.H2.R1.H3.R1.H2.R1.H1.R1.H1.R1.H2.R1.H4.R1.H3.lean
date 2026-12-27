import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s18119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274616862) (lf 57349) (lf 57349)) (node (lf 127554691580068) (lf 1044957721713770556) (lf 127554691580068) (lf 127554691580068)) (lf 2023647) (lf 3359007)) (node (node (lf 110511187435657) (lf 9150485879449511854132) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339638464533) (lf 846754799298215950) (lf 31339638464533) (lf 31339638464533)) (lf 1013431976714764448) (lf 3539285)) (node (node (lf 720655664502898824) (lf 13691240524) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8412670172896167502018) (lf 846774590507466800) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1117020816129425576) (lf 116561319460894)) (node (node (lf 85837127663780156267462668) (lf 1004393986301149204) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 100948774286038799349235726) (lf 2039929) (lf 98966247473176))) (node (node (node (lf 1335443) (lf 1117004865827602462) (lf 1335443) (lf 1335443)) (node (lf 12684927117) (lf 846764700003172360) (lf 12684927117) (lf 12684927117)) (lf 16711885013) (lf 3162411)) (node (node (lf 10403029131) (lf 136347495383094) (lf 10403029131) (lf 10403029131)) (node (lf 134702322458773) (lf 1044916484390125588) (lf 134702322458773) (lf 134702322458773)) (lf 1892547) (lf 3178857)) (node (node (lf 83418980840614172431630340) (lf 15033401440) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99135164195684672269221896) (lf 1062952873400696888) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1941613) (lf 1597564)) (node (node (lf 1368227) (lf 1062972118612672548) (lf 1368227) (lf 1368227)) (lf 44535388905489) (lf 8389615675) (lf 83571340443672))) (node (node (node (lf 11074084997) (lf 927833887449989160) (lf 11074084997) (lf 11074084997)) (node (lf 130853293572238) (lf 8781496930589865377800) (lf 130853293572238) (lf 130853293572238)) (lf 1827019) (lf 3506487)) (node (node (lf 1171471) (lf 109959484866618) (lf 1171471) (lf 1171471)) (node (lf 31339638497305) (lf 846766893926055972) (lf 31339638497305) (lf 31339638497305)) (lf 15906709733) (lf 3178869)) (node (node (lf 10268893319) (lf 122604673761288) (lf 10268893319) (lf 10268893319)) (lf 15772278987) (lf 16846332147) (lf 92368640737296)) (node (node (lf 10847144904496058220550) (lf 1004400584847409194) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 696403) (lf 3219847) (lf 116553870131228))) (node (node (node (lf 11208351879) (lf 927833890537193512) (lf 11208351879) (lf 11208351879)) (node (lf 1089970077883973778) (lf 6936741460621285212172) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 15101305037) (lf 3293509)) (node (node (lf 44531361898505) (lf 918844283602698312) (lf 44531361898505) (lf 44531361898505)) (node (lf 1423205656064065564) (lf 846767993437749286) (lf 1423205656064065564) (lf 1423205656064065564)) (lf 15638257863) (lf 3506559)) (node (node (lf 972865490711134356) (lf 1004406080392364044) (lf 972865490711134356) (lf 972865490711134356)) (lf 114912724033677) (lf 136905641205973) (lf 1008885489690476560)) (node (node (lf 57727112241161) (lf 122608700391472) (lf 57727112241161) (lf 57727112241161)) (lf 9003002018649834406036) (lf 3162383) (lf 112158642372636)))) (node (node (node (node (lf 155659) (lf 1116991671687872542) (lf 155659) (lf 155659)) (node (lf 58827831861259) (lf 1044957723055947856) (lf 58827831861259) (lf 58827831861259)) (lf 9076798002143725928598) (lf 3490079)) (node (node (lf 7379382255801213173892) (lf 918833288352202804) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 64325524299813) (lf 8707709957593427836942) (lf 64325524299813) (lf 64325524299813)) (lf 876645) (lf 3359067)) (node (node (lf 10134659219) (lf 954876379022393422) (lf 10134659219) (lf 10134659219)) (node (lf 8412670172895966150788) (lf 1044938474622779440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1925227) (lf 918841538447507508)) (node (node (lf 1288081172555055118) (lf 1004406080929234964) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 8781650092566125297862) (lf 8121131065) (lf 83571205652504))) (node (node (node (lf 872488965) (lf 14227767326) (lf 872488965) (lf 872488965)) (node (lf 103365502861452) (lf 7674593206973476683784) (lf 103365502861452) (lf 103365502861452)) (lf 15101272217) (lf 3309867)) (node (node (lf 11476787339) (lf 109959484866614) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675319459988) (lf 1098959680723943444) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 8929278100447367282850) (lf 3342697)) (node (node (lf 117110136316053) (lf 16644030584) (lf 117110136316053) (lf 117110136316053)) (node (lf 128107132035269) (lf 8560172059089269456956) (lf 128107132035269) (lf 128107132035269)) (lf 13429788191944845590604) (lf 83572547584016)) (node (node (lf 10773348927599102173218) (lf 1004400584578973734) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 123709085573325) (lf 8389566573) (lf 136347495153692))) (node (node (node (lf 13221601413) (lf 927833887450021928) (lf 13221601413) (lf 13221601413)) (node (lf 20401496080) (lf 8707800026287440527368) (lf 20401496080) (lf 20401496080)) (lf 1810525) (lf 3391803)) (node (node (lf 43432789811215) (lf 14227767354) (lf 43432789811215) (lf 43432789811215)) (node (lf 33539064487979) (lf 9002812838871671652388) (lf 33539064487979) (lf 33539064487979)) (lf 16443613413) (lf 3342709)) (node (node (lf 31337759285257) (lf 1044957718224109576) (lf 31337759285257) (lf 31337759285257)) (lf 59928820162629) (lf 2007157) (lf 98965710602256)) (node (node (lf 15503515783) (lf 1004417077522071594) (lf 15503515783) (lf 15503515783)) (lf 1728659) (lf 3318163) (lf 8321941532))) (node (node (node (lf 22541666230281) (lf 9150593959243499175976) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339638579237) (lf 846753699786588172) (lf 31339638579237) (lf 31339638579237)) (lf 778319) (lf 3375437)) (node (node (lf 44533509398541) (lf 123158724870216) (lf 44533509398541) (lf 44533509398541)) (node (lf 565315) (lf 8707709970787567370278) (lf 565315) (lf 565315)) (lf 15503777959) (lf 756683906732064784)) (node (node (lf 1269787) (lf 1062972117002059788) (lf 1269787) (lf 1269787)) (lf 130306960629901) (lf 1117027414004498644) (lf 1116971880747565072)) (node (node (lf 31338833158153) (lf 130856849883184) (lf 31338833158153) (lf 31338833158153)) (lf 974937) (lf 3457297) (lf 15033171996)))) (node (node (node (node (lf 1204357) (lf 8321941534) (lf 1204357) (lf 1204357)) (node (lf 10994736881380117200906) (lf 1071986468652433516) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 5973385241) (lf 3227941)) (node (node (lf 7379454317793767399556) (lf 123157382692916) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103915996995733) (lf 738671706507608084) (lf 103915996995733) (lf 103915996995733)) (lf 942187) (lf 3539291)) (node (node (lf 7748434236364146507923) (lf 13825458254) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13893165191) (lf 846774590507515954) (lf 13893165191) (lf 13893165191)) (lf 8255266859) (lf 1597498)) (node (node (lf 15100813465) (lf 134151156957279) (lf 15100813465) (lf 15100813465)) (lf 1712209) (lf 136905641238745) (lf 112160387203096))) (node (node (node (lf 1409392645) (lf 16643981342) (lf 1409392645) (lf 1409392645)) (node (lf 1400999) (lf 936823494652854280) (lf 1400999) (lf 1400999)) (lf 761931) (lf 3244337)) (node (node (lf 9887580933094851559428) (lf 14227767350) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11437512781245968597014) (lf 846766900637040676) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 7047258181) (lf 3260781)) (node (node (lf 954862087250813074) (lf 122608163643452) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 128107668906121) (lf 8707800054874742849596) (lf 128107668906121) (lf 128107668906121)) (lf 130307833233612) (lf 756683904920043536)) (node (node (lf 11342749829) (lf 846767995786592294) (lf 11342749829) (lf 11342749829)) (lf 123709085556937) (lf 114852565098911132447113276) (lf 1008898681950502940))) (node (node (node (lf 1105927) (lf 7527172394363048755240) (lf 1105927) (lf 1105927)) (node (lf 32439284441139) (lf 720657313635139596) (lf 32439284441139) (lf 32439284441139)) (lf 6510321693) (lf 3244349)) (node (node (lf 9961593089371192508422) (lf 123153758814266) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11585104750433446215706) (lf 7231970443788607258660) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 16443547813) (lf 3219847)) (node (node (lf 10330573028832560988168) (lf 1004384090159480844) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 100344827939109294114947140) (lf 66528305913909) (lf 9664151568)) (node (node (lf 31338833174565) (lf 97862105317424) (lf 31338833174565) (lf 31338833174565)) (lf 102762974726248130400632900) (lf 3293449) (lf 8321974300))) (node (node (node (lf 79791760533807327459983364) (lf 11275305000) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538661834773) (lf 8707709956493916209164) (lf 33538661834773) (lf 33538661834773)) (lf 1827023) (lf 3408207)) (node (node (lf 88520417992845) (lf 1117002667073142856) (lf 88520417992845) (lf 88520417992845)) (node (lf 1613893) (lf 6936777505910978658346) (lf 1613893) (lf 1613893)) (lf 13282128667113555558440) (lf 83571205759000)) (node (node (lf 3959676955) (lf 1004396184921784334) (lf 3959676955) (lf 3959676955)) (lf 8707854109071898132620) (lf 1117027413064843444) (lf 83571205439512)) (node (node (lf 57728186064937) (lf 116011093688376) (lf 57728186064937) (lf 57728186064937)) (lf 581655) (lf 3408153) (lf 1032220)))) (node (node (node (node (lf 1204359) (lf 8321974302) (lf 1204359) (lf 1204359)) (node (lf 11476967565) (lf 6936615357632695353352) (lf 11476967565) (lf 11476967565)) (lf 5973286937) (lf 3211559)) (node (node (lf 5033271307) (lf 1116991671956865076) (lf 5033271307) (lf 5033271307)) (node (lf 134702322573461) (lf 6936723450620822208532) (lf 134702322573461) (lf 134702322573461)) (lf 1990885) (lf 3440993)) (node (node (lf 46731190542357) (lf 14228095060) (lf 46731190542357) (lf 46731190542357)) (node (lf 44535120437257) (lf 9002857882564526833714) (lf 44535120437257) (lf 44535120437257)) (lf 15906726091) (lf 13826023502)) (node (node (lf 319523) (lf 122606552809508) (lf 319523) (lf 319523)) (lf 53331750412361) (lf 136905708339416) (lf 136349643374616))) (node (node (node (lf 4630683653) (lf 8456732702) (lf 4630683653) (lf 4630683653)) (node (lf 1958059) (lf 7231970428395444469768) (lf 1958059) (lf 1958059)) (lf 614427) (lf 3227955)) (node (node (lf 13758472331) (lf 1015862) (lf 13758472331) (lf 13758472331)) (node (lf 66524279136309) (lf 1098986071956291652) (lf 66524279136309) (lf 66524279136309)) (lf 7315693605) (lf 3244399)) (node (node (lf 2080579607) (lf 1004393985495842824) (lf 2080579607) (lf 2080579607)) (node (lf 8560262142083443769480) (lf 8781713131959281877052) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 131407344877774) (lf 7527028265980833103888)) (node (node (lf 8412526037914533249156) (lf 1044957720237375526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 941365585509941392) (lf 8523849825) (lf 12080021532))) (node (node (node (lf 9597689991) (lf 918826691282436136) (lf 9597689991) (lf 9597689991)) (node (lf 133602810945683) (lf 1062937482385784844) (lf 133602810945683) (lf 133602810945683)) (lf 8389369933) (lf 3547567)) (node (node (lf 9346855575561) (lf 136347764326458) (lf 9346855575561) (lf 9346855575561)) (node (lf 68723570860061) (lf 8781496945983028166692) (lf 68723570860061) (lf 68723570860061)) (lf 7047274535) (lf 3506557)) (node (node (lf 88520954929289) (lf 1004396184787566604) (lf 88520954929289) (lf 88520954929289)) (lf 130306155323595) (lf 112434676543674628493180980) (lf 918813497277120528)) (node (node (lf 26940786663433) (lf 116011093688368) (lf 26940786663433) (lf 26940786663433)) (lf 134705007206597) (lf 3244301) (lf 1008918473160097820))) (node (node (node (lf 110511187370119) (lf 12080037940) (lf 110511187370119) (lf 110511187370119)) (node (lf 64324987412501) (lf 6936723447322287325198) (lf 64324987412501) (lf 64324987412501)) (lf 123709890896033) (lf 3375445)) (node (node (lf 88520417976457) (lf 116561923440716) (lf 88520417976457) (lf 88520417976457)) (node (lf 97926681115943859833552900) (lf 8560136020396645777450) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 136904835915945) (lf 1597468)) (node (node (lf 10478020865789331144716) (lf 1004417075643023374) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 61028331806735) (lf 8523800631) (lf 756688304174596120)) (node (node (lf 128104447402149) (lf 127558314950712) (lf 128104447402149) (lf 128104447402149)) (lf 2023641) (lf 3440925) (lf 918826688060915742))))) (node (node (node (node (node (lf 90117) (lf 92367298560030) (lf 90117) (lf 90117)) (node (lf 127554691580040) (lf 1071979319478042684) (lf 127554691580040) (lf 127554691580040)) (lf 1826967) (lf 3408159)) (node (node (lf 110512261177481) (lf 900818889842688052) (lf 110512261177481) (lf 110512261177481)) (node (lf 64325255864357) (lf 7231970431693979353102) (lf 64325255864357) (lf 64325255864357)) (lf 1013431976714698912) (lf 3359063)) (node (node (lf 936828446616682632) (lf 1117004866096398412) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7822338331541218279556) (lf 103358120001584) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1049465172316979368) (lf 1597470)) (node (node (lf 10478164998020038557708) (lf 1004396185324437524) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 100949364644900102929432590) (lf 8121147497) (lf 9150395792063801491480))) (node (node (node (lf 1597587) (lf 112158642372638) (lf 1597587) (lf 1597587)) (node (lf 15906349221) (lf 6936714436824497684488) (lf 15906349221) (lf 15906349221)) (lf 14564368537) (lf 3195179)) (node (node (lf 11476770955) (lf 8321974326) (lf 11476770955) (lf 11476770955)) (node (lf 846776247694688404) (lf 7674647256766074994708) (lf 846776247694688404) (lf 846776247694688404)) (lf 1990891) (lf 3211625)) (node (node (lf 83418980840616371656237060) (lf 15033417824) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 99135754527527676485877768) (lf 1071960072789655608) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1639378441399517284) (lf 1597566)) (node (node (lf 1400995) (lf 1071979317867429924) (lf 1400995) (lf 1400995)) (lf 53331750395921) (lf 8523833403) (lf 92361661333532))) (node (node (node (lf 13221568645) (lf 92367298674728) (lf 13221568645) (lf 13221568645)) (node (lf 167129056083984) (lf 9002857859474782650376) (lf 167129056083984) (lf 167129056083984)) (lf 2056415) (lf 3227961)) (node (node (lf 17043571204107) (lf 13690830906) (lf 17043571204107) (lf 17043571204107)) (node (lf 66524279119897) (lf 801730897383931940) (lf 66524279119897) (lf 66524279119897)) (lf 16443580645) (lf 3195253)) (node (node (lf 83573018345606) (lf 1004406080123928584) (lf 83573018345606) (lf 83573018345606)) (lf 13893197963) (lf 16443662515) (lf 756683910557270032)) (node (node (lf 10847144912192639614982) (lf 122606955462698) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1745107) (lf 3252619) (lf 123151745204252))) (node (node (node (lf 11208417415) (lf 927833890671411240) (lf 11208417415) (lf 11208417415)) (node (lf 133052920774802) (lf 846753699786522636) (lf 133052920774802) (lf 133052920774802)) (lf 14832804045) (lf 3342661)) (node (node (lf 44533509398543) (lf 113263120072776) (lf 44533509398543) (lf 44533509398543)) (node (lf 1548469) (lf 7231970444888118886438) (lf 1548469) (lf 1548469)) (lf 15638257831) (lf 3539327)) (node (node (lf 972861642219094152) (lf 1004410478438940684) (lf 972861642219094152) (lf 972861642219094152)) (lf 130306960662733) (lf 136905641205941) (lf 136349106503696)) (node (node (lf 31339370061861) (lf 122609505796144) (lf 31339370061861) (lf 31339370061861)) (lf 9002984002601856041108) (lf 3293455) (lf 13825064988)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964502642718) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1342104577679573002) (lf 1062977070374420584) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 6510288981) (lf 3522847)) (node (node (lf 7379454313395251101828) (lf 918833288486420532) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64325524299797) (lf 8781496933888400261134) (lf 64325524299797) (lf 64325524299797)) (lf 942181) (lf 3391835)) (node (node (lf 12013707411) (lf 123159127523406) (lf 12013707411) (lf 12013707411)) (node (lf 1630279) (lf 1062952873400696880) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 112163272884278)) (node (node (lf 1288081172555022350) (lf 1044957719029415956) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 8191291231262545068174) (lf 66528306077753) (lf 10201022488))) (node (node (node (lf 1409359877) (lf 116556554731550) (lf 1409359877) (lf 1409359877)) (node (lf 129754989936804) (lf 6936741458422261956616) (lf 129754989936804) (lf 129754989936804)) (lf 16711885001) (lf 3326251)) (node (node (lf 1155085) (lf 13690830902) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 7231970434992514236436) (lf 31339772796967) (lf 31339772796967)) (lf 1876069) (lf 3178861)) (node (node (lf 117110136283269) (lf 1032316) (lf 117110136283269) (lf 117110136283269)) (node (lf 114912455598217) (lf 8707746011679214305340) (lf 114912455598217) (lf 114912455598217)) (lf 1639378441399468108) (lf 684626316519211024)) (node (node (lf 10773348921001831055364) (lf 122606687027238) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 114912858316945) (lf 8389566525) (lf 8321744924))) (node (node (node (lf 11074183301) (lf 1008898681950650408) (lf 11074183301) (lf 11074183301)) (node (lf 167129056083984) (lf 8781587002582412951560) (lf 167129056083984) (lf 167129056083984)) (lf 6510321749) (lf 3440955)) (node (node (lf 43432789794827) (lf 15033172026) (lf 43432789794827) (lf 43432789794827)) (node (lf 33539064422427) (lf 846766893926121508) (lf 33539064422427) (lf 33539064422427)) (lf 15906676933) (lf 3252619)) (node (node (lf 10330428896601853558792) (lf 1062972116733624328) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 44535388872717) (lf 68727329415221) (lf 810727106085814288)) (node (node (lf 1035920284480454790) (lf 1044957720505810986) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1744981) (lf 3350935) (lf 8456159260))) (node (node (node (lf 40133852274697) (lf 1008898683830009896) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339638579221) (lf 7231970430594467725324) (lf 31339638579221) (lf 31339638579221)) (lf 1040479) (lf 3391821)) (node (node (lf 44533509398537) (lf 136352864600136) (lf 44533509398537) (lf 44533509398537)) (node (lf 1614019) (lf 8781496947082539794470) (lf 1614019) (lf 1614019)) (lf 1908841) (lf 918841536031588368)) (node (node (lf 2080612379) (lf 1071979316256817164) (lf 2080612379) (lf 2080612379)) (lf 8707854109071898132676) (lf 1117027414004498612) (lf 79173293932560)) (node (node (lf 57728185999397) (lf 134155384815664) (lf 57728185999397) (lf 57728185999397)) (lf 729111) (lf 3178773) (lf 1117015860944044060)))) (node (node (node (node (lf 1335429) (lf 116553870163998) (lf 1335429) (lf 1335429)) (node (lf 1400971) (lf 1099008066416705644) (lf 1400971) (lf 1400971)) (lf 6510288969) (lf 3309861)) (node (node (lf 1138699) (lf 136351522422836) (lf 1138699) (lf 1138699)) (node (lf 134702859460787) (lf 6936714443421567451156) (lf 134702859460787) (lf 134702859460787)) (lf 106994141370981130044981282) (lf 3318163)) (node (node (lf 1220629) (lf 1117005965608026190) (lf 1220629) (lf 1220629)) (node (lf 8486430125394151096454) (lf 936846584397103154) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7181262891) (lf 954875282128011340)) (node (node (lf 15100813457) (lf 1004393987374891044) (lf 15100813457) (lf 15100813457)) (lf 44535523156041) (lf 136905708437736) (lf 9150503878454858579992))) (node (node (node (lf 2483134469) (lf 1015838) (lf 2483134469) (lf 2483134469)) (node (lf 11476983951) (lf 7674647250169005228040) (lf 11476983951) (lf 11476983951)) (lf 1007709) (lf 3260721)) (node (node (lf 9887797105876965343236) (lf 15033172022) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512780695877238806) (lf 846768000148668454) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7047258149) (lf 3309933)) (node (node (lf 954862087049461892) (lf 1004379691844468744) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8560262142083443769540) (lf 8781587031169715273788) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1957999) (lf 9663922192)) (node (node (lf 15369314469) (lf 1004406082137194534) (lf 15369314469) (lf 15369314469)) (lf 114912724066449) (lf 8523800687) (lf 11274616860))) (node (node (node (lf 1006706695) (lf 7600959370658021179432) (lf 1006706695) (lf 1006706695)) (node (lf 92484965266054652776169490) (lf 6936642381429482881036) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6241820749) (lf 3277117)) (node (node (lf 13892722831) (lf 16643981370) (lf 13892722831) (lf 13892722831)) (node (lf 1548349) (lf 7674692301558441803812) (lf 1548349) (lf 1548349)) (lf 15369543845) (lf 3375485)) (node (node (lf 10330573028832560971784) (lf 122606285062156) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 100344237589254090412032012) (lf 68727329169461) (lf 79173159174160)) (node (node (lf 22542605918217) (lf 122607492284464) (lf 22542605918217) (lf 22542605918217)) (lf 102762089264516544363790356) (lf 3326217) (lf 8456192028))) (node (node (node (lf 79791760605864921497911300) (lf 11275321384) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64325524299827) (lf 8781496932788888633356) (lf 64325524299827) (lf 64325524299827)) (lf 1843297) (lf 3440975)) (node (node (lf 88520417992841) (lf 109959619510344) (lf 88520417992841) (lf 88520417992841)) (node (lf 46734412161093) (lf 846770192461004842) (lf 46734412161093) (lf 46734412161093)) (lf 13282196222757367775272) (lf 107212585271320)) (node (node (lf 10403070090) (lf 122605076348942) (lf 10403070090) (lf 10403070090)) (lf 8707854107422429315212) (lf 2023543) (lf 83571339657240)) (node (node (lf 57727649128457) (lf 122608163455032) (lf 57727649128457) (lf 57727649128457)) (lf 103367511432038938879508502) (lf 3424537) (lf 136347764326428)))) (node (node (node (node (lf 1597575) (lf 8456192030) (lf 1597575) (lf 1597575)) (node (lf 15906201765) (lf 7674485120582419595272) (lf 15906201765) (lf 15906201765)) (lf 8120901657) (lf 3227943)) (node (node (lf 2885804043) (lf 98964503232564) (lf 2885804043) (lf 2885804043)) (node (lf 103915996881045) (lf 801722100888240148) (lf 103915996881045) (lf 103915996881045)) (lf 1876163) (lf 3514795)) (node (node (lf 46732801155093) (lf 14228111444) (lf 46732801155093) (lf 46732801155093)) (node (lf 57729259970569) (lf 882808885621522488) (lf 57729259970569) (lf 57729259970569)) (lf 15906726059) (lf 14228676692)) (node (node (lf 352291) (lf 1004406082002976804) (lf 352291) (lf 352291)) (lf 44535523123217) (lf 136905574121688) (lf 10201563160))) (node (node (node (lf 4630814725) (lf 810740295796162600) (lf 4630814725) (lf 4630814725)) (node (lf 1368207) (lf 7674692286165279014920) (lf 1368207) (lf 1368207)) (lf 104576584825608356753915930) (lf 3359031)) (node (node (lf 9731940485) (lf 1032246) (lf 9731940485) (lf 9731940485)) (node (lf 31339772715033) (lf 1099008062188847212) (lf 31339772715033) (lf 31339772715033)) (lf 7852564549) (lf 3285391)) (node (node (lf 3691192343) (lf 1004396184519131144) (lf 3691192343) (lf 3691192343)) (lf 1663051) (lf 1990771) (lf 7600815242275805528080)) (node (node (lf 1368103) (lf 1062972118746890278) (lf 1368103) (lf 1368103)) (lf 1008921229322190992) (lf 8523817057) (lf 98964368424988))) (node (node (node (lf 10134560903) (lf 918826691416653864) (lf 10134560903) (lf 10134560903)) (node (lf 98968060313746) (lf 1098966279404814348) (lf 98968060313746) (lf 98968060313746)) (lf 6241755165) (lf 3178821)) (node (node (lf 26939175854093) (lf 136347898544186) (lf 26939175854093) (lf 26939175854093)) (node (lf 68723570810909) (lf 9002857874867945439268) (lf 68723570810909) (lf 68723570810909)) (lf 7449927719) (lf 3383707)) (node (node (lf 88520954912905) (lf 122604942131212) (lf 88520954912905) (lf 88520954912905)) (lf 112713566560397) (lf 112434676557187076642734132) (lf 113259361976336)) (node (node (lf 57727649128487) (lf 103360468844592) (lf 57727649128487) (lf 57727649128487)) (lf 134704470204565) (lf 3260685) (lf 13690830876))) (node (node (node (lf 92918464454789) (lf 12080070708) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538930286629) (lf 6936741461720796839950) (lf 33538930286629) (lf 33538930286629)) (lf 123709622460577) (lf 3391829)) (node (node (lf 114908697043081) (lf 123158993305676) (lf 114908697043081) (lf 114908697043081)) (node (lf 117111747322053) (lf 8707709972986590625834) (lf 117111747322053) (lf 117111747322053)) (lf 136904835899561) (lf 92361661374494)) (node (node (lf 10478164980977407000588) (lf 1044957718626762766) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 61028197556239) (lf 16712130803) (lf 92369177608216)) (node (node (lf 128104447402121) (lf 129757338239032) (lf 128104447402121) (lf 128104447402121)) (lf 1777815) (lf 3473693) (lf 927833887449874462))))) (node (node (node (node (node (lf 548869) (lf 92367432777758) (lf 548869) (lf 548869)) (node (lf 127554691563656) (lf 1099000917242314812) (lf 127554691563656) (lf 127554691563656)) (lf 2023623) (lf 3440927)) (node (node (lf 110512261243017) (lf 112162266251316) (lf 110512261243017) (lf 110512261243017)) (node (lf 64325255864341) (lf 7674692289463813898254) (lf 64325255864341) (lf 64325255864341)) (lf 1013431976446263456) (lf 3424599)) (node (node (lf 936836693155217544) (lf 112158642765900) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8412634141899923931268) (lf 882808885621522480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1117020816129196200) (lf 10939760670)) (node (node (lf 10551960965571011592206) (lf 122605479002132) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 114912858267791) (lf 66528440295481) (lf 810731504132325400))) (node (node (node (lf 7158066364012550996100) (lf 13825064990) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906152589) (lf 7674584199774221926408) (lf 15906152589) (lf 15906152589)) (lf 15101272265) (lf 3244331)) (node (node (lf 13624254603) (lf 8456192054) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675319574692) (lf 846758097833099284) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1925315) (lf 3228009)) (node (node (lf 117110136283283) (lf 1117015861212676192) (lf 117110136283283) (lf 117110136283283)) (node (lf 99135754527527676485861384) (lf 1098981670956531768) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1639370194860933196) (lf 13087260796)) (node (node (lf 1466531) (lf 1004396186532397094) (lf 1466531) (lf 1466531)) (lf 53331750363153) (lf 16846307562) (lf 3624124444))) (node (node (node (lf 10000375941) (lf 92367432892456) (lf 10000375941) (lf 10000375941)) (node (lf 20401496104) (lf 7674728314962298044424) (lf 20401496104) (lf 20401496104)) (lf 1826971) (lf 3277113)) (node (node (lf 43431850270731) (lf 112158508154938) (lf 43431850270731) (lf 43431850270731)) (node (lf 66524279021593) (lf 6936777502612443775012) (lf 66524279021593) (lf 66524279021593)) (lf 15638241477) (lf 3228021)) (node (node (lf 1253401) (lf 936823494854443016) (lf 1253401) (lf 1253401)) (lf 1679437) (lf 16577880243) (lf 756683910691487760)) (node (node (lf 11342766215) (lf 1004406082405629994) (lf 11342766215) (lf 11342766215)) (lf 1728707) (lf 3285391) (lf 442396))) (node (node (node (lf 13356032135) (lf 954855488435683368) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 1044912086343614476) (lf 1482805) (lf 1482805)) (lf 1826911) (lf 3408201)) (node (node (lf 26939175837705) (lf 116561655005256) (lf 26939175837705) (lf 26939175837705)) (node (lf 1548449) (lf 7674692302657953431590) (lf 1548449) (lf 1548449)) (lf 16040911015) (lf 107212047630352)) (node (node (lf 972865490711134344) (lf 1004417075508805644) (lf 972865490711134344) (lf 972865490711134344)) (lf 130306155323533) (lf 136905641074869) (lf 9664692240)) (node (node (lf 26940786647049) (lf 127558314950704) (lf 26940786647049) (lf 26940786647049)) (lf 9003002017000365523092) (lf 3326223) (lf 14227767324)))) (node (node (node (node (lf 1106053) (lf 3892756510) (lf 1106053) (lf 1106053)) (node (lf 1342130966965346338) (lf 1071984269629177960) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 5973385289) (lf 3178789)) (node (node (lf 7379454317793297612932) (lf 113261777895476) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 64324987297813) (lf 1062937482922655764) (lf 64324987297813) (lf 64324987297813)) (lf 827427) (lf 3440987)) (node (node (lf 12013723795) (lf 136353267253326) (lf 12013723795) (lf 12013723795)) (node (lf 5302198343) (lf 1071960072789655600) (lf 5302198343) (lf 5302198343)) (lf 7315742763) (lf 1335350)) (node (node (lf 10805780625) (lf 1062972117538930708) (lf 10805780625) (lf 10805780625)) (lf 8781650092566125297806) (lf 8121032761) (lf 1116976278525132824))) (node (node (node (lf 2483101701) (lf 15033171998) (lf 2483101701) (lf 2483101701)) (node (lf 129754989936780) (lf 7674611221371986198536) (lf 129754989936780) (lf 129754989936780)) (lf 14564270233) (lf 3178801)) (node (node (lf 42333143932939) (lf 112158508154934) (lf 42333143932939) (lf 42333143932939)) (node (lf 11437512781245968695318) (lf 9002857866071852417044) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 7315726437) (lf 3195245)) (node (node (lf 810731505810817156) (lf 136347898577016) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 128106595131529) (lf 8781532987974186729532) (lf 128106595131529) (lf 128106595131529)) (lf 15906726093) (lf 756683904920027152)) (node (node (lf 88255274414891845003001860) (lf 846767994981285926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 123709085573321) (lf 8389500989) (lf 8455962652))) (node (node (node (lf 13221666949) (lf 92367298707496) (lf 13221666949) (lf 13221666949)) (node (lf 167129056083984) (lf 9002947931467330224136) (lf 167129056083984) (lf 167129056083984)) (lf 6510321741) (lf 3506491)) (node (node (lf 43432789794823) (lf 1117015860944044090) (lf 43432789794823) (lf 43432789794823)) (node (lf 67624059232299) (lf 936838887815708708) (lf 67624059232299) (lf 67624059232299)) (lf 15906676901) (lf 3449251)) (node (node (lf 10330573011789929414664) (lf 1071979315988381704) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 59928820162573) (lf 68727597867093) (lf 9664118800)) (node (node (lf 1384489) (lf 1062972119015325738) (lf 1384489) (lf 1384489)) (lf 64327672045589) (lf 3383707) (lf 475164))) (node (node (node (lf 40134926082057) (lf 1008898683964227624) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325255864371) (lf 7674692288364302270476) (lf 64325255864371) (lf 64325255864371)) (lf 778271) (lf 3457357)) (node (node (lf 10035389073414974177288) (lf 13422788680) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1630403) (lf 9002857875967457067046) (lf 1630403) (lf 1630403)) (lf 66527500509225) (lf 918841536568459288)) (node (node (lf 1946378251) (lf 1099000914021089292) (lf 1946378251) (lf 1946378251)) (lf 8117504253868195217548) (lf 1117027414004367540) (lf 10200776728)) (node (node (lf 57727112224777) (lf 122607492333618) (lf 57727112224777) (lf 57727112224777)) (lf 680007) (lf 3227925) (lf 16643981340)))) (node (node (node (node (lf 1597573) (lf 475166) (lf 1597573) (lf 1597573)) (node (lf 1925291) (lf 6936606350433440595976) (lf 1925291) (lf 1925291)) (lf 6510288921) (lf 3326245)) (node (node (lf 1006739467) (lf 12080611380) (lf 1006739467) (lf 1006739467)) (node (lf 99517816152213) (lf 7674584206371291693076) (lf 99517816152213) (lf 99517816152213)) (lf 1892581) (lf 3375457)) (node (node (lf 46731190509587) (lf 123159530176596) (lf 46731190509587) (lf 46731190509587)) (node (lf 1646665) (lf 1098976173398360114) (lf 1646665) (lf 1646665)) (lf 16040960235) (lf 954875284275494988)) (node (node (lf 123156108083344) (lf 1004396186398179364) (lf 123156108083344) (lf 123156108083344)) (lf 53331750412365) (lf 136905708437720) (lf 116558433779736))) (node (node (node (lf 4630618117) (lf 1032222) (lf 4630618117) (lf 4630618117)) (node (lf 16040419495) (lf 846751500763332616) (lf 16040419495) (lf 16040419495)) (lf 761883) (lf 3309873)) (node (node (lf 9887797112474035109892) (lf 123153624596534) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339772813353) (lf 103364830920752) (lf 31339772813353) (lf 31339772813353)) (lf 7852630117) (lf 3342701)) (node (node (lf 954862087250813060) (lf 1004380791356112904) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7969930299079227113608) (lf 8707908141265799938108) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1648386740300103782) (lf 756683905859649552)) (node (node (lf 12148056197) (lf 1004410480183771174) (lf 12148056197) (lf 12148056197)) (lf 123709085556881) (lf 14093884496544902529118) (lf 92367298560028))) (node (node (node (lf 2617319431) (lf 8265042157312772997160) (lf 2617319431) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 7674512144379207122956) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 8389369941) (lf 3326269)) (node (node (lf 927820697673220230) (lf 1015866) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33539064504349) (lf 8560136017098110894116) (lf 33539064504349) (lf 33539064504349)) (lf 1892455) (lf 3391869)) (node (node (lf 88520954929301) (lf 1004392886252634124) (lf 88520954929301) (lf 88520954929301)) (lf 100344827885064449117683724) (lf 112434676557187077582389300) (lf 109960827043856)) (node (node (lf 57727112241189) (lf 14965735472) (lf 57727112241189) (lf 57727112241189)) (lf 102762974726248130400632852) (lf 3178765) (lf 13422362652))) (node (node (node (lf 79791760605869319544422404) (lf 1116985075021316136) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 29140480991253) (lf 6936642382528994508814) (lf 29140480991253) (lf 29140480991253)) (lf 6510288977) (lf 3457359)) (node (node (lf 114908697059465) (lf 113263388508236) (lf 114908697059465) (lf 114908697059465)) (node (lf 97926681079912863791333380) (lf 7231970447087142141994) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13282196222757233557544) (lf 13086474268)) (node (node (lf 15944730714125) (lf 122605076414478) (lf 15944730714125) (lf 15944730714125)) (lf 8707854109071898083468) (lf 8523817079) (lf 10200793112)) (node (node (lf 57728185999369) (lf 122608700391480) (lf 57728185999369) (lf 57728185999369)) (lf 1827033) (lf 3375389) (lf 136347898544156)))) (node (node (node (node (lf 1204363) (lf 13422362654) (lf 1204363) (lf 1204363)) (node (lf 12684976269) (lf 6936642379230459625480) (lf 12684976269) (lf 12684976269)) (lf 15101272277) (lf 3309863)) (node (node (lf 5033517067) (lf 123151745237046) (lf 5033517067) (lf 5033517067)) (node (lf 134702859460773) (lf 81367618945044) (lf 134702859460773) (lf 134702859460773)) (lf 1925351) (lf 3162467)) (node (node (lf 46731190509573) (lf 1117009264142909524) (lf 46731190509573) (lf 46731190509573)) (node (lf 57729796874249) (lf 936852081955274808) (lf 57729796874249) (lf 57729796874249)) (lf 16040943787) (lf 15033983072)) (node (node (lf 417827) (lf 1004417077119418404) (lf 417827) (lf 417827)) (lf 53331750412305) (lf 2056315) (lf 10201579544))) (node (node (node (lf 9463472261) (lf 98967321215016) (lf 9463472261) (lf 9463472261)) (node (lf 1958055) (lf 8560136001704948105224) (lf 1958055) (lf 1958055)) (lf 1827037) (lf 3408183)) (node (node (lf 13758505101) (lf 136347764326454) (lf 13758505101) (lf 13758505101)) (node (lf 66524279136297) (lf 6936723459416915230756) (lf 66524279136297) (lf 66524279136297)) (lf 7852564517) (lf 3342703)) (node (node (lf 3691241495) (lf 122604673695752) (lf 3691241495) (lf 3691241495)) (lf 5302231115) (lf 7852679219) (lf 7822176171160722800656)) (node (node (lf 10846928731713944436742) (lf 1099000915765919782) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 1008921229322158224) (lf 8389599329) (lf 98964502642716))) (node (node (node (lf 11208302727) (lf 8265069178910537269288) (lf 11208302727) (lf 11208302727)) (node (lf 133052988022946) (lf 6936714439023520940044) (lf 133052988022946) (lf 133052988022946)) (lf 8389369885) (lf 3227973)) (node (node (lf 44531361898509) (lf 8456732730) (lf 44531361898509) (lf 44531361898509)) (node (lf 1423171021246464028) (lf 6936741474914936373286) (lf 1423171021246464028) (lf 1423171021246464028)) (lf 16040927463) (lf 3408255)) (node (node (lf 720660063086346376) (lf 1004400582834143244) (lf 720660063086346376) (lf 720660063086346376)) (lf 130305886871693) (lf 136905641320661) (lf 116557896908816)) (node (node (lf 31338833174537) (lf 122608163455024) (lf 31338833174537) (lf 31338833174537)) (lf 9003002018649834406084) (lf 3293453) (lf 1117004865827602460))) (node (node (node (lf 92919001325701) (lf 98964368474164) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538930286613) (lf 846754799298150414) (lf 33538930286613) (lf 33538930286613)) (lf 1013431976714764496) (lf 3424597)) (node (node (lf 114909770817677) (lf 136353133035596) (lf 114909770817677) (lf 114909770817677)) (node (lf 125908377247941) (lf 8781496949281563050026) (lf 125908377247941) (lf 125908377247941)) (lf 136904835670185) (lf 109964249595934)) (node (node (lf 10478164998020038606868) (lf 1062972117136277518) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 61028197523471) (lf 16712130791) (lf 756688308603781144)) (node (node (lf 128104447385737) (lf 130856849883192) (lf 128104447385737) (lf 128104447385737)) (lf 1728711) (lf 3490077) (lf 954855485616750622))))) (node (node (node (node (node (lf 90119) (lf 12080021534) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 1062972120760156228) (lf 1400875) (lf 1400875)) (lf 2023575) (lf 3473695)) (node (node (lf 6198790635083801870468) (lf 9150503893848021368884) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538661720085) (lf 8560136005003482988558) (lf 33538661720085) (lf 33538661720085)) (lf 843877) (lf 3539287)) (node (node (lf 3422724115) (lf 116562057658446) (lf 3422724115) (lf 3422724115)) (node (lf 8412670170696942895236) (lf 936852081955274800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1117020815994978472) (lf 13087244318)) (node (node (lf 1288081172555055126) (lf 122605479067668) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 131405666967695) (lf 8121131113) (lf 10200989720))) (node (node (node (lf 1089541) (lf 113258154016798) (lf 1089541) (lf 1089541)) (node (lf 15906349197) (lf 6936723444023752441864) (lf 15906349197) (lf 15906349197)) (lf 16711950553) (lf 3260715)) (node (node (lf 10403045515) (lf 13422362678) (lf 10403045515) (lf 10403045515)) (node (lf 1098981675319574676) (lf 936830091722686484) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1990851) (lf 3309929)) (node (node (lf 117108257235077) (lf 16644014200) (lf 117108257235077) (lf 117108257235077)) (node (lf 128106595147913) (lf 7674728343549600366652) (lf 128106595147913) (lf 128106595147913)) (lf 1639378441399517260) (lf 7526956208386795044880)) (node (node (lf 10773132748219717271556) (lf 122606686961702) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 114912858317001) (lf 8389615725) (lf 245788))) (node (node (node (lf 11074117765) (lf 918826688061063208) (lf 11074117765) (lf 11074117765)) (node (lf 167129056083984) (lf 8560226073697495678984) (lf 167129056083984) (lf 167129056083984)) (lf 9224371956932425629850) (lf 3359035)) (node (node (lf 43431850270727) (lf 13825065018) (lf 43431850270727) (lf 43431850270727)) (node (lf 11511308765289616048152) (lf 7674647265562168016932) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 15638241445) (lf 3277173)) (node (node (lf 31337759301641) (lf 936823495659749384) (lf 31337759301641) (lf 31337759301641)) (lf 59928551710789) (lf 9224480056519836713138) (lf 7527082309176361648144)) (node (node (lf 15503532199) (lf 1004410480452206634) (lf 15503532199) (lf 15503532199)) (lf 1990867) (lf 3293443) (lf 136347495350300))) (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (node (lf 33538930286643) (lf 6936777489418304241676) (lf 33538930286643) (lf 33538930286643)) (lf 794719) (lf 3424585)) (node (node (lf 44531361882121) (lf 954873080487510088) (lf 44531361882121) (lf 44531361882121)) (node (lf 1540256) (lf 8560136018197622521894) (lf 1540256) (lf 1540256)) (lf 16577781927) (lf 756683904920084496)) (node (node (lf 972865490711117960) (lf 1044957718492545036) (lf 972865490711117960) (lf 972865490711117960)) (lf 130305886822541) (lf 134705544077493) (lf 9664708624)) (node (node (lf 57727649128485) (lf 129757338239024) (lf 57727649128485) (lf 57727649128485)) (lf 729159) (lf 3375377) (lf 1117009263874179100)))) (node (node (node (node (lf 1138821) (lf 442398) (lf 1138821) (lf 1138821)) (node (lf 1342130965958639626) (lf 1099005867393450088) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 8120901717) (lf 3195173)) (node (node (lf 7379454317793767399558) (lf 116560312827956) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915996995749) (lf 1098966279941685268) (lf 103915996995749) (lf 103915996995749)) (lf 876647) (lf 3490139)) (node (node (lf 12013756563) (lf 13825441870) (lf 12013756563) (lf 12013756563)) (node (lf 13893181639) (lf 1098981670956531760) (lf 13893181639) (lf 13893181639)) (lf 7449960491) (lf 1597494)) (node (node (lf 123705863905425) (lf 122606553661476) (lf 123705863905425) (lf 123705863905425)) (lf 8781650092016033906830) (lf 136905775554793) (lf 83571205685272))) (node (node (node (lf 4630585349) (lf 123153624596510) (lf 4630585349) (lf 4630585349)) (node (lf 129754989887628) (lf 846751500763267080) (lf 129754989887628) (lf 129754989887628)) (lf 16711884953) (lf 3211569)) (node (node (lf 42333143965709) (lf 13825065014) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104703966975552176150) (lf 9002893894868871446548) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7852597349) (lf 3244397)) (node (node (lf 954846693886673028) (lf 14965956656) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 128107132035209) (lf 8560226102284798001212) (lf 128107132035209) (lf 128107132035209)) (lf 15906676941) (lf 9663905808)) (node (node (lf 12148088997) (lf 950362886608748582) (lf 12148088997) (lf 12148088997)) (lf 123709085573265) (lf 68727329366077) (lf 92362869375004))) (node (node (node (lf 13221798021) (lf 92367432925224) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 6936615359831718608908) (lf 1466419) (lf 1466419)) (lf 8389402717) (lf 3178813)) (node (node (lf 9961376916589078724614) (lf 123153624596538) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11585104750433446281242) (lf 1098968476816965668) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 16443547845) (lf 3187075)) (node (node (lf 10330573028832560988180) (lf 1004380791624548364) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 59928551661581) (lf 68727597867061) (lf 79173159141392)) (node (node (lf 26940786663461) (lf 1099000916034355242) (lf 26940786663461) (lf 26940786663461)) (lf 64327135043605) (lf 3227913) (lf 136347495383068))) (node (node (node (lf 79790579942186610048679940) (lf 136350717116456) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538661834789) (lf 8560136003903971360780) (lf 33538661834789) (lf 33538661834789)) (lf 1843423) (lf 3359055)) (node (node (lf 79724190736521) (lf 13422805064) (lf 79724190736521) (lf 79724190736521)) (node (lf 1663171) (lf 846770192460939306) (lf 1663171) (lf 1663171)) (lf 13282196222757368004648) (lf 13087473688)) (node (node (lf 3959660571) (lf 1004392886386851854) (lf 3959660571) (lf 3959660571)) (lf 8707800064226900869260) (lf 1103514964915290292) (lf 1116976278524887064)) (node (node (lf 31339370061833) (lf 1044957721042681906) (lf 31339370061833) (lf 31339370061833)) (lf 679959) (lf 3375385) (lf 1015836)))) (node (node (node (node (lf 1138823) (lf 136347495383070) (lf 1138823) (lf 1138823)) (node (lf 12684976293) (lf 7674476113383164837896) (lf 12684976293) (lf 12684976293)) (lf 8120901705) (lf 3162407)) (node (node (lf 2885787659) (lf 12080627764) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573477) (lf 9002749779680795328532) (lf 134702322573477) (lf 134702322573477)) (lf 1925349) (lf 3408225)) (node (node (lf 29139004497941) (lf 136353669906516) (lf 29139004497941) (lf 29139004497941)) (node (lf 57729796874309) (lf 8707709977384637136946) (lf 57729796874309) (lf 57729796874309)) (lf 16846266603) (lf 112163273277516)) (node (node (lf 303139) (lf 122606552743972) (lf 303139) (lf 303139)) (lf 44535523155985) (lf 1121531563521933528) (lf 123155503644696))) (node (node (node (lf 2483200005) (lf 136347764326430) (lf 2483200005) (lf 2483200005)) (node (lf 1400975) (lf 936823494652919816) (lf 1400975) (lf 1400975)) (lf 680011) (lf 3326257)) (node (node (lf 9731940491) (lf 16643981366) (lf 9731940491) (lf 9731940491)) (node (lf 31339772813337) (lf 97867272749106) (lf 31339772813337) (lf 31339772813337)) (lf 7315693637) (lf 3162479)) (node (node (lf 1237015) (lf 1004392885984198664) (lf 1237015) (lf 1237015)) (node (lf 8560262138234951729288) (lf 8781695117560772362300) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1648378493627318350) (lf 756683906128085008)) (node (node (lf 15369412773) (lf 1004417077253636134) (lf 15369412773) (lf 15369412773)) (lf 123709085524113) (lf 8523849849) (lf 92367432777756))) (node (node (node (lf 2617368583) (lf 112161460944936) (lf 2617368583) (lf 2617368583)) (node (lf 92487031319405306755432466) (lf 882793497290637324) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 6241820701) (lf 3350935)) (node (node (lf 1187857) (lf 1032250) (lf 1187857) (lf 1187857)) (node (lf 68723570860085) (lf 8707709969688055742500) (lf 68723570860085) (lf 68723570860085)) (lf 7449944167) (lf 3416479)) (node (node (lf 84122774184073) (lf 1004393985764278284) (lf 84122774184073) (lf 84122774184073)) (lf 100344827939109294114897932) (lf 112434528969722038816768052) (lf 112159850332176)) (node (node (lf 31339370061863) (lf 103359663538224) (lf 31339370061863) (lf 31339370061863)) (lf 102762974726246480931749908) (lf 3195149) (lf 109959484866588))) (node (node (node (lf 92919001325703) (lf 92367433465896) (lf 92919001325703) (lf 92919001325703)) (node (lf 64324987412517) (lf 6936714440123032567822) (lf 64324987412517) (lf 64324987412517)) (lf 12986944728738600517712) (lf 3539279)) (node (node (lf 114909770817679) (lf 927853681880711244) (lf 114909770817679) (lf 114909770817679)) (node (lf 97926681115941660810297348) (lf 7674692304856976687146) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 136904835915977) (lf 112163272884252)) (node (node (lf 33537050976269) (lf 1004406080526581774) (lf 33537050976269) (lf 33537050976269)) (lf 44535523139655) (lf 8121147447) (lf 83571205455896)) (node (node (lf 92919941079177) (lf 122609505796152) (lf 92919941079177) (lf 92919941079177)) (lf 1777863) (lf 3391773) (lf 92362869375006)))) (node (node (node (node (lf 1597579) (lf 13690830878) (lf 1597579) (lf 1597579)) (node (lf 15906201741) (lf 7674512142180183867400) (lf 15906201741) (lf 15906201741)) (lf 14564368585) (lf 3326247)) (node (node (lf 9597722763) (lf 475190) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460757) (lf 846758097833033748) (lf 134702859460757) (lf 134702859460757)) (lf 1990887) (lf 3195235)) (node (node (lf 46732801187861) (lf 136354475212896) (lf 46732801187861) (lf 46732801187861)) (node (lf 99135754527527676485877828) (lf 1044938474622779448) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9224444023324234301610) (lf 16644595832)) (node (node (lf 1351843) (lf 1044957720103157796) (lf 1351843) (lf 1351843)) (lf 53331750395977) (lf 8523849851) (lf 1116976278794076184))) (node (node (node (lf 10000343173) (lf 918826688061030440) (lf 10000343173) (lf 10000343173)) (node (lf 1958031) (lf 8707709954294892953608) (lf 1958031) (lf 1958031)) (lf 1810635) (lf 3424567)) (node (node (lf 918813498284261508) (lf 8456732726) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 66524279136281) (lf 6936741473815424745508) (lf 66524279136281) (lf 66524279136281)) (lf 6778560549) (lf 3482023)) (node (node (lf 10268893331) (lf 1004400582565707784) (lf 10268893331) (lf 10268893331)) (lf 13893214411) (lf 16577896691) (lf 8264898028930557345808)) (node (node (lf 10847144912192706764834) (lf 122606955397162) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 1008921229187940496) (lf 3187075) (lf 112155286749212))) (node (node (node (lf 13355786375) (lf 113260972589096) (lf 13355786375) (lf 13355786375)) (node (lf 1089970077883973778) (lf 6936723446222775697420) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 15101305045) (lf 3260741)) (node (node (lf 26939175854089) (lf 112163608428616) (lf 26939175854089) (lf 26939175854089)) (node (lf 1423205656064114740) (lf 846767993437683750) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 16577798375) (lf 3441023)) (node (node (lf 7969714099905612644488) (lf 122604942196748) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 130306155323589) (lf 136905641320629) (lf 123154966773776)) (node (node (lf 57728185999399) (lf 116011630624816) (lf 57728185999399) (lf 57728185999399)) (lf 8117540287063797563540) (lf 3326221) (lf 112158508154908))) (node (node (node (lf 92919001391241) (lf 109963242962996) (lf 92919001391241) (lf 92919001391241)) (node (lf 64325524332597) (lf 6936777490517815869454) (lf 64325524332597) (lf 64325524332597)) (lf 8302034753247350751392) (lf 3473749)) (node (node (lf 114909770817673) (lf 13691224140) (lf 114909770817673) (lf 114909770817673)) (node (lf 117111747289221) (lf 97860293378096) (lf 117111747289221) (lf 117111747289221)) (lf 1117020816129425608) (lf 112163272884254)) (node (node (lf 10478164998020038606860) (lf 1071979316391034894) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 100949364644900102929465414) (lf 136356019716326) (lf 756688308737998872)) (node (node (lf 92919873962120) (lf 134155384815672) (lf 92919873962120) (lf 92919873962120)) (lf 1827015) (lf 3522845) (lf 1008898681950502942))))))
set_option maxRecDepth 524288 in
private def p18119 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194a166c1071476094c5268a490b5e12d4108853d079a1abc2e186c505990f361298a4d020e28ec52485af096a14aa090c1071476094c5268a490b5e12d40048a17148a0d3c09082f98b8a1ac42954121948a002450b8a4904a6293425a8107147616bc12a82110242287c0cf804b03720a54519853d0d8e0b362c4855485971374280429d8cbe1aec3634121869e00d417485af096a05dc1e782e105f22de43284009820e28ec1298a4d0422067c0238219044a28b4524819b0b5e09540dc8009143e0a54519809d85922dec5c640099462041c51d8047044a094c5268a490b5e095425a8219145a14340cd80ab128e251400483cb079e0f3452282eb06120d1429486ab0d5a16fc2e086210c5e2e3410782cb059a027404d843b0d1217342f380ed049100260838a3b044a094c5268a490b5e12d410c8a2d0a1a066c108829d0a461aac35785bf0b8618842f686c5041e156c0018009058a048214ec253149a041c51d8a490b5e12d42868a310537148c147c24504ae1ab212ac2111462131c0db8a4703e220f2083c221142e0a7414d8a1f00620a3c519810704a6293429e819d146e084410b8223036a06dc5168a490a1a025c25a820f0c4218942df85c30bd61aac360863904aa122c1a2834f148a0bac18483cb0aae0afc090448b8a4a292214ec253149a134c52284bb053a13345248221142e085c516850d03362e5214ec253149a134c52284bb05d2067c0dc82170442088c013804b145a285c5248a1f0336025c286834f079e083c17c86210d9e196a129c2530432285c10d8a49042228c414e84d3148a0dbc1a782371436040c06d8746853b285c5188297146e28cc11b82311436040c51480db03ae0aac39a42798bae095e368862e84a728b40cd84d1042228c40cf82791492143414e8a3b045a17240238b8d0372188431282a1052e16fc2e18a1f146e28cc31686ab0c72041c124825304ae091406b82ab091607c45148525148e0d1427180bf002e072a14eca2d04f22924286819b053a08842698a17148a025c1a784b71725172651684d1033e0b4c164822d1466011c14b81b884f328b4268819f044628ec13c82c914660a5c1308011037109e61128a17044628ec516819b0422172415082788b93089450b8223147628b40cd84d10422067c0dc804b04f30b7450f4211833e09945b88211167e17740dc801104f229342e482610436088c5198a2d059228ea13cc265167e067c2ee81b90096287c008827904b628ca2eec4d1149a177450b82211731177659f84cd0bba28b452486b3095609942698a4516e22e5604b834f17252cfe51b8b3f146609945ca8a4d050a2e8450f4b95967e28cc132819f1723150c12e4b3f96e22cfc1088a2d059228ec1108a17012e088c5c88a489727149435585bf0c42083a5c8ca2d0a1a2e441074b3f842e28ec59f8ba714651ad62e586b4967f2e4c0858b3e972709940cf8b9a96e71b3c30b4b7184ca067c0cd819d145a28cc51b8217147609f413f8a1f149a042c13045dd8b921774526421184ca2e4c0cf8211099a06e4111804b14762cfe5ca8a1e842309945c984d3148a0ba40cf8a490b92293425a86b30bba28b459f81b9004e011c0258a17143e025c1a78b7316fe084259fcb930b9229342ee8a2d0d66292425a826509a629140cf849916e2285c1108a3b04e60a2c5198b3f143d2dc604b834f16e20842269c19f009e134c0dc46b38b922934524850d145a177610b8b988b932924132819f09a206e40138047009e012c50b8a45143e17242868b968b93292425b834f05d2149435786b30b86172432e85dd05f2047c05a8097172d2e4e51881cd172628cc51b8ba5145a2e8c5c6461b8b86186a5d3ca37174b099c10b8a3a97332e6451d4ba38c4216fc31682448a2f14c428b8519088d2e4e5c98a1f04ca2e86085819f04b52e6e1308b9a973f09145cec6170d9e18b25cdca4d173309fc51b4b9397262e5e516821714762e5613e8a3697272e4c51b4b8d971a083450b850d044a29225c9c27d147608841118a171492025c2868211172318842df862d171f07341228a30971b025c1054b8b8c322e263688622970f138c2804253820e094a16ec177012e0b741058b8596fe193a2eacb7f0ba92e0e175804f09a60c125c0c2eb009e134c1834b7f8d9e188221fcb6d06eb185c2df86a109dd0dbe1ba843f06dd2df634985dc96f718842df864f05bd2de6365865c84c3150c1304b778d5e2dd6365861096e7175432d80b5023e0be25b8c52516df188436786aa96db066c02b81c096d71b6c3004b6987e61814366868496cf2da45b3875707261d6a5b4c75511be0e5c4714b6787420e6c47a45078a86130c2b445058a0e12542824b6588de0f0c20e840896c711bc213848096c311bc1d4833f0715277e4f089df08112d7e17583db099e0c22216c42d02c513d636b867a89e713d424384f296bb115c1e9817b16b719f436685f896b30cf41a9434386860e3a5abc12902c52d56238830f067e0e9c1c54b53861e2d4623783ad07150ec623783b108c211f25a7c151169b180436d85ee8dc3182434d86e082cf05bc16a82ce82bb059c1fd815c969714342914b4989ae143c29b4b47898613fa5a2c46d02d62d025a1c25105592d0609e8186814b02840528446967f042c12f4b3d832e06aa59dc045017d) (ReplayFast.packedGroup 6 0x5ea311c33f088d041e0838622946311bc5184a37855a0b3c31ec63d0c931b5c3244a3387820bcc1e8463b8db618ea518c429090128b618686838db61a0c1f946758d7e19d2514c06b02a128962bb82b91685059e1288166943f138c2814a1b822e0b6c0be4a1780d60532209c413074a11da2e4c3c30b91182e32c860a88ff11841da847e8c7f1b3431f45f38d9a17ca4a3c57d0af612a2362c6cb0d8919f609d89468c0319f43004947882a119c0b88639030d0f861e1846307c125161e183e087bb0bec1ee483d87860f723a3c10b04b51b560be86c9895e17c217cc16b02720be40c34639969a053a048c1390c71023e047800d01211b1e26e86c38982140a359c06b06411ac62af856309511a9608c85db8782176a304c2510c12059c34d864c8cfb1b6c34a467b8ae61662329c46f0ca517b620883c10bd9198606c817a8ca7108422f84808ca305c42d0846d027a094416786490dae180c0c3464f8dae1b5231cc46d02e2061a310c3250c2f19ec36b86648c23094416745f78d9a19f22f6c3d5029e17ae33d86d70be1176e1ea85878cfa1b342fc817c89d31a6c30444af8dae17da17cc17d0527180436d85f484f31594130c4210b2909561868320835700ec0d5422388c60bec1ef4211895e161c2774065834213a4032412189821402083c6d10c5e091a027c04f0012088c512404f809e28cc0048a25032e041c5148231047a08ec5168a4b1436175c31286cb0c220982083c04f146600245128211024228b40048a25020e17143068a1b0d9e08fc13c8a4a824308e452584db04aa0482130c211020f00245128197034e06a4013803b006e00cc25c84bd148a287c50b8a49149a0d9c5af404f801228940cb8a371462078c130804f0c1a1b3c30b829314520be45168237020e286a17cc29314520984027860d0d9e28dc0048a251462078c13c85c505f10a4e130804f0c1a1b3c3108009144a065c118823d0476176c5164257848606b612b860e809f013c51d8a370012289451881e3035a0a4a027ca370012289451881e304f6013a2c9c42f02c50a4e0048a25032e06a40d384bd0b262932148c5450b2906b60048a25032e0a4c1488a4d143e12f401b81ac84c328dc0048a2505020a0c50f82611499179e1a7852484c3069413045dd899e15aa13cc50f04f1176e5258a1b0baf143c2e6404f801228940cb804e8b8b015c0cb85d70382121c24781a90b8a17322ebc1970c2e186436786d10c1a188c0d484890b99013e0d48557034e12e4526804f14910a6635d865284c3042c14c82608b9b026c107427989b609e22e5c5ad05bd172622f83e08b8b2dfc30645c38d2619822e0cb730c1916fe1ae8369088d0bde17483cf05ed166e30782570489164e0048a25004e00ec01b8a45143e0f6c0858132809f13240048a25004e00ec01b8033148a287c50b82eb07b6013a2abc197097a0a240d44529812a036c05842cd883e1022111ca3103c628da108c269146d019603281ca841301345af4009946200241048223147606bc0fc8a47042228b40e6819f0a52285c1128a490a1a12b414d82450b5e18b452685bf0c420b345c88a328a5328c40048211145a073404b8ba304120844516819b041e143c11e8a4a844700241048211145a066c0e68a31044608845248a170a1a025c10786210b7e18b412380db0476286a246c5cb0d91122e12286310b86163435284ee879b164c1fc859a85c31b2c3524209842228a4516819b0012073451b848d041228cc15581bf0c32170431182cd842228b40cd8b8d079a0b2404b8a3b0442285a13cc19b0c2e18840e08007041d08262468211145228b40cd8009039a0824525850f04f2070400382cc84f300240e68255973e28c2104c211145a066c12a8b8d04f208242454279833e00240d78211145a066c12a825b0216287c0e68a31041e14345248223044a28ec50b803102ee0b8412182790161124636885d685c328c406d82e0891b28a424784db14960954245c211145a066c107809b05c10f361088a2d03362e3410782c90a1a28ec1118a488613189430d8b6c85f3292c170c23f14350b3610782558c4216fc3168b8f0011094e2d582de842f036c1214211842200240d782171476086c52485ad1129041e02b8107038104860cc81c100ae08dc50d410789b608e452540b58d961aba04ecb9d0495013e1b38308801328dc0838a3b04a629340048a170242013c244848d09762914269821b145a025c10786210b7e193c05a8a1f052a16ac04e40b5942e28ec526821102ee16ac170404f820e28ec1298a4d0b5604842668009142e041c51d8253149a08440cf809d009e06e410d8295145a287c0cd809702ee00c4170864f0ca2194c2df85c30b8a188436285db041e02d424883450ab20f2c1e78a4502470bac184404f8012285c0838a3b04a62934108804f0096291450f8177079e0b8432885c30d8a16242ad409d9466067409081071476084410d809d1459048609084d3009e0bac51881071476094c5268a490b5e095425a8009142e0844166834506120f2c0918295146614f42ac86c30d8a17042e1862f0ca20b84057824882470f2c52685af096a287c0bb803105c21ed432885c30bda1b1409182c50ab50b3609084d3020e28ec1298a4d149216bc25a8009142e08441668a33052a287c0bb82e105f2)) (q (ReplayFast.packedGroup 6 0x9ac54a4307872a0e7c4714043865a13140218306984b0f9c1f884770c02061a611c043098a0cb41824c218552042c1314c1f801e00740974c1d801a006409741d583aa076c5604c1b86ca0eea60cc58d14d12fc616a85da886b0ea423e418397e2180a0bcc179086a060a60bc049055f027c05f419d814602fa0ccc199033a0aba21bc6070cea181423680c9061a1a1421b8380976f180c057845b176d305620d814e9827107c1114c11808a01241ef4c0f8d321afa328c2d70ca130365ca82ce97b72f6c17a4c0b881611443018b6b095e13d434a817b07a60d2c23b46a78ba21a9a604c0a3180f00f405f4bb1823e2ab2320cbb10c822eea1dac461076929460578a508c730464208816b0c7128b609e8a2c8ee716dc3b94c05827604e43d24c0391de16dc4764c018ece16dc3b24bff884a0edc2424be982d6199a1dac3b509052ec609e8a24967f046c5f4464189d219021c1c38303091b6634586d88c7304f431c8b3e91a30c345d848cf91a223742dd88ce91a316dc2de88d0914b04240a1489d913a16ec4524bfd827218e4333404d809a048a5d8c06b1761137e27084df08112fee1c5823f07112fe617983d28ec31dac2dd876097d311545f44bf7827618f6128857916e218f41564b89971218ba5fac16f17e7117416c817e97cf045c5f34bf1895e05fa5f7c11908ae16ac17c413580d2052a098c135002204c25f4c13b0aa62fa2330c13902d6104408c84570d9a0f5433c868116d617fc330818497db1a242fa4b8d81922e325f5c4af02f90e0e5d4838297d30adc2f64be7856e053a5a0c2c5168118ee31d85ee97cb0bbc2234be3889611da27dc4fb07992f8628a84a897bf13f42cc4bdd819206125edc6630c292f66179811f0d35286e08f8a1a97af05ac0c34313862610225aec45316b22d741e84a5785e6295a5eac5a10d112f4e2b68553023e0b6c5564bd18bea2dac3378bbd977a06125e7c5410ad52f361878388979705ac0be4bc9867a1a22181c04906052f1e203816086ff0c341bf4bc58c0211da5e1c07f02b9059603f8164978313ec25445078546141c1544bbf880e05925dec3f107012eee0b88b3e8d6f107435b4bb980ba08025dbc4af02f52ed62308b62887302bc21c462185e6114c31083d2976701241824bb1827203240a686738be619ca5d2c30d01922e9433946cd8d9a0f525d2c659064518d608d86cd07cb115408d855307a90c9620c854907ca0bc41928ba50641002e0058634975f13f427d8304975b02245d5c01902592ea633a8606866f1aec19b443988b612bc335817b08720d4a2f5c5eb02952e9e01f80888d3f127c2b446178c2e0f42339c6050ce61a7a5d2c3f10b1605425d0c13b057e05425cdc04306052e36149818496bb19b433f4a1b88a60bcc5c683d28db7152429085b08ae30cfc1c4456d8ae212642b646d7884e121212bc25716791b4621c83808d9f131418246cd8bd60532365c45f083a11f21bfc33d06fd1afe2288ba08d7b20f44a2812b06091aee202859886670c3c19946b788be1202356c03f00860f7a354c05f08111a9617e883c8d3f11a45cd45db88ae176a17cc46d05f10b7622b86a48337066c16e469b87822d72146c45d14350a2e145828c8827119c20941ab897e06aa2e6c1990b9906262368188837b06640de41c1833207020e1c199038506fe0cc81be841f066c107420b8336082a106c19b04190bd617482f48353065c0d4438188d20e021eac3c107a90f461e083d087af0f041eb418588da06120c5c46d031516d623585b4870711a41c1437f88d20dfa0d3c197034d1a2e34d868a8bfb1a6c2fe45cf8d96173a321c6cb0c851a3e368868e8c1f1b44307469d8da21ab2336c6bf0cd917a635f85e88d0b1b3434246878dae1a1a335c6d70cd51a2636d86888c8f1b6c32346578cae1af2349c6570d51198e32b86628bc71a4c2f145d18d261742322c6bb0c89124e36784928d231b3c35b45e18d9e1782249c69d09251a3e34f849288771a4421d468d8d1a10ea345c68f08751a26344843a8d0f1a2c21d43f38d0e0fca342c68507e5061e23681869743105423bc46708ed0f7620f846307b911fe237847e8e8f06943a345d78336175a1a1c471068506e60cf81b886030bac180430785d60c1a2a3c3c70a8d04461e48110839706840e5448388de120a240c46f090111f6237847c87cb0f0c1f243df87860f7a1f1c3c307c50c0e1758302860b0bac182438b88e20e2a242c46f09090c4e1768312871b11c41c6438988e20e221c7c471071d098e0d2826284bf069412f425b834a096a12ec1a504b90ec621283b09737061421c8380973304ec1584b9788e20c3c204428d850a0a345654b958c92180a5c9c3270811197629280b5816a19725c8c45d02de0b640be4b7b8aa62dea5c7c4c70a052e3630b831e96f7117416d85da8dab1b540a5466788da04e40c346598d9a199a2ffc6590bfd2dc62d1816687a70f041e94aa1815e05fa532caa114ca05dc5844a4588b629125afc42f0b292d0e2cc84e10811176e08f85da8b8f047c0be400b80161a4c2e34b4180d2054259fc46d168119be36d866e82a7137429c414b82a60fac0a54a4d8782103c08f855108ae0f521eec3c307b9088e1e1822287f70fec2038594949712840124a4995d20d3452f4a47825604940124a45815e) (ReplayFast.packedGroup 6 0x88c06b80d500a202a2111cac70486001c551422181c6306c4ce421d89b6070207bc0f904090336005806112aa03344d0846f01ee080410281a1038e00f44c780f9032a056c11382a9054613242a18263003a008c05f81538a5a12a207bc997133e09944cc8153028a163407b82c682a7267c23883ff08de0fd44c78195017a03f407c899d067224dc18e885510a60e5442840cd8a420334171899a81ef09143228632819b0b4c1154061801625544cb8061042a033410f899f132e085410e89a1048a18c417084ad133611bc07b84ef0b5a04562dd892081ef11c426a84d70a72268a066c0cd08e208dc4b780ed02a6268a076c4db00ae02a65cf81c080c3002c4aa8997043e26840518061015103361188992818703e40ff40a98472268a030c4710a1608c44c984db0a6a1ae4348861b0c5a0704123805100ae035c06a896e801706bc005821b043230bc03080a9018608e44b540c392d2142c061823112ad030e2388863100a136c29a86b90d22186c31681c1037e091c06680ec815306bc0058219185e17a4238846f10ba1ffc11b82310472253c4ab896b019203340654061835e11bc425800b185e086410d8953035e018405489330186035c07b894f00a608c411c895712d6032e26d8aa681871cdc06f8237129d02a623880ff0e6e04544a780a9186d01862388849088210f44b283710445002e4a981af00162564061806705c625840658113052a056c4ae806105921fdc3bc8139082a05342f884af0f5e05ac228817a8197002c061895912a611bc065819501ae03cc4ad894f01362b1c121848f0a1e18c44b5861b16da08f44ab40cb835e254c00580c3087a25441328471088211bc0a2818d0196259411083bb077a0cac1b9422192be11c423783bb077a0d141af8315065e258c4b3803909620bd432f86450b1a0b1a065c74108e211bc433839d10bd030e171800b12b206bc4b080c301960a544ae82c91099032e4af893308060fd44a8816305d1030e061896d0b562582061c9611266256420183f5052e0a840b1895f12ba25440a482c90ef101864b0895908de11344ae400b92a606bc23782250442002c06189dd00c20f9c06589d3089b0b2442543e788de1ffc238885d01f21cfc0648973013e30da030c2250186279c11089dd0016254c0d7847100c20f9c14b80cb13d603e42d788030e86032443043e793ba11c44e982c9022a212439b80fd017a278c111c395108d032e49e89e713ba100c1fa8295052e26144f589d502c616bc1744061818608840058953035e11c44b980f1013e035402c80610196088c227884e844724f44ee840307ea088c16485b913a60a544ea8163130a0ba60a4877c80c325cc04f80f1035e06d43748061017d031e34a86e68187254c06180c705d206bc37d86e90e5a11c409e818b0c0e2dac33a869500c20f9c42f4061817a01821f3c7310e7230d4226833d08ee0f9c1c0473181fa03c44bc839510ad1ba623888630e8a03f405e80f10dd2216a396c4710ff61cc407e80bd01e21ba43fc46fb88e21cd442080fd017a03c441f86e9872a25e2174c1af08de219a063c0c3035e031c1748171089e062430184af0bd211bc4358bf30f6117a62dc8870889f2114076c46f10da11c4431839d08060fd45dd860716d617a434a80ed00ce1b9c432844f082a2d5c3bf444f88de21b42388863073a11dc22788768dcf102c5f142e9835e213c0d7846f109606bc111c5b91099031e0d780ca8187002c0d780c3018e032e23787ff01962012063c47108de03240638862822b11c43fb80c91091032e2dc8802818f21742dc88608187089406140c59746083a061c09b158e090c247850d0a1e18c430d8b6d185901862dc8742801708841128953035e30c442c800b127601844b880df138a273420183f5031a058c15089cf0b5e1d0a030c9c5139a11c420183f501e2027c06a8061134a270c0b182a1052a273c4e085af0556210a005c859028a06bc132847101f2056c4e186fb0172002c61b8970801711c400580c30e62032c39d40c388e2030c06287fa801711c4237800b018e038c1de89c8818f11bc3a2873f048618c432185bb058d002e4c1847107ea088c06387310dd21cec39686e70e7a033408a811d0016090a063c47101c6272419589c705d200e4063885e8df703e415789710df627240718c348df711bc23883ba818f032406386fb0f461ff412281150015216642c8c33130530de02c80d4986b11c4237873f0e760e5439c4c3388de065406b80f901fa02f4078893b139225c4029802b049a18c42e78073062a0c645c189c690b308844e28225139a06bc238846f054206544e780fd017a16bc4e4886b10c20e5442c4c31937e30be10c895a985b284411e89ba9857026c563495392a608841734c298066069a0f5c1eb13f227540f38998984f10bc2cc49e584fa0a0456d41eb984e27940f58996984f078c0f8899e914b10ac217808c82af055c4524bf7805a2cf25cecb770a492b3604b8acc96270cac5c14acd8a1e2b1e1238b89041d2a9e1238aa3973a070254ac487091e149238ac2b717ed11fe214818f08fd1c4e38a87130049097e2a1825e873f0e7c5538acd04ea2c4a1ccc49f0aba2d1a157c03d01de0aba183c30711be0e6447a451d8986137428e8b470aba12a21cfc39f15460a04563439f84d2))) (q (q (ReplayFast.packedGroup 6 0x3140eb81ef03e202a410d82e30cbe073409288a103920b240e14125852a002c06281d703de07c4054821b05c6197c00581cd0392070c1648124838724fc4f781c31351072649d89a51396070e11d8600824b002c15d846f11b623343c685b90252112a062c0a9044a086c00582e30cbe09944df895b012e049414a82a113a627ac164820b018a189a092c0a9044a256c10d89bf13aa002c171865f04ca11bc4c2819b02ee0b244e98395052e27ac09287c70fd61fd42dc844a824b16244ea40a980160b8c32f826508de049414b82a1015227544f389d3130a070c4df8c3102ee072415e87c30b761f2a0e4c7c7055608c44d341c38a1a0b2410686270532172a054c125052e100c22282a10222002c171865f036e06d40cf80a903860b7c11682eb00160734238846f0392005c05c809f016e072c1dd84e3048607c4505897b141216b407184bc848727b412189c3059223520e4c1cd03920094280805d07fd0b7e11880a88387002c0db8125054202a41fa843d07be07340e1805d0d3e072a0e1c00b036e02a40e68b8707fd02a600582e3036e049415082df033213c431c865f039a070c10c80a9059609020e1c64507ce1104237843d01960dcc1a781770fb21f742dd87e0833306640eb81d9128106664d581ef1271049600582e3036e067c2218401087a0fd40cc8395107a25142a382eb025204940e183cb05bd0f9e4fd81d713750f2e0e68443088208c411e822d0a3e181c25484e307fd0b7e0e68639079626ac0ec82df12810f2e0e681ef03ae24e416fc32d0a09070e1fa843d107a0bac20084430a8e25141e582e30016197c13289d513d6279c4e985af096a14f42ac86c1091a2dcc32a82df059226fc10a8213046212a452389a709aa014415581c285632dbc5a5419980160b8c0db865f0d2219d41f384770016112c0cc846f119e23620ccc9fb05c60b9c26a892b08de066441785bb106d06662bc85a313fe12d4171800b027a2eec302860b0be618fc37182ad056206642da824f0a7a076428582a71282148c089815b0d56052c3788492889711c4232846f057a23644968837124a244c48e83779776168c2bc8171027a112c20583c106ed1a46238846508de24bc4ea89eb13ce16bc2c4847711b224b441b8925122624745dd85a30af205c409e844b08160dde30186050d0e1a141bb8c248ceb073428086390a420ffa1f3c6750b5e27ec0f881d707ce138c4dd467593fe113c0f884e307cd197e0e689dd13e607c40f781d71402250c2ab89b28c8b27d40eb89b48c7318e44d581db13f118e60eb81f1137118ce15d8638839312840e480248c0f00f402e8087039602dc52546018442171412085e989c6072a2e2c05d00b209022d5c5ab13aa265c0e889a68b5716ac4c981e3135516ae0eb81cf1331155e271852180ba072a289c50d041d144633386010d7d13c64c381d7130112f623787610ed112ae50681f113f911de23788bd116a16ec45f444f93fe075c4de43ff889e0ffc4a4444f83e607bc4fc444d8a16149220ac37916910ffe0f881f312810f9e50585af141d0dc6164819a863b24cc4a6893b01b6175c129cb89049105d60ba81d7048716b44fd41758b5a279a065c95f03ae255a062c29904a5018606c805300dd013637085b480170b8c00580ab009a08a40d7824300c20b8c00580ab009a08a40d789c5012e24c4065822d0a4211941b8831d0a920a8422e898902ea031428885130db216c21b8c2e3140a002c055804d045206bc200846f07ea0c742ca89f30b1221a42dc887480c3002c171804d015608a40d780cb04ca018412182d9063b0b8c00580ab009a08a40d78870848711bc3db87b10b721ed2030c061053218cc12240cb84ca27744df80970196274c164820b170a0182065c9dd052a0a5c4c289eb02ee16ac3da406188de212c42785b905bd01360058265009a06bc11b8231047201844cb8973134e0dc44f4404d8016099402680cb132e0c7461440cb84ca018611b82310472032c0308245132618c45ba8c288197268c4bf8c29035a085a030c2450c622dd430d8c2905d225ba026c2e30016086c11b8231047201344ee824313cd0136026897d142226ec06d80570195013612286310c3621c42d6806112ee0ba40264395887a0fd414a829712890dc661485c105d1090e2d688708447015410e400b85c6002a0d3c0df048502a6238809f034d018611c8a02809b08c44d9400b84ca018400580a9009a09120d3c0ef186d033626b84f0809b065c318862d16ea2dfc0d581a70352000c01680370956122425984bd0972033410f820f138e260c4e7836707b60132066c0cd141502a6005806104ca088c054859b034d02a625e896d0966259c25f8963005a00dc49980a912a1088e132859b0351002e030800b04ca256c4ee8371045626fc111860d16e62dfc1ca89e9047a08fc4d385c512e50e5628785d7041e25cc003823b043a269a1b8c95b00c2099410f89e7097206a418ec60d16e608dc118823912e6269c4f482e980ae0872111c19707fe100420183f50356069c2ab89df006e27ac1b38209130903364a5898d1426281c054c3db00850186005895500c2033405489a304420b8c115422189ba11c428a853881532654238846f0a1e0b8c1158997015225bc04d8ac701ae0882054c50f08e2027c11d899309b6) (ReplayFast.packedGroup 6 0x99c1378ace8ad715bc0e1856a8e6f0254059473580ae07021d3c11705f10cce1d383328e630f0c39842c9972e0b24398c3c70add1cb65528aa905122a42383c16f17e11c1608c82f88d4b158421086a487cf10341f3443d81de10f228ec1a30a3910de1cd84368df7103450d46cd881a2f6235dc4110d990a5e14b85430add0e761fb86ba818f0e74063839d03151b8637087a08de3304c47946e98afa1662371c8970b722252370c5b90f351b663cd85b90f391b4648885b9121d12ae19f84aa87c310841f0418b8cde2dac064818b03120fc436846cf8272062a227c3c517c910b60ad8202834b0694227407980f210b2360c33f07191ae61ce88ae8c4711c431142ff85fe0f7a359c36506ba0e2234fc0df15011a4619f83a7179919d619e80c917790fe61fc8bbe8cbf04641ea465581560e02322c11302f518e625c81a88c3f195c30f4381820204140608391070118d60ec822286430c341c983208997132c264883c8c4f04f4341462182722d3c0c243ef87de061230bcb9505a1181e09c813d0f11180660880be86ff0e4c1bf42fd85fa090a2eec3df0bba25122eac0c9067a2f440bf45cb85e6103c22983d08603132c180447d884a11f22d5cb830b560c122e4c39716b116ee593834f14d913c620e85c888cb13c423288948b5b109418783ad066916ae265822a8b4b0e84359446d822605da225c5f707a10fb6236833d01920e5c225818507da1626343860288fb0eb423e457f82362ab22b4c33d08690546103822880db01b40a84287964a0a1c56744f188ca154448c44a7892a13c2105c4a7094a0bbc10544ff89be13fa2acc2310401155e342868c8097012c0dc4555865e14122a7cc210549151e29f856b092a15fa218c32b0d5a0c121abc19f034608a21aac35508620d5a2a0c1af045109c6581827115fd14f610281ff09c62d1a29dc1af045d14a619486ce8a3f146c29844f1893a14c2272c5410b49125e2a085a5092e2f3a26ac059010d12f62d0859f11ad128e24c84a30a61100e236840289570c441c742c988e20c3c1644493836e06bc5dc8088891b1c34387802488ef0e341c7830f077d11962a6854f111d113e0cf82a285730ae415f82c310f10ae63c082b90f0d112e19e80c9030a2ea41c04447835e07fa222c2ed078a1022088c13f0221110e1fc8bc688830f3c54f412386720cd42628122887b016401e808a886b0f042298686863f185c18f440382e22f521ffc2a90546150c13143f58e0a1c1c01243e788a62fe21f2c45b15410f2e2088634872b04ec5f3437788362d021b9c40d0c410a1614289e486e3106c5d0431d88a22f2a16fc4610869055e02d815685bb10441f241ab832e06aa0bbc41d02ed0b360c886b685930f0c166429985520a8c2a185688487107422f883c841b0b8c173420b8b4a111a0f5c5ff030107a620685da839305bc09241c388420f7a0dbc1af040906662158bde82ef117c1ef417589f22f02092c41105b9032e48f89270b7224a2062c23d040502c60fd85568153250c0f2899a801710041fa80a90b3203140cf840107ea02a400581cd0886110406584e3046208f40e5801b0162089428f86b10b2902c605880cb0016073427181cb00ba08ec11e823105c6197c06280a904ca10041fa81250b2a0a5c150817503de08320bac9ed13860dc44c3412592be07bc49940b18196002c0e684e30396017400d823b047a08c4171865f018a06dc0cf80a908020fd449e89bf13d225cc04d85d70c4a18a43628b7d024a08944ad80d9005202c40bb898505421652092c58104ca110c22089e70a3e1ac425489eb0a7616bc25a85548197032c4d389d500160494171865f018a02a4238840108de0fd417385950aca0a5c150804313a60aac0cc8175038603fc1de417593aa0314054840107ea165414b89d30556002c171865f0156089461881750592228a0ccc0cb134e275406280a908020fd42ca829713a60aac00581250aca010c15082e30cbe0cbc0e1822502ea06620e1c9e313c22614220843d12b60db40bb834b0f7d032e005812505c6197c06281b5015207342208401087a0fd40e4821b044a088430085c501960b9c2ca80f30aca0a84045804309e20cbc322836d02ee070c1a587da8393002c171865f07ce16b420083f5015216542b28198838726dc0eb89f6833311c4232846f11aa24ac419890f124222e41bb8918824b06644ea893d03ba269a062c00b039a0312054c00b039a02a4062c1eb0b56138c29080c5024a265c0f4893c824b07bc0f18936818b27544cc81e5128102a600581cd036a02a410d8225018a04944e1895f012e070c31c83ff00ba072c27284ab0a1e083c5bf862d0492036c11d89748387270c04b822113fa143c1078b7f0c5a092406b80db01ca03a44ba894113ee01640cdc32f0115049606280a9044a086c00582e30cbe07340f881ef03ae04940e4820b0486049406280a9044a002c27880cb001603140cc82e30cbe02a411281f1024a073410d81ef03ae0724132820b033605dc16481c3072a0a5c22780430c8a0f3c3e082bd0fcd090e110823b0c02083618e8934841718e44b3898b047608f40bb803112f612ac29485d50bad072649d89a50aae272a092c00b018a075c0f781f10152086c171865f052a049415e800b039a11bc0e481c305922272092c2950016)) (q (ReplayFast.packedGroup 6 0x5ac5fe431b87d228da029c053063601cc35384f286770d842944337898a2eca03ac4d903be10fa015c149005601d2199c4db06f2034429b86570bc901c6029802f096e0c641e780e100e10c4633185d300e90c3e26c8374861710ac19b42fb861e0f9a0f5c30d067a19545ac414b80fe0402084c11907a5013e45c8109009e22dc22588b8809f0bec23088ab0f8a07ac3c3814b116204641e088b908ba013c18588bb08d6167c5ff86d7114e0ebc1f388af0cf20cf43ee8688861f19e4337837e8617064c02742fb91720bec22588b685f7013c178c427032612020a5c04f02960b260c986b6829722e4084c8b30b7222ea027c70d0e1e1d340a58391009e1b2c4598645074a0e8c35c830b114e22ac19f830f0d220bec20f8c1308c60dac199833506da132428a84dd0d5a016404f84a9091a291c29f81090591013e02787c503d61e1c4588457023210441ea86810bfe22e45c8889e84df115c32f414b82961f140f587870e9a227c0b782f104de0cec45783b10622229c035835308f6203c09c8bdd086e2e94310857309d616142cc88b686a71f140b7804f03d61e1c35b88b1024a0b4c173433b87520c46027874d03d61e1c3e286cb1162198440742f18f8a227c0b781eb0f0e1d3445582f10bea2dac333880e85e31f1405787ea84df07ac3c384190762229a12ac56507c1052e0a5880e830b005c05f414b82961f120bdc6bf0d2a2dac5f4404f8f8a07ac3c3874d0a92203c09c816b0b16013c03588a704aa22cc22886bf0d2a1a5c5b584af0cd62f740c288af018203645aa833902f605fc45588b10226107c1f182f1117216bc1aa42558e9a07ac3c3804f00d6229c033858b101e15243e387c502d607ac3c380af04aa22c408c84110d360ce417885f50b5a19d445742558f8a02bc22d816b03d61e1c09c824309e20bc40898439148a180c2fd8255030a19b445780c106a60cec5a9404f8b161f14407816b03d61e1c09c85490e9a1694458804f1156116c0578311048613c417881130872291430186650be217ec12a8185029a19b445780c108320d4c13788a706762d42188c7c50b16203c0a5c16b03d61e1c28888b2809f1d34407858b0b4a22c40f58787027215243e283dd114e1064027814d022613c40a588b30cb2303a027c74d101e162c2d288b10a920f743e2816b03d61e1c09c85ef0be62dac34c8bdd030a1afc45780c111662d841d484f106222e9c02745a58f8a05ac0f587870272115c08c8411029a17bc2f885f316d612bc27a869917ba0ce452283d30d7e22bc05588ab05e222cc19f846107520db22c5c7c5101e05ac0f58787027215243a6858b0b4a22c408c8411029a17bc2f88b6b095e061406e83388b4b1d342a4839106161b2c459458b8f8a05ac0f58787027201ac07380e1114e061430184af067222c418583dd116622ac3ec84f08673115c08c817a864b13f419c430b874a0e8c3a1414b8a9207ac3c383dd08c60f8445388b700d6052a137c1eb0f0e0c2c18788a70832169212ac5fb0cda17e432c81eb0f0e1f1413788ab07ba229c20c806b07360952137c45b015e17220a5c3250226052c0a6858b04dd1d0e45583dd114d194e5b58bd68c8b1f9c1d288a6831f063c17b444b8b6e22ea0f5c8bb117207ac2db88b683d7112c3a688bb0f8222cc45c859f0f8a11740c884290fc211ac32988b10ed212141e08461115602bc0f588a7075a22bc19e843b0bfe191423fc15d08860cbc61341eb88961d343e287c111661da423088ab015e064432988b111721f8420682f3041a07aa1b9c3cd16be13ac1b941eb8f8a117443c87430aa6047c0f583d0889722ec3e088b31172167c3e2845d032210a43f0846b08fe22ac166848517fe22c41d788a7078222bc20682f3041a0cf443c868d0aa6112a3f5cbf511711f9e1d186b916aa22aa3f0c7c50fbb05ac40747d9822629123e0c7c1117517560b580af072e17523e3c3b111551f0e348823f16a91f062dc88b8867310ac19c404b89a2012a14ac2950e8d1dfe26d850f0efd1efe5b98b7f16da123c2e6437586ea0702310c16b01921882396c4c10a610dae23182fb06d50dce22183f90226019c1b940a1814202fa038c6630ba601c2354c1410d51119623289271126154c48b467b886e13ac33d428b80d210445a78090850f1cb4145828685130a24561427384e609a213bc27704da0a0c5624277959609dc5884383861a0e6c06483828b8f115c2e3415182de0b645fa82d10156054236dc22d0db60a9a3dbc5a105b205bc167414f82760afc0a747b589820f32184c3090b990a7625d829c879f0d2418c82f485ef10a4242429d879e0bdc14e855a80c701940e5806308111ec655a81cf15651ebe00b800f010d1e8e5828ad1039e2b8a3c6c78d006e00ec555478d952600e456846298136175c06885e30c511dfe0e08007041d1df660b82af06691de620c8a288ed3064451845eb8bd60f9a33ac66f16d605ac33a44cf899e2eca1a0c341071d07ae0f5868082bf096c3a3810d02bd1d862a98bb08e8b21bc2de88708e871f1416d88788e7f16f43f7473d8b7a16dc491473b808206e626381b887930f241e181328e73150c12e43f182e204f40c2404b8542012a191ca4d023e1a042ff817884df10641f88147064509a61348ac9163209ec58a426984de2b6c1348b2484df) (ReplayFast.packedGroup 6 0x245425e818d01ae11ac47c845b0d321b5c17383af009e241c09e833d05c6223c2a2863d16e20acc12882b50c9a2dcc345862d049a27420c2c3210fc900360068184874f0eb42424321923219941c188f90582116c464879510520b6404883a70c06223c25783e506421d72160c16b02de204a09ac2c102690ed623b83ba87070e0c2d2866487071e54346882b070619941da875d0d1a118424183a9176a0ec421b88e68d1b0e0c3328bb50d191a6e2bd856e8d331a3448c44379212105c48e43838cca064c3ae891907621a34325882911921e54472891b120e04e420c8091086e16cc0b883828d1b245c2db891a8ccb199448a45c9822e172233ac18d041919ce0ca82e680fb01f40ff466b871e0052334c52d042a08b2333c361045d199648d85b9123105462d0815087eb045c1fa44178736105a31dca250c7615820b2c22f0452132c28f4137826e0594438466382ee0d84365465f839e2b820dcc0470371194e0c68bc28ad303e41734053805e014a229c63515b909f617682ef0712005213bc0fd05cd09c609c826f0ca619e20d2c45304ed004e0098021025e0692135c4690ad1099e1358267153909ae138826784ce09f41358b0084cf2a7c1338a9a8637045c18d4659885e251c2ca465788a20e9a32ac5a302e23034048461782e2185c5dd416182c204fc1ff43e390e61954438414190ce0f8c4384079828201e2231c463084220f224fc49f168919562db886e87c716e443942a785c60a9a182c30507c5151612e87390a8a2d7a325c42705bd1916098810b054918ae5ad83e68c4312dc01a82f4866b10ac19a410781be041c04d46098ace25120b3c64702cd179e52185a9147d17760068baa86ff045c160837e8b9704dc0b244d38096134a2d7c40b16f5154602783c7856e0f1a262c651009d0b0e161811b0aa22aa2261c4c5098620f22cec2d5074d15861618c14861f015c1874537883a1772287c56109e1134e26984d10ad513563048b44836706cc114822b0a5e02fa0f0ca2f03c22c221e3c25116210f161958b9a8667142c2f342898b52148a142c1db050906fe0eb82ab09b606fa143c0f309a90a1626c8734850713741e383c509822f8213fc0dd066509ee26d82e90c3e14da13bc40d146509ce143827b050a2a4c1418aac84d309cc13b826884e709cc144427b850e0a1413d827f152d141e30d86ae893706ac23c8b2a812f143c04b82231716083a199c057012a0cca085c10b025d0a762a685ca807300e414e403b8076126a030c02900c1053e20d814e863f114c18f43f588320fd20a5c18d029504262088108879f12dc1e7426f882209ba252c4630d49127e14983e4892b15f42718c2688f7125424f857d09f211ec2b7420b88a2082a24dc4bf17b606aa23cc4b91679026e04d8512886b2cfc02742ff88c60bfa219c4b917ed0d4e0d7850286370b541288171027a0adc1d3835308660c6a20fc1af0a0d100e20783c108d20c342d743f5873623421dbc19317fd0c860c9820c831305ac0c442cd8cca0c8200ac0150e21070e23181c2802b0054166871e872f064c1da42cd8e4216dc391428b82720a2a00ac015003f1c7400f8722851309a4166828904ed0b36134827f04ed082e5e28bd6803f16e43904015802a06443b48461003e1c2c38b86ff0ca20834384401f802a1c64234833d003e188437c816f086a180c3818bbb009d007e166871a802b100c09687010e32100c10586ef067a0d1400a812d004604bc2378469003e0f0422983b703261bd405f86e502de04641cb80af148a29542fa84790d12167420f43b78416114c1e0871908061bbc19e8469002a008c00f801b0dae1bd41fa816f0232168416c843b0d1a17fc2fb83e507ce1b941db86fc8417100c10586fe88071c6424d840287a30e4c1e8449b825a1294310849b0de512962d086ef09370cf40b884690122180c21a871a87db04e41f644038e32082c2018171002a008c00f801b0dda1c5c09c8bdd025a1bdc301871305b2117408c8bea880700542528023003e126c00d820b0dda1c5c20186b7025e1bdc298871305b2046409285a91519082e230846f078a008c00f81730415100e0c986ea87a311641e082f3081a100c334867906a216a41e846218b461684392412d85d600540118177025a090a2d6c5650b5914ee171853a8b5b108c2d645fd83fa1cea2f8c16b176e2f5a2f5c50b0972148c5bb8bf68b0b04e42c245e58cae18aa199c50b06650a5e26882968bab15241b945d39446076455e45ad82520f8a12ac12904a9105e035841702722e942c685ac8b93106450b45af8d0619e42e545ad81920e6c18681390ce61de22c4c1710b120fc22d2c4610ed1162e1d7818e8b0b10640358ba48a7f06840cf8200863f10341798393061a0c7a092c16b024914463658243098a0ca4281431d82d60c74149818689d30cbc1df42b38b4615e40b386490dba16d432684e90c9618fc128813d07e218f415982b505d110fe09e843e889f115422744eb8d920532246c03f175911165bb81aa82cb06340b2412d8aca04b20a1c01b0046050c222447b88421662227c40d07a9112e08d85ea887f09440b882d7146d10e622e82db074d107e00f802302e6113a1f4c16b16f50f4e5b8816f05aa19342fe85c686ff01a436a4375969a02421b6c4570e090dae22d85d486a7)))) (q (q (q (ReplayFast.packedGroup 6 0x24c0f9c7ef05ce064c3f485b90fe103ee12980fa812700040238219012602fc04f824083cb07cc0ec8ae6835b075c51a411583de2b82065c0cb0e7a045449541a98eca1d7c2de8762834f28ac5208a27048a18c4316861b16fe1dfa049c001008e024c05f8017019a07342f440fb809207bc5918af30bae2a02068c1ef0d3d03360668a3d03de2c7a066c1f303e228d2049c001008e02fc00e80930f6600040d787b9048a013c31687a70fe21f3412d8b7f0b46185c1288513162d01265158a3f0136286201bca3515022c840838af28003000401b8ac10c9a2b7c0e88b02806f00041158231006e2af401dc1d7159500de0f1865e805b00b451181f315a900b60f381e5147900ae2e981e5039e289a001c0f9156900060008b0d005628bc0018b07005a18f40d3402d96162c342858ac1045e0abc53e82ff15be00b45848c2303f62c141a48856805b2c2c58684b909ae00ec582802d0d4608440668b0f062a133a016cb0b0972183c34e8479051200dc1048a9e800708bc0158001145e00f45858b0d0a162b0411580a301f602fc25c834506c214942228b04800308bc115802d000602f4397800115a6038c11b8a76800300b4001822f017a1cbc11580011666038c11b8a8a800300b4001822f017a1cbc3d9822b005601241a2863d0d821f8c0cb84b9089a1aac3578b7316ea11e4000821d01a229e40718ae481a307ec06841979662038c54440d18972113435782e101a2038c1cd80cd150d03465978337163901261a28a23147628fc52085b5144e02f439780e304662862001c02b045e08ac0018a230ad23022001c003045e00162b4822f007a0672001c02d005628ec51f8a41000a28640718379048e18c43168b750bc211e4000800301a10016015802d147628fc52080050c56289a01dc3170075001625c850b032e136c2da859b069211e40d48a390002001401b821d143a1864104869d0d1e290c2a58522805b08bc024834506c206b459c8ad9165a12e40d586150d6a1a4c54a802d166e13bc2c68b22835b08bc0248361068a06b456b8ad10a160a3e25b8257851e14920d6c049045e0d841a2802b045610cc11b81ad09162a2412b8ae8835b16b40d68b35164212cc19b41ad897206b43578b7503562ca419b8b1a891706b435586af16e62dd40d5847915c6000410e4433947e28e422281ac805b0cec0168b2c809300ac117804901fa03ec5104049805608ac11780a3017e009c01e80491446166c24d442589ae136c573433789ae122a12bcb2b05d217040d5402d8b3606aa015c02b005a095a0d3ca7d0d821092016c02d005608bc0d38b3301d602f439741a7845e00ac0168345017a1cbc0758ad3034e2cc2016c02d0056095e586834515822c2c0d3c50b09722e74219402d805608bc1b08345005a2ce456c8b2d0866183430a8b730d6a2a540d38aeb0c56095c54541a780aa0702016c22b005a2b5c568850b096e149435586b516e618dc31a81a7157a08cc53b402d845600b424d860d0c2a183c5b986b50c5e18d40d384bf035a08cc57441ad89721132015c02b00ce08143d9402b845e06b43108055045e1a345838ac116162c3421985eb0c2616a42e185d1161e0f3c582833704120c5454f802b16051a3602a868d16722ccc56c80eb005a10cc30985c30ba20f3c0398b2d062a0cda346c6350c322dcc307862d048e03ac56984331661188634686208d3303ac06f8a848d1b1ecc033822b046607fa335c0f105cd06b6335833b045606b45608b0d005a126c3068b7305d208dc53e41ad8d1a18f434c8a8b15b2069c01681ad09351a6631a861916e6183c3168433034e29da346cb3915ae18d401685c109351a2e5cf86348cd718f4310c6210c9b08c4115463d846e08aa315c233045512fe5418a8b151212fc226462195be2af45748a79086606b40d3428996162c34587850b0511095e06f84bf005a095a07ac05901e9187e19785928b6b073c25c844d0d561abc5b98b75043a000423c45ad80ba07ec0cd459786522e0a0cdc03d01f6066a01dc349007506fe5b981be81eb03d4045459389ba07f45c7442586f21f8a1d3c425074d02961e180a48b0b047c1f34571822604641f0818488ef046423b45678b3e168446d40d9945e036453e453589b6070430f853488af115c22d88f886a304641a84423869e1882084c45702110f3e01783ce824f108c093433b80920cea0f5c39303d510fe2d0843e89330e6c2c244438f1609443c0430588be1074117822b01461802052c0a50c010bfe1bc827a85fb159c17e415f82560bfa0aec2ed05de19aa040c15d085e097439c815f0e8e126404083e1060905762178565025209542d6815d088615c2297c5650a5d161e2ca83cd0afa140a093c12705fd14be1fd852e89871af426183cc8a5f159429745719846165a297c255025216b42c98c230799132e1e184cb0a2d0e2e1c5801486a3115c1a8449f815e1b32234c469179112160b5816f102d0dee1bd85b488ef02bc3158178888311045824437823e04643c043bb846207fa1c1c3a90ae10d462c383e68643169c1a841538a5e054a189cb550a6104fe00c813f06250a4e1498b448583073c5694185830a1f92159c1af0a7606760ce822a830b0e0c47c82c1030a1d7441488c912320b6424f804e830b061448d82c1070620a446489190b72) (ReplayFast.packedGroup 6 0x73400b82eb0676010c1ad83c3084202d41228289032a18c4317819700ee056c30d869d004a0f8454a858f0a3a1cd41c68977027d02d617381950a5e078a00bc02f0006032c17380f90456080400282370b0200040e680b5048a005c0ca863102b62dd40e1878d030a126c08f8a92802f09140ca8631028a2dd43218017058e2b2a05ac22b039a2b0453e8b05035618345b982e9068500be07a80bd01ea0d140658003040607fc02382e7039a08640d780ef016a0654017833b03c60154144824501d618c43178b310c361a7454a81c083c72c0c0278545070500be1a284fd039a00bc1de81e3070e0822017c345039a08fc01740b5816a2c2c577822314f902d602a82450c6218bc30d869d0382123c54a80b480e30af403840f58006032c0ff804704062ebc10c82e70002073412b80d701fa03c40d780f5049200dc0f886310c5a186c5bf804900aa06f415581070e720a5412e857b04c206143b0847884af000c06581ff008e080c5d7821909fa073405f83bf013e03d415e8288800b07f400241f1849a18c4316861b16fe012402a81c1023a123c05acafb016a2a220f1cb0b15de07c4111823f14f900be02a81e30d16065459c8b2d1666051401783cf06320c42111c50d0f7e0c243558a9484131a2c59c8b2d15fa12dc286825683e32c2c5828aef161a12dc28682230a0e14920f1cb0b160e2c1457784b7079e143432e407196162c1c582807114f9041e53f8b17020e2bc20f0c219055e01d20eec4b109dd027604e8a150c6a29ca0edca6f14e2293c60c81ad895a0c3a08ec1c1090e123c14d40f5961628bc53e8aef160e2c143df865b079d01d603a82450c6218b430d8b7f01ea1efc5448a870a26136400381c081eb2be41428a7a81df28bc51f8a2b048a18c4316862f0c362dfc34e80490a26027c00380bf03820d1454a40df862e2c1a05ac0df185501d65858adf16122c0c53e8aef095a01d2001c003028100ee0a482f88007000c56f803b010f2b9c0f88ae080770454255803b00062b7c574800105ce021c1168a5f046e29e404a80db016a2bb42d489210eca11440c680ff0f3620cc57282f9069a15c447f40b58bfa012c2b28a990086061408e8ae3096e0d3c05985d90bbe2de435a842306660c542c98aea810f01044d989af0432077456e8087041206b453c8aed013616a425a82b08077000c57481150a0a0cb457184b7062a26cc4d78adf15c2078c55e8041098e0b2c0f08aeb14be0ccc05a84228007000c219803983b6075c58f4003822a00ec00181d701ea2c8401c822d14d20b9c11b8a8101b60a2407f8b1d04fe08e4591403993e216042fe800b04ca131c02080ef05ce021c0d68195164a10bc297815b0b52161c0218aa5062a00e458d40f58bfa002c2638041059615544f88b2103c22c8c58e822d14d208dc13f8a8080072c2c08a803b0002000c1168a6308820b9c11b8a7d01ea03fc583827f068708e458640f593b217f40058041010e03d40d6834281eb1d9405780dd11fe03d458344418596155411b8b0d160e09fc53e40039616276408a803b0bfa002c263804104320784001858115de14344ec800b04ca0b9c04381ad161e16a425a820914fa173431281950d8a14bc0ad855b00861102104c09f00b210f415787c301a906b62c7859103590786282850105ce0cc426f80f9010d07460e88ac0835b2e4c1044115835a04520ecc1e103b6076451e41dd81f22aca08acadf022a289a077c0d7043203bc5798a8104a6026a0d6c1dd03b206b20eeca2f03ba2c0a255c03b15be2af40f18ae08077074401d8ac083a307440e78b0283a700ac0e98ac080e7015403940f58082187c19783bd011603d425544bd84221264057828886930d2424c44b9884210ac5c044b38b3210ac047449991f623fc2dc8900891716e43cb447b8db21e5a23cc6e311210c961ce832480eb163403a444d8bae29da222c44d14810d261a48b31088a29c2226ca2b0bae2862222c34b16550d262dd834d069229aa1dcc3b916ce2c1a0efcb091606077c11e8ade83a7074c51740d981b2298a219cb090737077c581438385562c021a1c5a9161d03160fb80c4862f038453e42df810a0652026c19f034608aa000c0010a661fbc3f8804f0f9a1e9c25e8579009a2eea130c55d04c1002616f800883cf079c0e781db15a9079e55e81e715cd0bfe53c81cf14ed0b2e26382ca85e311ec1e642df81d60394536427594ee29fc13a8a74857b1a6451d80e31431005e0d586391655000600b800104220af43d98b0305ce06443b682bb009d0af60d78b0305ce1ee40c8876d056e013a00bc017057a084423083b10c96169417884270faa1f8c3b6872f0f4e032420c8139093219ec36742bd802e1fb439f87e9076216943ea876d057a1f8c17381930e5e105c3d342bd87060fdc16f42898ece1d942dc875e802f005c1168207009e1fc43d387cd0b46185a12dc6511195091e1168231040501ce014807284671fb43f781598b6e1fc2043c05b010e0564173421d842a251a108c7f10fd216e43f74009942a03a400440938126285406d8a188127037c0728a4e802f024c2b48211012600040238219017e0abc3978017048207dc3d987af009e01940e587a70686139c3f18c2701921fb415e8a808423024c0008219055e02c412042098116023c21786a88127)) (q (ReplayFast.packedGroup 6 0x1540c68027006600c4021832d011a2a4c13c85dc80a70004004801f043e01cc0a0802900a60cbc1ac83bd0d86138411b838e80a70504029828901d2015a039c0010982147c004401589420054348850280b303a406d8a8480ab014c3d1834b006a012e11b8057049218bc248873705fd00ae5318a7314be00a40768a4e8053298c52f81cf14b9007e0ff802b02810026039800100120104065819f0052090402c804b05ce03cc0d782f100de15ec02a8083003e054a041c2df077d0156065800900e6010401480010482016402582e701e601bc2bd81af05e2067c13e815300a901be6138199011101560008073099a00a4065800900960f340d78731044a090417380f3073a073402c8531094614642b78389084203542cc801d014e100412f851707b212f402a404b80e6000401480cb044a05041e6804b010e084202aca6314e6297c534809d14ce06fc350402980e600040048041019613340cf81fd0bfa089417382410282016414380f3011613dc197827d005212f429686b10cb100a65318a5f03ae29a2004c0090146080c0a0400980e603140e6800901ae0904335809b035e025c0418479049a00a4318861b0b9e027c5758b2300aa06f415b806e8013000406580c509fa01cc1128009077e14b41de847106c60d7c0d781b105ce0734266819f051211e400b8385010608440ca842f019a058c1ef83fb0cca0a5c08f826701ca294a066c42f0792055420489470b1e008c2318132818b04540a0400980120a2204bcadf15de2c34517809714c5001e02080068147076456f81d90145030e07f82e6816b29cc53085d7149d028e0f28a26813f2b34229409d94e629ac537842518320772043c09d007300e4043409d95be0e6c5324009801228bc53180e7160d026e531809d14bd01ce03982290136030c173409b845201cc0008241013e032c0ff820105ce00f42e284fd09f20354044842f02b6301c296836506d20d9c359827d07be10141fe81850b2a15242728623004305a40b98021021e1ac404ac47904220e7c2ed81e908ea23a2049c5190769020e0d38a2e80f313243da4073828208a40158079045200ac02685c5033601ca03cc0f90f622ac2039c2410b8a027c21e80d506620c9c348877c80af074456f4053960e0b04572404d83ce2b7c0ea8b088057074c0158ade808f23ac47685bd11d100be0178037024a122c3ce4037906a16e4416402f906604943cd400180a60002001c9211066195c3cd40018196015c001807303ee07e4000822d05ce03f419280f1031a0f340e6804701ae013c0d784790e7202f42d5802f009a00dc08382b7088501ce11681410002000c06b82e701f203c407e823d001a17a402880fb00e32c345778a7d160e0de4314400581ee0b9a000c003000208c41164001800600140008235045607e4062406184d20a9423c4005800600040d08231045607e40fb82e7047606540ae814501960f34613839d085e1344203857b128e058c1a082a10ade0a241ed830b077a01c40024049984e0652000c00305ce08ec0ca80010196050424a8521001b03345848b0303ea28ba000c057043202ac000800309c6131c0dc8141016217a428085030a5e003403c8289030a0d14089804b02f2012425780d10d2e2c2c53e8b0f01c216a4373892080af08ac029c231000500b60168ac1145e07b45844049947e01242f38b6f014501365178a7d16062c14584858d00a500ee15e80df145d00be51782530091001e4528598800b28ec50c8a2b147a111452085e50829000e00181cd000a2ba456f80cb0b02001c5738201007608b452f823714f200bc10b403b95ce12b41008ae115be073401d400780060b9c0028ae915be00040e680070156018402381fd144e015c060809f01e202fc10c834515ba1434026875f0e6611440b581830311015e0e6805680c3000c002800701960b9c570858115be073455e81ff01f209140ca8631028a056c32182c705022a62017c4ad0c6218bc170869d09e613bc18a802f1529001e5748adf14be08bc4d689b1000207340fe8a2715c2039412686310c5e173c248869d000e29241a7802f15ca0ca45714007805202cc051800702da026422e85a700de10ec0a485ff02f900ee10c803b047e0cdc5754057843200ea026c0eb15ca0cec1478ae280772b7c56e8a791746026a017c345069e2e0c5714005800a08b411c8005045e000c065803b03fa0f34268802f05ce03fc1168237010601340ae805706de12e410e859880af2e0c1a4403b800a08b411b8003005e035c002822d0002073411c8073013a092c04986310c5a015c07680950c36173c2f08a4116722c8c08e8061019e117401d407381ae08b44ed89d7161628bc5818a6314fa0d0c04a805505d2142c30e827b0a6a17442f1837d0b6601cc03080cf0832051c5b48be88147149c244852a812728643458a8a805f000c0658005045e08b40e6809303fa08dc1e6802f03b6013c14480db15020aac29d873914fd024e002822d046e01d600b8288805f07345858b03161229f42c681ac802f024c06c40058006073406582e7005e03e400281fd073a0f340f084d1002e027c02c81af01aa065419f8bfb085a309c1b081c30d35005e001802f000a07f410c81cd00e90016017803d0006032c17380f90456028c1008005068a13f427c8237009a) (ReplayFast.packedGroup 6 0x1e642c5892708ca23ac0d280370cf100e611980030592061400a82d305c611940928830806f159c486803711a500a6012801511f9000e00a80030ec50056012803b076e0b240c28039002a10a42c580291256153448088ef063e160c27684030b9621ca00ac0390f3a08cc01d82c9030a005401283b70072240422b803d053a19fc33686790cde0bcc2a6819302320b8c2b68131155e0c0c5cd810503d60ebc014403d876e23ba00ac03900760b240c287a105c615b400a889a807308cc01d82c9030a00941db85750b6e00f4214818f0b1600e44768391121e0c34171889508ca1bec20184ed026d00f62db879b00760b2417181310ada16dc0c282c3112900ee0018c0080570cf41e8400380560094169803b007a000c0248185078201340c8805105c615b42b380530096089c181848508ca2aec55c83e513220d1c5f6404b80a600f401d804905c60144057804d03220614012856d009616a452d405380920b4c028804d032200ec1d3883106d62432028c03b004a23f2026c049030a009401e803b05c604c42b6804d05ca1e6408c8a8f14a216a41138a8c809b06143c9888708220fa4410404b8ada296c52c85530602295c440404980761fb201ec03b004a0b4c3f98185007a064448182f705c6226441b80af06d605ac3668913075a23c201ec03b0fe6009416982e3030a1e7c48188990232104405781790bf217cc1ca88bc80770614207803b007a0b8c2db883500870fa444b403d82b200ee3f782d305c6061401e80af007500f60128039120900ee1918894807316dc47f403782de11a2012c5a5072e0092016c02d0f31009e0138830804b1184012842705ca1202017c7650e9210e4399402588c200941d482e509050096012802f0f3100ce21b82b9155100c60c585f4805f0094016c79b0b6e1e72015c2e50d6d0096012890d004a08cc1d8876305c623ac41883f5112500960128029921e16dc48840259802009420b8027906a16dc41940258762300a001c4550005007e3568c13003e0222010c8d5106623fc48788ed1232168c0b8840d05e609ac166401f80b6017c5b2401b882204640a64019865611b200ac131058500360b883ec8013104408c84eb1721001e2bb8b98800b0e0408086710cee0304343860b07dd000e22c88f88003002411d80cb0012000402e8005000e000c0e584e7184e12ca000c005000e00040068015002d00360038005000600343a04015844a00b40a04005800e002400a839d000201e40fb81c7038a073400181a105ce08f4118815d045200f4037857b128e0d040ca808502ba054c2d58005048a0ee200ac007040a00040018289044a005a003c009000602c4003803b0511001e00480010982001c00a80b100060a2400b8365012614c200ac5e90036138c09084c10a0610ac0d08515050608844a38062800f0024118800903f208a4065800903f6000c00084fd051200ec1b283be800700040018007044a035c00480bd0176087c05b80cb0282128c25381cb00ca0064028805d005a130428180210856098c0b9827700e20cd409180a909960f640304007804a05740018009034200041188229099a00540658141003e017405880070a5a251a00fc103001a0ecc50f4015801208c400182e7031a009406b8015093a14240e5805d0282013c1088499003e2c0c15d847a803f09243168b7f016a111405681ef041e2bca00ac001001208c400a8228800b18c43168b7516fe00140d58b2d1506175c57a400595b2113455f40038002000c10f8025044a02f40e680d701960014173872d09fa03f42848519071a007c5838a8518562bda012c23d0011000e0048003046208a2001c04f035e052c23c8211000600dc21c80328043145405e872c803f0c1c47488fb0726242a00ac4cd0a61002601080150196009c00080090a2a01e400f82e704060f3429f818d01fe152401289470b3210840c2802f0421008600a802700020b9c01080f90055008600a80270002002411c851509ba14e406984c1045207f408183ab0a61005606580270002002428a807905ce08fc11c8021045200c410183cd0a620a242a0801505e20d8c1af853916aa00a42b5857b009100ce328878a806307f403a40218002009c0108225040100860008027005600841b284e880430004004851509ba14e401380cb005607f427e8221007a0b9c11f802500620d9c1ae8bfb07ee10141fe805f0b2a02242a4815b0386061405c84e5004216fa018c0790a6100ae11281fe804f009c11f8008804f05040158027001100ae00080090a2a130426e86c7062614e200fc2e701e6080a00ac01f00b20052013c03903bd009617682ef0715007e00f8a4e802b29f406e8b0680130004004821b002a080400a804d0281007e53180e314d9005600480010436000426080090a36068c00f821f002a08dc0ae8073019613f427c8175128e0984012807f00f60614108802f0a92191413982a908f10096004823702ba000428d81a30196251c173802506b20ef41c783f70b2a1ac42a1802900560a2401384788053056c246402784ce036c13a40258002032c13082e7001208dc0ae851b03461994109867300fa01dc5af815b004a15243588543012a05a40884015803e014c06180530002002400f821f00e6050401480cb0a36068c2608015128e0d1406b82e70096))) (q (q (ReplayFast.packedGroup 6 0x2640a68035063202cc2ec8b7904de12ec17a405d833a08ba02dc8d70b72235202bc2e308e6015a02cc24f054d015e16c800080ab13e4178405385c6153a026c2e307fd012621883c4800f0afc003404585c61502009c2e30025010e2bd8260807b0b8c154403985c60a9201bc2e3054500ce17182b280630b8c20f402f8afa2d0a015c2e3053100a622f8536804b0b8c0da82a9008a08a2010c41b058a01b200ac5b911ad00362b184fa800b15340194003804a0b4c0018005001a0b9436b86b70722061422b801505c60084014816b006200ac1d7892b12220bcc1e0833d0f3a0dcc2a481a50cf219fc234866d064100ae0068025000a0b9400a82e300421adc0c2802900561034021402b82d61dac24f889a80530b4c0128003000a0034172801505c6008435b81850782115c36b88391016047c1f386790d0217fc40d85a102de11a40c08827015e0ebc3b340218d6e06142068823120a0fa44454015800a00f41718025001a0b9435b8185000a0b4c00a88350ece0dac48883a711dd005641189050eb22384445816b074e0fa42e388f707d62e32006c7f1000b000c00a802905c600bc36b86b7030a012402680050b3e00dc1d7800d111a231c08f8021009d00360b583c108b600ac234800d10f500de00a82e3005200bc35b8185009a00dc3a4811f07ce013c33c864716e21d42010c02107cd003633c8584800b0b4c00a8029000600bc35b818500920134018816b0dae0e44171845b006e00340128053075e0012010c1670cf1001623588d5121e008401c85a3067a0c3403380ab000900e6179840d00721e6a029c74b023e1d3c1f386790c8e2dc43a9404d802a01240b58003005e1adc0c283c10dae0b4c171802908b600dc0068755075e014c2cf887f11c6047c2a9804c80a70034476404d88d217d433c86d300b60602024c003005e1adc0c283c10dae0054171802908b60034235881d009a0ebc4198807104a047c19e83e7009219e2017c0370322064c394801505c6064c01b802e809b00dc399403986e615245ae890e806305ac1a84029806e00542358003004a00c401c80290eae064c16486d7030a0ebc1e0840d11fe221447a811f0aa60c34227804f00a619e2014c015007205ac018803708d6000c01282d30052061422b83c1081a015436b88ff0b3e1d5c1d788c3009e013447a40558322064c1b6872680a715e4313404d8af204f418683f30d0a155c30586df06f60fc201bc01500060b4c01b804d015e0e84029816b07ca17e42fd85f70cda0b8c17286b7030a11dc0d285d505e61b340d283550b521e12029c037009a005417286b7030a0b8c403811f009e0f9c33c864716e22052026c037002a009416982e50d6e0614206803905c6015c0b588890b8e0a4c4564039804a207a01bc01505a600c40578037001a207201bc45b007100c6006802511bd0056006846b0006009400a80370dae1adc1c8818507821f6c01887d5081a1db43978373075e15240d286790f4e013c3f18579145900c60128003002a00dc3ed86b7030a0f0436b846b082201343f782e30f4e04e439783af0f72046c16e86790fc60c3401882fa809b00343ea4037802a064c39740318b661a0a00ac00d00060b4c17286d70d6e0e440c28031006e00542cf82e30faa1db41b98549034a19e432387a70f72013c02687cc802b00dc018800305ca1adc0c286d70722003416987d70ee21eac1b98549034a19e432382e3002a1f443dd8171059e09443e4404d82e21842018c2e50d6e0614006803105c61e9c09c87d500d60f2c3dc4031806e000c1728b6308921adc0c2800d05a61f5c3d5806b02720b8c3e887bb0caa046c225826d0d7500360068031009a015402c859f00061adc0c283c1004a115c1d386d7076e109c16987330eae1d6c394816b08fe11a402981130bea19e436987490302154c02dc5b1069e0f5a02cc03100b50156018800d076e0644394404d80620edc3974031809a00c405782e500aa1174006846b05a600e405780030d6e06141e083a70dae117416988250eea0cf423f811300b100c600182e50dae0e441d3804d00aa1174006802505a6207c3c888f502d611fc089803102f90156026802505a601741d3805511fd017600681910f35013623587ef0b3e00dc22c804d0d6e06141e083a70f4e1f8c19e80c9009e16243e6405388fe0a7c1e68595065e0fe2026c00d03221db2006c04d00a60b9435b8185082200341db873300ba05ac5bd874880b70edc3b24053801a0b9435b8185074e014c22d846b05a602bc0268039104a0cf402d404d801a0b9435b818505c6013202ec3b70e66003400182d300520db40c2405b85a60f0408c805982f217d4024c04910290156487836b106500361db872f0006014c17283a716c611243f7859f0f4e1f8c00687cc80a7014c23e845f00a9014e01b83b70006009402980550d9600a41c8881f0eae23d4442816b031617d4146405787d2221202ac185006e0094169836d103d014e01288fe8093168402440518fbe22b4444871511890136027889500970f4c46a404982de1a2201dc7ef0eda10d43dc4037804a1f6a014c565005200da01cc16b02fe17d45b58b45009d00de2b28427004a117c26140298d96090c19483cc802b167c2d187d0800700a41198003059206141e0802508ae0edc00a803905c6) (ReplayFast.packedGroup 6 0x543658011001e012c015c12b00121b2c20e83c3035e000c237800f07620bf402b802b0485004622f841d035e000c02681770c12004402b8529009206da015c1af092613fc0ab853c804b0f0c0d78037009a304c08684ff0925005620e80030322005200fc009000a0004001820d0322004c0128427001a013c00e8c1d183e007c0148ba7007e0ec40198b3b0a62146c02240298abe109c0d7800308de06dc0ff858f0462050c022822b02a62cea00ec427009e003400181af006e013412c801d0022008c2548215008a08ac0a980be804b00240008003000a08340c88185002e044c00f8549007211540408c0500be011c2f6867916d602443d482bf0f49007e0d78645004a00fc1dd4019983a00240d780190c8a0eec0124017835e01340158031003a00442ac81b2800b000400182e7000a007c0c880350f721d243c0845d10f60b6400b811305f2201a00bc04300021b2c004800305ce064409680550a1e05dc00b80290006198c1ab86690951005e16c800309fa0cac101823b002e02ac5fa85f516d6024440340358002000c17380050322109c010803501160b6c21c8551102900d63d384c50f99007e000800305ce06440c2801f008200ea010c25d0e720a4200fc5530076022c16d843903922cfc40640058002002400182e70322001401a86cb10f61ee43c0802705b2117417c811300420ec400f40358002000c17381910466009c21c802c80532e0c00740058002000c1738191026215b40c280290f72001401e4029826215b40c280590aa61f343b682d70afd0086007845f083a000c237802909e205dc25184971626165c0528246803f117c20e8003005213c40bb83990a8e0d7c1b0801f048d003e22f841d000600840078034809f13e437440418f020214403402188be000c23783050042059201ec783010a202201cc027010a00b2017c00303220b9a00cc009035e00f401c8041174e006408540018422001c000401b8452054c6034019801206bc02983dd094600ca00ac12902c100260048871009e002400c88010e820f8c213801508de006c09d808500b606141fd83cd078600bc288405b8a92000c3308bd708720614301845f0aca010c25786491076134c0a8401b801201dc00c81910ef500660048140802b1ecc004c077002a0644031808d0012006402d883300d204e45f486050be6006c0c2807d00ce01b444a405b8e661d4c3a7806b0c6601fa00cc027011201ea004c07700c600540468191003201c40348087010a061403e804f00d2002402d40718e6610e4042818500fa1d2200cc02700f605ac03480710032234a046c19100061e6c045c45d009e1dd40b5813d17ae180c25786490c9e1e2c16c85a10ca22e445fa87b705a21e0408980ab049e081c36d408982d601c44934087902a0066027800985b205bc22e800302760aec0048185146a1b543658019011d02165f78270802b018c00389210003013c00a82d900020b8c44886511059020e00082d90029018e03b8211032208cc3b687ef0e5e013c15d80630af21f343d3843f051601fc3dc40638fa61eb4031828b00fd02063b9876e80ff061403ec56504f20f342be851080f730043b14079800e084203bc07300ee0844003892080ef084417382e3000e01d6027889104b620b2039c00305cd01c609c8377169a061a00ac015119501be44188f30e2a22a2036c11706ea04d2035c76b0e9e1cac38a874a80cf1d4c3c7887d1146045c09a85ef16d62d1440c405b82d6016c43d4065836a003c001841d08be057c01a40638f5a1ef432887ca80bf1f3c3e885b70fa5016e22e82db06fd01660c2813117a5015e1af8666808f10441ea40358c020592010c0a10995001e023800711aa0054003c035000e008402f80570a5e15140b786e3009e0b545dd84d500ca180c2d1876b095e0f94482405780be008402d805f004200d42b28279008615cc02981af0c0e11cc02786e102822eec15d86050cfa18fc08980590559008623982d900020b8c010805e800f001c02b88d480c304e42e44057802a001e030805f00ae001c01a84510dc60b540278bbb027a13545b5831d0b461a5408984130de101860308057806a11cc02580ca800f001c2398288800f11cc065800700ae06340318035024e0b9c37182d301022354032c05f031a11cc0278251027a2adc18e82b50226194c0a040638b72015c46b80618b421b8c02f84d5009d015e01a800708e6095433a81a8800f001c02f805711aa015c02dc4510dc61674370405780421e2c21c887a808f11cc06540218b72013c3288896800f017c02d88d500b600d423986070096013c5dd86050be618fc493879b06e2053c0038067022606ec60980470042111c3a2404b80160f0c21084a50aca0f741e6804307f6137c1a98052806b061401a805700c2047c027813d0096237416a831c80c320cc02bc035030a102c2a983e90e0e205201ac6e300ae016c01a81850816031c368804f027a082c1d183a511fe1f0c476405b8b7211cc171800105b2235a02bc81500ae20ca020c041007e00f201ac05b030a05bc01a8061112e16bc49540618dc60f4c027405f906a16e44194035830a11cc171800105b220cc02f80351255017e3cd86750ec900d62d1816f08160f0422884670232024409c817b0c06181460584af09ea1a1c2f983390212)) (q (ReplayFast.packedGroup 3 0x7e00080cb03220832000c001112a005400f80730322109c00880030002008401787771022206416a83c6805f00540398191002200040b586070062061c30186050be600cc08b80610be200bc02883b100de2302019c649002a01cc0c8801100021e243c78b710f41007e00d8011002a000444a801f0eee204441b8819022e04ec31d401f8c0e00c45eb86050be600cc08b80610be2158400f40338f121e7c320878e80631cac3a7831b0ea500be5eb86050be61dac3d0811700c217c447983b11209007e48183b111e1006e01780158002248400080070fdd004600087ee800b146c00d40018002002400281af003e) (q (ReplayFast.packedGroup 2 0x60058015001200040d780050096003a002c0150012002c000801b001a109c02781af05c6004c00e8019183a307c2af8029174e00fc1d8812f00ba008c002853080170024000801f00220b8c0058185002e00642a4807b004e1984016400b803e032c0048001035e002c20e845f0056003c03286090049) (ReplayFast.packedGroup 1 0x400180051242001400082e3000601d2002c001000601e2000c00105ce064c003892100020b9c0c980830009001e003800583e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18119 : (runProg 6 (evenMask 217) (s18119,get4 s18119 0) p18119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [15, 57] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6367 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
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
  intro h16 h56 h64 h78 h86 h87 h92 h95 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u96 (R u87 (R u86 Z1229 86) 87) 96)
  have u31 := (R u95 Z1572 95)
  have u93 := (R u96 (R u95 (R u87 Z1600 87) 95) 96)
  have u91 := (R u96 (R u95 (R u87 Z1603 87) 95) 96)
  have u79 := (R u96 (R u95 (R u87 Z1606 87) 95) 96)
  have u127 := (R u96 (R u95 (R u87 Z1607 87) 95) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s18119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5204 u56 56) u79 79) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z6584,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u107 Z2236 107),Z3460⟩,⟨⟨Z185,Z5622,Z185,Z185⟩,⟨Z1321,(R Z7128 u92 92),Z1321,Z1321⟩,(R Z2484 u128 128),Z3715⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5834 u56 56) u120 120) u127 127),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1778,(R Z7634 u88 88),Z1778,Z1778⟩,(R Z2676 u120 120),(R Z4232 u79 79)⟩,⟨⟨Z696,Z6180,Z696,Z696⟩,Z2018,Z3052,(R (R Z4987 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5289 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1138 86),(R Z6770 u16 16),(R u86 Z1138 86),(R u86 Z1138 86)⟩,(R u107 Z2271 107),Z3517⟩,⟨⟨(R u65 Z225 65),(R (R Z5660 u91 91) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1353,(R Z7233 u88 88),Z1353,Z1353⟩,(R u113 Z2513 113),Z3793⟩,⟨⟨Z483,(R (R (R Z5864 u56 56) u120 120) u126 126),Z483,Z483⟩,⟨Z1859,(R Z7737 u92 92),Z1859,Z1859⟩,Z2734,(R (R (R Z4716 u56 56) u120 120) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6336,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2062,(R u45 Z3115 45),(R (R Z5056 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5356 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z6853,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u109 Z2319 109),Z3578⟩,⟨⟨Z300,(R (R Z5723 u93 93) u126 126),Z300,Z300⟩,⟨Z1427,(R Z7425 u88 88),Z1427,Z1427⟩,(R u113 Z2549 113),Z3842⟩,⟨⟨(R u107 Z547 107),(R Z5992 u92 92),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u109 Z1930 109),(R u113 Z2924 113),(R (R Z4795 u56 56) u120 120)⟩,⟨⟨(R Z959 u23 23),Z6408,(R Z959 u23 23),(R Z959 u23 23)⟩,(R u45 (R u43 Z2103 43) 45),Z3320,(R (R Z5132 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5401 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1305 u93 93),Z6962,(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u109 Z2357 109),Z3639⟩,⟨⟨Z360,(R Z5795 u127 127),Z360,Z360⟩,⟨(R (R Z1545 u22 22) u32 32),(R Z7522 u92 92),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,(R u113 Z2604 113),Z3885⟩,⟨⟨(R Z614 u92 92),Z6068,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1982,Z2986,(R Z4896 u126 126)⟩,⟨⟨Z999,(R Z6468 u88 88),Z999,Z999⟩,Z2204,Z3382,(R (R Z5171 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5244 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1062,Z6656,Z1062,Z1062⟩,(R u107 Z2241 107),Z3465⟩,⟨⟨Z189,(R Z5630 u126 126),Z189,Z189⟩,⟨Z1325,Z7141,Z1325,Z1325⟩,(R u49 Z2491 49),Z3733⟩,⟨⟨(R u65 Z434 65),(R Z5841 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1782,(R Z7655 u88 88),Z1782,Z1782⟩,Z2681,Z4440⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z6200,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,Z2043,(R u64 Z3065 64),(R (R Z5000 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5299 u56 56) u79 79) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u86 Z1142 86) u88 88),Z6800,(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,(R u107 Z2275 107),Z3524⟩,⟨⟨(R u65 Z232 65),(R (R Z5678 u91 91) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1359 u92 92),(R Z7255 u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2521 113),Z3800⟩,⟨⟨Z501,(R (R (R Z5870 u56 56) u120 120) u127 127),Z501,Z501⟩,⟨Z1875,Z7777,Z1875,Z1875⟩,(R Z2759 u22 22),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨(R Z905 u22 22),Z6360,(R Z905 u22 22),(R Z905 u22 22)⟩,Z2077,(R u64 Z3169 64),(R (R Z5070 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5366 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1225 u22 22) u23 23) u32 32) u56 56),Z6870,(R (R (R (R Z1225 u22 22) u23 23) u32 32) u56 56),(R (R (R (R Z1225 u22 22) u23 23) u32 32) u56 56)⟩,Z2329,Z3591⟩,⟨⟨Z309,(R (R (R Z5739 u56 56) u93 93) u120 120),Z309,Z309⟩,⟨Z1471,Z7442,Z1471,Z1471⟩,(R u113 Z2553 113),Z3849⟩,⟨⟨Z579,Z6012,Z579,Z579⟩,Z1955,Z2946,(R (R Z4834 u56 56) u120 120)⟩,⟨⟨(R u87 Z981 87),Z6428,(R u87 Z981 87),(R u87 Z981 87)⟩,(R u109 (R u107 Z2141 107) 109),Z3326,(R (R (R Z5136 u78 78) u91 91) u126 126)⟩⟩,⟨⟨⟨Z158,Z5409,Z158,Z158⟩,⟨Z1309,(R Z6992 u92 92),Z1309,Z1309⟩,(R u45 (R u43 Z2393 43) 45),Z3671⟩,⟨⟨Z369,(R (R Z5807 u56 56) u120 120),Z369,Z369⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7535,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2617 113),Z3987⟩,⟨⟨Z618,Z6088,Z618,Z618⟩,Z1989,(R Z2993 u126 126),(R Z4901 u126 126)⟩,⟨⟨Z1003,(R Z6484 u88 88),Z1003,Z1003⟩,(R u43 Z2213 43),Z3395,(R (R (R Z5183 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5256 u79 79) u91 91) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1067 u22 22),Z6692,(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R u43 Z2246 43),Z3491⟩,⟨⟨Z193,(R (R Z5643 u56 56) u120 120),Z193,Z193⟩,⟨Z1339,(R Z7192 u92 92),Z1339,Z1339⟩,(R u49 Z2499 49),Z3741⟩,⟨⟨Z455,(R (R (R Z5849 u56 56) u120 120) u127 127),Z455,Z455⟩,⟨(R u107 Z1828 107),(R Z7688 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2699 49),(R (R (R Z4540 u56 56) u93 93) u120 120)⟩,⟨⟨(R u96 Z822 96),(R Z6287 u16 16),(R u96 Z822 96),(R u96 Z822 96)⟩,Z2049,Z3092,(R (R Z5032 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5307 u56 56) u79 79) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u95 (R u87 Z1185 87) 95),(R Z6823 u88 88),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,(R u45 Z2299 45),Z3547⟩,⟨⟨(R Z268 u22 22),(R (R (R Z5694 u56 56) u91 91) u120 120),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1385 u31 31),(R Z7298 u16 16),(R Z1385 u31 31),(R Z1385 u31 31)⟩,(R u49 Z2525 49),Z3814⟩,⟨⟨(R Z508 u78 78),Z5918,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1883,Z7783,Z1883,Z1883⟩,(R (R Z2781 u120 120) u126 126),(R Z4768 u79 79)⟩,⟨⟨(R u86 Z921 86),Z6367,(R u86 Z921 86),(R u86 Z921 86)⟩,Z2086,Z3183,(R Z5083 u78 78)⟩⟩,⟨⟨⟨Z88,Z5382,Z88,Z88⟩,⟨Z1255,(R Z6901 u16 16),Z1255,Z1255⟩,(R u45 Z2333 45),Z3601⟩,⟨⟨(R Z323 u23 23),(R (R Z5746 u93 93) u127 127),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1490 u31 31),Z7454,(R Z1490 u31 31),(R Z1490 u31 31)⟩,(R u113 Z2557 113),Z3868⟩,⟨⟨(R Z590 u16 16),Z6036,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1964,Z2962,(R (R (R Z4855 u56 56) u93 93) u120 120)⟩,⟨⟨Z991,(R Z6449 u88 88),Z991,Z991⟩,Z2176,Z3357,(R (R (R Z5146 u78 78) u93 93) u126 126)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5413 u56 56) u120 120) u126 126),Z163,Z163⟩,⟨Z1313,Z7005,Z1313,Z1313⟩,(R u109 (R u107 Z2419 107) 109),Z3682⟩,⟨⟨Z381,(R Z5814 u126 126),Z381,Z381⟩,⟨Z1731,Z7579,Z1731,Z1731⟩,(R Z2651 u56 56),(R Z4115 u126 126)⟩,⟨⟨(R u45 Z634 45),Z6120,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1993,(R Z2998 u126 126),(R (R Z4919 u78 78) u126 126)⟩,⟨⟨Z1007,(R Z6534 u92 92),Z1007,Z1007⟩,(R u43 Z2223 43),Z3433,(R (R (R (R Z5189 u56 56) u78 78) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5266 u79 79) u93 93) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1127 86),Z6739,(R u86 Z1127 86),(R u86 Z1127 86)⟩,(R u43 Z2251 43),Z3500⟩,⟨⟨(R u1 Z201 1),(R Z5650 u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,Z7206,Z1343,Z1343⟩,(R u113 Z2508 113),Z3760⟩,⟨⟨Z472,(R (R (R Z5858 u56 56) u120 120) u126 126),Z472,Z472⟩,⟨Z1850,Z7703,Z1850,Z1850⟩,(R u113 Z2713 113),(R (R Z4660 u56 56) u120 120)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6312 u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2054,(R (R Z3103 u92 92) u128 128),(R (R Z5051 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5312 u79 79) u126 126) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u95 (R u87 Z1189 87) 95),Z6849,(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,(R u45 Z2310 45),Z3557⟩,⟨⟨(R u86 Z283 86),(R (R (R (R Z5703 u56 56) u91 91) u120 120) u126 126),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1417,(R Z7381 u16 16),Z1417,Z1417⟩,(R u49 Z2529 49),Z3821⟩,⟨⟨(R u43 Z519 43),Z5976,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1888,Z7791,Z1888,Z1888⟩,(R (R Z2834 u120 120) u127 127),Z4791⟩,⟨⟨Z933,Z6384,Z933,Z933⟩,(R Z2098 u120 120),(R u64 Z3267 64),(R (R (R Z5123 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5395 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1290,(R Z6928 u16 16),Z1290,Z1290⟩,(R u45 Z2337 45),Z3620⟩,⟨⟨Z354,(R (R Z5750 u93 93) u126 126),Z354,Z354⟩,⟨Z1529,Z7458,Z1529,Z1529⟩,(R u49 Z2579 49),Z3878⟩,⟨⟨Z596,Z6052,Z596,Z596⟩,Z1972,Z2971,(R Z4882 u127 127)⟩,⟨⟨Z995,(R Z6458 u88 88),Z995,Z995⟩,Z2198,Z3375,(R Z5167 u78 78)⟩⟩,⟨⟨⟨Z176,(R (R (R Z5594 u56 56) u91 91) u120 120),Z176,Z176⟩,⟨Z1317,Z7086,Z1317,Z1317⟩,Z2476,Z3707⟩,⟨⟨Z390,(R (R Z5824 u56 56) u120 120),Z390,Z390⟩,⟨Z1756,Z7600,Z1756,Z1756⟩,Z2663,(R (R (R Z4176 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z692 u16 16),Z6148,(R Z692 u16 16),(R Z692 u16 16)⟩,Z2006,(R u43 Z3018 43),(R Z4941 u93 93)⟩,⟨⟨Z1019,(R Z6552 u92 92),Z1019,Z1019⟩,(R u107 Z2229 107),Z3454,(R Z5200 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5206 u79 79) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z6592,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u107 Z2237 107),Z3462⟩,⟨⟨Z186,(R Z5623 u126 126),Z186,Z186⟩,⟨Z1322,Z7138,Z1322,Z1322⟩,(R Z2485 u128 128),Z3716⟩,⟨⟨(R Z402 u88 88),(R Z5835 u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1779,(R (R Z7643 u88 88) u92 92),Z1779,Z1779⟩,(R Z2677 u120 120),(R (R (R Z4240 u56 56) u79 79) u120 120)⟩,⟨⟨(R Z697 u16 16),Z6184,(R Z697 u16 16),(R Z697 u16 16)⟩,Z2021,(R u64 Z3057 64),Z4988⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5291 u79 79) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1139 86),Z6784,(R u86 Z1139 86),(R u86 Z1139 86)⟩,(R u107 Z2272 107),Z3519⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5661 u91 91) u93 93) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1354 u92 92),Z7242,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u113 Z2515 113),Z3794⟩,⟨⟨Z485,(R (R (R Z5865 u56 56) u120 120) u127 127),Z485,Z485⟩,⟨Z1862,(R Z7738 u92 92),Z1862,Z1862⟩,(R (R Z2756 u22 22) u56 56),(R (R (R Z4720 u56 56) u120 120) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6340,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2064,(R u45 Z3121 45),(R (R Z5057 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5361 u91 91) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1222 u22 22) u23 23) u32 32),Z6854,(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,(R u109 Z2320 109),Z3583⟩,⟨⟨Z302,(R (R (R Z5728 u56 56) u93 93) u120 120),Z302,Z302⟩,⟨Z1429,(R Z7434 u92 92),Z1429,Z1429⟩,(R u113 Z2550 113),Z3843⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z5996,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R u109 Z1931 109),(R u113 Z2928 113),(R Z4797 u126 126)⟩,⟨⟨(R Z962 u23 23),(R Z6412 u92 92),(R Z962 u23 23),(R Z962 u23 23)⟩,(R u109 (R u107 Z2129 107) 109),Z3322,(R (R Z5133 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5402 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z6973 u88 88),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,(R u109 Z2360 109),Z3641⟩,⟨⟨Z363,(R (R Z5798 u56 56) u120 120),Z363,Z363⟩,⟨(R u96 (R u86 Z1556 86) 96),Z7532,(R u96 (R u86 Z1556 86) 96),(R u96 (R u86 Z1556 86) 96)⟩,(R u113 Z2605 113),Z3886⟩,⟨⟨(R Z615 u92 92),Z6076,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1983,Z2987,(R (R Z4898 u56 56) u120 120)⟩,⟨⟨Z1000,(R Z6472 u88 88),Z1000,Z1000⟩,Z2205,Z3388,(R (R (R Z5174 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5246 u79 79) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1063 u22 22) u23 23),Z6676,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,(R u43 Z2243 43),Z3467⟩,⟨⟨Z190,(R Z5631 u127 127),Z190,Z190⟩,⟨Z1326,Z7142,Z1326,Z1326⟩,(R u49 Z2492 49),Z3735⟩,⟨⟨(R u65 Z440 65),(R (R Z5843 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1784,(R Z7656 u88 88),Z1784,Z1784⟩,(R u49 Z2682 49),(R Z4484 u91 91)⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z6216,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,Z2044,Z3067,(R (R (R Z5008 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5301 u79 79) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u86 Z1143 86) u88 88),Z6809,(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,(R u107 Z2276 107),Z3525⟩,⟨⟨Z247,(R (R (R Z5683 u56 56) u91 91) u120 120),Z247,Z247⟩,⟨Z1362,Z7258,Z1362,Z1362⟩,Z2522,Z3810⟩,⟨⟨Z505,(R (R (R (R Z5871 u56 56) u120 120) u126 126) u127 127),Z505,Z505⟩,⟨Z1876,Z7778,Z1876,Z1876⟩,(R (R Z2760 u22 22) u56 56),(R Z4749 u126 126)⟩,⟨⟨(R Z906 u22 22),(R Z6364 u92 92),(R Z906 u22 22),(R Z906 u22 22)⟩,Z2079,(R u64 Z3171 64),(R (R (R Z5071 u78 78) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5368 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1226 u23 23) u32 32) u56 56),Z6871,(R (R (R Z1226 u23 23) u32 32) u56 56),(R (R (R Z1226 u23 23) u32 32) u56 56)⟩,(R u45 Z2330 45),Z3593⟩,⟨⟨Z315,(R (R (R Z5743 u56 56) u93 93) u120 120),Z315,Z315⟩,⟨Z1474,(R Z7444 u92 92),Z1474,Z1474⟩,(R u113 Z2554 113),Z3854⟩,⟨⟨(R Z586 u16 16),Z6016,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1956,Z2953,(R Z4836 u126 126)⟩,⟨⟨(R Z986 u91 91),Z6432,(R Z986 u91 91),(R Z986 u91 91)⟩,Z2155,Z3328,(R (R (R Z5137 u78 78) u91 91) u127 127)⟩⟩,⟨⟨⟨Z159,(R Z5410 u126 126),Z159,Z159⟩,⟨Z1310,Z7002,Z1310,Z1310⟩,(R u45 (R u43 Z2394 43) 45),Z3672⟩,⟨⟨Z372,(R (R Z5811 u56 56) u120 120),Z372,Z372⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7536,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2628,Z4020⟩,⟨⟨(R u45 Z622 45),Z6092,(R u45 Z622 45),(R u45 Z622 45)⟩,Z1990,(R Z2994 u126 126),(R (R Z4903 u126 126) u127 127)⟩,⟨⟨Z1004,(R Z6488 u88 88),Z1004,Z1004⟩,(R u43 Z2214 43),Z3412,(R Z5184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5262 u79 79) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u86 Z1071 86) 87),Z6696,(R u87 (R u86 Z1071 86) 87),(R u87 (R u86 Z1071 86) 87)⟩,(R u43 Z2247 43),Z3495⟩,⟨⟨Z194,(R (R Z5647 u56 56) u120 120),Z194,Z194⟩,⟨Z1340,Z7193,Z1340,Z1340⟩,(R u49 Z2505 49),Z3756⟩,⟨⟨Z459,(R Z5850 u126 126),Z459,Z459⟩,⟨Z1833,(R Z7691 u92 92),Z1833,Z1833⟩,(R u49 Z2700 49),Z4626⟩,⟨⟨(R u96 Z823 96),Z6296,(R u96 Z823 96),(R u96 Z823 96)⟩,Z2050,(R (R Z3100 u92 92) u128 128),Z5033⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5308 u56 56) u79 79) u120 120) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1186 87),Z6833,(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u45 Z2300 45),Z3548⟩,⟨⟨(R Z270 u22 22),(R (R (R Z5698 u56 56) u91 91) u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1386 u31 31),(R Z7311 u16 16),(R Z1386 u31 31),(R Z1386 u31 31)⟩,(R u49 Z2526 49),Z3816⟩,⟨⟨(R Z510 u78 78),Z5956,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1884,Z7784,Z1884,Z1884⟩,Z2787,(R (R (R Z4780 u56 56) u79 79) u120 120)⟩,⟨⟨(R u86 Z922 86),Z6368,(R u86 Z922 86),(R u86 Z922 86)⟩,Z2088,(R u64 Z3216 64),(R (R (R Z5084 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5383,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1275,Z6908,Z1275,Z1275⟩,(R u45 Z2334 45),Z3602⟩,⟨⟨(R u87 Z336 87),(R (R (R Z5747 u56 56) u93 93) u120 120),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1519,Z7455,Z1519,Z1519⟩,(R u113 Z2558 113),Z3873⟩,⟨⟨(R Z591 u16 16),(R Z6040 u16 16),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1965,Z2965,(R (R Z4857 u93 93) u126 126)⟩,⟨⟨Z992,(R Z6452 u88 88),Z992,Z992⟩,Z2177,Z3359,(R (R (R Z5147 u78 78) u93 93) u127 127)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5414 u56 56) u120 120) u127 127),Z164,Z164⟩,⟨Z1314,Z7006,Z1314,Z1314⟩,Z2435,Z3683⟩,⟨⟨Z384,(R (R Z5816 u126 126) u127 127),Z384,Z384⟩,⟨Z1742,(R Z7588 u92 92),Z1742,Z1742⟩,(R Z2653 u56 56),(R Z4116 u126 126)⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R Z6124 u88 88),(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,Z1994,Z2999,(R (R Z4920 u78 78) u127 127)⟩,⟨⟨Z1008,(R Z6536 u92 92),Z1008,Z1008⟩,(R u43 Z2225 43),Z3434,(R (R Z5190 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5267 u79 79) u93 93) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1128 86),Z6742,(R u86 Z1128 86),(R u86 Z1128 86)⟩,(R u43 Z2252 43),Z3501⟩,⟨⟨(R u1 Z206 1),(R (R Z5652 u126 126) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1350,(R Z7227 u88 88),Z1350,Z1350⟩,(R u113 Z2509 113),Z3763⟩,⟨⟨Z475,(R (R (R Z5859 u56 56) u120 120) u127 127),Z475,Z475⟩,⟨Z1853,(R Z7734 u92 92),Z1853,Z1853⟩,(R u113 Z2714 113),(R (R Z4680 u56 56) u120 120)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6316,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2056,(R (R Z3104 u92 92) u128 128),(R (R (R Z5052 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5341 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u95 (R u87 Z1191 87) 95),Z6850,(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,(R u45 Z2312 45),Z3572⟩,⟨⟨(R u86 Z285 86),(R (R (R (R Z5704 u56 56) u91 91) u120 120) u127 127),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1421,(R Z7393 u16 16),Z1421,Z1421⟩,(R u49 Z2530 49),Z3823⟩,⟨⟨(R u43 Z522 43),Z5980,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1890,Z2893,Z4792⟩,⟨⟨Z936,Z6388,Z936,Z936⟩,(R Z2099 u120 120),(R u64 Z3270 64),(R (R Z5125 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5396 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1301 u91 91) u93 93),(R Z6930 u16 16),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,(R u45 Z2338 45),Z3632⟩,⟨⟨Z356,(R (R Z5751 u93 93) u127 127),Z356,Z356⟩,⟨Z1538,Z7459,Z1538,Z1538⟩,(R u49 Z2588 49),Z3881⟩,⟨⟨Z602,(R Z6056 u88 88),Z602,Z602⟩,Z1976,Z2972,(R (R Z4885 u56 56) u120 120)⟩,⟨⟨Z996,(R Z6459 u88 88),Z996,Z996⟩,Z2201,Z3376,(R (R (R Z5168 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z179,(R (R (R Z5604 u56 56) u93 93) u120 120),Z179,Z179⟩,⟨Z1318,Z7098,Z1318,Z1318⟩,Z2479,Z3708⟩,⟨⟨Z392,(R (R Z5828 u56 56) u120 120),Z392,Z392⟩,⟨Z1768,Z7601,Z1768,Z1768⟩,Z2669,(R Z4189 u79 79)⟩,⟨⟨(R Z693 u16 16),Z6152,(R Z693 u16 16),(R Z693 u16 16)⟩,Z2012,(R u107 Z3028 107),(R (R Z4948 u56 56) u120 120)⟩,⟨⟨Z1025,(R Z6556 u92 92),Z1025,Z1025⟩,(R u107 Z2230 107),Z3455,(R Z5201 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5207 u79 79) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z6596,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u107 Z2238 107),Z3463⟩,⟨⟨Z187,(R (R Z5628 u56 56) u120 120),Z187,Z187⟩,⟨Z1323,Z7139,Z1323,Z1323⟩,(R Z2486 u128 128),Z3719⟩,⟨⟨(R Z405 u88 88),(R (R Z5837 u126 126) u127 127),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1780,(R Z7653 u88 88),Z1780,Z1780⟩,(R Z2679 u120 120),(R (R Z4246 u79 79) u126 126)⟩,⟨⟨(R Z746 u16 16),(R Z6188 u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2029,Z3061,(R Z4989 u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5294 u56 56) u79 79) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1140 86),Z6787,(R u86 Z1140 86),(R u86 Z1140 86)⟩,(R u107 Z2273 107),Z3521⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5662 u91 91) u93 93) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1355 u92 92),(R Z7248 u92 92),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2516 113),Z3795⟩,⟨⟨Z495,(R Z5866 u126 126),Z495,Z495⟩,⟨Z1863,(R Z7739 u92 92),Z1863,Z1863⟩,(R (R Z2757 u22 22) u56 56),(R (R Z4732 u126 126) u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6352,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2067,(R (R (R Z3153 u93 93) u126 126) u127 127),(R (R (R Z5061 u78 78) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5362 u91 91) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1223 u22 22) u23 23) u32 32) u56 56),Z6863,(R (R (R (R Z1223 u22 22) u23 23) u32 32) u56 56),(R (R (R (R Z1223 u22 22) u23 23) u32 32) u56 56)⟩,(R u109 Z2321 109),Z3585⟩,⟨⟨Z304,(R (R Z5730 u93 93) u126 126),Z304,Z304⟩,⟨Z1433,Z7435,Z1433,Z1433⟩,(R u113 Z2551 113),Z3845⟩,⟨⟨Z565,Z6005,Z565,Z565⟩,Z1943,(R u113 Z2934 113),(R Z4798 u127 127)⟩,⟨⟨(R u87 Z968 87),Z6416,(R u87 Z968 87),(R u87 Z968 87)⟩,(R u109 (R u107 Z2139 107) 109),Z3324,(R (R (R (R Z5134 u56 56) u78 78) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5407 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,(R Z6977 u88 88),Z1307,Z1307⟩,Z2382,Z3653⟩,⟨⟨Z365,(R (R Z5803 u56 56) u120 120),Z365,Z365⟩,⟨(R u96 (R u95 Z1654 95) 96),Z7533,(R u96 (R u95 Z1654 95) 96),(R u96 (R u95 Z1654 95) 96)⟩,(R u113 Z2614 113),(R Z3984 u79 79)⟩,⟨⟨(R Z616 u92 92),Z6080,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1985,Z2988,(R (R (R Z4899 u56 56) u120 120) u126 126)⟩,⟨⟨Z1001,(R Z6476 u88 88),Z1001,Z1001⟩,Z2206,Z3390,(R (R (R Z5179 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5247 u79 79) u91 91) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z6680,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,(R u43 Z2244 43),Z3488⟩,⟨⟨Z191,(R (R Z5634 u56 56) u120 120),Z191,Z191⟩,⟨Z1327,(R Z7184 u16 16),Z1327,Z1327⟩,(R u49 Z2494 49),Z3737⟩,⟨⟨(R u65 Z446 65),(R (R Z5847 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u43 Z1789 43),(R Z7657 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2688 49),(R (R (R Z4498 u56 56) u91 91) u120 120)⟩,⟨⟨(R u96 Z820 96),Z6220,(R u96 Z820 96),(R u96 Z820 96)⟩,Z2046,(R u64 Z3070 64),(R Z5009 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5303 u56 56) u79 79) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u86 Z1145 86) u88 88),Z6812,(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,(R u107 Z2277 107),Z3545⟩,⟨⟨Z256,(R (R Z5685 u91 91) u126 126),Z256,Z256⟩,⟨(R Z1383 u31 31),Z7263,(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u49 Z2523 49),Z3811⟩,⟨⟨(R Z506 u78 78),(R (R Z5872 u126 126) u127 127),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1879,Z7779,Z1879,Z1879⟩,(R u86 Z2770 86),(R Z4752 u78 78)⟩,⟨⟨Z907,Z6365,Z907,Z907⟩,Z2080,(R u64 Z3173 64),(R (R (R Z5072 u78 78) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5371 u93 93) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),Z6872,(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,(R u45 Z2331 45),Z3595⟩,⟨⟨Z318,(R Z5744 u93 93),Z318,Z318⟩,⟨Z1475,(R Z7447 u92 92),Z1475,Z1475⟩,(R u113 Z2555 113),Z3861⟩,⟨⟨(R Z587 u16 16),Z6020,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1959,Z2958,(R (R (R Z4845 u56 56) u91 91) u120 120)⟩,⟨⟨Z989,Z6436,Z989,Z989⟩,Z2174,Z3341,(R (R (R (R Z5144 u56 56) u78 78) u93 93) u120 120)⟩⟩,⟨⟨⟨Z161,(R Z5411 u127 127),Z161,Z161⟩,⟨Z1311,Z7003,Z1311,Z1311⟩,(R u45 (R u43 Z2395 43) 45),Z3675⟩,⟨⟨(R Z375 u16 16),(R (R (R Z5812 u56 56) u120 120) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7537,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2648,Z4092⟩,⟨⟨(R u45 Z627 45),Z6096,(R u45 Z627 45),(R u45 Z627 45)⟩,Z1991,(R Z2995 u126 126),(R (R (R Z4917 u56 56) u78 78) u120 120)⟩,⟨⟨Z1005,(R Z6496 u92 92),Z1005,Z1005⟩,(R u43 Z2216 43),Z3415,(R (R (R Z5187 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5264 u56 56) u79 79) u93 93) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u86 Z1072 86) 87),Z6722,(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,(R u43 Z2249 43),Z3496⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5648 u56 56) u120 120) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,Z7196,Z1341,Z1341⟩,(R u113 Z2506 113),Z3758⟩,⟨⟨Z466,(R (R Z5853 u56 56) u120 120),Z466,Z466⟩,⟨Z1837,(R Z7695 u92 92),Z1837,Z1837⟩,(R u113 Z2708 113),Z4628⟩,⟨⟨(R (R Z825 u78 78) u79 79),Z6300,(R (R Z825 u78 78) u79 79),(R (R Z825 u78 78) u79 79)⟩,Z2051,(R (R Z3101 u92 92) u128 128),(R (R Z5043 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5309 u56 56) u79 79) u120 120) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1187 87),(R Z6839 u92 92),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u45 Z2301 45),Z3550⟩,⟨⟨(R Z272 u22 22),(R (R Z5700 u91 91) u126 126),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1415,(R (R Z7334 u16 16) u88 88),Z1415,Z1415⟩,(R u49 Z2527 49),Z3817⟩,⟨⟨(R Z511 u78 78),Z5960,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1885,Z7787,Z1885,Z1885⟩,(R (R Z2809 u23 23) u56 56),(R Z4787 u91 91)⟩,⟨⟨(R u86 Z926 86),Z6376,(R u86 Z926 86),(R u86 Z926 86)⟩,Z2090,(R Z3237 u31 31),(R (R Z5086 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5385,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1278,Z6911,Z1278,Z1278⟩,(R u45 Z2335 45),Z3604⟩,⟨⟨(R Z348 u79 79),(R (R (R (R Z5748 u56 56) u93 93) u120 120) u126 126),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1525,Z7456,Z1525,Z1525⟩,Z2575,Z3874⟩,⟨⟨Z592,Z6044,Z592,Z592⟩,Z1966,Z2968,(R (R Z4872 u56 56) u120 120)⟩,⟨⟨Z993,(R (R Z6456 u88 88) u92 92),Z993,Z993⟩,Z2178,Z3372,(R (R (R Z5161 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z165,(R Z5416 u127 127),Z165,Z165⟩,⟨Z1315,Z7044,Z1315,Z1315⟩,(R u64 Z2452 64),Z3684⟩,⟨⟨Z386,(R (R Z5819 u56 56) u120 120),Z386,Z386⟩,⟨Z1754,Z7598,Z1754,Z1754⟩,(R Z2654 u56 56),(R (R Z4124 u78 78) u79 79)⟩,⟨⟨Z676,(R Z6132 u92 92),Z676,Z676⟩,Z1995,(R u43 Z3005 43),(R (R (R Z4933 u56 56) u79 79) u120 120)⟩,⟨⟨Z1009,(R Z6544 u92 92),Z1009,Z1009⟩,(R u107 Z2227 107),Z3451,(R (R Z5191 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5281 u56 56) u79 79) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1129 86),Z6755,(R u86 Z1129 86),(R u86 Z1129 86)⟩,(R u107 Z2269 107),Z3505⟩,⟨⟨(R u1 Z213 1),(R (R Z5658 u91 91) u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1351,(R (R Z7228 u88 88) u92 92),Z1351,Z1351⟩,(R u113 Z2511 113),Z3765⟩,⟨⟨Z477,(R Z5860 u126 126),Z477,Z477⟩,⟨Z1856,(R Z7735 u92 92),Z1856,Z1856⟩,(R u113 Z2720 113),(R (R Z4696 u56 56) u120 120)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6328,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2058,Z3105,(R (R (R Z5053 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5348 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u95 (R u87 Z1192 87) 95),Z6851,(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,(R u109 Z2313 109),Z3574⟩,⟨⟨(R u86 Z289 86),(R (R Z5705 u91 91) u126 126),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1422,Z7402,Z1422,Z1422⟩,(R u49 Z2531 49),Z3825⟩,⟨⟨(R u43 Z531 43),(R Z5984 u88 88),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u45 Z1892 45),(R u49 Z2902 49),Z4793⟩,⟨⟨(R Z957 u23 23),Z6396,(R Z957 u23 23),(R Z957 u23 23)⟩,(R Z2100 u120 120),(R u64 Z3276 64),(R (R Z5126 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5398,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1302 u91 91) u93 93),Z6937,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,(R u45 Z2339 45),Z3635⟩,⟨⟨Z357,(R (R (R Z5752 u93 93) u126 126) u127 127),Z357,Z357⟩,⟨(R (R Z1540 u22 22) u32 32),Z7492,(R (R Z1540 u22 22) u32 32),(R (R Z1540 u22 22) u32 32)⟩,(R u113 Z2602 113),Z3882⟩,⟨⟨(R Z612 u92 92),Z6060,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1979,Z2975,(R (R Z4890 u56 56) u120 120)⟩,⟨⟨Z997,(R Z6460 u88 88),Z997,Z997⟩,Z2202,Z3378,(R Z5169 u78 78)⟩⟩,⟨⟨⟨Z181,(R (R Z5606 u93 93) u126 126),Z181,Z181⟩,⟨Z1319,(R Z7109 u88 88),Z1319,Z1319⟩,(R Z2482 u128 128),Z3710⟩,⟨⟨Z394,(R (R Z5832 u56 56) u120 120),Z394,Z394⟩,⟨Z1774,Z7602,Z1774,Z1774⟩,Z2674,(R Z4220 u79 79)⟩,⟨⟨(R Z694 u16 16),Z6156,(R Z694 u16 16),(R Z694 u16 16)⟩,Z2015,(R u107 Z3033 107),(R Z4950 u126 126)⟩,⟨⟨Z1031,(R Z6560 u92 92),Z1031,Z1031⟩,(R u107 Z2232 107),Z3456,(R Z5202 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5243 u56 56) u79 79) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,Z6640,Z1042,Z1042⟩,(R u107 Z2240 107),Z3464⟩,⟨⟨Z188,Z5629,Z188,Z188⟩,⟨Z1324,Z7140,Z1324,Z1324⟩,(R u49 Z2490 49),Z3724⟩,⟨⟨(R u1 Z414 1),(R (R Z5839 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1781,(R Z7654 u88 88),Z1781,Z1781⟩,(R Z2680 u120 120),(R (R Z4248 u79 79) u126 126)⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z6196 u92 92),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,Z2032,(R u64 Z3063 64),(R (R (R Z4998 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z5297 u79 79) u127 127),Z35,Z35⟩,⟨(R u86 Z1141 86),Z6797,(R u86 Z1141 86),(R u86 Z1141 86)⟩,(R u107 Z2274 107),Z3522⟩,⟨⟨(R u65 Z231 65),(R (R (R Z5676 u56 56) u91 91) u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1356 u92 92),(R Z7251 u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u113 Z2518 113),Z3799⟩,⟨⟨Z500,(R (R (R Z5869 u56 56) u120 120) u126 126),Z500,Z500⟩,⟨Z1873,Z7776,Z1873,Z1873⟩,(R (R Z2758 u22 22) u56 56),Z4743⟩,⟨⟨(R Z904 u22 22),(R Z6356 u88 88),(R Z904 u22 22),(R Z904 u22 22)⟩,Z2076,(R u64 Z3160 64),(R (R (R (R Z5069 u56 56) u78 78) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5365 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),Z6869,(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,(R u109 Z2328 109),Z3589⟩,⟨⟨Z307,(R (R (R Z5734 u56 56) u93 93) u120 120),Z307,Z307⟩,⟨(R Z1439 u32 32),Z7438,(R Z1439 u32 32),(R Z1439 u32 32)⟩,(R u113 Z2552 113),Z3847⟩,⟨⟨Z573,Z6007,Z573,Z573⟩,Z1949,Z2942,Z4830⟩,⟨⟨(R u87 Z969 87),Z6424,(R u87 Z969 87),(R u87 Z969 87)⟩,(R u109 (R u107 Z2140 107) 109),Z3325,(R (R Z5135 u78 78) u91 91)⟩⟩,⟨⟨⟨Z141,(R (R Z5408 u56 56) u120 120),Z141,Z141⟩,⟨Z1308,Z6983,Z1308,Z1308⟩,(R u45 (R u43 Z2383 43) 45),Z3654⟩,⟨⟨Z366,(R Z5805 u126 126),Z366,Z366⟩,⟨(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),Z7534,(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128)⟩,(R u113 Z2616 113),Z3985⟩,⟨⟨(R Z617 u92 92),Z6084,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1988,Z2992,(R (R (R Z4900 u56 56) u120 120) u127 127)⟩,⟨⟨Z1002,(R Z6480 u88 88),Z1002,Z1002⟩,(R u43 Z2212 43),Z3392,(R Z5180 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5254 u56 56) u79 79) u91 91) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z6684,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u43 Z2245 43),Z3489⟩,⟨⟨Z192,(R (R Z5639 u56 56) u120 120),Z192,Z192⟩,⟨Z1338,(R Z7186 u16 16),Z1338,Z1338⟩,(R u49 Z2495 49),Z3739⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5848 u56 56) u120 120) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u107 Z1815 107),(R Z7658 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2694 49),(R (R (R Z4500 u56 56) u91 91) u120 120)⟩,⟨⟨Z821,(R Z6236 u16 16),Z821,Z821⟩,Z2048,Z3080,(R (R Z5010 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5305 u79 79) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u86 Z1147 86) u88 88),(R Z6820 u88 88),(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,(R u107 Z2278 107),Z3546⟩,⟨⟨Z262,(R (R (R Z5689 u56 56) u91 91) u120 120),Z262,Z262⟩,⟨Z1384,Z7276,Z1384,Z1384⟩,(R u49 Z2524 49),Z3813⟩,⟨⟨(R Z507 u78 78),(R Z5906 u88 88),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1882,Z7782,Z1882,Z1882⟩,(R u86 Z2779 86),(R (R (R Z4764 u56 56) u78 78) u120 120)⟩,⟨⟨(R u86 Z920 86),Z6366,(R u86 Z920 86),(R u86 Z920 86)⟩,Z2084,Z3176,(R (R Z5077 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5372 u93 93) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z6892,Z1254,Z1254⟩,(R u45 Z2332 45),Z3598⟩,⟨⟨(R Z321 u23 23),(R (R Z5745 u93 93) u126 126),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1489 u31 31),(R Z7451 u92 92),(R Z1489 u31 31),(R Z1489 u31 31)⟩,(R u113 Z2556 113),Z3866⟩,⟨⟨(R Z588 u16 16),Z6032,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1962,Z2959,(R (R Z4847 u91 91) u126 126)⟩,⟨⟨Z990,Z6444,Z990,Z990⟩,Z2175,Z3353,(R (R Z5145 u78 78) u93 93)⟩⟩,⟨⟨⟨Z162,(R (R Z5412 u56 56) u120 120),Z162,Z162⟩,⟨Z1312,Z7004,Z1312,Z1312⟩,(R u109 (R u107 Z2409 107) 109),Z3680⟩,⟨⟨Z380,(R (R (R Z5813 u56 56) u120 120) u127 127),Z380,Z380⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7569 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2650 u56 56),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨(R u45 Z628 45),Z6112,(R u45 Z628 45),(R u45 Z628 45)⟩,Z1992,(R Z2997 u126 126),(R Z4918 u78 78)⟩,⟨⟨Z1006,Z6516,Z1006,Z1006⟩,(R u43 Z2218 43),Z3432,(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5265 u79 79) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1126 86),Z6725,(R u86 Z1126 86),(R u86 Z1126 86)⟩,(R u43 Z2250 43),Z3498⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5649 u56 56) u120 120) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1342,Z7200,Z1342,Z1342⟩,(R u113 Z2507 113),Z3759⟩,⟨⟨Z471,(R (R Z5857 u56 56) u120 120),Z471,Z471⟩,⟨Z1849,Z7701,Z1849,Z1849⟩,(R u113 Z2712 113),(R Z4644 u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6304 u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2053,(R Z3102 u92 92),(R (R Z5047 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5310 u79 79) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u95 (R u87 Z1188 87) 95),(R Z6842 u92 92),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,(R u45 Z2306 45),Z3551⟩,⟨⟨(R u86 Z276 86),(R (R (R Z5702 u56 56) u91 91) u120 120),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1416,(R (R Z7343 u16 16) u92 92),Z1416,Z1416⟩,(R u49 Z2528 49),Z3818⟩,⟨⟨Z512,Z5972,Z512,Z512⟩,⟨Z1887,Z7788,Z1887,Z1887⟩,(R (R Z2810 u23 23) u56 56),(R Z4788 u93 93)⟩,⟨⟨(R u86 Z927 86),Z6380,(R u86 Z927 86),(R u86 Z927 86)⟩,Z2093,(R u64 Z3265 64),(R (R Z5087 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5393 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1279,(R Z6925 u16 16),Z1279,Z1279⟩,(R u45 Z2336 45),Z3613⟩,⟨⟨Z353,(R (R (R (R Z5749 u56 56) u93 93) u120 120) u127 127),Z353,Z353⟩,⟨Z1526,Z7457,Z1526,Z1526⟩,(R u49 Z2576 49),Z3875⟩,⟨⟨Z593,Z6048,Z593,Z593⟩,Z1969,Z2970,(R (R Z4879 u56 56) u120 120)⟩,⟨⟨Z994,(R Z6457 u88 88),Z994,Z994⟩,Z2180,Z3373,(R (R Z5163 u78 78) u126 126)⟩⟩,⟨⟨⟨Z175,(R (R Z5417 u126 126) u127 127),Z175,Z175⟩,⟨Z1316,Z7073,Z1316,Z1316⟩,(R Z2457 u16 16),Z3688⟩,⟨⟨Z388,(R Z5822 u127 127),Z388,Z388⟩,⟨Z1755,Z7599,Z1755,Z1755⟩,Z2662,(R Z4160 u78 78)⟩,⟨⟨Z688,Z6136,Z688,Z688⟩,Z1997,(R u43 Z3009 43),(R (R Z4935 u79 79) u126 126)⟩,⟨⟨Z1018,(R Z6548 u92 92),Z1018,Z1018⟩,(R u107 Z2228 107),Z3452,(R (R Z5197 u79 79) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5288 u56 56) u79 79) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1131 86),Z6758,(R u86 Z1131 86),(R u86 Z1131 86)⟩,(R u107 Z2270 107),Z3506⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z5659 u56 56) u91 91) u93 93) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1352,(R Z7229 u88 88),Z1352,Z1352⟩,(R u113 Z2512 113),Z3767⟩,⟨⟨Z478,(R (R Z5863 u56 56) u120 120),Z478,Z478⟩,⟨Z1858,(R Z7736 u92 92),Z1858,Z1858⟩,Z2731,(R (R Z4712 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6332,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2060,(R u45 Z3108 45),(R Z5054 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5355 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u95 (R u87 Z1194 87) 95),Z6852,(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,(R u109 Z2315 109),Z3575⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5707 u91 91) u126 126) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1423,Z7414,Z1423,Z1423⟩,(R u49 Z2532 49),Z3830⟩,⟨⟨(R u107 Z542 107),Z5988,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u109 Z1918 109),(R u113 Z2921 113),Z4794⟩,⟨⟨(R Z958 u23 23),(R Z6404 u88 88),(R Z958 u23 23),(R Z958 u23 23)⟩,(R Z2101 u120 120),Z3318,(R (R Z5130 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5399 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1304 u91 91),Z6950,(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u109 Z2356 109),Z3637⟩,⟨⟨Z359,(R (R Z5792 u56 56) u120 120),Z359,Z359⟩,⟨(R (R Z1541 u22 22) u32 32),(R Z7503 u88 88),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,(R u113 Z2603 113),Z3883⟩,⟨⟨Z613,(R Z6064 u92 92),Z613,Z613⟩,Z1981,Z2976,(R (R Z4894 u56 56) u120 120)⟩,⟨⟨Z998,(R Z6466 u88 88),Z998,Z998⟩,Z2203,Z3380,(R (R Z5170 u78 78) u126 126)⟩⟩,⟨⟨⟨Z184,(R (R Z5621 u56 56) u120 120),Z184,Z184⟩,⟨Z1320,Z7119,Z1320,Z1320⟩,Z2483,Z3712⟩,⟨⟨Z397,(R (R (R Z5833 u56 56) u120 120) u126 126),Z397,Z397⟩,⟨Z1775,(R (R Z7633 u88 88) u92 92),Z1775,Z1775⟩,(R Z2675 u120 120),(R Z4224 u79 79)⟩,⟨⟨(R Z695 u16 16),Z6160,(R Z695 u16 16),(R Z695 u16 16)⟩,Z2017,(R (R Z3047 u91 91) u127 127),(R Z4951 u127 127)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z6564 u92 92),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u107 Z2235 107),Z3458,(R Z5203 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18119 ok18119)
