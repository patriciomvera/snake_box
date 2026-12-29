import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s32735 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 199021) (lf 15965240741926) (lf 3589)) (node (lf 6320051723) (lf 8947708622027800) (lf 6320051723) (lf 6320051723)) (node (lf 14649955909) (lf 17479207775278) (lf 14649955909) (lf 14649955909)) (node (lf 62248651) (lf 9776433994760) (lf 62248651) (lf 62248651))) (node (node (lf 13764332424324) (lf 24470383644) (lf 16377276035108) (lf 13764332424324)) (node (lf 8202250789) (lf 20508) (lf 8202250789) (lf 8202250789)) (node (lf 58963) (lf 8739493169369146) (lf 58963) (lf 58963)) (node (lf 126583) (lf 8388192490790920) (lf 126583) (lf 126583))) (node (node (lf 11415071251) (lf 52512328) (lf 13080607617074) (lf 11415071251)) (node (lf 5660817894048289818) (lf 17475986544670) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 47699) (lf 14525079255052) (lf 47699) (lf 47699)) (node (lf 222127) (lf 7330600272815116) (lf 222127) (lf 222127))) (node (node (lf 9998691925764108) (lf 27669321744) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 102083) (lf 14045636759592) (lf 102083) (lf 102083)) (node (lf 124647) (lf 15972892725286) (lf 124647) (lf 124647)) (node (lf 210235) (lf 8175712672446478) (lf 210235) (lf 210235)))) (node (node (node (lf 83603) (lf 201607) (lf 15966851354674) (lf 83603)) (node (lf 14641550861) (lf 15413589071896) (lf 14641550861) (lf 14641550861)) (node (lf 29715958413) (lf 17482160576558) (lf 29715958413) (lf 29715958413)) (node (lf 17074789935) (lf 14315161690120) (lf 17074789935) (lf 17074789935))) (node (node (lf 53302923) (lf 13424767036446) (lf 8601226628356132) (lf 53302923)) (node (lf 32930883237) (lf 33317477404) (lf 32930883237) (lf 32930883237)) (node (lf 8600134121530516) (lf 28506630216) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 31780409) (lf 5850795049756684) (lf 31780409) (lf 31780409))) (node (node (lf 7471476828873860) (lf 58820192) (lf 15969252575288) (lf 7471476828873860)) (node (lf 6697975103968410) (lf 8949221255833630) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 114379) (lf 15349713500174) (lf 114379) (lf 114379)) (node (lf 214297) (lf 8597924872222732) (lf 214297) (lf 214297))) (node (node (lf 59064991) (lf 13768341875728) (lf 59064991) (lf 59064991)) (node (lf 7473132551373956) (lf 17072526508072) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30722629) (lf 16247771682858) (lf 30722629) (lf 30722629)) (node (lf 209221) (lf 6274108103346196) (lf 209221) (lf 209221)))) (node (node (node (lf 39131781) (lf 26220194832) (lf 15969267273796) (lf 39131781)) (node (lf 14910508559) (lf 8949632767390744) (lf 14910508559) (lf 14910508559)) (node (lf 32132931271) (lf 8738255413472308) (lf 32132931271) (lf 32132931271)) (node (lf 121577) (lf 7329775102217224) (lf 121577) (lf 121577))) (node (node (lf 4165213707) (lf 27423184940) (lf 8175715893671974) (lf 4165213707)) (node (lf 5586648824694721558) (lf 14045636759580) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 111255) (lf 34146942036) (lf 111255) (lf 111255)) (node (lf 33355323) (lf 14315162738700) (lf 33355323) (lf 33355323))) (node (node (lf 6414433838244998) (lf 10500112) (lf 8319479992864828) (lf 6414433838244998)) (node (lf 49640628) (lf 27690310686) (lf 49640628) (lf 49640628)) (node (lf 24418845) (lf 28363014180) (lf 24418845) (lf 24418845)) (node (lf 198949) (lf 6695220254615566) (lf 198949) (lf 198949))) (node (node (lf 5263725831013024772) (lf 53516304) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 14114132549) (lf 13768341875756) (lf 14114132549) (lf 14114132549)) (node (lf 27577895) (lf 15349993995324) (lf 27577895) (lf 27577895)) (node (lf 203089) (lf 12939141607444) (lf 203089) (lf 203089)))) (node (node (node (lf 43855495) (lf 13424765463576) (lf 8385310030842916) (lf 43855495)) (node (lf 6556824359486610) (lf 33325903896) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 10891858449) (lf 25012237366) (lf 10891858449) (lf 10891858449)) (node (lf 13096848487663668) (lf 16236078460936) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 10876100109) (lf 14044993460278) (lf 16790399774762) (lf 10876100109)) (node (lf 16255315481) (lf 13765120643102) (lf 16255315481) (lf 16255315481)) (node (lf 25473609) (lf 15349711927304) (lf 25473609) (lf 25473609)) (node (lf 17557085600958) (lf 11426238319628) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 79387) (lf 41434128) (lf 79387) (lf 79387)) (node (lf 50163359) (lf 33317477416) (lf 50163359) (lf 50163359)) (node (lf 30255981217) (lf 15349719267364) (lf 30255981217) (lf 30255981217)) (node (lf 216367) (lf 8385307078052878) (lf 216367) (lf 216367))) (node (node (lf 30917873314) (lf 12389920552984) (lf 30917873314) (lf 30917873314)) (node (lf 7614145052117128) (lf 17482160576556) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6489412817325690920) (lf 16386969361516) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 207763) (lf 12254120535076) (lf 207763) (lf 207763))))) (node (node (node (node (lf 69253) (lf 197999) (lf 12942120613930) (lf 69253)) (node (lf 5372024291182003210) (lf 14039194292248) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14649952781) (lf 14593515615278) (lf 14649952781) (lf 14649952781)) (node (lf 62772907) (lf 8383657005292552) (lf 62772907) (lf 62772907))) (node (node (lf 26883461764) (lf 26894700572) (lf 7331290688813092) (lf 26883461764)) (node (lf 15718443557) (lf 26862442524) (lf 15718443557) (lf 15718443557)) (node (lf 124627) (lf 27697650746) (lf 124627) (lf 124627)) (node (lf 33353271) (lf 5780013988191244) (lf 33353271) (lf 33353271))) (node (node (lf 11422413333) (lf 53560908) (lf 8597929972496434) (lf 11422413333)) (node (lf 25416263339) (lf 14589757512734) (lf 25416263339) (lf 25416263339)) (node (lf 48667) (lf 14526153000972) (lf 48667) (lf 48667)) (node (lf 203021) (lf 13487825776652) (lf 203021) (lf 203021))) (node (node (lf 10069198377858062) (lf 24979725328) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 5840189336936548930) (lf 17069305270312) (lf 5840189336936548930) (lf 5840189336936548930)) (node (lf 120483) (lf 14523744937002) (lf 120483) (lf 120483)) (node (lf 219451) (lf 8600948797657102) (lf 219451) (lf 219451)))) (node (node (node (lf 5509637) (lf 213375) (lf 26348652600) (lf 5509637)) (node (lf 14645746189) (lf 13764315339800) (lf 14645746189) (lf 14645746189)) (node (lf 7754883078391948) (lf 54041646) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 62772943) (lf 5851894024521736) (lf 62772943) (lf 62772943))) (node (node (lf 10342375949) (lf 14044987168798) (lf 8315216432485414) (lf 10342375949)) (node (lf 32932981397) (lf 13768073439260) (lf 32932981397) (lf 32932981397)) (node (lf 45639) (lf 27702369356) (lf 45639) (lf 45639)) (node (lf 16271069753) (lf 6624851241478156) (lf 16271069753) (lf 16271069753))) (node (node (lf 8139287) (lf 66684542) (lf 16798721298488) (lf 8139287)) (node (lf 8809037429298330) (lf 24469072926) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 128723) (lf 16246153730062) (lf 128723) (lf 128723)) (node (lf 211229) (lf 8386956077071372) (lf 211229) (lf 211229))) (node (node (lf 20003) (lf 17479207775248) (lf 20003) (lf 20003)) (node (lf 101959) (lf 17488066179112) (lf 101959) (lf 101959)) (node (lf 64344805) (lf 14525089216562) (lf 64344805) (lf 64344805)) (node (lf 214345) (lf 8596276678510612) (lf 214345) (lf 214345)))) (node (node (node (lf 51718789) (lf 28505319440) (lf 16245755795536) (lf 51718789)) (node (lf 10633247847109646) (lf 7895063669542936) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 7825252091006094) (lf 7191379980619828) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 124531) (lf 6626362533106696) (lf 124531) (lf 124531))) (node (node (lf 10615529999) (lf 99884) (lf 8177090283216934) (lf 10615529999)) (node (lf 5588619561848556566) (lf 53516316) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 114375) (lf 34156379256) (lf 114375) (lf 114375)) (node (lf 65922747) (lf 16789063919628) (lf 65922747) (lf 65922747))) (node (node (lf 9857674860046344) (lf 27400353808) (lf 8601229849581628) (lf 9857674860046344)) (node (lf 17062196791) (lf 34132786206) (lf 17062196791) (lf 17062196791)) (node (lf 30122813644) (lf 29977296946) (lf 30122813644) (lf 30122813644)) (node (lf 207141) (lf 21512089614) (lf 207141) (lf 207141))) (node (node (lf 24202527876) (lf 17482429013008) (lf 24202527876) (lf 24202527876)) (node (lf 5912387943877872708) (lf 47737900) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61198023) (lf 16246165788732) (lf 61198023) (lf 61198023)) (node (lf 214357) (lf 15962810118164) (lf 214357) (lf 214357)))) (node (node (node (lf 5509489161) (lf 14044985595928) (lf 7330053738222628) (lf 5509489161)) (node (lf 8527424342803602) (lf 12390725860380) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 28105874121) (lf 26891292726) (lf 28105874121) (lf 28105874121)) (node (lf 33484564181) (lf 6909074462504968) (lf 33484564181) (lf 33484564181))) (node (node (lf 9575649051678728) (lf 17480967322678) (lf 8175716430542890) (lf 9575649051678728)) (node (lf 16255308313) (lf 41439262) (lf 16255308313) (lf 16255308313)) (node (lf 23368217) (lf 16246152157192) (lf 23368217) (lf 23368217)) (node (lf 33354337) (lf 8174200575511564) (lf 33354337) (lf 33354337))) (node (node (lf 41760403) (lf 26862440464) (lf 41760403) (lf 41760403)) (node (lf 34275686071) (lf 17066620905512) (lf 34275686071) (lf 34275686071)) (node (lf 15491736379552) (lf 16246159497252) (lf 15491736379552) (lf 15491736379552)) (node (lf 205107) (lf 8174475721856014) (lf 205107) (lf 205107))) (node (node (lf 7661178405) (lf 14039194286104) (lf 7661178405) (lf 7661178405)) (node (lf 8177645701662856) (lf 15421642156076) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 61198025) (lf 5779876012365832) (lf 61198025) (lf 61198025)) (node (lf 217441) (lf 13491071125540) (lf 217441) (lf 217441))))) (node (node (node (node (lf 99973) (lf 200053) (lf 15965777612842) (lf 99973)) (node (lf 31451858058) (lf 39866392) (lf 31451858058) (lf 31451858058)) (node (lf 31863445189) (lf 17479744648238) (lf 31863445189) (lf 31863445189)) (node (lf 121453) (lf 7328538151626760) (lf 121453) (lf 121453))) (node (node (lf 37558923) (lf 30115938332) (lf 8597928093448228) (lf 37558923)) (node (lf 15719492117) (lf 22556) (lf 15719492117) (lf 15719492117)) (node (lf 6128983214411523140) (lf 8952248670928954) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65400503) (lf 6624438924614668) (lf 65400503) (lf 65400503))) (node (node (lf 28628560531) (lf 54085198) (lf 14318905096248) (lf 28628560531)) (node (lf 33738290859) (lf 17475986545694) (lf 33738290859) (lf 33738290859)) (node (lf 38427) (lf 16247763818508) (lf 38427) (lf 38427)) (node (lf 215313) (lf 16374054809612) (lf 215313) (lf 215313))) (node (node (lf 25677872791) (lf 30089960464) (lf 25677872791) (lf 25677872791)) (node (lf 28642218693) (lf 15420568410152) (lf 28642218693) (lf 28642218693)) (node (lf 117349) (lf 15349720840234) (lf 117349) (lf 117349)) (node (lf 205119) (lf 12253580518420) (lf 205119) (lf 205119)))) (node (node (node (lf 18094597) (lf 203137) (lf 13494292351036) (lf 18094597)) (node (lf 8468059687) (lf 8738114216421400) (lf 8468059687) (lf 8468059687)) (node (lf 8318658068973708) (lf 17483234322478) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 34288293583) (lf 6696318960945160) (lf 34288293583) (lf 34288293583))) (node (node (lf 4830535840238408708) (lf 51199006) (lf 14315952304166) (lf 4830535840238408708)) (node (lf 16792832795796) (lf 12806265531420) (lf 16792832795796) (lf 16792832795796)) (node (lf 42519) (lf 8953900354302028) (lf 42519) (lf 42519)) (node (lf 33484559065) (lf 11291505739788) (lf 33484559065) (lf 33484559065))) (node (node (lf 41759383) (lf 20413165584) (lf 8386962519522364) (lf 41759383)) (node (lf 8202775069) (lf 25005945886) (lf 8202775069) (lf 8202775069)) (node (lf 128667) (lf 14522128550932) (lf 128667) (lf 128667)) (node (lf 218397) (lf 8387368393934860) (lf 218397) (lf 218397))) (node (node (lf 85667) (lf 17479744648208) (lf 85667) (lf 85667)) (node (lf 54366919) (lf 24979725356) (lf 54366919) (lf 54366919)) (node (lf 62245573) (lf 28369254456) (lf 62245573) (lf 62245573)) (node (lf 212301) (lf 6626364143719444) (lf 212301) (lf 212301)))) (node (node (node (lf 10228231) (lf 34142485520) (lf 16799269709932) (lf 10228231)) (node (lf 15449482771) (lf 27420301336) (lf 15449482771) (lf 15449482771)) (node (lf 107089) (lf 27696077876) (lf 107089) (lf 107089)) (node (lf 65924851) (lf 8315212405953544) (lf 65924851) (lf 65924851))) (node (node (lf 27824823943) (lf 30115938350) (lf 8389845784776742) (lf 27824823943)) (node (lf 16930540709014) (lf 17072526508060) (lf 16930540709014) (lf 16930540709014)) (node (lf 102039) (lf 14519709476872) (lf 102039) (lf 102039)) (node (lf 33355375) (lf 6625950753114124) (lf 33355375) (lf 33355375))) (node (node (lf 9857679021582344) (lf 14352) (lf 8600956045414468) (lf 9857679021582344)) (node (lf 8470158879) (lf 27400362024) (lf 8470158879) (lf 8470158879)) (node (lf 48671) (lf 25543353918) (lf 48671) (lf 48671)) (node (lf 204071) (lf 5851894829828110) (lf 204071) (lf 204071))) (node (node (lf 15692243223684) (lf 17484844941328) (lf 15692243223684) (lf 15692243223684)) (node (lf 31325523593) (lf 48788524) (lf 31325523593) (lf 31325523593)) (node (lf 64868007) (lf 15352410447934) (lf 64868007) (lf 64868007)) (node (lf 210263) (lf 6697969839011860) (lf 210263) (lf 210263)))) (node (node (node (lf 4757210232804084740) (lf 15415080173592) (lf 8596691142857764) (lf 4757210232804084740)) (node (lf 7664330261) (lf 14177439071260) (lf 7664330261) (lf 7664330261)) (node (lf 54894281) (lf 8739904949361718) (lf 54894281) (lf 54894281)) (node (lf 33484556981) (lf 8386818101245960) (lf 33484556981) (lf 33484556981))) (node (node (lf 75283) (lf 15418170064954) (lf 8316591358901290) (lf 75283)) (node (lf 10985778093510680) (lf 12528165345310) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 65385173) (lf 29972568076) (lf 65385173) (lf 65385173)) (node (lf 197891) (lf 6626363069977612) (lf 197891) (lf 197891))) (node (node (lf 49100427) (lf 33317474320) (lf 49100427) (lf 49100427)) (node (lf 97981) (lf 14043220831272) (lf 97981) (lf 97981)) (node (lf 58987) (lf 15347303863334) (lf 58987) (lf 58987)) (node (lf 219445) (lf 13075775778830) (lf 219445) (lf 219445))) (node (node (lf 14107824679) (lf 10878089968664) (lf 14107824679) (lf 14107824679)) (node (lf 54368971) (lf 17488066179116) (lf 54368971) (lf 54368971)) (node (lf 33481411273) (lf 9638995040264) (lf 33481411273) (lf 33481411273)) (node (lf 207203) (lf 16377289169956) (lf 207203) (lf 207203))))) (node (node (node (node (lf 99975) (lf 209269) (lf 23932727346) (lf 99975)) (node (lf 6051088909) (lf 13764315338776) (lf 6051088909) (lf 6051088909)) (node (lf 28105345677) (lf 14183613110318) (lf 28105345677) (lf 28105345677)) (node (lf 62248653) (lf 12253577372680) (lf 62248653) (lf 62248653))) (node (node (lf 40705675) (lf 21918930974) (lf 8317827504185380) (lf 40705675)) (node (lf 25414690469) (lf 26862443548) (lf 25414690469) (lf 25414690469)) (node (lf 32941386389) (lf 7473269960645704) (lf 32941386389) (lf 32941386389)) (node (lf 66973367) (lf 8172551308057612) (lf 66973367) (lf 66973367))) (node (node (lf 28635900549) (lf 55658068) (lf 16792815695928) (lf 28635900549)) (node (lf 25684694683) (lf 7260371382986782) (lf 25684694683) (lf 25684694683)) (node (lf 113363) (lf 15346492262414) (lf 113363) (lf 113363)) (node (lf 205077) (lf 7331287467587596) (lf 205077) (lf 205077))) (node (node (lf 7824008820894862) (lf 14042952394768) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 30791801541) (lf 54041640) (lf 30791801541) (lf 30791801541)) (node (lf 27576869) (lf 14527771484202) (lf 27576869) (lf 27576869)) (node (lf 200005) (lf 13490531108884) (lf 200005) (lf 200005)))) (node (node (node (lf 37032581) (lf 42752016) (lf 16380510395452) (lf 37032581)) (node (lf 14914706987) (lf 24467500056) (lf 14914706987) (lf 14914706987)) (node (lf 6020121941324106766) (lf 66649134) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 122605) (lf 8385168833792008) (lf 122605) (lf 122605))) (node (node (lf 53549706) (lf 28505319464) (lf 16789862903846) (lf 53549706)) (node (lf 8470687283) (lf 17479207775260) (lf 8470687283) (lf 8470687283)) (node (lf 111315) (lf 33340059726) (lf 111315) (lf 111315)) (node (lf 17144231350488) (lf 21511565324) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 48049811) (lf 14588952195088) (lf 8387374836385852) (lf 48049811)) (node (lf 21723557161004) (lf 8950595645378590) (lf 21723557161004) (lf 21723557161004)) (node (lf 25475661) (lf 14526155098132) (lf 25475661) (lf 25475661)) (node (lf 215327) (lf 8600948529221644) (lf 215327) (lf 215327))) (node (node (lf 7125357093) (lf 17069305270288) (lf 7125357093) (lf 7125357093)) (node (lf 54365831) (lf 34124356652) (lf 54365831) (lf 54365831)) (node (lf 60132005) (lf 31197024312) (lf 60132005) (lf 60132005)) (node (lf 213327) (lf 6697282644239380) (lf 213327) (lf 213327)))) (node (node (node (lf 43848327) (lf 26212323352) (lf 6696460157996068) (lf 43848327)) (node (lf 25146780339) (lf 28494047256) (lf 25146780339) (lf 25146780339)) (node (lf 13040393801) (lf 30112006196) (lf 13040393801) (lf 13040393801)) (node (lf 125557) (lf 12937530994696) (lf 125557) (lf 125557))) (node (node (lf 27690344074) (lf 47269428) (lf 13079533875242) (lf 27690344074)) (node (lf 7664855577) (lf 21218480158) (lf 7664855577) (lf 7664855577)) (node (lf 25473621) (lf 14523736024072) (lf 25473621) (lf 25473621)) (node (lf 34291445487) (lf 8314800625960972) (lf 34291445487) (lf 34291445487))) (node (node (lf 14864921996436) (lf 12803044293648) (lf 14864921996436) (lf 14864921996436)) (node (lf 11197297449266222) (lf 26862443560) (lf 11197297449266222) (lf 11197297449266222)) (node (lf 114335) (lf 14522669618212) (lf 114335) (lf 114335)) (node (lf 204075) (lf 6696319766251534) (lf 204075) (lf 204075))) (node (node (lf 5299825683971458054) (lf 10878086297624) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 29180138121) (lf 52465708) (lf 29180138121) (lf 29180138121)) (node (lf 16267907625) (lf 16248990390376) (lf 16267907625) (lf 16267907625)) (node (lf 210267) (lf 8599300335509524) (lf 210267) (lf 210267)))) (node (node (node (lf 4758337233298133510) (lf 17480959458328) (lf 12941289091108) (lf 4758337233298133510)) (node (lf 15719492147) (lf 24172843036) (lf 15719492147) (lf 15719492147)) (node (lf 59089613) (lf 30112530486) (lf 59089613) (lf 59089613)) (node (lf 17075377129652) (lf 8386955540200456) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 40708755) (lf 14045667956808) (lf 8600952555753514) (lf 40708755)) (node (lf 8471737899) (lf 14177439078430) (lf 8471737899) (lf 8471737899)) (node (lf 59093657) (lf 15346760174604) (lf 59093657) (lf 59093657)) (node (lf 203659) (lf 8174475453420556) (lf 203659) (lf 203659))) (node (node (lf 9998687764228108) (lf 24441804816) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 49903776) (lf 17479207775272) (lf 49903776) (lf 49903776)) (node (lf 124645) (lf 15349988228134) (lf 124645) (lf 124645)) (node (lf 219447) (lf 16374323245070) (lf 219447) (lf 219447))) (node (node (lf 14103628297) (lf 7258858749180952) (lf 14103628297) (lf 14103628297)) (node (lf 54367883) (lf 47212590) (lf 54367883) (lf 54367883)) (node (lf 29153899) (lf 8172413332232200) (lf 29153899) (lf 29153899)) (node (lf 202089) (lf 22322114598) (lf 202089) (lf 202089)))))) (node (node (node (node (node (lf 9733) (lf 200045) (lf 16240118650918) (lf 9733)) (node (lf 5370334616419582986) (lf 20413173784) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 14651005509) (lf 13768878748718) (lf 14651005509) (lf 14651005509)) (node (lf 62248619) (lf 6624438387743752) (lf 62248619) (lf 62248619))) (node (node (lf 26879528068) (lf 26220194844) (lf 16789594468388) (lf 26879528068)) (node (lf 8202250773) (lf 12081180) (lf 8202250773) (lf 8202250773)) (node (lf 42515) (lf 26892341306) (lf 42515) (lf 42515)) (node (lf 33354359) (lf 8599298724896776) (lf 33354359) (lf 33354359))) (node (node (lf 3898878469) (lf 52528712) (lf 16241715605554) (lf 3898878469)) (node (lf 5660817893911712794) (lf 12390725868574) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 47691) (lf 15349712975884) (lf 47691) (lf 47691)) (node (lf 206089) (lf 8597237677450252) (lf 206089) (lf 206089))) (node (node (lf 81439) (lf 33317476368) (lf 81439) (lf 81439)) (node (lf 104131) (lf 14183076237352) (lf 104131) (lf 104131)) (node (lf 118467) (lf 16246160021542) (lf 118467) (lf 118467)) (node (lf 212283) (lf 8316450161850382) (lf 212283) (lf 212283)))) (node (node (node (lf 99987) (lf 213919) (lf 16791485081650) (lf 99987)) (node (lf 8199096845) (lf 17062862805016) (lf 8199096845) (lf 8199096845)) (node (lf 31863442061) (lf 14596199980078) (lf 31863442061) (lf 31863442061)) (node (lf 12886153764588590) (lf 15964429144072) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 72205) (lf 12803741611038) (lf 6626366559638566) (lf 72205)) (node (lf 32930883221) (lf 23580) (lf 32930883221) (lf 32930883221)) (node (lf 8599858840176788) (lf 30117249096) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 16271594041) (lf 5991532539160588) (lf 16271594041) (lf 16271594041))) (node (node (lf 14592727393412) (lf 65095288) (lf 16244131530808) (lf 14592727393412)) (node (lf 8809175004832938) (lf 6556821374921758) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 128735) (lf 15349981936654) (lf 128735) (lf 128735)) (node (lf 217369) (lf 6909212438330380) (lf 217369) (lf 217369))) (node (node (lf 59064985) (lf 14043220831248) (lf 59064985) (lf 59064985)) (node (lf 8036082504795268) (lf 58769448) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30722597) (lf 16383600024618) (lf 30722597) (lf 30722597)) (node (lf 206151) (lf 11289873106964) (lf 206151) (lf 206151)))) (node (node (node (lf 43326085) (lf 26221245456) (lf 16244145182788) (lf 43326085)) (node (lf 14914706959) (lf 7191376222523416) (lf 14914706959) (lf 14914706959)) (node (lf 32132931215) (lf 24474840116) (lf 32132931215) (lf 32132931215)) (node (lf 121553) (lf 8174200038640648) (lf 121553) (lf 121553))) (node (node (lf 4165213703) (lf 27431573548) (lf 8316453383075878) (lf 4165213703)) (node (lf 5588619561984091174) (lf 52465692) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 108231) (lf 33344778336) (lf 108231) (lf 108231)) (node (lf 66975475) (lf 15964430192652) (lf 66975475) (lf 66975475))) (node (node (lf 78361) (lf 12072976) (lf 8389848737566780) (lf 78361)) (node (lf 97855) (lf 28495620126) (lf 97855) (lf 97855)) (node (lf 59095765) (lf 29973626916) (lf 59095765) (lf 59095765)) (node (lf 199973) (lf 11291506264078) (lf 199973) (lf 199973))) (node (node (lf 5263726380768838660) (lf 17482160576528) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 10890807817) (lf 14043220831276) (lf 10890807817) (lf 10890807817)) (node (lf 29150759) (lf 14526165583932) (lf 29150759) (lf 29150759)) (node (lf 206161) (lf 13076581085204) (lf 206161) (lf 206161)))) (node (node (node (lf 52252295) (lf 12803740038168) (lf 11704337454116) (lf 52252295)) (node (lf 8527424343074466) (lf 34131213336) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 13040392721) (lf 8949636793922614) (lf 13040392721) (lf 13040392721)) (node (lf 6705586425683814452) (lf 16373517938696) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 10876100105) (lf 15419383005238) (lf 6697972791801898) (lf 10876100105)) (node (lf 7664325145) (lf 14177439076382) (lf 7664325145) (lf 7664325145)) (node (lf 31769177) (lf 14527762571272) (lf 31769177) (lf 31769177)) (node (lf 17557083503806) (lf 6626088192068620) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 8141339) (lf 17475986537488) (lf 8141339) (lf 8141339)) (node (lf 66944695) (lf 23592) (lf 66944695) (lf 66944695)) (node (lf 15491736383696) (lf 14525353983012) (lf 15491736383696) (lf 15491736383696)) (node (lf 197939) (lf 11701384664078) (lf 197939) (lf 197939))) (node (node (lf 30913938566) (lf 12527360030744) (lf 30913938566) (lf 30913938566)) (node (lf 8177095005538440) (lf 14596199980076) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12674634408824872) (lf 16799283079276) (lf 12674634408824872) (lf 12674634408824872)) (node (lf 211297) (lf 22053679140) (lf 211297) (lf 211297))))) (node (node (node (node (lf 71301) (lf 205711) (lf 13079559568426) (lf 71301)) (node (lf 31590274699) (lf 14588952203288) (lf 31590274699) (lf 31590274699)) (node (lf 5984022775292528652) (lf 15418152481838) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65918635) (lf 11015016163336) (lf 65918635) (lf 65918635))) (node (node (lf 3938827) (lf 27431573532) (lf 8175715625236516) (lf 3938827)) (node (lf 15718443541) (lf 27400362012) (lf 15718443541) (lf 15718443541)) (node (lf 108179) (lf 28502960186) (lf 108179) (lf 108179)) (node (lf 65400563) (lf 5850382732893196) (lf 65400563) (lf 65400563))) (node (node (lf 11416119813) (lf 53577292) (lf 8601228507404338) (lf 11416119813)) (node (lf 25416263323) (lf 15414394379294) (lf 25416263323) (lf 25416263323)) (node (lf 42571) (lf 14527763619852) (lf 42571) (lf 42571)) (node (lf 206095) (lf 14312462643212) (lf 206095) (lf 206095))) (node (node (lf 10069198377856014) (lf 26862443536) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 5840188786643076100) (lf 52465704) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124611) (lf 28364533802) (lf 124611) (lf 124611)) (node (lf 198973) (lf 11291507836948) (lf 198973) (lf 198973)))) (node (node (node (lf 9703941) (lf 217471) (lf 31180509240) (lf 9703941)) (node (lf 10559440846080012) (lf 14176633773080) (lf 10559440846080012) (lf 10559440846080012)) (node (lf 8317833031813260) (lf 17482429013038) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 66969319) (lf 5992631513925640) (lf 66969319) (lf 66969319))) (node (node (lf 10346570253) (lf 14178131155998) (lf 12254361707558) (lf 10346570253)) (node (lf 32930876053) (lf 14042952394780) (lf 32930876053) (lf 32930876053)) (node (lf 61017) (lf 28507678796) (lf 61017) (lf 61017)) (node (lf 31773241) (lf 6695219986180108) (lf 31773241) (lf 31773241))) (node (node (lf 14430743) (lf 20408446992) (lf 16386939738168) (lf 14430743)) (node (lf 8809174868251802) (lf 8949358694788126) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 108187) (lf 16247764342798) (lf 108187) (lf 108187)) (node (lf 212253) (lf 8598062311177228) (lf 212253) (lf 212253))) (node (node (lf 22051) (lf 14043757704208) (lf 22051) (lf 22051)) (node (lf 20746823) (lf 66649128) (lf 20746823) (lf 20746823)) (node (lf 61196997) (lf 14526162962482) (lf 61196997) (lf 61196997)) (node (lf 216393) (lf 6626089265810452) (lf 216393) (lf 216393)))) (node (node (node (lf 51726981) (lf 30115938320) (lf 16248977021032) (lf 51726981)) (node (lf 10633247847107598) (lf 8739488605966360) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 8389164252632206) (lf 26890768436) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 30729779) (lf 6696731277808648) (lf 30729779) (lf 30729779))) (node (node (lf 10615537167) (lf 26220194862) (lf 8317827772620838) (lf 10615537167)) (node (lf 25683650215) (lf 54041628) (lf 25683650215) (lf 25683650215)) (node (lf 126687) (lf 14518635730952) (lf 126687) (lf 126687)) (node (lf 65918651) (lf 5851894561392652) (lf 65918651) (lf 65918651))) (node (node (lf 9857679021583380) (lf 27669313552) (lf 8598481338927166) (lf 9857679021583380)) (node (lf 8471207455) (lf 12081192) (lf 8471207455) (lf 8471207455)) (node (lf 49759) (lf 58540088) (lf 49759) (lf 49759)) (node (lf 208165) (lf 12940773718030) (lf 208165) (lf 208165))) (node (node (lf 30648912546) (lf 55617552) (lf 30648912546) (lf 30648912546)) (node (lf 5911824443228325896) (lf 17479207775276) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 61197991) (lf 16247776401468) (lf 61197991) (lf 61197991)) (node (lf 217429) (lf 16237689073684) (lf 217429) (lf 217429)))) (node (node (node (lf 9804456457) (lf 14178129583128) (lf 8174478674646052) (lf 9804456457)) (node (lf 92725) (lf 12528165338140) (lf 92725) (lf 92725)) (node (lf 30253883085) (lf 8950598866604086) (lf 30253883085) (lf 30253883085)) (node (lf 33484564149) (lf 7331286930716680) (lf 33484564149) (lf 33484564149))) (node (node (lf 18702439554060) (lf 13770116599866) (lf 8316453919946794) (lf 18702439554060)) (node (lf 10985778093516840) (lf 17475986542622) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 31765017) (lf 16385201724424) (lf 31765017) (lf 31765017)) (node (lf 100727928) (lf 8314938064915468) (lf 100727928) (lf 100727928))) (node (node (lf 41760395) (lf 27400359952) (lf 41760395) (lf 41760395)) (node (lf 34275686047) (lf 47212584) (lf 34275686047) (lf 34275686047)) (node (lf 15491735330976) (lf 16247770109988) (lf 15491735330976) (lf 15491735330976)) (node (lf 207155) (lf 8315213211259918) (lf 207155) (lf 207155))) (node (node (lf 5513169417) (lf 14588952197144) (lf 5513169417) (lf 5513169417)) (node (lf 104011) (lf 55617580) (lf 104011) (lf 104011)) (node (lf 33481412297) (lf 5850244757067784) (lf 33481412297) (lf 33481412297)) (node (lf 220075) (lf 14315704852516) (lf 220075) (lf 220075))))) (node (node (node (node (lf 71303) (lf 202101) (lf 16240655521834) (lf 71303)) (node (lf 16105366963338) (lf 17475181236248) (lf 16105366963338) (lf 16105366963338)) (node (lf 27567950477) (lf 17069305270318) (lf 27567950477) (lf 27567950477)) (node (lf 25028547102796) (lf 11291504691208) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 40704651) (lf 83484) (lf 8175853064191012) (lf 40704651)) (node (lf 15717386773) (lf 24172846108) (lf 15717386773) (lf 15717386773)) (node (lf 6128138514200037396) (lf 33334816826) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66973427) (lf 6694807669316620) (lf 66973427) (lf 66973427))) (node (node (lf 28635900563) (lf 54101582) (lf 15968178829368) (lf 28635900563)) (node (lf 25684698795) (lf 6415946446563358) (lf 25684698795) (lf 25684698795)) (node (lf 63003) (lf 16385202773004) (lf 63003) (lf 63003)) (node (lf 216337) (lf 16786373242892) (lf 216337) (lf 216337))) (node (node (lf 7821947101064334) (lf 33317477392) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 30789702341) (lf 17069842143272) (lf 30789702341) (lf 30789702341)) (node (lf 28627557) (lf 14525355555882) (lf 28627557) (lf 28627557)) (node (lf 209815) (lf 21513662484) (lf 209815) (lf 209815)))) (node (node (node (lf 9710085) (lf 26212315152) (lf 14318926078012) (lf 9710085)) (node (lf 6319525391) (lf 24199063576) (lf 6319525391) (lf 6319525391)) (node (lf 106063) (lf 58769454) (lf 106063) (lf 106063)) (node (lf 34288291535) (lf 7329637663262728) (lf 34288291535) (lf 34288291535))) (node (node (lf 37033092) (lf 24470383656) (lf 15965226037286) (lf 37033092)) (node (lf 16791892478100) (lf 13768341875740) (lf 16791892478100) (lf 16791892478100)) (node (lf 36375) (lf 34144844876) (lf 36375) (lf 36375)) (node (lf 17144231350488) (lf 11428944694284) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 40185479) (lf 12802238984208) (lf 7331843665856572) (lf 40185479)) (node (lf 8202770973) (lf 8949633572697118) (lf 8202770973) (lf 8202770973)) (node (lf 8811378329097370) (lf 14522665423892) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 220445) (lf 8598474628040716) (lf 220445) (lf 220445))) (node (node (lf 87715) (lf 14045636759568) (lf 87715) (lf 87715)) (node (lf 60658375) (lf 27400363052) (lf 60658375) (lf 60658375)) (node (lf 62245541) (lf 29979867192) (lf 62245541) (lf 62245541)) (node (lf 216397) (lf 8596688995374100) (lf 216397) (lf 216397)))) (node (node (node (lf 10231303) (lf 26212317208) (lf 5992772710976548) (lf 10231303)) (node (lf 5514450355327091730) (lf 8950869717981208) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 10892384841) (lf 8740316997789748) (lf 10892384841) (lf 10892384841)) (node (lf 64874163) (lf 8385581150655496) (lf 64874163) (lf 64874163))) (node (node (lf 21243958406) (lf 83502) (lf 12254898578474) (lf 21243958406)) (node (lf 16929599868054) (lf 58769436) (lf 16929599868054) (lf 16929599868054)) (node (lf 126615) (lf 15346490689544) (lf 126615) (lf 126615)) (node (lf 33353279) (lf 6696319497816076) (lf 33353279) (lf 33353279))) (node (node (lf 20574972553) (lf 21217950736) (lf 8601235755161704) (lf 20574972553)) (node (lf 17062194735) (lf 22568) (lf 17062194735) (lf 17062194735)) (node (lf 115423) (lf 31730778220) (lf 115423) (lf 115423)) (node (lf 208167) (lf 5992632319232014) (lf 208167) (lf 208167))) (node (node (lf 85543) (lf 65073168) (lf 85543) (lf 85543)) (node (lf 31327621829) (lf 17479744648236) (lf 31327621829) (lf 31327621829)) (node (lf 60657319) (lf 16247776925758) (lf 60657319) (lf 60657319)) (node (lf 214359) (lf 8316450967156756) (lf 214359) (lf 214359)))) (node (node (node (lf 4758336132710927364) (lf 15419375140888) (lf 12254093272100) (lf 4758336132710927364)) (node (lf 15718443571) (lf 17063668104220) (lf 15718443571) (lf 15718443571)) (node (lf 59089615) (lf 27696602166) (lf 59089615) (lf 59089615)) (node (lf 33484548789) (lf 6909211901459464) (lf 33484548789) (lf 33484548789))) (node (node (lf 13380115) (lf 15419384053818) (lf 8386960103603242) (lf 13380115)) (node (lf 10985778092986392) (lf 12803044300830) (lf 10985778092986392) (lf 10985778092986392)) (node (lf 56994457) (lf 14521858017292) (lf 56994457) (lf 56994457)) (node (lf 199555) (lf 6696731814679564) (lf 199555) (lf 199555))) (node (node (lf 12803069781130) (lf 20496) (lf 12803069781130) (lf 12803069781130)) (node (lf 50166433) (lf 14592978742312) (lf 50166433) (lf 50166433)) (node (lf 6381115388755739682) (lf 29974097958) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 210231) (lf 14312731078670) (lf 210231) (lf 210231))) (node (node (lf 14103629321) (lf 10878090492952) (lf 14103629321) (lf 14103629321)) (node (lf 61709003) (lf 66649132) (lf 61709003) (lf 61709003)) (node (lf 65393353) (lf 6624300948789256) (lf 65393353) (lf 65393353)) (node (lf 209251) (lf 16789606033444) (lf 209251) (lf 209251))))) (node (node (node (node (lf 75403) (lf 203659) (lf 12943194355762) (lf 75403)) (node (lf 14641550885) (lf 14039194294296) (lf 14641550885) (lf 14641550885)) (node (lf 29717011085) (lf 15420568410158) (lf 29717011085) (lf 29717011085)) (node (lf 62245581) (lf 21510516744) (lf 62245581) (lf 62245581))) (node (node (lf 44899979) (lf 26213898270) (lf 8319476771639332) (lf 44899979)) (node (lf 25414690453) (lf 27400363036) (lf 25414690453) (lf 25414690453)) (node (lf 32939281045) (lf 8739907365280840) (lf 32939281045) (lf 32939281045)) (node (lf 64868023) (lf 8313288797461516) (lf 64868023) (lf 64868023))) (node (node (lf 12389946041476) (lf 55617603) (lf 13494536666168) (lf 12389946041476)) (node (lf 33738815147) (lf 7893690085304350) (lf 33738815147) (lf 33738815147)) (node (lf 113355) (lf 15346760698894) (lf 113355) (lf 113355)) (node (lf 206101) (lf 8175712404011020) (lf 206101) (lf 206101))) (node (node (lf 7824008685366414) (lf 15417347172368) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 28642216581) (lf 17482429013032) (lf 28642216581) (lf 28642216581)) (node (lf 30726757) (lf 15971283161130) (lf 30726757) (lf 30726757)) (node (lf 202053) (lf 15964432289812) (lf 202053) (lf 202053)))) (node (node (node (lf 39129733) (lf 51140624) (lf 16792827258940) (lf 39129733)) (node (lf 14910510607) (lf 8949357889481752) (lf 14910510607) (lf 14910510607)) (node (lf 6020685853485732878) (lf 6556824327711796) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62771921) (lf 11425701448712) (lf 62771921) (lf 62771921))) (node (node (lf 27417449604) (lf 30115938344) (lf 6697972254930982) (lf 27417449604)) (node (lf 7664854567) (lf 14043757704220) (lf 7664854567) (lf 7664854567)) (node (lf 114393) (lf 34145369166) (lf 114393) (lf 114393)) (node (lf 33484820696) (lf 12940773193740) (lf 33484820696) (lf 33484820696))) (node (node (lf 41758343) (lf 15413589061648) (lf 8177093236006972) (lf 41758343)) (node (lf 21723557160988) (lf 27421874206) (lf 21723557160988) (lf 21723557160988)) (node (lf 25475613) (lf 15971277393940) (lf 25475613) (lf 25475613)) (node (lf 217375) (lf 8601223407130636) (lf 217375) (lf 217375))) (node (node (lf 6050564613) (lf 52465680) (lf 6050564613) (lf 6050564613)) (node (lf 8106588688450694) (lf 14042952394796) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8601235784829092) (lf 31730751544) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 215375) (lf 7330601346556948) (lf 215375) (lf 215375)))) (node (node (node (lf 52236935) (lf 21917358104) (lf 7329778860313636) (lf 52236935)) (node (lf 32662973107) (lf 8951419473799192) (lf 32662973107) (lf 32662973107)) (node (lf 10892382737) (lf 8952247865622580) (lf 10892382737) (lf 10892382737)) (node (lf 16271074901) (lf 13074970472456) (lf 16271074901) (lf 16271074901))) (node (node (lf 27690344070) (lf 51210292) (lf 13491852308522) (lf 27690344070)) (node (lf 16255315509) (lf 12390725865502) (lf 16255315509) (lf 16255315509)) (node (lf 23374409) (lf 28355620872) (lf 23374409) (lf 23374409)) (node (lf 34291441343) (lf 8385169370662924) (lf 34291441343) (lf 34291441343))) (node (node (lf 14863981684872) (lf 13765120637968) (lf 14863981684872) (lf 14863981684872)) (node (lf 50165431) (lf 27669322792) (lf 50165431) (lf 50165431)) (node (lf 115297) (lf 15347303339044) (lf 115297) (lf 115297)) (node (lf 207147) (lf 8314800894396430) (lf 207147) (lf 207147))) (node (node (lf 5299825684776764422) (lf 20411594776) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 31327621769) (lf 14183613110316) (lf 31327621769) (lf 31327621769)) (node (lf 12674634408839240) (lf 16386432490600) (lf 12674634408839240) (lf 12674634408839240)) (node (lf 212315) (lf 8601224480872468) (lf 212315) (lf 212315)))) (node (node (node (lf 4758337233298133508) (lf 26213891100) (lf 13078728568868) (lf 4758337233298133508)) (node (lf 7126927893) (lf 26862440476) (lf 7126927893) (lf 7126927893)) (node (lf 59089609) (lf 8952248134058038) (lf 59089609) (lf 59089609)) (node (lf 17075377121460) (lf 7331836686534664) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 47000211) (lf 14595423774792) (lf 8390121199556650) (lf 47000211)) (node (lf 8202774059) (lf 14589757511710) (lf 8202774059) (lf 8202774059)) (node (lf 65385161) (lf 14522663326732) (lf 65385161) (lf 65385161)) (node (lf 205711) (lf 8315212942824460) (lf 205711) (lf 205711))) (node (node (lf 9998691925767188) (lf 24979724304) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 35395) (lf 13768878748712) (lf 35395) (lf 35395)) (node (lf 117443) (lf 15350793537574) (lf 117443) (lf 117443)) (node (lf 198969) (lf 6697969033705486) (lf 198969) (lf 198969))) (node (node (lf 14107824649) (lf 7469964983286808) (lf 14107824649) (lf 14107824649)) (node (lf 8247326714725514) (lf 17478939338798) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 28628523) (lf 8313150821636104) (lf 28628523) (lf 28628523)) (node (lf 204137) (lf 12941583743014) (lf 204137) (lf 204137)))))) (node (node (node (node (node (lf 9735) (lf 203117) (lf 12254925841450) (lf 9735)) (node (lf 5372023466279846922) (lf 12389920559128) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 10891856397) (lf 14043757704238) (lf 10891856397) (lf 10891856397)) (node (lf 65920747) (lf 6694807132445704) (lf 65920747) (lf 65920747))) (node (node (lf 13764332424324) (lf 25007256604) (lf 6697971986495524) (lf 13764332424324)) (node (lf 15719494197) (lf 24441804828) (lf 15719494197) (lf 15719494197)) (node (lf 109267) (lf 27429214266) (lf 109267) (lf 109267)) (node (lf 31780407) (lf 8319473013542920) (lf 31780407) (lf 31780407))) (node (node (lf 7121154581) (lf 17481641819208) (lf 16379155083314) (lf 7121154581)) (node (lf 25685227187) (lf 12528165346334) (lf 25685227187) (lf 25685227187)) (node (lf 63069) (lf 13075512851468) (lf 63069) (lf 63069)) (node (lf 208137) (lf 12938067865612) (lf 208137) (lf 208137))) (node (node (lf 10069194215795726) (lf 22544) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 100933) (lf 14595394670632) (lf 100933) (lf 100933)) (node (lf 124651) (lf 16247770634278) (lf 124651) (lf 124651)) (node (lf 215355) (lf 8386818906552334) (lf 215355) (lf 215355)))) (node (node (node (lf 6836920372497540) (lf 210303) (lf 25274906680) (lf 6836920372497540)) (node (lf 14645746213) (lf 39868440) (lf 14645746213) (lf 14645746213)) (node (lf 31867640461) (lf 15420836846638) (lf 31867640461) (lf 31867640461)) (node (lf 12885122300288046) (lf 16239307053064) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 3896777221) (lf 13765814292510) (lf 6696735304340518) (lf 3896777221)) (node (lf 25414683285) (lf 34124356636) (lf 25414683285) (lf 25414683285)) (node (lf 8600133718083732) (lf 33338486856) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 31779433) (lf 6273007517968396) (lf 31779433) (lf 31779433))) (node (node (lf 14592728181380) (lf 65111672) (lf 15970863194168) (lf 14592728181380)) (node (lf 8809175004832922) (lf 7049402587835422) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 114331) (lf 15352397864974) (lf 114331) (lf 114331)) (node (lf 218393) (lf 7331424906542092) (lf 218393) (lf 218393))) (node (node (lf 30107057304) (lf 15417615608848) (lf 30107057304) (lf 30107057304)) (node (lf 8036632260609156) (lf 17484844941352) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 26511909) (lf 16385210637354) (lf 26511909) (lf 26511909)) (node (lf 211273) (lf 6625951826855956) (lf 211273) (lf 211273)))) (node (node (node (lf 51714693) (lf 26894700560) (lf 16381584137284) (lf 51714693)) (node (lf 10629947297647630) (lf 7261744967225368) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 32132404879) (lf 8949361647578164) (lf 32132404879) (lf 32132404879)) (node (lf 119505) (lf 8314937528044552) (lf 119505) (lf 119505))) (node (node (lf 6316368399) (lf 30115938348) (lf 8386822127777830) (lf 6316368399)) (node (lf 5588619561984091158) (lf 14183613110300) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 126675) (lf 8953903038656608) (lf 126675) (lf 126675)) (node (lf 66975467) (lf 16239308101644) (lf 66975467) (lf 66975467))) (node (node (lf 7656974857) (lf 24979716112) (lf 8600954971672636) (lf 7656974857)) (node (lf 8471211567) (lf 30106239006) (lf 8471211567) (lf 8471211567)) (node (lf 59095757) (lf 28364587050) (lf 59095757) (lf 59095757)) (node (lf 202021) (lf 11428945218574) (lf 202021) (lf 202021))) (node (node (lf 5263726381305709572) (lf 17070110579728) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 14112033289) (lf 14180660309036) (lf 14112033289) (lf 14112033289)) (node (lf 62771943) (lf 15971287879740) (lf 62771943) (lf 62771943)) (node (lf 211285) (lf 13488899518484) (lf 211285) (lf 211285)))) (node (node (node (lf 6977933276680327) (lf 13765812719640) (lf 6626366291203108) (lf 6977933276680327)) (node (lf 8527149196461202) (lf 21216902172) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 13040390673) (lf 7191380249055286) (lf 13040390673) (lf 13040390673)) (node (lf 13096641922902068) (lf 16785836371976) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 10876099081) (lf 47793718) (lf 6909079025907754) (lf 10876099081)) (node (lf 16255314473) (lf 14589757509662) (lf 16255314473) (lf 16255314473)) (node (lf 25473561) (lf 15352396292104) (lf 25473561) (lf 25473561)) (node (lf 17556546632894) (lf 6696456936770572) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 15481371) (lf 12079120) (lf 15481371) (lf 15481371)) (node (lf 66944671) (lf 34124356648) (lf 66944671) (lf 66944671)) (node (lf 7931769028452512) (lf 15349987703844) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 199987) (lf 6626363338413070) (lf 199987) (lf 199987))) (node (node (lf 15829951136902) (lf 12802238986264) (lf 15829951136902) (lf 15829951136902)) (node (lf 8177644761352328) (lf 17070110579756) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12674634408300584) (lf 5005819820644360) (lf 12674634408300584) (lf 12674634408300584)) (node (lf 213345) (lf 12941315307556) (lf 213345) (lf 213345))))) (node (node (node (node (lf 75397) (lf 218023) (lf 13491876431914) (lf 75397)) (node (lf 25009407114) (lf 15413589069848) (lf 25009407114) (lf 25009407114)) (node (lf 5984586550283113484) (lf 17067426214958) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 61707947) (lf 10188750858248) (lf 61707947) (lf 61707947))) (node (node (lf 11278859) (lf 28496930844) (lf 8316453114640420) (lf 11278859)) (node (lf 8201194005) (lf 27669321756) (lf 8201194005) (lf 8201194005)) (node (lf 109141) (lf 8741142436823098) (lf 109141) (lf 109141)) (node (lf 66974455) (lf 5991120222297100) (lf 66974455) (lf 66974455))) (node (node (lf 11422415381) (lf 17482178690124) (lf 13081949796408) (lf 11422415381)) (node (lf 33738290867) (lf 17063668112414) (lf 33738290867) (lf 33738290867)) (node (lf 42523) (lf 15971275296780) (lf 42523) (lf 42523)) (node (lf 211217) (lf 15961736376332) (lf 211217) (lf 211217))) (node (node (lf 5155429569463331854) (lf 27400363024) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5840189336398889988) (lf 17481623703592) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124579) (lf 29975146538) (lf 124579) (lf 124579)) (node (lf 199997) (lf 11428946791444) (lf 199997) (lf 199997)))) (node (node (node (lf 18092549) (lf 219519) (lf 31717382200) (lf 18092549)) (node (lf 10562741395018764) (lf 39869464) (lf 10562741395018764) (lf 10562741395018764)) (node (lf 8318658068976780) (lf 17070915889198) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 62770895) (lf 11288262494216) (lf 62770895) (lf 62770895))) (node (node (lf 10346576397) (lf 14594742986782) (lf 12941557526566) (lf 10346576397)) (node (lf 12943601780884) (lf 47212572) (lf 12943601780884) (lf 12943601780884)) (node (lf 45591) (lf 30118297676) (lf 45591) (lf 45591)) (node (lf 31765049) (lf 7328538688497676) (lf 31765049) (lf 31765049))) (node (node (lf 14433815) (lf 10878086295568) (lf 16799258171448) (lf 14433815)) (node (lf 96829) (lf 7471889933956126) (lf 96829) (lf 96829)) (node (lf 128715) (lf 16385203297294) (lf 128715) (lf 128715)) (node (lf 215325) (lf 7331837223405580) (lf 215325) (lf 215325))) (node (node (lf 26147) (lf 17067426214928) (lf 26147) (lf 26147)) (node (lf 27041351) (lf 24172846124) (lf 27041351) (lf 27041351)) (node (lf 61196965) (lf 15971285258290) (lf 61196965) (lf 61196965)) (node (lf 221513) (lf 6274520420209684) (lf 221513) (lf 221513)))) (node (node (node (lf 69127) (lf 83472) (lf 16798732839016) (lf 69127)) (node (lf 91699) (lf 26883428376) (lf 91699) (lf 91699)) (node (lf 8389164252630158) (lf 27427641396) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 65923827) (lf 7330049980126216) (lf 65923827) (lf 65923827))) (node (node (lf 4866635141830415366) (lf 25007256622) (lf 8388196517322790) (lf 4866635141830415366)) (node (lf 13081309170838) (lf 55617564) (lf 13081309170838) (lf 13081309170838)) (node (lf 114327) (lf 15343269451784) (lf 114327) (lf 114327)) (node (lf 17488499299514) (lf 5992632050796556) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 5047131659050690568) (lf 30089951248) (lf 8600955240108094) (lf 5047131659050690568)) (node (lf 17062196783) (lf 24172845096) (lf 17062196783) (lf 17062196783)) (node (lf 48719) (lf 28369305660) (lf 48719) (lf 48719)) (node (lf 197927) (lf 16376747580430) (lf 197927) (lf 197927))) (node (node (lf 30644978820) (lf 17072526508048) (lf 30644978820) (lf 30644978820)) (node (lf 5912387943877872648) (lf 14043757704236) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62770887) (lf 16385215355964) (lf 62770887) (lf 62770887)) (node (lf 218453) (lf 16375128551444) (lf 218453) (lf 218453)))) (node (node (node (lf 9808650761) (lf 14182424550424) (lf 8315216164049956) (lf 9808650761)) (node (lf 8202250803) (lf 13765120637980) (lf 8202250803) (lf 8202250803)) (node (lf 54894285) (lf 27428165686) (lf 54894285) (lf 54894285)) (node (lf 32947153589) (lf 8175711867140104) (lf 32947153589) (lf 32947153589))) (node (node (lf 18702439554056) (lf 14044994508858) (lf 8386822664648746) (lf 18702439554056)) (node (lf 10985778093516824) (lf 21218482206) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 59093717) (lf 15343538936844) (lf 59093717) (lf 59093717)) (node (lf 51572699232) (lf 8385306809617420) (lf 51572699232) (lf 51572699232))) (node (node (lf 49102491) (lf 28476198928) (lf 49102491) (lf 49102491)) (node (lf 34275683999) (lf 17478939338792) (lf 34275683999) (lf 34275683999)) (node (lf 52837) (lf 16385209064484) (lf 52837) (lf 52837)) (node (lf 208179) (lf 8386131711779854) (lf 208179) (lf 208179))) (node (node (lf 14103629349) (lf 17062862796824) (lf 14103629349) (lf 14103629349)) (node (lf 20748875) (lf 58769452) (lf 20748875) (lf 20748875)) (node (lf 65393381) (lf 5990982246471688) (lf 65393381) (lf 65393381)) (node (lf 221537) (lf 15964972306468) (lf 221537) (lf 221537))))) (node (node (node (node (lf 75399) (lf 205173) (lf 16378094476330) (lf 75399)) (node (lf 16105366963338) (lf 12527360038936) (lf 16105366963338) (lf 16105366963338)) (node (lf 31863445133) (lf 52465710) (lf 31863445133) (lf 31863445133)) (node (lf 25028547102764) (lf 11428943645704) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 44898955) (lf 99868) (lf 8316590553594916) (lf 44898955)) (node (lf 5552520258781471764) (lf 24441805852) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 6128983214411523092) (lf 34140126266) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64874167) (lf 6905913903422476) (lf 64874167) (lf 64874167))) (node (node (lf 28628560517) (lf 15421668114516) (lf 16243057784888) (lf 28628560517)) (node (lf 25684698779) (lf 6556683935967262) (lf 25684698779) (lf 25684698779)) (node (lf 6237280849675981850) (lf 16795909023756) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 220433) (lf 6697968765270028) (lf 220433) (lf 220433))) (node (node (lf 7824008820896918) (lf 23568) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 27567426181) (lf 53516328) (lf 27567426181) (lf 27567426181)) (node (lf 30724709) (lf 15349989276714) (lf 30724709) (lf 30724709)) (node (lf 222127) (lf 12940775290900) (lf 222127) (lf 222127)))) (node (node (node (lf 18098693) (lf 51132432) (lf 15968193531964) (lf 18098693)) (node (lf 14910510631) (lf 7049401782529048) (lf 14910510631) (lf 14910510631)) (node (lf 14919441935) (lf 17484844941358) (lf 14919441935) (lf 14919441935)) (node (lf 17486886587598) (lf 8174062599686152) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 27417449604) (lf 26220194856) (lf 16240104992806) (lf 27417449604)) (node (lf 16792832788628) (lf 14043220831260) (lf 16792832788628) (lf 16792832788628)) (node (lf 60951) (lf 28508203086) (lf 60951) (lf 60951)) (node (lf 33484826856) (lf 11703822603276) (lf 33484826856) (lf 33484826856))) (node (node (lf 48050839) (lf 13764315328528) (lf 8176268602279996) (lf 48050839)) (node (lf 8201198109) (lf 8739489411272734) (lf 8201198109) (lf 8201198109)) (node (lf 113245) (lf 28358766612) (lf 113245) (lf 113245)) (node (lf 210207) (lf 8317824282959884) (lf 210207) (lf 210207))) (node (node (lf 91811) (lf 14595394670608) (lf 91811) (lf 91811)) (node (lf 52792967) (lf 27669322796) (lf 52792967) (lf 52792967)) (node (lf 64342725) (lf 28371355704) (lf 64342725) (lf 64342725)) (node (lf 221517) (lf 12251945788436) (lf 221517) (lf 221517)))) (node (node (node (lf 37556871) (lf 11222520970264) (lf 11429459545124) (lf 37556871)) (node (lf 5516420955310679586) (lf 7473263518194712) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 13040393805) (lf 28501387316) (lf 13040393805) (lf 13040393805)) (node (lf 65922739) (lf 6626912288924680) (lf 65922739) (lf 65922739))) (node (node (lf 14177456166022) (lf 99886) (lf 8597241703982122) (lf 14177456166022)) (node (lf 16930540702870) (lf 65073180) (lf 16930540702870) (lf 16930540702870)) (node (lf 8670640303869078) (lf 14522662278152) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33349183) (lf 7329638200133644) (lf 33349183) (lf 33349183))) (node (node (lf 21649238665) (lf 21218475024) (lf 21649238665) (lf 21649238665)) (node (lf 17062194719) (lf 24441805864) (lf 17062194719) (lf 17062194719)) (node (lf 114383) (lf 31733923948) (lf 114383) (lf 114383)) (node (lf 197931) (lf 11289067800590) (lf 197931) (lf 197931))) (node (node (lf 7394316839) (lf 17488066179088) (lf 7394316839) (lf 7394316839)) (node (lf 29178038921) (lf 14045636759596) (lf 29178038921) (lf 29178038921)) (node (lf 8671741968485542) (lf 16385215880254) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 217431) (lf 8386819711858708) (lf 217431) (lf 217431)))) (node (node (node (lf 4758337232222555140) (lf 42807320) (lf 6626916047021092) (lf 4758337232222555140)) (node (lf 8201201189) (lf 41434140) (lf 8201201189) (lf 8201201189)) (node (lf 30253882057) (lf 28501911606) (lf 30253882057) (lf 30253882057)) (node (lf 32943483573) (lf 7331424369671176) (lf 32943483573) (lf 32943483573))) (node (node (lf 4938833749578622995) (lf 48842298) (lf 8317828309491754) (lf 4938833749578622995)) (node (lf 95803) (lf 13765120645150) (lf 95803) (lf 95803)) (node (lf 59093705) (lf 15346491738124) (lf 59093705) (lf 59093705)) (node (lf 201607) (lf 6907838048785420) (lf 201607) (lf 201607))) (node (node (lf 8194894349) (lf 34124353552) (lf 8194894349) (lf 8194894349)) (node (lf 97953) (lf 17066889341992) (lf 97953) (lf 97953)) (node (lf 118501) (lf 14525086070822) (lf 118501) (lf 118501)) (node (lf 213303) (lf 15962004811790) (lf 213303) (lf 213303))) (node (node (lf 7661177353) (lf 6344065068055576) (lf 7661177353) (lf 7661177353)) (node (lf 53843595) (lf 12531118139438) (lf 53843595) (lf 53843595)) (node (lf 17073763371208) (lf 6694669693491208) (lf 17073763371208) (lf 17073763371208)) (node (lf 199017) (lf 11704633152550) (lf 199017) (lf 199017))))) (node (node (node (node (lf 83595) (lf 215971) (lf 13080633310258) (lf 83595)) (node (lf 8199099917) (lf 14176633772056) (lf 8199099917) (lf 8199099917)) (node (lf 31864494733) (lf 17069842143278) (lf 31864494733) (lf 31864494733)) (node (lf 31871060172) (lf 12940772145160) (lf 31871060172) (lf 31871060172))) (node (node (lf 53288587) (lf 26213899294) (lf 8600951750447140) (lf 53288587)) (node (lf 32932981427) (lf 27669322780) (lf 32932981427) (lf 32932981427)) (node (lf 8600134121530564) (lf 27701320776) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 8953906156129462) (lf 8383657542163468) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 14588969297028) (lf 55674452) (lf 14319173532728) (lf 14588969297028)) (node (lf 25145726619) (lf 8738115021727774) (lf 25145726619) (lf 25145726619)) (node (lf 128733) (lf 15347297571854) (lf 128733) (lf 128733)) (node (lf 211225) (lf 8316449893414924) (lf 211225) (lf 211225))) (node (node (lf 42286745) (lf 47212560) (lf 42286745) (lf 42286745)) (node (lf 30789700229) (lf 17070915889192) (lf 30789700229) (lf 30789700229)) (node (lf 28625477) (lf 15972893773866) (lf 28625477) (lf 28625477)) (node (lf 204101) (lf 16239310198804) (lf 204101) (lf 204101)))) (node (node (node (lf 43324037) (lf 51141648) (lf 13494560786494) (lf 43324037)) (node (lf 8468057615) (lf 7049676660438040) (lf 8468057615) (lf 8468057615)) (node (lf 6020685853485730830) (lf 7190143030029364) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 122601) (lf 6626087655197704) (lf 122601) (lf 122601))) (node (node (lf 53549700) (lf 83496) (lf 6909078489036838) (lf 53549700)) (node (lf 8470687271) (lf 48788508) (lf 8470687271) (lf 8470687271)) (node (lf 111303) (lf 30120394836) (lf 111303) (lf 111303)) (node (lf 33484296408) (lf 13078212148236) (lf 33484296408) (lf 33484296408))) (node (node (lf 48053911) (lf 17062862794768) (lf 8317830725410876) (lf 48053911)) (node (lf 21723555584028) (lf 8950870523287582) (lf 21723555584028) (lf 21723555584028)) (node (lf 24422989) (lf 16246155302932) (lf 24422989) (lf 24422989)) (node (lf 218399) (lf 11015017736206) (lf 218399) (lf 218399))) (node (node (lf 5262036981152760836) (lf 17481623703568) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 102985) (lf 47212588) (lf 102985) (lf 102985)) (node (lf 118375) (lf 32002333752) (lf 118375) (lf 118375)) (node (lf 216399) (lf 8315763772384276) (lf 216399) (lf 216399)))) (node (node (node (lf 43851399) (lf 26212325400) (lf 8174203796737060) (lf 43851399)) (node (lf 32664022707) (lf 8741137873420312) (lf 32664022707) (lf 32664022707)) (node (lf 13040393745) (lf 33333243956) (lf 13040393745) (lf 13040393745)) (node (lf 16271067733) (lf 14311925772296) (lf 16271067733) (lf 16271067733))) (node (node (lf 14177456166022) (lf 12806293058614) (lf 15965762908202) (lf 14177456166022)) (node (lf 7664849433) (lf 12528165343262) (lf 7664849433) (lf 7664849433)) (node (lf 31765077) (lf 29966233608) (lf 31765077) (lf 31765077)) (node (lf 34290392767) (lf 8596275604768780) (lf 34290392767) (lf 34290392767))) (node (node (lf 14864921996424) (lf 15414394371088) (lf 14864921996424) (lf 14864921996424)) (node (lf 50165407) (lf 28476202024) (lf 50165407) (lf 50165407)) (node (lf 12391577405141072) (lf 29973573668) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 216365) (lf 6626088460504078) (lf 216365) (lf 216365))) (node (node (lf 31052353159) (lf 20412643352) (lf 31052353159) (lf 31052353159)) (node (lf 31329718921) (lf 15420568410156) (lf 31329718921) (lf 31329718921)) (node (lf 12674634408839208) (lf 16798746208360) (lf 12674634408839208) (lf 12674634408839208)) (node (lf 215387) (lf 11429486808100) (lf 215387) (lf 215387)))) (node (node (node (lf 27017941639) (lf 51140636) (lf 15964957601828) (lf 27017941639)) (node (lf 15717393957) (lf 27669319708) (lf 15717393957) (lf 15717393957)) (node (lf 15421268400328) (lf 33333768246) (lf 15421268400328) (lf 15421268400328)) (node (lf 16868812368052) (lf 8177086256685064) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 76309) (lf 15420057501768) (lf 8601227433662506) (lf 76309)) (node (lf 8471209515) (lf 17063668111390) (lf 8471209515) (lf 8471209515)) (node (lf 56988313) (lf 14523737072652) (lf 56988313) (lf 56988313)) (node (lf 207763) (lf 8385581687526412) (lf 207763) (lf 207763))) (node (node (lf 9998691925767180) (lf 26862442512) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 36419) (lf 48788520) (lf 36419) (lf 36419)) (node (lf 117411) (lf 14527770435622) (lf 117411) (lf 117411)) (node (lf 202041) (lf 6909075267811342) (lf 202041) (lf 202041))) (node (node (lf 87595) (lf 8736602387921944) (lf 87595) (lf 87595)) (node (lf 105037) (lf 12806265531438) (lf 105037) (lf 105037)) (node (lf 29152811) (lf 5780013451320328) (lf 29152811) (lf 29152811)) (node (lf 207209) (lf 13079022697510) (lf 207209) (lf 207209)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 204141) (lf 22858985514) (lf 4650039322884967428)) (node (lf 5372024290913567754) (lf 12802238992408) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 14651005453) (lf 14181197181998) (lf 14651005453) (lf 14651005453)) (node (lf 62772939) (lf 7328125834763272) (lf 62772939) (lf 62772939))) (node (node (lf 26883461766) (lf 26221245468) (lf 6909078220601380) (lf 26883461766)) (node (lf 7664323093) (lf 24979724316) (lf 7664323093) (lf 7664323093)) (node (lf 108227) (lf 8950874281383994) (lf 108227) (lf 108227)) (node (lf 31254071) (lf 11014211902476) (lf 31254071) (lf 31254071))) (node (node (lf 11416121877) (lf 14595960645708) (lf 16791473516594) (lf 11416121877)) (node (lf 25685227179) (lf 12803044301854) (lf 25685227179) (lf 25685227179)) (node (lf 47643) (lf 15349981412364) (lf 47643) (lf 47643)) (node (lf 198925) (lf 13075507343372) (lf 198925) (lf 198925))) (node (node (lf 10069198377858070) (lf 24441805840) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 11428729413) (lf 15420031537192) (lf 11428729413) (lf 11428729413)) (node (lf 120515) (lf 16385209588774) (lf 120515) (lf 120515)) (node (lf 217403) (lf 8598062579612686) (lf 217403) (lf 217403)))) (node (node (node (lf 68101) (lf 211867) (lf 25543343160) (lf 68101)) (node (lf 14641547789) (lf 12802238995480) (lf 14641547789) (lf 14641547789)) (node (lf 8318658068976836) (lf 17070110579758) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 66969323) (lf 16789062871048) (lf 66969323) (lf 66969323))) (node (node (lf 6047408653) (lf 13770109259806) (lf 8174478943081510) (lf 6047408653)) (node (lf 32932981413) (lf 12531118139420) (lf 32932981413) (lf 32932981413)) (node (lf 45651) (lf 34143796296) (lf 45651) (lf 45651)) (node (lf 31779385) (lf 10189287729164) (lf 31779385) (lf 31779385))) (node (node (lf 77335) (lf 66668158) (lf 16248963387448) (lf 77335)) (node (lf 8809175004828826) (lf 8738252460682270) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 108235) (lf 15972886433806) (lf 108235) (lf 108235)) (node (lf 220441) (lf 8316587332369420) (lf 220441) (lf 220441))) (node (node (lf 18979) (lf 47737872) (lf 18979) (lf 18979)) (node (lf 8036632797480068) (lf 65073192) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62247653) (lf 16795916888106) (lf 62247653) (lf 62247653)) (node (lf 213321) (lf 7329639273875476) (lf 213321) (lf 213321)))) (node (node (node (lf 43330181) (lf 27431573520) (lf 16793901000772) (lf 43330181)) (node (lf 10633247847109670) (lf 7472851201331224) (lf 10633247847109670) (lf 10633247847109670)) (node (lf 8389164252632262) (lf 25011713076) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32005804240) (lf 11700579357704) (lf 32005804240) (lf 32005804240))) (node (node (lf 10611335695) (lf 83500) (lf 7331428396203046) (lf 10611335695)) (node (lf 5588619561984085014) (lf 17069842143260) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 108183) (lf 34150087776) (lf 108183) (lf 108183)) (node (lf 66975419) (lf 16376747056140) (lf 66975419) (lf 66975419))) (node (node (lf 9855475836790792) (lf 26862434320) (lf 8390123615475772) (lf 9855475836790792)) (node (lf 8471211551) (lf 33327476766) (lf 8471211551) (lf 8471211551)) (node (lf 58043085) (lf 29975199786) (lf 58043085) (lf 58043085)) (node (lf 204069) (lf 11703823127566) (lf 204069) (lf 204069))) (node (node (lf 30783392389) (lf 54041616) (lf 30783392389) (lf 30783392389)) (node (lf 14114132489) (lf 17066889341996) (lf 14114132489) (lf 14114132489)) (node (lf 64869095) (lf 15972898492476) (lf 64869095) (lf 64869095)) (node (lf 212309) (lf 14313536385044) (lf 212309) (lf 212309)))) (node (node (node (lf 70153) (lf 13770107686936) (lf 6696735035905060) (lf 70153)) (node (lf 8527424074368146) (lf 21218475036) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 11827525788405776) (lf 7261748993757238) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 13096848483985460) (lf 6697968228399112) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 18693983049736) (lf 51211318) (lf 7331291494119466) (lf 18693983049736)) (node (lf 16255314457) (lf 17063668109342) (lf 16255314457) (lf 16255314457)) (node (lf 31765065) (lf 15972884860936) (lf 31765065) (lf 31765065)) (node (lf 8989227831901374) (lf 7329775639088140) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 15482395) (lf 24441802768) (lf 15482395) (lf 15482395)) (node (lf 25684700831) (lf 15417347172392) (lf 25684700831) (lf 25684700831)) (node (lf 15491736383648) (lf 15972892200996) (lf 15491736383648) (lf 15491736383648)) (node (lf 202035) (lf 7330050785432590) (lf 202035) (lf 202035))) (node (node (lf 15829951136902) (lf 13764315330584) (lf 15829951136902) (lf 15829951136902)) (node (lf 8177645701663880) (lf 54041644) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65393383) (lf 11013942417416) (lf 65393383) (lf 65393383)) (node (lf 215393) (lf 13078754262052) (lf 215393) (lf 215393))))) (node (node (node (node (lf 83589) (lf 199029) (lf 14316510158890) (lf 83589)) (node (lf 31455794850) (lf 17062862802968) (lf 31455794850) (lf 31455794850)) (node (lf 28105348749) (lf 48788526) (lf 28105348749) (lf 28105348749)) (node (lf 8812479994762410) (lf 6695219449309192) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 11279883) (lf 28505319452) (lf 8386821859342372) (lf 11279883)) (node (lf 15719492133) (lf 28476200988) (lf 15719492133) (lf 15719492133)) (node (lf 15725791765) (lf 30113579066) (lf 15725791765) (lf 15725791765)) (node (lf 65400551) (lf 9776970865676) (lf 65400551) (lf 65400551))) (node (node (lf 4974933052512019460) (lf 14596229081166) (lf 13494268229688) (lf 4974933052512019460)) (node (lf 25416259227) (lf 41442334) (lf 25416259227) (lf 25416259227)) (node (lf 63051) (lf 16246153205772) (lf 63051) (lf 63051)) (node (lf 213265) (lf 16236615331852) (lf 213265) (lf 213265))) (node (node (lf 21650814607) (lf 27669322768) (lf 21650814607) (lf 21650814607)) (node (lf 5840189336935760900) (lf 14595931543592) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8530729332999330) (lf 14525087119402) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 203069) (lf 11703824700436) (lf 203069) (lf 203069)))) (node (node (node (lf 9705989) (lf 199041) (lf 32791128120) (lf 9705989)) (node (lf 10562741395015692) (lf 7471476811786264) (lf 10562741395015692) (lf 10562741395015692)) (node (lf 8318657665534092) (lf 55617582) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 66969295) (lf 6625950216243208) (lf 66969295) (lf 66969295))) (node (node (lf 4830534739116168196) (lf 42810398) (lf 13078997004326) (lf 4830534739116168196)) (node (lf 16792832795812) (lf 17478939338780) (lf 16792832795812) (lf 16792832795812)) (node (lf 42567) (lf 33339535436) (lf 42567) (lf 42567)) (node (lf 33485089513) (lf 8595176093132812) (lf 33485089513) (lf 33485089513))) (node (node (lf 40185491) (lf 20412641296) (lf 8316593774820412) (lf 40185491)) (node (lf 8202775085) (lf 8738527338591262) (lf 8202775085) (lf 8202775085)) (node (lf 104091) (lf 16797520160782) (lf 104091) (lf 104091)) (node (lf 217373) (lf 8176262159829004) (lf 217373) (lf 217373))) (node (node (lf 84643) (lf 48788496) (lf 84643) (lf 84643)) (node (lf 5876288089845695494) (lf 24441805868) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 64346853) (lf 16246163167282) (lf 64346853) (lf 64346853)) (node (lf 211277) (lf 11702189970452) (lf 211277) (lf 211277)))) (node (node (node (lf 3936775) (lf 99856) (lf 16386952846444) (lf 3936775)) (node (lf 7933291059) (lf 8950594840072216) (lf 7933291059) (lf 7933291059)) (node (lf 8389164117101710) (lf 7473267276291124) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 64349875) (lf 8174474916549640) (lf 64349875) (lf 64349875))) (node (node (lf 27824823947) (lf 27431573550) (lf 8319477040074790) (lf 27824823947)) (node (lf 16930540709030) (lf 17483234322460) (lf 16930540709030) (lf 16930540709030)) (node (lf 126663) (lf 15343537888264) (lf 126663) (lf 126663)) (node (lf 130687) (lf 11288799365132) (lf 130687) (lf 130687))) (node (node (lf 9857679021583368) (lf 33317468176) (lf 8601230118017086) (lf 9857679021583368)) (node (lf 17062196767) (lf 24979724328) (lf 17062196767) (lf 17062196767)) (node (lf 65119) (lf 29979918396) (lf 65119) (lf 65119)) (node (lf 200999) (lf 16789064443918) (lf 200999) (lf 200999))) (node (node (lf 15692243223684) (lf 58769424) (lf 15692243223684) (lf 15692243223684)) (node (lf 5912387943877871624) (lf 14181197181996) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62770855) (lf 16795921606716) (lf 62770855) (lf 62770855)) (node (lf 221525) (lf 16787446984724) (lf 221525) (lf 221525)))) (node (node (node (lf 9808654857) (lf 14594741413912) (lf 8385584908751908) (lf 9808654857)) (node (lf 7664330277) (lf 14039999593500) (lf 7664330277) (lf 7664330277)) (node (lf 30253883081) (lf 8950873744513078) (lf 30253883081) (lf 30253883081)) (node (lf 33484557013) (lf 8316449356544008) (lf 33484557013) (lf 33484557013))) (node (node (lf 18702439553032) (lf 14594750326842) (lf 8597928898754602) (lf 18702439553032)) (node (lf 5624718383880622104) (lf 12390725867550) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 56994505) (lf 14519710525452) (lf 56994505) (lf 56994505)) (node (lf 100724832) (lf 11701116228620) (lf 100724832) (lf 100724832))) (node (node (lf 49100435) (lf 30089957392) (lf 49100435) (lf 49100435)) (node (lf 17480431529118) (lf 12806265531432) (lf 17480431529118) (lf 17480431529118)) (node (lf 58983) (lf 14522670142502) (lf 58983) (lf 58983)) (node (lf 212277) (lf 12938336301070) (lf 212277) (lf 212277))) (node (node (lf 7661178377) (lf 39860248) (lf 7661178377) (lf 7661178377)) (node (lf 28089931) (lf 65073196) (lf 28089931) (lf 28089931)) (node (lf 61197001) (lf 6272457225279496) (lf 61197001) (lf 61197001)) (node (lf 197987) (lf 16239850215460) (lf 197987) (lf 197987))))) (node (node (node (node (lf 83591) (lf 207221) (lf 16790411339818) (lf 83591)) (node (lf 8199099941) (lf 12802238994456) (lf 8199099941) (lf 8199099941)) (node (lf 31864494789) (lf 17481623703598) (lf 31864494789) (lf 31864494789)) (node (lf 12814616116631596) (lf 11703821554696) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 53287563) (lf 34142485532) (lf 8386959298296868) (lf 53287563)) (node (lf 5552520258781464596) (lf 24979725340) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 32940337813) (lf 27432884296) (lf 32940337813) (lf 32940337813)) (node (lf 66973415) (lf 7328126371634188) (lf 66973415) (lf 66973415))) (node (node (lf 28635902613) (lf 55617571) (lf 16380497262648) (lf 28635902613)) (node (lf 33738815155) (lf 7049265148880926) (lf 33738815155) (lf 33738815155)) (node (lf 114397) (lf 29972569102) (lf 114397) (lf 114397)) (node (lf 210195) (lf 6909074999375884) (lf 210195) (lf 210195))) (node (node (lf 7824008820896910) (lf 34124356624) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 30791799493) (lf 14596199980072) (lf 30791799493) (lf 30791799493)) (node (lf 27576901) (lf 14526160865322) (lf 27576901) (lf 27576901)) (node (lf 198981) (lf 13078214245396) (lf 198981) (lf 198981)))) (node (node (node (lf 18106885) (lf 26213891088) (lf 16243071440956) (lf 18106885)) (node (lf 8468059663) (lf 7190139271932952) (lf 8468059663) (lf 8468059663)) (node (lf 6020685853485732934) (lf 65073198) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62773969) (lf 8314800089090056) (lf 62773969) (lf 62773969))) (node (node (lf 27417449604) (lf 26894700584) (lf 16377544470566) (lf 27417449604)) (node (lf 93751) (lf 47737884) (lf 93751) (lf 93751)) (node (lf 6165082517612825622) (lf 30118821966) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33484826840) (lf 12253578421260) (lf 33484826840) (lf 33484826840))) (node (node (lf 41758355) (lf 14039194284048) (lf 8317006091683900) (lf 41758355)) (node (lf 11122461266434076) (lf 26885001246) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 25475669) (lf 14525081352212) (lf 25475669) (lf 25475669)) (node (lf 213279) (lf 8319473550413836) (lf 213279) (lf 213279))) (node (node (lf 84517) (lf 15420031537168) (lf 84517) (lf 84517)) (node (lf 60661447) (lf 23596) (lf 60661447) (lf 60661447)) (node (lf 64342693) (lf 31193878584) (lf 64342693) (lf 64342693)) (node (lf 210255) (lf 6626913899537428) (lf 210255) (lf 210255)))) (node (node (node (lf 39654023) (lf 13421544225816) (lf 6626091413294116) (lf 39654023)) (node (lf 5516420680164066322) (lf 27688737816) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 10892384785) (lf 8951423231895604) (lf 10892384785) (lf 10892384785)) (node (lf 8813030826419378) (lf 7330599735944200) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 27686409350) (lf 47212579) (lf 12942094397482) (lf 27686409350)) (node (lf 7664855593) (lf 66649116) (lf 7664855593) (lf 7664855593)) (node (lf 111193) (lf 15347295998984) (lf 111193) (lf 111193)) (node (lf 6885977045520137278) (lf 8174063136557068) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 11015690987656) (lf 12528165338128) (lf 11015690987656) (lf 11015690987656)) (node (lf 17062190623) (lf 24979725352) (lf 17062190623) (lf 17062190623)) (node (lf 130783) (lf 15346766466084) (lf 130783) (lf 130783)) (node (lf 203051) (lf 6625951021549582) (lf 203051) (lf 203051))) (node (node (lf 5299825134215644166) (lf 66649104) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 31325522569) (lf 15420031537196) (lf 31325522569) (lf 31325522569)) (node (lf 119401) (lf 16246167885892) (lf 119401) (lf 119401)) (node (lf 221527) (lf 8597925945964564) (lf 221527) (lf 221527)))) (node (node (node (lf 4758337233296296964) (lf 51195928) (lf 8597240898675748) (lf 4758337233296296964)) (node (lf 8201201173) (lf 17475986537500) (lf 8201201173) (lf 8201201173)) (node (lf 54893257) (lf 8951423500331062) (lf 54893257) (lf 54893257)) (node (lf 17075377129684) (lf 8175849306094600) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 39660179) (lf 51213370) (lf 8319477576945706) (lf 39660179)) (node (lf 8471737907) (lf 14039999600670) (lf 8471737907) (lf 8471737907)) (node (lf 65389273) (lf 14522126453772) (lf 65389273) (lf 65389273)) (node (lf 201987) (lf 7330050516997132) (lf 201987) (lf 201987))) (node (node (lf 9996488740972556) (lf 12081168) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 96929) (lf 47737896) (lf 96929) (lf 96929)) (node (lf 120549) (lf 15349719791654) (lf 120549) (lf 120549)) (node (lf 214327) (lf 16236883767310) (lf 214327) (lf 214327))) (node (node (lf 14107824677) (lf 6555171302161432) (lf 14107824677) (lf 14107824677)) (node (lf 61710027) (lf 14042952394798) (lf 61710027) (lf 61710027)) (node (lf 120427) (lf 7327988395808776) (lf 120427) (lf 120427)) (node (lf 201065) (lf 12254388970534) (lf 201065) (lf 201065))))) (node (node (node (node (lf 99979) (lf 199555) (lf 13492950173746) (lf 99979)) (node (lf 14645746219) (lf 14588952205336) (lf 14645746219) (lf 14645746219)) (node (lf 31867640517) (lf 53516334) (lf 31867640517) (lf 31867640517)) (node (lf 122479) (lf 13490527963144) (lf 122479) (lf 122479))) (node (node (lf 44906123) (lf 12528863702046) (lf 8390120394250276) (lf 44906123)) (node (lf 24340417173) (lf 30089960476) (lf 24340417173) (lf 24340417173)) (node (lf 7755433910044820) (lf 8951013599386696) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 127609) (lf 11015017211916) (lf 127609) (lf 127609))) (node (node (lf 14592728181394) (lf 58803808) (lf 16243326221368) (lf 14592728181394)) (node (lf 33737762475) (lf 24200636446) (lf 33737762475) (lf 33737762475)) (node (lf 113307) (lf 29967806478) (lf 113307) (lf 113307)) (node (lf 213273) (lf 8386818638116876) (lf 213273) (lf 213273))) (node (node (lf 30241275545) (lf 12806265531408) (lf 30241275545) (lf 30241275545)) (node (lf 8036632798268098) (lf 55617576) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 28625445) (lf 16246161070122) (lf 28625445) (lf 28625445)) (node (lf 206149) (lf 16789066016788) (lf 206149) (lf 206149)))) (node (node (node (lf 51712645) (lf 24470383632) (lf 14319999819844) (lf 51712645)) (node (lf 14914706983) (lf 25004373016) (lf 14914706983) (lf 14914706983)) (node (lf 6020685853350202382) (lf 7893830477048884) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 122577) (lf 6696456399899656) (lf 122577) (lf 122577))) (node (node (lf 73231) (lf 99880) (lf 7331290957248550) (lf 73231)) (node (lf 8470160935) (lf 17479744648220) (lf 8470160935) (lf 8470160935)) (node (lf 126681) (lf 33341632596) (lf 126681) (lf 126681)) (node (lf 128635) (lf 13490529011724) (lf 128635) (lf 128635))) (node (node (lf 48049799) (lf 39858192) (lf 8388199470112828) (lf 48049799)) (node (lf 49641141) (lf 8739901728136222) (lf 49641141) (lf 49641141)) (node (lf 24422941) (lf 16795911120916) (lf 24422941) (lf 24422941)) (node (lf 220447) (lf 10189556164622) (lf 220447) (lf 220447))) (node (node (lf 5263726381306497570) (lf 17069842143248) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 10890808901) (lf 12806265531436) (lf 10890808901) (lf 10890808901)) (node (lf 29151847) (lf 32804497464) (lf 29151847) (lf 29151847)) (node (lf 221519) (lf 8597238751192084) (lf 221519) (lf 221519)))) (node (node (node (lf 52240007) (lf 26212326424) (lf 8314941286140964) (lf 52240007)) (node (lf 32662972051) (lf 30104666136) (lf 32662972051) (lf 32662972051)) (node (lf 13040392777) (lf 34138553396) (lf 13040392777) (lf 13040392777)) (node (lf 16271059509) (lf 15961199505416) (lf 16271059509) (lf 16271059509))) (node (node (lf 2285640201) (lf 13770115551286) (lf 16240641863722) (lf 2285640201)) (node (lf 16255315497) (lf 12803044298782) (lf 16255315497) (lf 16255315497)) (node (lf 23374361) (lf 14525078206472) (lf 23374361) (lf 23374361)) (node (lf 17557085609182) (lf 5992769489751052) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 14864921995400) (lf 17063668104208) (lf 14864921995400) (lf 14864921995400)) (node (lf 66944699) (lf 30089960488) (lf 66944699) (lf 66944699)) (node (lf 30257029793) (lf 14525085546532) (lf 30257029793) (lf 30257029793)) (node (lf 210223) (lf 6696457205206030) (lf 210223) (lf 210223))) (node (node (lf 24471487622) (lf 20413167640) (lf 24471487622) (lf 24471487622)) (node (lf 8177645701663940) (lf 53516332) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 12673603213496360) (lf 16386966215788) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 221531) (lf 11704364717092) (lf 221531) (lf 221531)))) (node (node (node (lf 20437077124) (lf 51141660) (lf 16239836557348) (lf 20437077124)) (node (lf 15717393941) (lf 33317474332) (lf 15717393941) (lf 15717393941)) (node (lf 43603) (lf 34139077686) (lf 43603) (lf 43603)) (node (lf 17075373451444) (lf 8317823746088968) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 3898878483) (lf 17069316567112) (lf 12943168139314) (lf 3898878483)) (node (lf 5660817894048293914) (lf 41441310) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 65385113) (lf 28356669452) (lf 65385113) (lf 65385113)) (node (lf 209815) (lf 12250872046604) (lf 209815) (lf 209815))) (node (node (lf 5119330265992800268) (lf 27400362000) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 101059) (lf 17479744648232) (lf 101059) (lf 101059)) (node (lf 120551) (lf 15352404156454) (lf 120551) (lf 120551)) (node (lf 205113) (lf 7331287736023054) (lf 205113) (lf 205113))) (node (node (lf 7931189803) (lf 21246262296) (lf 7931189803) (lf 7931189803)) (node (lf 10891859525) (lf 47737902) (lf 10891859525) (lf 10891859525)) (node (lf 62773995) (lf 5991119685426184) (lf 62773995) (lf 62773995)) (node (lf 209257) (lf 13491339560998) (lf 209257) (lf 209257)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7419cba0d78676021839a2d69cfa35497758dcdcae32590028d8ccc63b1a35f40f901d5dddc222478b4201a86f6333902a37d8f3a1c787fa05a46776fb96a2708976673d866e741891e2d09cba5418532735a3620ba86763c78df24098cce3548c8273e55071588f171bb9c4119bd6a27089cba0d78b6e0e683960058086150854e6fb9cae73582ea07985ee15c84a63b18de63c5866e114843a73f9c9a19ecc0610840bf0d7867a7418b6e02f9cd61538395400c1e61294163118900272640bf72080be0589c9a5a89c225dd9bee0ba950619e9d062dba33f0d78b293b4cdf63b455070d79cea40084223019cfe1149505400c47e11e90015ddc67a74190072db84070d78405383c4223049d01058c0be73a9c8219e9d062db83525a89c220d7846217c81626fb84070218399058c2ea046843a19b84063aa8f1502fc67a7419c820d496a27089cba4019cfe8d79cd602f9c9a10fa37201380860259bee73d88560ba811a2ce88125dda33e0589cae38381e615d85f63798ec6129637319e9d062dba3670d7839902fc67a74190068d79cd62db9c820d7839a73f835e005808602584226fb9cf62158c12204845202f9d018d7dcfe2db835e15383a200580860259bee73d885620497761109c9a1838419401d0061b89cd5401e35e19e9d062db9c8272e835e3209cfa0f88d568d99006726636719e9d062db9c820d496a27089cba0d7843a6fb80860e8854272b81e615d85f612985d63bdcec640f8ef58d7c67a7418b6e7209cba3208c7273e9d020f8a32e726846a5a5632f0d7900730184222cac0160e6467b72096a272e835e8d79cae8d9856e15e9cea2ca9cd619e9cfa2d697660e68086320a3612cac35e14ca32d19edcba3548b2a0f88b8219e8bb93c6c6fe0258b721d14deb246891e73d8ae31bf80962dc874919edcba3548b2a8d79cae5a89c220d78fee37a8f1a40190223338cc2246891e2b88c9273d86fe0258b721d383a21fe853219e8c2673f467b735856e2119bee0ba867619e85ea10e84d272680368dbcc0610963678d99c818dac9e2251636772e976673d8b428d99cfa3549cba0f88b822ee8ff637d8efe1754e370878dfb37e8e358d9d6a270897668d79cae0d78b5a0e6839602185326fb9cd60baa3658d8dbee70882ea8d89cf53aad03e3aa63677359bee73d8c828d8dcfe215881211495158d7c3525a89c2272e81e6325857612b8ec6379901e5d99cf62d0891e8d6cd4e33156a30d7808e5a89cfe2d983993b2d0423b256a30239cba0d796a26fba352135854a14f85567359cae741835a3258b360e68aea2bb8b5a73e8d52330901e3798e9a3b187d2720a35a12a85ea17d9c9a04a84258d6c56e0f047d30d683e215d87d18d0e32a3a68de63fa8bb95a8c08e0d783928d09c9a023854a73584525d996a11f4c7d200284ad5a8c146308835e73d8856204839a72e835e2ba8aee2d69cfa5a883e2720a3570f18026108634304684428d4a3421529cd58d4c08e8d2c35e0e4486326085a9215c86228d88558d0c4d62fd835614f9cae17d840e3aa8de63c586718cfc0621bd853e1509c2274182ea24781621c78e133848f3740d8f355e1cc9e133438f0239c220219bee01380161bd835e2bb8b222d98b6e0e39cfe7418812247871e3cb8f363798df23aa8e121089c9a0d58bf60468442103816217a82ea1a09cd55d9c35e0258b720e651831ba9c4102fd766460846a1209c9a70380be04d841902fcc127408c1a67284165d9a33e8d29c8211f9cea1899cae8d497861b4a3425f080be310888e5ed635315d9cb98d3d00a40d8e898d2cc1230697668cf8afe460a34702e83c58d0c6ce069633f74099ca703889612197b673a8c4206597c21b595ed8cecb3e01983898cdcc1a05084258ccc61273550037039d0204d8c121084c2f30b8eaa40f90018cbc60a13084c60068af20e8632b0d580a611983ad8c9ce1a73cd04e39a41b725b8e7240e8fa506cc1b200981b5729c0a22e083ad725c1422995c133278b5233b5c0b7029c96704846e7295c9712184726ff5c0b7259c0a11d9cf18c8caa62b08dbe296888d3d5d01a3d5631f2a989ee2b3631b2a988d61f888918b8caaa8b8631704a81658c4c6261348b0a10a4d3b3058421328c9aa2998ca22c78d8a34e630f194a30b3658d922c763078af83368c0c2d601247d32e083b11f1c7d225e87c54fcc18a4fc4c0f3038c0a29953f34f981924fc62ff27e82b92f2d0463e34bc72f28ada2f162fb29f89260bca2f73e4903a39662f329d82f22aea2ef39590463f262eb1f688158b9caaa1d887e223488918b8c76222662df3638dc523acaa623a8a8a2b162db1f8884d70adc3670a857670c62d73638caa13362d330484298b3c29e8b2ce6a4138e398b1c9fe0ae505b39e8fd641646470b2866217f42bf3068a650abc2be26082ad190c64629886418b0cb7e2fe8c498afc26e0b483358aec2da0ca62b712785898acc25a0c362af049812e29962ab07d84c9) (ReplayFast.packedGroup 6 0x902cc5e22363bf2ab86ca0ca8a6237063bb2a582ce2ae8fc641382521a5a3b939ae3be39a64073628d862c7636b242a369900c90a2a389418ffc90a250493b1c889398fec90a24e63f70bda3f33958e3d8fbc2c6094969e0c341138b28295043c10e0048111703cbda70363eb2eb8d758f9ccd63388b1d8f8c20e73ec8fe73e63df35d8b5233e63db2ab89ee2b58d1a2b38a3a31f8dbd8f5c4b219063d312c86498f3cc4e8f2cc562c763c727f82b18f0c5b216263bf4138fc58eece6a0c363b72ac86c28ecc27a0ca59cb27f99c98e6caa68e6637b26f88fe8de63af348a3ab27d8be635d504b41390498e9c1be0bc63a312c85a18e7c6ce09ea2b98e6c9e22a18acd8e5c6d23ab639305480d66f3638f23d8ad58e2c79e3e3cf8e8e1d0463d35c2327f9c213e4d03a3e4638314e85a18dec92a0a5a3773e3904638f633b3638d1a741caae1af8dc173fcf8e4118e6d73ec92a726cf9240e8e5a0bd5c230ce82620ac5c0f3468aae2f38b1e3628c4e36f59cb09a82b1671c90a3378c0e2c74e7b3f58e79395d046395575b09a8d32168569f0bd969b39a904e3945697346950733991832788d6d40ac9ca2ae4fe70b583290e0c06e0e04f1f2a3872224f4f172e98ba226a4eaf3638e8b34c8dc10f2c3622e983c9392cb122bf80b20f14e0f020817537fcfd639246730178fe672b461738c8e81102cb6a24d8cfd0e3c9f635b437b2d78c39017d182017417b04f8a65058cc06107405f058805e0e39bee0269c6667199ca05e9cd6184861a1859c9a10d9cfe8cc817105ec05e0269c6610b9c9a058805e0e39bee0da809a719861204a9cd6112867a73f417305c801605e405f72e809a719805e1408f15017c16201784b25a6816201784b273a9cba0da809a71983d20fb9c8273e837e7039cba0269c660f49c820da837a5d6802611b84863839c99017c16217a8dfe10284d619f9cd60178e8a40d8f1e19c440b72e836a0269c66102969937fdcba0da809a71983d20fb9c828dd9cf930ac9fe0ad440b14385127088dfe741416373a9cba0da809a71981620f483ee5419c8273e9c9a0df9c0e11b840a7358eae17c9761102dcba0269c660fb9cfa1029029058dcea0da81627268f163ab85f25a741630da9cea0588c2a3c5cf1673541630da9696106841e05880262bf83c6720550772e836a0269c660f483ee7209cfa2e5a3853abc09a5419c65102c09a719a37a72e836a0d383d27208b960df9c0e8e0a3867268bf6047846e1028eae40d8e8a8ce9c2214d86818e1c41a00983c58e0c09a71984361139c9a6fba37f04a84198dedcba0269c6614385127088b4674163772e583c12d1c36a8dd4b2b2da8cf10dfcb968d1437b72e836a0269c660fb8b2a0f1405f0269c660d3837e2d1837a2cf9d060179cfd8c8c97a25fa3218ddc1f615197858dcca86250636f04d84218d8c6f6204871d3cfcfc23cf438f0269c6610c84460e3635f1658e818ccc82a2128a6573dc1f65a8c08208d4c4736a8c4530ac09a71984461128c2a6fb5507111842e1129bee7268c2b73f812a8db476b1da80491d3c6f62478719017cb5e0269c66013806e019805e73d9c226fb86fe24d874d2d1c34e2d1851e0df4bf32fc8c2940cc9de26a502b3209cfd3fcc09224d82453f9c09a71984de72e43cb03183c937fcc9e8aa4d7b37f903135acd6a25f8d793b3d0363fc4ec70b882de0124de3378800d3a6c35215d84a9393d0224108fed1d3c8461d3483f1bd8b42247871d0e8c35e023854a0e8482320f88222994e3340f8ec5380ce023934dfb37e902d37dc6fe1d34df31bd871e3328deb3ce8de7405902919dc1e6325835a3cb8f3a3798df63b18e3240a867612b4c2f1708cc519dccc6170821d0e4c35e0218391046cbf60d5811a204867510ac3be0f080262bf84292cacb9673e467730b840919bc02a091459740f8e99103c35e0258b720e743bb2b98dfe3f9438f8cc9c9902fcb1e01283ba2c7804a34d827e16a409b02684d60e3409b5a89c2272e835e02f976673d838e8dda356726866e73a809a0e680120f183be2e5856e1659cfa72b8b2e079840e17d9cd61539d062478d52325a36212b440f02fa356726866e73a835e026839a00483c62e79d022fe83be1659cae0219bee046856e8dd838e5a89c2254190021538ece7358df210e8eae103466f02fa3760e38b2a19b409b5a89c222db9d0602f97662d687c637a9cba73e8d522c88aea8d59c9a8dd838e73d806a1bd835e0f083c602680ba703811e8dc867673a859672b81e6325800e331a35e378637315b96a27088b6e74180be5d98b5a1f18dea72e9cfa3548b228dd838e19b9cea165a3718d5c35e5dd839a2ba8aee8d563770e3835e0d5835a7269cae5dd839a2ba8aee0f084b2107577700480160f18afe1084b2b0e3835e17a8676726841e1068aee2ca467717c85fa19d438f5d99cf60d783960e3839119bc0be0d7866e00580260e68aea0f1467772b8532735466f5a8976673d866e)) (q (ReplayFast.packedGroup 6 0x29da545931c4b216664af8fea3fe08c8745907c99e35d640b02487458fbcce635a63e394d87998eecb561cf63631d887bd8c4ca862b3630716ea5298bec07601f893d8bcc27e02dc0b626a5ca71cca3f9671c08e251577733499c5413ca9a94b504727fa4fd388c8b6388504329fa4c540fcaa28fb503b29fa3e137ccb4237c4677139867540dcab28c1502323fa2f9406ca968bc5017344a4ad404c9ca8ee4c472df8c45046c44204650030daa3113ffc5229484fe3238a4093f7ca9690743832d2838110ac36610a41630d981613f5cb3a8d84fc30d690013efc3e67294fbb0d99775107c36210743132a8831112bc35a12b44ab0d684a9129c35a12943af0d483ad0edc3520ed44130d584111c5c6f61c5471b1bd87191c4c6f61c4471f1bd871d0e2c34e0e248732a6887124ac8fe24a492323f89210c6caa20c6430b2a883090c5caa20c54daf2a78dad21fca9a21f487b2a6887921bca9a21b48772a688750e1c34e0e14e633f58e61003d0360034efb40d8ef93edd0424084f334108f313a1d0423a14f674068f653aed01a3ae4e274068e2537bd03a37b4f474118f453d8d0463d84edf4118edd3e9d04e3e941eb41381e93c0d04e3c04ebf4138ebd3c9cf263ff4f433c98f411d7cfc21d74f873f08f85385cfc23854e073f08e053c8d0163c84eff4058efd2b9d03e2b94de340f8de13ecd03e4044ae73f78ae53ebcfe22b94a2b3ef8a293eacfba28a4fa73ec8a293d1cfb628a496f3ea896d38bcfae25b4def3e9896d1d7cf461d741eb38b81e9003cdee003654f2e083b30d483b1952c25a0c3caa20c365472728abb2a58ab924ec9de2a38939950c2620ca64f327fa4f13f9cab23f9483f01a883d8dbc3668db63470d8a3455e1c36a5e14d3b0d98d398b7caae8b762d70daa2d58b4c3668b4439f0d7839d1cfc6fe1cf474b1bf874932bc91232b43970d783950f3c3620f3441b0d984192b4caa62b44acf2a98acd2b2caa62b24ac72a98ac50f1c3620f143c30d883c10efc3620ef494b242894924fc90a24f494724289451fdc7061fd47431bf87411d1c6fe1d148932aa88912b5caa62b547771c0877594fc36610744270d98425108c36610848972aa8895223caaa223489b2aa8899227caaa2274dcf2ab8dcd36fcaae36f4dc72ab8dc5719c09a7195caf0179cad133c36a13344d30da84d1132c36a13244c30da84c1131c36a13162ab0daa2a9920c26a8b143332ac83310c9cab20c9432b2ac83290cbcab20cb4dc32ab8dc1372caae37246cf1b3a4810dfc3620df63370d9a33523ac9ea23a62bf2aca2bd94ec07e03f65372eb8d6994ccd8a3618c56703a3e635a43372ac83351d9c76626a652f0c28a2221c652b095902b2728a960a7a41240a652701c80fd948c516149a0f1947cd1a35b8d76946ccd270365173c18e6d944c7a226a650f09e85a18dec5ba095a3798e3caa627da38d942cd1a35d650732c8d6990bcaa690b63871d5a2ea1e5a3863d8650309a82b593fcd1a35b8d763359c0d93ecf8e1e464f78fd828d908caa2094830d3d4c35e9084f2b40e8f51399cf2a39952fb03792f95eec8a65ee64f33488d7593bcd821a4864593ac1527604e230368e213a2cab21b68e89939cf6e3d2492723f8925938c1520be64df0828a7e32fa379936c20e8de649f03681dd388e49e0768f5240e8e21935c7561e664d33db8e1991dca8291d5cfb29f9cf9933c9fe35b64cb0d7855d931c21a73e64c33468d6d924c21a0bd439b157839a158458f39c8eee16346d31b4a49192fc2520a562b32a886aa8ac63972aba39592ec8fe07e89290e6c08e0e664b72a886a28ac640b1d8a409387ce563874f9b3f58f9938acf2a38a64b338e8f6f4138f6d19ec07205942a30d986790a3c2a2256828d92bc6a692364532a9833e91464ab22e8a762a587da9288e1a389904e4068f6e3f488722548ab9929c8fe26e821a32f8a7e24a493b2428939928c15222b81d53c7c90a3c7649f2ec89ce036875622d8799926c9822698d6d925cd1e2f38d65924c4b25d6643b26fa439923c3aa16362e3238a2e1415d0563b0d01a3b0648b08382f5250c90a25064878fc8295920cab209e82da0cd647f0b2866208282f591ec9a226785a191dc1520bc4eaf0868a7e32f9cf9167c6b62a98ead166c59a269859d91cc26a91bc9e60ac646b28e8a3e192639f2aca39d919caa691463b328f8a2e8ec646327e82b1917c58a916c5fe3baceea3c1d0463c1645701c816d3b9d04e3b9645327c8acd3e8d04e3e8896d913cd2634b8b1d912caa623d89ea2b1644713a9fc5910d0563ded01a3de643f035829d90ec20e0a562b734285b68ad64371b28ab2363a41a37046471278645250c22e25064333488d6d90bca8a23c8ac590ac9660a464270358291908cb5a0e562bb2aca2b9907c9c22328ab9906c996269a2bb1aea2b98dcc90a8dc4e7f3ca8e7d905e04a81d85127f24eef40e8eed904cfce390d03a390640f3478d162c7502740d9025) (ReplayFast.packedGroup 6 0x2b44eeb095849e1a48d1293b8eea162459f16797d58f7cbe68ea8d6a2678ce21f38df61ef577f082a739167c59e512575f1ad867e12ca4692c8ce560be459f2c8834216795214c1c2525f48e723538e4290e459f16795fe09482c626f820e29f930a4c1a42239b8e723958e420bc829205480d698253071ab976d41cc6aa1ab975d167d77e16797de8e98cb241c960244c91368f750734c19071167d5fe5df930a4c197e61678d321b197a23728c5e5db81b206286963539ee15dfe76a5f789ee5df97e59dae76a57f676f73ca6325e8676b5e482529858e3a73c930a9b9976d9d9ce623c4676339aa7099d7c5d2092c0d20a3423f092801a08f52fb03492f99c5c8c605490198f8c5c2578544373ca2b12c8d5222c8944a51097da9d797929c597da0838a7e348a3aa5ec930a0358fde232a3e19d7d7da2a78d129c582560838a7e9d7a43a16e96a59d7c8fe38e8e3e3908fa22f28fce1d489262ae870a228877e5eca75b27d8be61ef4b232c8944994ccd1a370a5323724b23510952229f820e2c897da46391925f98a9634ca3961b18dc237297a228e8d7e2968d86317a3ce0b297ce9d68aba22888b222a97b25efa70f1c9a70d9d6ca7e23f8fc63f28fa63958bca1f682f224997be051870a30d885d9c3cc362134b23548820e5108a7e23f8b225f697de5f997922a58d0a9858aae0958e3a38f8e423e88bca3f389262ae877e5eca70e4c24dd792d976d2c8d7da548944234f820e29f834a463919237597e64c290628ce8d1a1b28f365e88dca37082ca5db8c3e3158c5e90197ce2c888ba064a70a4068fc63f281520528f6e2f2887a24987561c544bb12e84b233e670300581018f7cd321b18dc236189ee8f763a727ba4314c1c2520b189be0838a7e90a892a3e28f9e73c8e668e9830941cd30609482c626f820e29f89ee3488d6e35d8cb22d4a42a24a8f8a3e79cf2399a4220c297e60bc868606f8dc2372907241da6f573fc30e73f8929982d7be23a97b15dfc9be0838a7e8ce8d1a5dfa60a35b577f3e29cf25df95fe98c97915dfd5e65df92f6094a7019d5c086059675304d80499d3c6c219f82da1b384b2190864a04d8d399d2cc12108674797688799d0c1b21a8818a7b8673f28d8ac58f8cfca8f88fcd9cec5b20a5673704a84219cccee638e672f23688959cac0b294967273208d6937dc07e37d67231c18a659c6e71a5f6671f2db8ced9c6d7e69c5cdd25f7671306583099c3c8c622e97be5f387e23f8670b29b8ab99c1cc5e22366fb73c8fc63f763df34ca6fa8f7a4c19c0e6e698c97619bfdcf298c66fb348a4c21b18d763708dca338a6f72e2a4059bcc9a60cd66ef3708dca930a6eb35d8d8a3618b8a2d48b1d9b9c6a206283159b8e40636f66df260897e1ada3a19b6c2ce9b5c6960c466d3021839d9b3dcf25f44faf3eb8f3e1c54c6734c8c66983662f063a62e21d66cb0638309983c6c69018dc15f4c2ce9835443510943e27297d1510c9be26c94419b1c0d28c166c33d08e95318cc663188b1d9afc70e08690219aec9f290b62b30b1a2b19adc2c60c366b31dd89a99abc18e96466ab29ea2ea3d989219a9c1521c39d7d9a8cfa63d7669f3949cf23dba63798d83099a6cb6a1cf66973268cf19a4c266041668f04881659a2c26a0ae66871d8888d9a0c2c60bd667f3178dbd99ec7da3e94caf3458cad99dc08a1d0667326982b199bc18e0c4666b1d5a529999c74a2d88859998c0ba0f362db236a2d9997ce6a2ae665b3468dbd995cb7237d66532318ab9993c55a7048569992c9a60ae664709882b998fe63e24a6643249a63f2f2a63b3f28ab998dc96621c66331a382ce952662f28883098c4c9da8c4662b27a88f62b5662739582f1988ca8a8c7661f904a521986c99e22748170548815985c256170a439984c6da0ca638b1c38a7a8e28925983c69e908660b32c8929981c08a1d16603094818e0a4a5ff390a5a9968c9a60ca6553238a5a11e6c756063879a96a642b95489291e6cf2a1e6479f1e7879a247a42997ec9ea2b365f71e58f2a96a65f3296885d94be52e0a365ef094818e41365eb1b5a5dd979c102978c02a08d65df3638dc1976cf7a39d64bb32ca4b9975e41e1f265d3048808a05948172a08e563d882f22888815973c08205965cb34a84b632b65c725b8f561e665c32c7a5bf1fb8c5222365bb0b6833596dc03608d65b32c08ced3e3cf8e24865af37ba5ab39c8f7641365a701c816e0098101222cc0e22287f5968c762224659f1d48879966cb6a37d659709585c20a765931d58871963c07e1d0658b1f98a65961c9ee2b1658309482c60c2657f5a6830921be44221b4f673d98f9593eca7a1c3a4fa249657b2eb8d7195dcb6a1d163e32f28f2a390892a0a48cb2259a3e195ccc3e33fc7e22234cf733f8af233d656f27b8ad595aca2221c65673e38795958c94a3c68569957c05e026855d956cd3237065572d58745954e3760a465372a189da2b1652f353892994ac7da21b6523))) (q (q (ReplayFast.packedGroup 6 0x66ed9ba0fc9b71a52dac21149ad5a51cdd256b69432aa8a422a98a2e2288806213995265688b264b693f9ea9925a4ed2523749241046cb3a04669372e5a93302c83cda4bcd6ea48692b2ab8aa69dae76a4e969272e783c1a48caae2a9a91f61c9866a46cdd261b63d32ab8aa66b8d8fa63c8dd263f5a4f2ab8ab261c961e1aa97fd68fc6ea6a359d76de83ee0fa9bb6a4299d5667da3e68c83ee0fa9a4ea42999d68edae2120846a68e5ae368d84766b85823265899a16a580302e83bd588caae2ac9646588982260062c321aa2c1673ca4a291a3d1669d9a60fd83ea6b359a767383ee669691701d8105a3ccb96a3c691302c83c5a43c0b20ef690b02ca9072e583c5a40caaa2ac96c65cc819657468ff2a9a8fea3dd74e3749745697da3e26589766978d6ea3d55bb56e95d61a896f156ec6ae1a995b9a3fcaae5d5505b4168dada37caaea37a8fe1ab86965bf68ff2ab8ab2575869a56f55c7064818a57168fba3e9a3a1219b49a3ec47211b9a59a3dcd4e5d3635f8d783ada3cc3c600c8b1da3bc0b2a3acb9e0f168e72aa8ab206c68e302883b10ebc0a612083ad608c68e60868df2ab8ab2a36d6ae5b2869e56c43af2e183ad615caaa2ab8ab25889856063932d591caae2ac9645583caaa2ac960e603818e4c468d72aa8aae3048b9e31a62d304da2d1a34c2c629d82f1a33cfc69c268cb2658976a31cd7635b8bce8f9670b26ca709a30cbbea2fcf263a968bb2e7a345849caaa2ac813602e81b973bc9fe35d55e7141850e848458716183ee0fa9ced384c69a1ab95e5161e1260fd9c61160c58625a8581057c0621c58e1205768b703180ba22468b3301a36d859e1667da851a839616713b84ea7d14eeb16c8ee982ec9f20d182b172fcc9e1324c5b316876e2235c872a387e22368c361cc884d07cc7ae2d5807e1d2413307c81320125c6b25489662ae8e6a0c34e9b3258e991d1c07e2d587ae1d1521f0ea86a6857517331c8dc5436d09283ea0ba0f79c69424d0920f483ea721509372f83d68594e2345c915a42491f6388921d42cd0b242b90da4339066388c18e38868af007803a05968ab304a735a29e8a6844843278c68a710e842e76a68a38739dee111a0d1a1bc56a07d84d1836e0daa1b9de210d9da1a1bc442a1b60db78ea11a10ca1d577dddf610e84468365df777d842e76c689f005803608e689b004802a08e431f0c78132069417700f802205d689717da1b15e6d2f654381525e66893a24a896878843a793689710f84527796893897a1c61109e29a23c2aa03f688b2d9a36598fc9b298f68873559e09a20ce2a3f6687f0ce83299d8c9b29d8687b1989041a1dc15207768732358ac54d5cb6e0e5528b4a2815a053935555ddd6a10b9d614a2d28a05595754d1c15a0539345a1bc44e8324b232c88e6da1ae65e0c256071a3868a58161b7247a1b5a19e2ae97368638bb82f998ece5698e685f7fe8576813685b304a53da15c4367ce685316b83aa7fc684f81384de7f3684b095a487272a485a11c03609168438aba7ee0595f7fa109f7e83b85167d05f7f144850e7df68438839f6a149a0e5a0fc9ba3ab683b2d98395a0dc08209166632a0815a0bf43032e7a6610bbc2ee2838301a0cc876a0bca062ae682b07e8f1da09cdc63728d2e90141a3260a3f9067c1a20678049a08cffa2ef681f0238949a06c08e025893da05cafa0078b1a08d8cf28ff4a1739d8f7a39c8aa2063875637b8a1621c66279898e6da04ce6e0548a82989680f2758295a02cc9ea01cb5e33c67fb8fea7fa8ff68030b683499ffccf22da893d9fec09208d67f728e8a3e19347f31fc80499fcca5e0cd4f1f2778f1d21bc6a621b67ef020808a24f486f31087561f6886e36b630309b83320cb82768c067eb9138dc97c3c6a27c367e704881ad987e61e90e502b2329029741cd8e74167e3296884d9f7c6ba0b68649520c98226887c951dd4821a394750b4d60a51d426f0b4826e0ca67db13c85899b0e6c21c567d71ae832d3b8e4a608686621278ee19f4d472127947d9f3cbbe03a8e063fe64870828a76921a47d8ade2b69eca6319f2ca5a37142df0b784c9044c20e26f82c6044645b127868e916a2b59f1c25a1d586a29d165a39688ace9f0c97e260a3bd968ca3e28e86ca968a7bf1b28dc19eec66263064ef2a2a4ed971ca9a1d5a5c5936ca7e095a4d99edc2c6908659727580d696562b7096a2b59ecce7a3bc6747065a7460c662b71a3a2b5044c25a044a5499ebc7569804ee33b885299ead92a374991d9e9c1ee0a067a3023a79f2db839d591e79a582d60a1ab869a591560b582869e5fe679b59986921aa960d599c6a21a286a659967971a3a0399e4c252044a42140ac0d640a6603035a6012e3cb922e389a99e3ca6e24a678b2d9839d9e1d8ea5a186aa660678366486aa5a3677f1c389259deccbe4ce67770629f0d9dccdd261986a663c676b4eb8dd24e7673b1928d3a190660b00584213e6c8e62b44ee33e68ee193bc8f2) (ReplayFast.packedGroup 6 0x579c5165795aef096a6e5582d60a241cd9e9e6475f29da68107ac90607a46fb1be875d691caae69153632da93616b9ca8aa1c5adb098a87d6b5c07a8d25acb27ba4c13f8c27a98443832ab8fe10d3c34e0e04fd70188fd56b0c9b229ba641696c26269655db27695d96aec3429685ab7155a7a16abc26a82e47f322688961dc87f1697c3468c45a5b0cea2b9695cd2e349a4068f38dc540cc90a40c488b299813a2225a4f15a855a3278ced691c90e1c089fe34689a9465c68e1a59195690da42691850a147a0fd691e22a8a485128465a43896a142140a29168fc9da2a1a3f968eca8a2b35a373469ced68bc6fe2c58af6279893e8fe822e33c4d9b3668a65689df7e7e784de7d45a0f1bf870227e87c9520d4828bf5a07a29a8a167ce6ce3e259eb0dba0da1129df5676c63229959d7355a0d50bfce660bf566729f96655f8cd325f859cf1a7a66d670de663529e5d66bc7061c0a705667c6fe1c0a759631c2ce5da58570b29039612c9e224f582327f890e1c08d225f8c26a26a57cb098a3c55e5c6620b282f55dce5228bba47d5dae7620c3566708682c673f56570849f69591c27a16a562327fa4c1585c12a109560f8c28649580c8e28d855db2a1893d4d8c9361d252ef9e981ee004823540ec9be40e4c0b2e28c0a2c751ab27b8d1a9bb4e13372a6ea3704aab2aa976a06293012aac1964bb4a43004802605b4a2f4d8868e4d449932648a4a2918a2e1a1864e2909822a398362265899a16884b6384a8de2aa999e46a9b1a6ad83ea6c883ee66b9b3a3928b4ea3c51ab2928a461a1864ea37846e46a80b20f18b9657685f258355db6d99b8e0fb9ac146ad9a646a842e67083ea6d951ab6b0843e3209ad52aac9922928a4628b86861938a42608a8e6580a8fa5dc4a432ab8ab2591962259596661a598c5264c99229086ea2aa8ab206c9a2d290caaa2ac81b269149932648a2e29095da46a847668f9b29576ca42265897631e8d76697a92946adb4a6e6843a10b843e6899adaa5c9bc1290ca2e5768a46290899625d961635b8d762f38b523358c8230791a746991aa2c756172aa8aa62ac98565e58dd2585932206398495e5caaa2ac984e586818e4c955db265897631e8d76a48499328b8aaa2ac89925da95da4bbc18e4bb499305f8aaa2658aae25d89925e5847668e9b1a6738d766ce8d565f28c425f859cf2e597a60f196a66ad80b20fa99ad5e5db4a1199b0e5e597a66b699d65a957a72e58b5a8d980120f157976de8aaa2658ab225d9bb635d8d565f2819657e499331c8c7e31e96a65e589921199b1a0f89b395e5daaea3b99a5264c99225d97661ef96026c29afea509af5580caaa2ab8b9e0f18c6a004a96d28bca2e580a8b23018c7294f84226738026005812aa2297966b29b826919baa68384465e984820ef9af15e9cc726ea8aaa5da886a3219ba15e5d6023018a2e1088016a22812aa2c8e125e9979668c844667657975808c72301842204a8a2e005a88a38497a667a84865e559eb68984466b657a731ca8b26909b9a5e9979736a9855580ca2e580a8e65e59a425dc97a7121847a6e6a8d66bb5797a39960228b97966959772121847a6f0a8d66c25797a398a2e5808e12114844a5dc979668c99da8d5a8aa68d847e6965797121847a5e5a8aaa3599f15e5dada8d59b0d5dccaae2ac9a4e5879872673869e60756032918a2e292899625d9b826e9960267a844a04aa8aaa399aca1069baa691a3561929af21508482a4b56032aa8aae2ac976e5f997ce57f8c420659baa6919073304a36d384caae2ac8e12576977241c869e6739761384caae2ac97965809a066738e115e5caae1ab86961a897a6673979567ada0e67a9b81595caae2ac962259996465955a9f14f8649681caae2ac960257686a657859eb1149ba5678c41a94f8016a5b4a2f1ba99e228b8162301842200986b60ef59e328ba356849836667899ba04aa37e1ad9ae5678caaa2ac96a65db95fe5f381966674a2f2aa8ab206c9b7267a8a2e005841a1ad99e25a9930a5db9aba5e459e36789a9e1149aa928bca2e67a9b722909a068f49aae66e8c8a2168aaa2a9930a5db95225f697ce5ef9a5e92a63d368183668d98aee2bda53ea3286b68f4a92aa489abb0ea9a36697caaa2ac9a2306281925a05a075a999ba8d98b6ea409a5d67adb7230184220059abaa22a9625a959bb66e9a0667a844a68868f7a3d97556dcc3668df86262658976a5d8d76a599b71a5dca2e04a84222c28aee0d9a37e18989760e68cee9fba3660d9a37e1899b7315680828c55b4304a82a16c8db426c884366e55b4310b844a6d05b033078b1d3efc3523ef5ae70f09acf2bf84216aecc82a229aaf6ae9aae6b383d26c05aaf0f883ee6ab5abb6b99b720f69ab9a5cc086a22696f2bba365a5ac12a10669672d68405a58d9e26a184466a7695f2e583c1185c6160e1695b1548d6da55c2ce90869532d6a94b01ea36566ee94a11384466e559a766999ba6ae694f3ec8fe9)) (q (ReplayFast.packedGroup 6 0xa9fc78a1c56a7b7e09f9e1479f45a9dc21a19a9d51672c9fe09aa4826728d2293ca4322d1a90a169687b0b2a879306cc1a108671f9c78561a9cd62268d8dc23728c9e2d48c09a83e2d637066e71668b0234aa6e5a7bc27e1684be3083903d2f5cbe22f5a405283c3160c4895a2834f7b3db9cf2a83495339da9ee3de895221e662f0639cf23dbaa361a18dca30fa62d729ccde2789ca59e3c9b29e3492326c89215e6c9b65e6479f274879da10c90aa106817010a8158f7c9f68f74a1722d8a1521bcd1221b66bf26da6bd983cd32983642b26fa4298e1c8a68e1661b9868dc9a0bc9c2232818ea0b47e71f98c1da9bc542a9acc9e33e641f25ea41d613c18e062984da33c8baa98a8cda6bc18ea6b8875a99cd8e996682f1d5a82da98c8baa8d6a5f0849af1a96c18a617467323280d619c504f22e818e2708fde1d58fc6a0b8f6e41352db4b680d65c2460b18285a9a95cb5e33e6a534b880d65c46a4f24589121326a4b16e9015a90c0d2a906a47278a4018c1c0de8c16a4316e829da8fc03200f87020698891a8ecbda35a6a373db9cf2063a56b0c58312259a569a8cc2520c55cff2719cfd2f4cbde2f48b1d9c8c90e9c86a2f317a72d9c7e71e1566a2b1d4a705a89e2f20415e5f0da9e5da88c7e22255cff29b9cfd248ca6e2486a1f1f888da216672f1f8a72d1cdc73624f6a1b065938da85cdd25316a133cc8feda83c18e98be62e25988799b5c2ce9b548d31f888d29a16a0b03581d9a0bce7673c8f7a3f1a82e21c449306283fe1a583121248ec239d6a0722e8a722ae8fc673c8f6e98d665329ca651283ca0e2ae6a03630a9ff34c86c637266371f6818e98d69fb03581d1a7dc30a98b8a0ea7ccf6e3f1a545a7bce7673c8f7a3f1a8319c1c7e2236a705a7ad35e22e99119b5c18a9b569e71f883819d1c7560b3a7455b8c5d217096e1a78c66a99869df1a882c6952664b25fa649a76c20e24a64df09485ce93769d7007804208d41131aa8111a74c666a6569cf8ff894a2778f19695da5637069cb10da011a71c0562cf83854d8c0924d869c31c39569a6fc36a0d98641a6ec7562298795923c25a1a8a48da6dcb622d7a3f9163c25a1a8a4b60ea858da6cc08208e69af3df8e7e0c269432a38a65945c77e3e847ff1ffa9418b3c2528b38309180e51618069ab22598e5a69c2520969471a68d83e60a81521c39021a67d59a561870e56468d7641a8d6642699b4e593761c39381999e66621469972a0815a0be63278c981d9a64d8520639329a32e8ca0c44e373f081e638d698f23281dd3b5ccea1cc894938dce363b559cf0b399cda62c14e0be47931d58791a61c0ba0694f971c38f9699a69838c88c5e2398a3628e888e2678dbd99ac8a699a697f1cc9a3d9a5ccf62968a3a9a587322d7884d2cac93e2caa3fd9a7c18e1f6a69e0be697b09687563da4f973e5a941a5dc70ea50696338a8f9da50c9ba29e89211fdc7f6299476734d87653dac18e1f68f69a4bcb621cf692b0ea9865515c18a0639455a40c8e694d4f6b0c5a5daa40481b3da88191fdcd8e725864e30687f5a48c8ae8ba6267899881278c68f3033a8f1a40c8ae21c66af23087da9ab68fb2628dbd8dcc9da8dc68f327a876223787c11dac7021da68e723081dd3dac1d638a8f69a37ce1a07668d71c39915a32e326075632331788e63e6a3222b15a4f2a887da06388ae6e9830a2578f4639b4dcf15a8b5e6934d2f34b8dcd3e5cf7a3e5652b1f68f6e3e9895e94a68a788c851a8416167859a0f287f84f67e068a32bd8b1633c688f3c583cd366cb162c38706366687f8939e1a204a241a1cc122a1bc0aa069682316a859a34a84cd49cd4160369271995c09699567a737b8fa99e8c5ce17098850e7c08e0e7679b06283099dfe86e157676304881a59d6c1f613366eb0ef83c20308f1595dc9da8dca57657666e70f180c216865571e9a5554cfcaee2c28cf128bca2e1a786aa4cf66cf02a80fd956c6c6956666f99ba0599a0caee2c28ced99ce24e83f83f2730666f7ce828a712664316685aa09c84cd966e59a1f1663f094a6c9984cd323725f6b3279f69968cb5e2d88949958cb5e33b64fb230a4e31d59ba51bec6faa08645b1afa2dd8f4c696a55638b63480d64d3486325f88618dfc6be1bc63631b186f18aec18a07561fb2968dbd849c0b20415f6b2db8cf1725caae3639c961935e67799a3fd7b5c5c292f5e67277a561797c35e1565cff32f89296f0c65e6edc3fe1805bab00480160695ba71f6818e0c29ba397688716e6c12a0125b8f87ea29210ba1416e0df067ad842e7b55b7b1c0890e26a5b732bb8afe2fa5b6725fa6716d2c36a0d885a56cec0aa01c8105446c8fe29e8f45441d11a44780493e3d106440804903dcf8e1e440f303c800203d514315a855a32784d144fd13e45080496cad15e45880495e6ca7a9df528b4a297996c8c2ce9165b1b2a0a4e15dfc2565df5b0f26da3896c2c9b693e5af701da88d3a6c4e63a65af329ba63d) (ReplayFast.packedGroup 6 0xb06ec1a809843a81b6c1b11484428046c17b04a05e355a099b04cd4e352a0554dfd37e056929db03cb6630e6c0ba848bc5b01cb0a30e6c0332a84cdaffc54e9e76bfb5d98945aefc9ea237a73e9a1681f0d1abbd95acf7239ba569975c9f69754097025a81d3f8cfe22988e892e4c90a27889aa16a8d762e4a345afdcd3216a431b0968d121aa8319afcc75622d8879afbca529966beb0838925af9c69a6ed67cb0b68a65955ca7ea76423308ca555986e7ca9866be3339aa45af7ca7e08382f1af6c9ee0d08ad5955e55635a6bd73108dada48ca82054a921af4cd1a97a66771de870e2309d8299da07d6c3cd6a9338bae6c36bcf062abcb1ab8311af1ca3a371669f0b1815222ba69daf0cdfa3946bbf19fa37daeec14e077698f035a98daedc69a3108d8236b55d727d87cd56fd5be1a5869a57555bf56f86ae5bf66f32dba6f2190a7f61508c9e103aaa5aecc36a0d88599aebc47e36a96c9a9fcb2ea9f6bab0b68d8e1b5864dae9cade0ec4d2f0f0a92634b6ba32a3872221345df13985dd6c3db6699281fa0339b0dae7c4b21ada4c6190a3561576b9b06f8291ae5c02e00e81adae4eb8658f6b8f09a85aa0ae82b202ca915ae2cd0a096868e273818e0b3831b2858319ae1d68e32f9685a89cf4238280e55f8caae5f840b709980b59ded3a69de939595ec5fa118857e5fe4f573489505391c7562a689d223f820e29fa42a0a48cb238e8e463e88f56340a57a9356483054a3858e3e48209aa3c601d8d2227c8aa68c7a38e28caa25ae0e396adfea9aa168dbdadec9be09482c6086aa969e4850a5994b230538b21addcc7aacc6b7300684d1adbc10e70d6b6b7fd83de70e6b671ae86c2134628b355a289a9ec3ea0f7a0ada29e17e0f4a1113ffea7a3ffa8a5ad8c51e8396b5f13c84e987fe1fe139851283a61ff83c84fa87f628b353a289ad6c1f68aa86b61336a0f1b18d32a839759314cc529a16b5773b8b52588649329fa4913bdc33e37a45df1778ef63856b533bf8ff59f5c61213365c70d0a7d5351c9ce22d8f2a390a4d6351a43d38bc756275a5c638b8d56380a43dad3cd22168560f1ada3a209aa4c634884b29b7867e90c86f235d8ce2a008b965836b4b34886b609a85a227fa43293c8b5212e6b472ba8b9633e8d7104cc6ca0ce82626b681320cc6ab3aac8331ad0c1060ad5787348826a9339cee16a85a22f383c600a97856edc2ca1999bb525acaa23dd8f7e37b8e7e25a658b9628b1d8e8cd228e86b3f03183c5acecc7e2b16b3727ba509accdc0e361a65903ec26603ea2fdacbc2561708295359c9ee3468d65acac98e25c82b5ac9cc362c76b232a1a2fa95d6b1f2d38d693ebc6f63eb65a3812a5a27f1844a10b8446816a00e6d09d71a22c08ea2265a3ac79f260ba9d72021a5a1ac7c08e968e3662d9a05a10f8452803a31675c5b033468dc9523e5a2252a3fe21189de981536b24389122938a526c052db4b69f2a81d851681252db4b69f261429f3d4b6c506148a05d49cd2724b680de034936949cd272523474b2d58749ac6c8061e1871537ac9f22b54cc7247874e37a8cc5ac5de867f3846e7ef634f21a88cd35ec1e63258e162cd8eda35e8cc12fccb3e0e2c44a2fca34e0e2635f8d7838575bdd3e0879d6dac4c16604983255b4c02600581055b3d6ce5b46a17a8594c1836c02600580fd77de0da77d845210f9d993adc0728c54e1732584ad066c19a3858eb5ac3cb320e16b0b0f48385ac1ca620cd6b03317a44e9b8643f274a43d1dac9fa1da804a03e87c1abfca72231a5459a4c0aa9f966370d1a46537ecf6e73c82c698d4ccb0aca6920ab421f079891e325821e37e8cc9abec5468aa6af71fb889dabcc02a00d81ad0bfc2fe3e76aef2a0995995fc2c695fa8d1a1ac2c62718a76a1a6aeba2081d55b6c6d60b6a5de8b789a641c83355b3d6da37496cdab9c33a0988d1a8ef41338ef897e04c6ab327f81330ae82b202a807604c614b1a2a14962deab2ab698b5ab8c1361066adf245890a0916adb37498bd6eedb6e3539bb9ab5ca922996ad332784c5ab3c2ce096868e0c666f3155839d884e4a60868f9e39982ed883c0aa040a12300581ad222c88a9bc5a9f03688c202659f31529a9d250c9e6250530726f8a7e4c199f2a7660ef305842513ac4ea83ba212140a20d13ac4ea84884de88c44eb13684ea84158c709698c5ab2c6b66726ac72289769ab0c5ae0ea849e8556abf197849e0dca0e99ffc6c21bc64032798a8e9ffa4019bbc6c634c89e29bb6abb25f899e3458d1e5ec8be658088e235a86fe96f8b6a4638b1daadc3aa1256ab337498b1aabc88e22587720696aab00983c5aa9ccfa6128cf1aa8c0b20425f477d184fe8416a9f7f99f162479fd1aa6cc1694f6a97082903daa4ca9a29ca679aa3c7da22b819221da4d29286a8b242891233e6a0b232aa09aa1c8c69979aed289cd0a16fa48d25aca1a0c6487f0c58312259896a2888a2621fa44236b6a8322eaa622548a0f3f18a0d)))) (q (q (q (ReplayFast.packedGroup 6 0x2cea8c23ef406330880e2b0eac1a021800610fa34aa59900681a80627caa04a81d84d635481e20ddc06a2ce83863318f3e2b78ffa2ed436f0f89739018c43e401a076021a3662baa96681aa34a135853e812a03601881e31de878a35e9c39018cc96354843e0189c3a0788bc60f8a9127fd41e33258d522ce8fee3ed8cc1018cd522ce83f63308e4e2f1400780383768068b3a018877a0389fbe30885de80b8006078a34a0e5808e01e8b5a7c79c2e520a02214583f60a29409001cc220389fbe018877a0dda01a2ce85de80bac1a8048086a59850a8d9a34a8088aea354836e7c7853e8028c96330901e40b859638c8f3e1f49fea1d38716001805a3859c2e15ba9311d3cc22b13ac190dbe966808806a0db45df4d58b6e078a366021ac190e1c06a1d341e3078854a01a9f1d0ddc0e25d99fbd078c54a1539f1e80b81e21d340630189c2e0389fbe30897668068b3a01683768088b5a3d4a9668d9ac1a75a808e15388127c7a02e078883d0ddc06270b80e27ef9766806878a80383f65c541e3153a02e24781e10dbd7668068b3a02190068d2a02e135891e1d38f3a379ac1e33341e314ca00a19da00d018c0e27efa9528088b2601e8c226b5a94a2db8b7280ba01a35eac1a75a85321528061038c4361139d6a0389c2e01c9a8e3089aa63f5836eb1081e21358386001806e01983768219f1e154853605c8166b0da00a00980363258616a728d525b4877a24e87aa2f1823a3fa82860a9859638c85de1f4856ea239fe9185c7ae5b4438707884d60dbac4210d844e75a80e270b80726a38b3e3089aa624d9f1e05980260e1a0225b4a0da1ee86160a98b8e3cf8e92ac283c67fa43873088fd6078843624d9f1e154ac361139d6a0389c2e01c8166135836eb108b3e0fb8d520e18e963c98bc630bc77a5b4493707884d60dbac4210d80e270b844e75a8b3e30881fa3a38e963c98936a7283ee3f0877a30b8bbd62dc0260594fc301c8d7b5b4816524dcb3e10d844e75a80e270b836eb1081e21358e8e3a48f3e01c86160419b3a02c9e8e7fa83d28d78c7a80a461710d80e270b8b3e0db8c221de87ae1edac4680788061c5416f01c810e836877a1eb816eb1187fa1c541e30dbac4210d844e75a80e270b80722cf8c226a98fd6078a856019850e185a01e24d8d7ab1188063a38e923cf871e1c5891a1de878233da0223588cca0434e8f01c8386ac283ee7faa022a4d80b29ca826a04187ba0ac4d7b143806635e8386ac283ee7faa022a4da72a91c81f135ec50e01c9a8e3a08e3205c81661a088428ab86e217a861a805a00a15c8fc124dcc220dbac4224dac3530bcb7a2e0a9127fa49373088b3e10d844e75a80e270b81e2185a85614380726a39aa63f581720598936210a2ae1a086e2186a0168028d4e15c8d7924dc4361139d6a0389c2e05c807205987ea308836eb11884e2478a8e62a4617a15806601c9a8e6a98fd60db8616b0d817205987fa20c883600da2aeb11891e20f8676802861ab00461701ca85614380666a39aa63f58172059883220da2ae3268682aa986e217a861a2d4a016802a9ca15c83ee1858fc1078c4361139d6a0389c2e01c9a8e2cf8c226a98fd60db817205987fa00d824608d891a2a382868ab81e220cac4601b871e1a08f3a1b8a636363861a3bfa016802857213798b617641e310d844e75a80e270b8072308816605c87eaae896d1038c4361139d6a2cf8c220db80ce01580e2b11ac420fa81e2b129f1e0208936807ab1a3cf8e9205c81660e180361fa8512091884e24ca02d24dc08205c81661fe883600d824608d891a279871e0aea3fa3cf826a3a49cbe0e184de80241e30dbac420fa8c22038ac4601584361139d6a2cf84d6a718e923cfab1a807ac4ea9f8c8a80840e33088436b1780e2078a8560a2a00d078cc223f584361139d6ab1780e202280560338b3e0dba2fe0e18e823a38de6b1081e280b855224d41e338c828607885368028c2e246823a8d6c0360594c2f325a359078c28608f823624681e207da00a3258c2e38540e310d844e75a808a01580ce2cf8c22b169f1eb15a2fe0e18e92381ac5203862ff1358936b0d8512803493702289364d8824608f825e8bf6c5b10d844e75a8b3eb1684d6b126c5b0228056b168385b17c3ea8036c5b3a48e06b1480e2b15c08a05ca68e20c9e8e071a01db12c36eb126c53027a68e7a36c4f1fe8171b12ec420a2850e0fa81fa03382ae5026c478219fd1b10dfc610da00db0fcf4238280edb06ec1a75d9d6a10f9d89b0edfbe7f7843e7f26c3780b84368285aa76a284366a9608782184368066857a159f1da72e02210da0953f5cfd6112a9c93f5e02610ba06d018df1e802a00e247806219d8fd5b0cdfe21b89fce11c8daa4c99b024cb6c2f20281ca4d96c2bb0a9fbe111a011b0ac43a10c9fc9563cb0a33e526f49b8156056925549bd26e05393d14dfd37e05381565636c23b08938205692a1b09eb769426c2305381565646c1f354a00d) (ReplayFast.packedGroup 6 0x8ab86e27f38d563539fda7f98b56185853a326855233b9c267f09f16246828a014857217e8e3503cc16e03880061109d62b1080627f480ea7f581e67f6806b2c9808a6a19a829a381720599e86210802600d803a049a2ae01a9c2607a80f25b49fe21de8b7e11d8bb6a53a2c107acb820f8a34103ce8ea7ee406b1fe8b261bf9a866a0878e0fd81c601a8bc67ee8ffa3818f8603ca34e23382860a29fe22199f162e78c0e08e8c6a1cca405079c0e2001816e308ac3a1109d62b1080627f481e603a9fd602286fe6a19a822d5a68e05c81667a1884200e86168ab9c26071844275881721fe9fc21358bf607a85527f98b363258cc2379900e30941eb1598c9a302ac31079c0ea14d81e67f69f167f5808a9a381667a1861670982ae0a281c649f41e703a9fd614e9fe62cd8536135808a2fd817205987fa309900a3b390260798cc20fd8ade7098c2e2ed41e72f18bba1e38b7a2e09c261009fb905bc062001844205b976675fa052021abfe823a9668208d52079a07e07a853280f86e219f8d6a81e85fa64941eb8148086affa08e07a9f32145a9668208d526b59c3e0ab828a35a946107ac086aff854a17841e71109d7e087844275fa9668208086affa08e8148d522cd9f3214583928d985322baa03e32581e607a9c3e1009ffe2e083e20dd41eb0fd81e90ddc5762ee84ae3b28fed07acd521e3828a2f18ff63bf85e505bc062001843e5d9a06103ac83205c40e72df8bbe3fa859611a8fbd01acb820f98bbea2fa329018c06a03a80e2018ac427f680e67c5828a07a9fba0df9e8605b8357027805a2ce8786ac681c6a8941eb7c5828a0168b3a02883de3229fd61e1ac3eac6416f3229fd5039c0ea03880627f6800601a844275880829a39e868d68172059812e322809e0168b3a1c28c227f5884e1e181c6ac68a8e3d0823a382828603940af7a1811e1a086e207a406301a80ea018800611080ae761816e087c54a0e4416f021abfe826a05601680ce1c29f360ab828a145891e05ba04214cac16177416f2ce821d02bc06a01680622ce80061108b5a0e8a96675c9d3e3d4828a135854e14c9d6e764406b03a8062001844201a80ae6f3a96671140afa54807a761a056aff9ad6826854a14c9f360dda04101ac0e200184427589c2601ca68e03880ea7f680062fd8b3a01884427588fc21ed9fd6201877a01c870a1bd83567a1811e05b80ae03f82a609a825e7c5a93601a9fba1c580a61198f2e3aa8de210481e617a9fc2130853a13484d67f9aa9e3248df10dbc072836816505bc0ea0389fda0018bf62ce80621109d623f087ba6a087a26a189aa2e39e861ed9fd601cac423088c7a2f9a2e27f8886a11d836e7c59b66100806a7ee816e2e18f2e3ec8c490dbcc2205c816600d812eae882461549fe6353997103ac0621c2800611080e203a877a1e287820db86767589c260208d7919dc54a6ad808e6b59bce71085e305c816620d80360918236128c9e68fe436f03a878a1de80620018442038836e7c59c167c99d3e01e9ad6401810e0418cca14c9f3e6d980b209989fe7c88d527c685a60f885765ba436f03a878a1de800611080e20db9d623f09c250dbc0ea1e2870a00184420db9356128891e1288bae6b59bce70d8d5214585e235a98a5178c94a2a38171177d4628da945d128dad6713436f03a878a1de80620018442153836e71384a2764436f03a878a1de8006110836e70d9d72128c07a35e436f0188532135806a03a878a1de8b3a00184420db9bce043828675b436f354891e021837670c81060438cca02c82668f189e60db9fed0ddc91e01a8b3a19dac4e1c740eb01880060dd80e9100c0b29ca83ce041826a9184377110840212883768d29ad60e580126f38aea0f19d66078c3e60784377135854a1539d3e764837675c44a3100835e0218392401a3661528af61358bae1b8ac1635aa68e05c932660984a28c0a2e66139619100c35e2eb84420ff84020218392401a366135854a2bd86e219fac1635aa68e4d684a28c0818a59744a37a79e7a7a483773548375100c4021b89d79100c46211c846e7599d8ea2e9d0d080c3e67fc40eb00184420389d6205c87fa03a41ebac585ea10440eb30880622eb80e2001844275880ea7ee81ea2ce8bf61b8ac427f3ab16355820205980260f18b7a2e78bb67f88fea3ec8c45080c012013808201c83be1c59f16709856e3ce828a0fd8efe17841eb04880ba06ba8ba32388da05c40eb00184422fd83560388b8208084a270983e607a81e28ca840211a80e9128c0e20019fc61109d6201c8b820f881ea8ca83879a39e85080cb8203880061109d620188b3a013806a7c58172059a68e1fe80367a1ac420f8a32a3a78ea63cc8f261c48bc22468d5209185527f941eb2cea8c103bc0729a340eb2ce86f602883863fa8fee3fe85962b98de23cc8e06a388902ac6aa7e1c680ee03a82561288d0e20089be08081d63868e263db81ea21d8a121be896d0e1cb3a2ef41e32e0878a)) (q (ReplayFast.packedGroup 6 0x5108fc52f8cbe6975431702b97da512a71a2f897e65de83165e4976e09596a6a928ef237f87124c24c0f16e90290c5c9ca348a3ae54197b25f58a6e3038cc257f83163244cc303796a5303cd22541859e1b0827a9ffa3823034c93094a42a0a48cb238ea43273ca6de5f497a1312e3f20a44be302b97e602b97da512a71a5a98be22f997b203785c65488a76082828e3908fce3f793092f8d44a2f896a530bc256a924be317184d6548820a2f889e235d8d225e482561c68e3a3b990165db4be31678be1309cede38f4c0f9268d6a34886c216a9182167837e0cc4bf716ca8492f8c23e7c94adf70da90e7fc494380ca44681246b32c08d3613385a119dc07697944af32f85b63b840eb08f9f8502bd7da03a80ad0c5c20e54840eb29b891a0c5979203a8676512859e12b95fe1b2a4369f097a25dba4c21a297de170a04d12bc676512930a2468a6e0c5979209584ae3408d0a74197de5e8a3aa1a382ce5ec88ca5da46772468a6e0c580ea5e4918e464813258895fe5f78d0a4c284af12b97a29168c3e317976e2aa97ce1a8aa8112bc25a26c88fe2a5868e0b3a6325da8e7222e88c637b97cea8a97bd0c5d18e464a39634c86c65e88dca370976e30f8c5e29897ce4c288ba064831604c95fe1a5aa810c5d44a16790128ed95fd03ac91a29b80ea5e4831619f9d068cea37e5db8d025f7859e5a99a5a4c285be1ac95fd0c5d7922468a6e03a8cb246391925e883163388b5e2d497de12b95fe04c944a54885c293644af096868e0b3867612b976d19deac632344af1a38c3e31784ae5f343172468a6e03a918e464831633ba6822c08c9a349ab029ef8dc236f97ce57f86865db8c3e12bc196aa093090c5d18e4648d1a94c90468ea86861b2944a0c595fd03ad18e464977a33d8d1a8cea3aa5e8976e5ec80ea5e4aad21a284ae33e8b022c28c9aac0a7be99697ce57f8c3e22c825a9d144af8ce97a21278d1aad5944a1678be103acd1a8ea97b25dba33a5e8918e46486c62cda6125e18bda317944a5f388b24048add02bd19246397d654884ae8e58d329bb86c65e88dca37097de3618b363158c5e5db97ce02b8cea5dea6421a086625a9a3464c285ca0649edd02bc4ae1b18d3237291925f5918e31797ce2cd8dc22968a3a30f97da19d8b562d38bde31da3fa21397b227997be03a80ae512467712b8d3246497d6463a6eeae0976e1b18dca3158dc236197de8e597a254886765dea6421a086628a2a34686ba21a11b9edd19dc4ae1b18d3237291925f5918e9bb8dc22988a3a5f78942b05834a1b18d3209e85aaa2e833512bd7da548979219d95fe463919204c944a12b930919dd7925f58bf630386765de979254897a21a086628ad849e5f7a036346918233484c5303d5225f697d629d930a303944a12bc4ae5a94c0f5a597de271822e6d98c26741a76e3f14bf754897da0b1979229d97d62fd8c0e5a5822e5f789c64c28c263f19cf23754c273f78aba5ec88c63c797bd303d7d65e48bf6279918e464977a94795225f697de271a2b65e8930a9168c5e5db97ce22e8bc12fdc3060d24be316ca0312f1ca72aa14bc329d82c6997a4b52eee3f290e4b7f016aa7d2cdc6c69848c569834ae731e9b012b7cade3468d6a35d8cb227d89e2167a7c244c913657a95f65a992a6232a306a9795e257786c694c4adf34693e22b98d76278859e9f043170948adea5583165d8818a4bd4ae742e90b6add4adf73c8fc639c8e4227296a64be829e16e97823f792f1284c93e25bcce608d495700c80460a09b7924dc6c616a41db035875606488b6076a4d221e490334689f62f58d75233dcc6723847670048438ce868120fea7a71e482715b83aa16b849e1eaa155200c30a3f187d32568ab91eecd1a6c0a6f637047b7346ab3273b47af1c3a3851eacaaea49abee9ba40af29c80ad1e8c0921d0474f98aa44a1c7ca86167471b272977d1c4c9ca1bec256a9046b3923a7b26bb46775a98d8e90d86be34b976e57f83aa1a89ff9185c3c2a498ba237245fb39ea631179c3320cb89a6298a7bd178c03e01182e69c845df238a685165c6623ab45732d48cee2c08be9159c8c69b144af29d8256272aa423908fceabf97be9488fde22e97b2a7997cd104c0d293d429b8dd8299100ca3a956437703483750e8c3428e743770b3a2cd025d356025a349087c9ca03488ba06481da3868e263db8fd2a0c41eb29f8be1079ca829a7419b23997cd05bc2c69e441272a688b60358e2d047c95691740eb03a88b25ee40eb5eb88aa5ea40e329c8ab902be9f299a406b310aa8d018c8e65ed4053aab81b1001cc220388006110806205bac3ab109fd20149d620229a866a08bf69a380ea1a080ae7f585ea1b88eb27f3ab163c881720598842209a2ae2b4861a3638d967f085721ac8daa7f8811e31e9fda9dc8069047c59a91e8b9e2248c6903cc11e11d886a0668411014c4d60388006110816e75880627f4808ab108c22b0e9a866a080f234f81720598842) (ReplayFast.packedGroup 6 0x3808cc206689ce4ee8a82054a38603696a5205c0ae2058e168c48eaa0d093e13aada5e02b4e173808cc206689ce38580ae98d8a6a54897d62498f66a484e1722d8e02330875606689ce50f93ba6c28152352a6a9380c0ae3aa94362a288f2385481733080ae2058ebe3aa8e013afe6ae3dc8f622f2a9225e6951d205c0ae8c489da94d8a8622d8cc23afa6ae98d8f7220593b9330c0ae1c28cc28c48a8694d95da22881fa3b2a6363b38ee24ee8e4e4974ee302b8cc28c4819a3b3870a57681fa94d88a2273a7ae4c24ecf0d095fd3b2c0ae1c28cc257681fa94d89da8c48ebf3aa88a21d5819a27380ae0d0a42e50d95ee98092fd330c0ae3ac8cc2547870e167a4ee5454eb33aa870e5f54eab02b834602ba4663a5ca8a5ef4cc302b8cc250f870e380c59e93b9435330d7d63308e0222d9309380c19a378c20e29f89ce378a4d63558d4a0a3a376a764de33d38f5a2f28e0294b4da729f89d2959abe931bdbee9639e59066cc6e5f78da63788199379c2ba356c0aaa45419b02ba56e228a31227ba42e37d97be54897b24c297d6066944a6c381523564de302b8da60cf9449369cda602b89ee90b8df65ef95225ec930a5f588c23784da702b83428c44d5b32c870e26da6a931bd7de57f80ae27b8c6e90b97bd0c6c18e0c64a1b2858dee286a6c931bd30a3798a9e02b8c6e0948e963568a8694d88a23aa818e912951227487563da9ba696a8da62868ded3aac0ae94d88e65464d5b3a58c6e094828602b859e547a56e35689be228951a06388f654480d61d5870e97d4e973798c6e0b18e9639babce5db4e9705487fa3959b1a91dabde19681fa08280ae5f5977a2a18ce6799495f2a082c62a787da22b9ba69b2a9ae2578e6e3688f4531bc7fa02b8df631b4e4f0b18e07af0a47537dc9ee91288f62f9a3aa2a18d6a2678df531bd7b21fe8c6e05c95220548e05066c0ae066a56d381c7fa02b8e060d19a5e95b87a275f88e61c397c5381c0ae50e88e694d859e95b4d5b02b8d43239a56d31be6ae3df8e7e38a8f76063875637999ce92880ae3798a9e4ee950e697ab4a547950a23f89b62aacd120968ded1c7c9d290944034c28d5a10080ae6ae8d421d3871e38189ce393976e06c8c6e2aa8e9650e80d68b382c65464e97350871e39380ae6ae84021d38e0635689ce5db81b23a58c6f30f80ae57c93e21d588b606480d621e9ee67008f7623c8c6e9698f2a57b9eee7478812a6e4e4f02b9aba57fa9fe9168d421c78e061008e4e3a5cd4238184025128e7b06388b61d5825297fa43d393d43a5e2979e094a6328b2a43d381c0ae350874e5ec4d4310080ae6ae834637a88e639395fd1c7cc5e1c747a31e8a58e0ab44035a98d5a16f8402a7f9791100d6a63508d5a16f80ae6ae8d9e3798c7e3178dea2b4840239e4d5b3678de65f74d4302b976e5a98d9e3798346167a53631fa9fe350978e16e9445350cd5a350a9fe91680ae6ae8d9e379874e381871e39e8e9609685c2065943250baace285925d39ec0ae1d38d5a3558e7a50a471f02ba3221c7a3222398a3a2b5897e36f4e975e285c250e4e930549d0d3a3cd563539f1139ece065e0978a4bc825203588b61e64e4f06c8aaa7a44e37a06a79d385c0ae94d859e2b44e0b27480d61e64e0757ea3e24f84dff29fa489379cde65f94df71ef95d62da8df537cc99e345a5c1379c0ae27b9192463ac2503dc9b61c388a61d580f5378c20e035979aa58a875375c2c640e4d7b007a9d695d430f0b1875e5a6830d162c2c60548d128ac825a1aa8e6e39c8e563bba8d26c684ee141858934dcd1693342bf0af865502bc0ae5f64d2f09a85a61ad8b45324cc9eabe438b28e8c1d0c5e0020fb9fb903ec26aa4482b902bc0ae0c5a71a5f980fa0e28c9227f8cce343cc8a93c83c1324c38a22897b25a98c8a321976e4c29cee93c8d6a5e483aa32489a64c297b22709b6699281fa4d8a9165b4807602a8d0e57f8326548816628f82c2297901a21781525ef4d0f0629e89283c18ea0baa62283438b0e29309333cd1e2f38d75153c54e4d5438b5ec89c25a9918e46489fe23280da0e2a4ce35aa432925899e3458bae2f697922c7a5be5f3a4d63d28ebe5db8cc70ea86a63108192125438b5a997b203688ca5a989fe5db8cc62f38d5e3208c7a3338d0ea448d2e5e483aa1a9a162865a19a82d9afa6bfa18e16b8b3e02d86e2041a17e013838934bc26a16a86eaab24d0f5a99d027199cba36a83d273a9c821baa68a0f04ccfa548099331d76e5a989fe73ba4f2269898a26597929ba83aa1a9a192858a18e0fb86ea82d9ab68f140fb5a980ae0c5a71a27f877a8ea8be68ebaaba2678d1e5e497ce03e87be5d9976e0f0930a0ea88ba864a0b60fba16103ec0ae9c6a3aa1deaaba5f3a3ae5e48be635a8d1e26996a65f9831622888ee4c297be331a3c603e9ab60f38c7e5db83aa310a0c285b83ee8684cc729c833a54895fe0b1825a1aa9c6a6e94c933248a765484c930ce8fde54895fe))) (q (q (ReplayFast.packedGroup 6 0x7d14ebf3f180e134bc29a6a844cf4278d2e0ceaae617a80462c584ce15b84d20b992262c3803e2c180323e38ebe10983ce06b8c6a06491367a3846a7a251377b69ef215d9ec134bcd2e00c803e06a9226427912a3da818e008803e05980620538666748513301890c367a9df542fcf664614ae768d86e22b94d2f34b86ee17a802200c86821549b660ab9cee42ecbe60414d2f9268d6a1bb8d2d265c99635b50b713a9082ad8a1fd420c4ea142a1fd356ccfa35a4d2f27f802200c8be604182b9133c9fe17a80222c5804600c8d2e3e38d5a09a8d228eba432168810613385460ad4d5b2c1803245a83ce3564f8f00f80320ce826206b8331356d0820b991c64898022011803e00c81aa44f919606388ba7b89ebea9883dea374d2f0b99226008804600f80321a18d2e471908222e8d5a26982628ea913e28391bd356cd2e42082e647186864898022011803e00c9a464748d8242d810666788ee4708f4644f8d5a064a4aa3e34f4729c87da22e8a9a0b3818e95aaa062538f4542dc8ba27f8022011803e00c82ba0ce913e28391be2f99a0d34bc9fe0088b0600c826a348a3ae90c81060f18d2e0ad5027997a6b5407c50e80c4f6b008804600f80326ca4e934908a7644a42e70b9a6362a2921648982e60d1a63628f85e22a28022011803e00c816a06a9b2a366d12a427886f0638e91178c03e00c826206b83250b9c96e48e92260b9902636687da1fe802225b804608e8aa617a8a9a00f88fe29e886e0d090f605a906e0b2820e22b815291d9d5a3948abe3e98d7e178486f0b98022011803e00c9b2a48982e695b88a227b9026366802201186fe00f80326ae8f6a40790b63e3912e1a4901641a8102444870e035886e0a69ce542ddaba4078a7a23f87da2a682ca0838faa3e4979a4059205366c7da25b89ee2a690de42990ae0b29aba3da901e43c90c24468d12414abb642f42e748982e6409490f2a0902d0b9d0ee011803e0c185ea0b987da0b38aa624390b64078d9a29a902e42750b709482ce0c189ee2a98d1a42d895628ea9fe2b18c3e228a9ae42750b727b8aa6346a55a255502f0949a4d409d012485501f3609251405c8f66674a131bf802201189e22a38a128fe40e322a80e1404c9ee90b500f035887125bc6fe0088046576896e68f500b0b1a3f692f4fbf3488fbd3fecce63304ff7279893d1d3c0220119aae1d382453fbca8668b4feb0539d75330c9e63304fd77df9a2613884f68414fbf2a989ee6de4fb73f5ac393e1def61ba9e953dfc0de7064f6b3488f693dccc7a35d4f6b2ac827a6de4f670b1a8129ad4a472948a4626a4f63aba8ab93d6c666a624f4fa20aa093d0ca765dc4f3f7b48d567b14e0b0948e093cec15a05393853ccde263cbcd5679c4f2336a9871152c08e152a3493bfcb6ea9b4ef7023a365303c22e3c7429b1ae86c2303834298aa4ee8c48d5a4c497fa601980a6048ef651382560358efe27b981a170829a08395453bfe4ee602a3126048a7a98a98061c389b62b5952e23981528e1980d3bde4ee602a3126048a7a98a98061c389b60988ef627c952e23982ba054980e033a3850a6c9b60a697993b8c246004a121356cc0e0d0a62a3b8826298da0ba27c8a3e0ae8d5a0c94eeb05681564a148731d5870e1f6a9ba93988713b8d32a30383428c4a4ee98a8ee25168eea550982660e985a3bcc2ca274870e054820e4084eeb55189d60b2985e083a9a13b8cc0e0d0a56e3228c0e0d0a31e28f89ee95b88e63b88cce28e8a3693b86ba35d89a60c9ab961b88c7e321976e05caae267a8c1e77d93562dba366008a3e53b8cc0e0d0a31e28fa62a27ba56e239810e28c86c22aca49a35ba6ea0c98d16abcab663b88eab3aa940603596b13b8dc2a5ff4eab03480da5144c0f6198ebe1ae86ca6078eaa0ce945a1b097fe55186ca3b8932a61c8a763ba97f23398c0d3b8d32a29d985e0838c0e32ca37a5b14c0f0958d6a5b18be63034ecf08ba46d3afcebe61986ca3aa4ebf551932a3af86e21b08ece09889fe0ae97ca01d8062199814e75da68eac44ecf5b197fe51685ba8128ecb19980613afc6ba6074c0f30398293acc5b20829f250e6e4ca0e64eaba4698710d4c3522e183b93a5c74a2154e171b18d322408dc1380c256127a3c1330c22e251481708babe11e6cce68dc477ba13a0391d3c67eae740af2398ad5018c06202b97b21d3819b0d1a629018c0ae06680621de82865f3a902167477b01880ae0d19449018d5220188e021fe80ae8c4877a5128eb24c287a2054879705c9d7d018c0621e680ae548819a5f38a8a239930a05c87951e6ce9602b4797230a4e9018c0ae8c4819a1de8ad293b8f9a05c806254693025f181521c380d66f3a58e75f440303589ce094879a3558e79066c75606689ce10080ae33088164c288b603587963d29cf23dba5ee385a4ee5db819221e887231087da5f04e173b380ad205d30a380881607e8e16330819a27380ae98d834629a82ae54880ce9204e17) (ReplayFast.packedGroup 6 0x8ce991d052ca7e05282160bc4103040816aa4e90be1afa3962c181760c1922600f803207f91c606e83ce46881961a89ebe0ea917507fc10205aa93a42fa45a30f912a05d92260b9909d003c1fe003416b2c58af60408d3e1d38cee3fb817644a92261bf95da07e8e8a05aa5362288da62758e921f68e4e422907a1d581966e88f8d369c2c64198e06434474f05a86fe68f923a1bf9a3e44a90be489810205d8da61d38a9a23f89ba48187564738d0a0968fa237b8f8a39ca4a68ac91b6a079251369cda63a29215369c6fe68f87fa3694e9342390d247c8a1322da7ad05dd0be28481764904da743b909e44a923a485920645a88ae1d5870e3694a13284916137ecc862b5417705d916125be3fa155893d254c53e150894906ac6fe008804608da8a2251417705d91ee0408dd249486ba0b6803e00ca5ea26981ae0cd416b27a86fe008870200ca62a23d87c20d180fd040c1023da816a42f895249292268ce912e0b181aa40490164868dfa48287566e990a106ac24e0968fbe474416b42f896e05a8a3e28e86ee1ba8b0e00f8422193416b254896e008803e2a2816a00c810206a924a36792263af8c423a4907a21b90fd3afd2262c38af64038c3a3af500f2c38b0631a4ebf1bf9e9a827a08a763818e204908d37ec9ee1bf80221c08032228a56e0d191c237e908e22d91f137ec8ae229908925bd24a254922698d896e37e93964378252404911e257920d37ed24a25489ee2b188a298d922637e90a641a89be0638ebe4459016403911137ed09e0b18952492a63627b8ac622892263af921637e8152394abde43b4ebf25490124924e93404919d391c2c60c44de31aa8d12416a2b1040d24a040901640481764898022011803e00c8342af6a39a2288de241a910e44591124418e2269689b605f900e4294de30d0a39a008803e404816a40581761bf8a124769086475a6a64774a1300f803206b8e21040c102448817647986ba6969096008803e46281660538e9296e89a609389820409122439909649292268ea91fa22d80d63788e4628492293a4c03e00c81ad254c102490487f270a66a3db8ebd040d24a05d9226427810221f8c3e48990f63da487f22e8b0e2c58b062bd916247baa66494887e4694103040921642f9a5a43b909e29c8952473856645f4d0f27d87c9254c03e00c90cd21fc19631086ae254887d040d09e489924a42f8ab600f803204090ae06aa33a4308e9243c818e22e8b0642c920a283904e1a1824e09691d2348982216a8d0e69250f3430922642c90f243dc2e644a50f322e8daa2839205430cf6a42bda5a42f410343b924a42b803242f810200f90c2433c1ae1b350c34898a1242f810247389ca22e8ab63a48aba3f38e423f18a9a008804600f803209590c2441911223f8756af48fa2344912d430c9ca430820e48e50c3095aa421c7916d42bd0b249241032ad92263a48a1242c89ca22e8aba3f19cf2008804608e8ab60d2803204090ae094a6ca41382c644450af45390f645680d642b50bf05d91ed42cc8ee66750af0839c1541dc196af2506f2a398493dcc9fe3dc4f8f09482c69c44e230b6a5c5200c25206388ba254a9f50b9ca760b188ba06389523de880105dc2e605d9249109ca76922417710981764904de342590e6008803204088fa47e80d66fb4427427912a109922622e90ee178d186018442705d9242489909e10985e237890f61a590fd378c5e222e89c629d8aba3f18de2458868e98b8d324734de33749251178c8ba271912a29d8aba3f1aa364584427427833a1788f8e0ce85ea4898b0e00f8b0600c829a1b081920f3842606b8c6a366de8a7a3846a7a645e300f80321784b471b29ad9178c6ca06b85e505dc02200f81760d1a4ee05a921698d8a3e0d1922600f803217881aa366916105dc1764898a9a4a98e8a2d190a642b90d243390660b28a826ae83421f690f28c48d8243788fe1c3918d2d1d2a600880320408e8a00f816a05d92262d18de20d090f641b81aa45380d6054913a6f24de3008803204086fe011803e8c4823a3789112441906a1c380d670f4de337893968e491f5378c6fe0839f3274f870e05490892d1d11645491f2423834203588b68c48de2483417705d8e8a008803e05a92a60c185ea1bf8b0e2c18af600c86ea1bb90b2109a3660f1825238895da68f81fa2d18c3a16690c246590fa42f9075388c0222bda36617a8b0e00f842605d86ee3a2816a1678c3a43041770b383064898022011a4ee98aa31208e817638890b209492f60839112445a4fa41a52f774f92f3b08806105de4ee05d513b06491394a9c6fe008870200c89ea23d91c1497ca8e68b51c303f87c10ddc9d6174837546fc1969b651935769ab668f518f9a8a9213a2c0221c1803e2a2a42e23a88f2276816699944cf1b68e8a09eab050b9d09e13392260b9806222e90ee44a91870b28a76948814e199a86145ad0ee03592050b9c2e6490513f1bb9d7944dc2ce98f4fd73f59f7e13984fa)) (q (ReplayFast.packedGroup 6 0x285963e2989ada5199aba62c933a3b2989629683813b2cd8e351988d384e9fe0c0d33a2989ada5199aba62c8a763618a3a62182560c09b0262ea7a2384902a39098963f3aafe951989a22e88d26284e1362ea596425a61644798950c0d8864ce8d8e62383021a297f10c0cdb22989ada5198d8e62383023d3833626091b246d86ee3b298ba384a4993b2e7a23b2a2193d3daba62c8a626b694660c08d8e36184c646c91b6623817e8b486ee0cb989624098ba9e8a21aa25a2010cbcf4e2e3430329898863638d86131832e80e8302a1751132678dc9285d116625955a363988e28e933a285a63662c8b8e4448fc5285d4664ce9116625955a363988e28598b2351c8ca1784a17445989651989d24ce80d6094910e46c91b6363988ea6098a222d8756063913696a8a1635191aa62e5117363988e55682ca35f8a3a44588ea27aa6366268ac64ce94662a0902e23798a1447c1fa62a89de2ca511762c8d8e623933a5568a760b28062199814e0be8e52444dcf29b597f1443d55a4ce8686363988e5fc8d7e1b2963e9b5910739b8f066ed80612e3ca763f747bb2d48d750c8cd1a3618d8a2948a3a2ab823ea7589e201191823378b1e35d8b8e1ee83224bb50ff8f2a7e936fcdbe86050f72768b293fcc26a9d685a11bfc9e62ca404701180221bf82366124e9f098833e0ca4e8711984768624e83a2ea61138ccb662d78ffd17ec5fa3c44dbf0fca0ad2fcc9fe90c4b3f5b286aa56c434f0d39bb12b6da7a6f1891e6eb434f6f18d526dd4067294a8f9002ea122ef400301999aa0009ab226389720029ab6699854e4019b1e67d82ea6c582b60a293b60f783f66b797a66cd400b0199b4e00280026ac808e6d399aa261898a25c97668d99b2e6c58b5a6cd8d721f28d520fd84a5002db160199a6626389720ad806666a828a0009ab20d7890a5d99b2e24794160f783f66b79b362d68b9600240676c580026ac898a25c834e6ad9b4ea52a9522ba9b3635c8d52019974d0d3da666c580026ac890a2628972a52a9525d98aea2db9b366cb9b4e35c891e354973a019c3e2a449add015cb320f68b822ef400b3208c7a4da40036c580026d1834e6c78c7243d8061000cc3e0009ade2948a4e261898a25c800a015889e0df9b360fb8dbe35d8065015c00a30f80026b78a52262897236f8056a448b966cd8d760fb80673559751015c34e6c78c3e294898a36f80662618a3225c99aa01583ea2fc97366cf8c8632092ea6cc8ac61f388b622e970d002cdaa0029b2517bcc8a35d44a71e297110d3c6ee6a24067135850e14484de6999b4e6c484a66cd83ee12a99f62458ff20199b2e0d399a912ac082ab7434f4349b3e1299b361e2844e0d344a72d4aa89019c90a24580761518245013c90a245807643f4003000800b1ba9a89000c0022cf8b326cf8c826cd40030008e9e3a1898a26383a616a84a6ac2804e015806666a9a664419a89000c98a26383a616a84a66c9857a0f4890a0028e323a0800295383b26cd8adaac2806e0159b2e07c99a9000c3d22428002028ab0aac399aa2d29b3607c9b2d129c4d6137aa4e6c4400b6a2800a1bb9b1d002db2615e898a26383a616a83d22958a522448916196850219384d26c485ee12984aa002aba5441c90a24590ff0aa823943ed0f66b4843e6ac50f7112842e6cf50f369b828a66f4b3b07188062ce50e73c69ab68fe50df2309941434cb5eaa2403300c803e0694e6b39aa6d536ec99e36e888d430c786b0b50b704d81a53ffcffe43095e67d285127eb44eb42da1fe13a50cf00a803606950b7ad790b5430cffe57985021429f510d3c8120d34f8318d99d93cdcf36050889617780aa04daae20439a5a0694f3741ca74a050a5525b44b3b2ce87863cd8f828d350bf78fa11e113a28d42cc1f608e50afa64818aa8650a729fab79428c9d67b5434f01b834d425c9d6acb40f729e80f5284c9d2284456729c8565283c8b628345e71b285e5423c26aafd508b26fabe9421c9daac8507b34cab812cecb3aac6506b346ab55419c18eaa04c5326fa5551fbc7ee314505b01eaaa13fbca76abb4c1b1c18fed050c142306504f2a39ca5409d9ae040501f8d18afe8db40bfaec80bd405ca9a94a4c67319a9fd403c2e27254fefa8f81013efe442afc4f8f5a69b193dacd1e2e59ced3afca76409434f2d2a6c20d34e930a686dd3a2e0fa352a105381e0fa0f9a0a91cdca8e1cd457f15fa0e537bcaee5634da7ab8841a0b5832d2c5e092204a07d2c1dd4e75784e6752474f2518a9113dc4f640744bf09ea8210bcd4f20ea954d085c99e57541bb27f833a991411f198849e1a382ce09685b2aa5816e282811d05dd39e56983060d2817664781ba73ca6d661941bb0b181766478662135923e4908e5205a997a2799b1a65681ba66196229bbaad263c81ff61988265d141bb64784d634fa2b663c86c65d6aa0e12fa75a90041770c1a3961afa33a91698f26618c5e61985b69d0416b3e28e52924a4a61989986) (ReplayFast.packedGroup 6 0x94394729f48176011871e5308d8e51f814a36d85b609394591c7c17601190ea43b8db22ab871e22aca6228e89e24608d762e297751c7c176011814a36381aa52f871e9f4947236184c651f8db608f94b20869f721a294591c7cd8e51f82ca19890ea43b8db236d8d86362a6ee99094b22e7821a2c789b273e8cb2a8e417705d8c7a68d417736d8a626b681aa0528d863638d7e28e81760e082961c7965263e98c20b189c61988eae63a86fe07e875e3949cf231797fe46f83011c7cd8e05281aa36d8a626b681761c7966264985b660786a2813471f363814a06a8db62989ada05d838236184c6127a79680e868a5874297647968a661829663c4383423aa0e5d681f607be8ee0ab417736d8a626b681ee05d968907bcdb62989ada30f8d8e1c7838207b821a5a188830b9886507bcd8e0e08c3e07b888222a99165a186621d748ab363838230f81ee22087de22aa87a317991122aeb8632f875e1989925220ce5a3e4886673f8c5e65c486731799691f7c9c626c997d0e0d35e4e589b20e0471f36c8db63618d8e35f8a3a1bf81fa3fc871e4d792c24e982964d3471f30f8d8e35f81ee3178303644997263996820a5c6626c841ef29d88ba0b996625a386620b289c698e82f506ac04636d8a3a98d90ee43a91aa28e804698d9aba4ff8d8e51f82ca052866236181ee516927e9b58e6e395a4926c682ee52c94a205189da94d88d606a41ef07e821a43d94b1011cd8e011981e0118d8e0a5991e6ae966247a91ee36d814a07b91aa64941ef09482c6082875a38e9cf29e6935d05acf6605b990a27488ea64140470a5804648f92420528db63618d8e07b986605a997a9bb84c663c85b2127824f1a2a20105ac2ca1988db236d8d863638a6226fa49205a8e5a73c8e428f4977e5a298f209e8336a2ea64107bc29601181ee4e741ab36c8d862968a3a2ab8b2a06aa9b622a840a21741ef011829607b8c5e65b41ef01182960b29986275814a1988eae65e85ce0c0820a0a18db630f8a6235f890e240995a5a281ee26089de0cd994605f80d6afca4b20a341ef36c8db630f8d862968a5228e8aae2ca81aaa6d873221781469fb82ee08d8e5207ba2be3db89aa05fa59d011c28636c814a3618a3a2ab87de276a53601190f606a8aeaa6d88660939ae61cc8965093c20a36c89622a0a47e3968e42093997227585ce92f9aba5a0424f2378882291824e1d693a61c79949258e982654486728e87de27682860118d8643d81aaa6d8aea0c08db230f814a35f8aae21988aa102890e2599aba25849672768a5a2948a3a23a885e9fb823600a81ee9ac496359d89024e0490f0b28a824058e5291f490309482ca3dea9ae3948a0691f48ab2ba8a5228ea7fa8fe802a07b872e9ac41ab28ea81606a8db23618cf2901a7fa2e681ee29140471f7a5360b2814a0a18d8635f8a3a0119aca3379aba24088aa23ca3ce484915e2439099240c8de31888d635e48ab0829682488811e9bb98e521ec11e4d347df0c0814a36c8db63618d8e28e87de22aa31e2b3a7c221e48ab28e8d8e361814a36d8db20c087de2b082ca1988db236d9aba21e88aa48e923246a48ab6ae82862ab89be924903a3968cb23ca8e428e98d665df89564728bae2f598d28e2879d21ec87a0e089be4e5487b0b286620828c3e35f887a22a88ea237890265a96863939955240ca7e26f8eae9249972657901639448ab0b28662650994a26f8ead21ec2ca19889d221e96863ab968d21ec2ca198820a094871e38e8e3e73c8e568f4a49261747df0a1823e0828ac626b89ea27b838233d9f8e7ec85ce16c84e6144994a63e9f767d380d6990905a017475b173a80d165c9be0b285950c0c8a20a5814a082828636d8c5e0c0996e6149aba94d968206c90ae08f86967a04303228814a0a58a3a0c089d222d939e961a5360e0c2ca19893a63ab93950c0c8a20a5814a0e0830222b939d0e0c8a228e9aba912a58694d8382652a4de65043034098d862968a3a48f995a0c099450e0ca3a5a2a44a59b88b64b0429736d814a3618d8e2988a5a35f8a3a29d838231781020a5824e25882520cd915e5a096628f3a47e0b28f42394aa9222888b259da70e59b42970528c5e0a5a4861719732052829692185ce3d088b2317810222e8db62fd87dd0a5cc5e3639912607887a0a5875921ec1924d747df1f7937624093a51f7ebb2472475b363935d0e0cd8e0e08c5e1d68f424d7475b04083823618a5a28e88a2426938e8f388b222a93769c393810e0c17e317829730f8d862968a3a040829622888ca22e88c664e922265483039c3a3cd0a5c102272820a363a5223d08fc63f391ea6448f6e390abf221e871a64189666308e160a585ce649414b3638a6235f8aae62391ae55691b646c82ca4438a1658f9ada6ae946662c8a764ce830234c827a0cd817e3848c3e3b2989638598ba0e098a222ea5223f18fca3db90163958bca21e88761d4875a1f7903262a814a314908a32d8cba3eb4383556910e))))) (q (q (ReplayFast.packedGroup 5 0x6c0968e06a84c659484ae5a186fe08a80621a0a34aaaf95d10c4cb562d4a3f906adb025a389c636396620b286623618a3a34c826a168a75a1bf8eae5a1416b0478046052a9fe0c482c63638a5a35f81aa3949cf205a832205d86965ff4323630a4b660741ab3638a3a35f8d866c081a90c4cd863638a5a35f8a3a1a186c605a81aa0c491ca47387b50c4cd8e35f817647b91ea1ed41ab06a830319a806106ac2c61d7a49207e86fe65f99166c898e905ac2c629d8e523959cf23f28e469ada54a05f895a5ff8aba06588a2a6a411f047831206a804605283022728a760828d8e1a186c605a816e40f85b29ee43036c0830217385c65d34303272820a363a9fe05a825205ba48663086a2607416b5988bf6594411f0c4814a06a820a0118d8e05a991e5a2811ea7f98f105ac31205281aa08280463638d7ea7f83221989662630935e0b1825216c816a1a19b0216d90a238e9cf20c2a6ca05fa61a0c0416b09481690c8c596011a9fe0c4814a06a820a2ab852a3469b0227b86e6255832235d9f8216c91caacc452ba7f820a3638d7e16d89d617386ea372852a0b1825292f8e3a73c830a05fa61a0c0a6ca21e935d14ac5ce275820a3628d8e457916259896524b0a44e0b2849e5df84ae38f96863958ede6c6852a59d8cb2a5f45b708299265a3811e63e4597011a9fe0c481aa0528a3a8c7a3122b3823e33d897e26b8dca1a1859617385b263e4597082816eae19f9d0c4c1aa6ae814a01183121b28d8e6479b02661859665e866248f92420828d8a2968a3aa7f8dca9fa98f225fa9b64258e3e395a47e0bb8fee051873221743133638a760c48e5691f85b63f38e421c6aa0116dc6ca3638a5a94888a2372899e223a9e90c4ce3e3f2871a94888a229686caa7f8dca267888e093d8e622e934d06ac04605281aa4ff9aba52f8a7609394720c48fca6ae94be1b29b0253089c62968aba2288dca267888e52b88ba49f4313363947e06a93fe1b29b0253084ae52c9aba52f8a760b286623618a3a39582f607e8b2a25f8dc9093c046a7f41ab363947e35fa9fe51c81771a385fa19140470528d8e35f804605d947e0b281aa4ff8c5e52b945a06586960c48e6e3c19bc201841ab01181aa05d94be1c794c22718a76363947e0b2814a19890ea43b8db630f8d862968a3a09384c68b5a75a8af927e05f8eae52c8b2a277949a2e38fc63f28f6e395abf20be9b1a52b81465288c662218732214424f05d804636c8db60528d8e) (ReplayFast.packedGroup 4 0xa5ab4e8b5802a006950204285c63df43231eea4310a5c9821eea49907fc1aa011816a4f78d8e55e814a36184c655b85b212781fe0a59b02346912644a8aae22a41ff052804605a8d8e36184c655e956e12783224f795aa07f95a62a58d0a16c825606a92a212b897e2778dca561902a23280d62808e2e317959512bc046363957a36184c655b814a127816a4f795aa0c88d0a0958a3a2ca81fa1d68e3a3b98e021a295450c8d3de55b85b20a5c23e595959907fc04655b8d8e55e814a6aea2b653a41ab0118d7e0528d8e55e816a4f7868636d8d861b184c655b95461b294ea0b3849e16ca42239b8e723c18eee181858211aa20905ac046363957a0528d862988b4653a816a1b184c655b95468ad95aa27f8826540416b011912a44981aa2988b4653a814a363816a56a957a8ad956d06acd866c09a3641a8c0905ac04628e8a622d1912644a8d8e55e814a3618d32a838ff25d6aa7256a86fe33d959a32f92a253a954643386969dd411fa3aa9fd011ca620478b460478046052816a3618d8e35f8a3aa7fa636131829663c991e27f81fd05ac14a3618d8e05a81aa1b184c636396621b1965212786621ba86e280d41ab0528d8e05a966204780463618a3a)) (q (ReplayFast.packedGroup 3 0x3618d8e9908046449912a2968a3aa7f8b9e983811e2da8b5e0428c7e213410b011810a0478cf628e8d863638a5a05a81aa07f8d3205293de56a85ce449912a990a9fe2e7a60e2da8b522d782729d68b2a277958643d95a65648c3e317887e565427356a85a291e898209c8b2a08da7ee8be885e1f29592561a87e2ec9501047c04604295aa07f8d3206a816a4f7814a28e811e168898209ca7fa08f8296566411f07f8d3206a8d86363a6428b5802a0474297173821232f9f9d042c1fe34c81aa011816a4f7912644a814a3618d8e6c0a6ee385a64208f959a5618b9e084a60e) (ReplayFast.packedGroup 0 0x11c1fe34c81aa))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,22859012653),(2,11442150190387240),(3,1875388849765298486119428),(12,51199119),(17,66975412),(19,28362222217),(20,8388201361776266),(21,24753123380773),(23,14317711826952),(24,44),(25,66968787),(26,4473854441044497),(37,29583829157),(38,14315832778760),(43,30255718048),(45,4439367835569164935),(47,1144975072032787807147140),(56,24202298039885),(57,1025689331325168799241),(58,3825749904630247444),(59,37558921),(60,1025706676258529615366),(61,4088545417140809),(62,8107273593110681),(64,105667),(67,52506761),(68,2290823138012576281),(70,7499696068109),(73,1118156606040701152273),(76,17549547355801),(80,104107),(87,923708835992394799626),(88,62223531),(91,1587452352362983956),(92,104589),(93,4296555239849501),(94,4511425704497862283),(102,59085465),(103,3735817413582200452),(104,16797136160919),(108,54082703),(109,5174290599591316502),(110,33461973640),(118,3875719578661393),(120,3842321375841801),(121,2784864855931409),(122,2994940296313369),(123,16446411322004),(124,31328406153),(128,5851614990586377),(133,8777913554014856),(135,1985002155293291025),(140,2301022659074210491029),(143,28501422229),(146,9855477985060881),(147,14180665303606),(155,25543392915),(163,19248976242696),(165,8595173534886425),(166,50150958),(168,62215818),(171,21515020424),(175,1182763120097559780877466),(180,2346093589917691833368),(183,8527493062551195),(185,3876957330356753),(187,19524392069132),(188,6415932217642524),(191,6146150981033273356),(192,16017949),(194,19657937923086),(195,1749582213826227220),(196,16042431721685),(197,4185192351450550822),(198,1172956300338697876497),(199,21649759878),(200,17144227410103),(201,11016497343630),(202,13078217176214),(203,3417904513294862),(204,13078217174158),(205,13078081645710),(211,8601235780072044),(212,7335878853892539431),(213,3840672102620681),(219,39918217),(221,2181820919266419214),(222,32945591500),(223,61165199),(224,4602093766156828825),(225,5781251098167310),(226,8390129952855210),(227,33484826825),(228,47270541),(229,59861157),(230,16798203341490),(231,30648912533),(232,30248103583),(235,20218434833935),(236,10351222039006726),(237,10351222040579590),(238,7335878509758284834),(239,47795846),(240,60386471),(241,60378758),(242,52260007),(243,30917873286),(256,2182562408059122193),(257,59853453),(258,17075365308565),(259,51734693),(260,435012128997090793891857),(262,48846474),(263,31455794855),(264,61429386),(265,5119507910001701913),(266,25012295335),(292,1983662949859603473),(296,16797136160921),(297,4474615965217476617),(298,28367202957),(302,8635867705732787),(303,3429292609877130898),(304,12806297577106),(305,16655125670067),(306,16654588274322),(307,34273574542),(308,16655125669522),(314,16792832002101),(317,12253555608085),(338,49629845),(339,64322213),(345,3418182885061137),(348,17075374762184),(351,3212337508568026660),(353,4186036773160776233),(354,1173118358319320021521),(355,2127673134846066202),(358,25549431974),(359,28496441388),(375,31998186697),(376,3418389577216529),(377,34267545230),(379,33484812497),(384,5174429134292276250),(386,4438204754808360086),(389,34275421351),(400,13081982624938),(411,14592727387780),(412,3751786640177377809),(413,13768094460553),(414,37033097),(428,4168023892818996370),(435,25146769038),(436,17548613347993),(446,9857678891561489),(452,9858297366852113),(453,11406618723912196),(454,9858297369999897),(461,14872049166469),(463,15696548434117),(464,14595962014340),(465,31326309001),(466,16040144767620),(467,4403409751710468244),(473,4169151857939541654),(474,984109663875323186975876),(477,15833181032070),(478,6697284817419317),(484,5912387943879447108),(485,14045121906700),(486,17141404625556),(487,1551520861901215186039304),(488,7473132551356569),(490,17556943498407),(491,850138490570293909512),(493,8989158027117721),(497,15970888681608),(500,24202299088919),(503,33341620825),(505,8812479994763946),(507,31595798217),(508,2198916836179791387780),(509,316280223325870615567883400858),(511,6129160785135704651),(512,3876957330354705),(517,17139791915673),(518,997784324694291520524),(520,4511953607518947994),(527,1736990112672211292710),(528,34290891444),(533,16245767637132),(536,29175148198),(537,17555600222286),(539,1478302501736384576017),(540,813190783305485917192),(541,11759150178276366),(544,1206411661978009832536593),(546,605631542721451687497252506),(547,16383207118022),(548,14321487285390),(549,16383207117966),(550,16383207115918),(551,16383071587470),(563,4293417964945825288),(564,31998188233),(570,59087561),(577,12803062398519),(584,23380216818244),(585,11969020535539732),(586,11970670340647444),(589,17556532186262),(590,32805067465),(591,15147331848340),(592,6626916073238581),(593,16796599290004),(594,16797136160916),(596,7755225462302373),(599,2290613471667301393),(602,3091958432413905595406),(603,7755433906367141),(612,58554549),(613,33484291800),(643,3418322745441809),(644,2784586084132881),(646,1018473647945519507741355025),(649,10915477798539807),(650,7786519121491432474),(651,8949636777393680),(656,53549703),(682,3885330769515879362079),(686,24202299093072),(689,30256771280),(690,15491466895520),(691,30256771232),(692,30256767136),(693,30255718560),(694,4403831274281687125),(695,12528434301960),(696,28506688165),(697,34290891417),(705,4401786243832358924),(709,4258729888145512973),(712,5173373463669519377),(714,4476100595728869524),(717,17554119159458),(718,2003438906652758532),(719,8947696658045992),(721,34267280537),(735,22279223282185),(739,24202294082065),(740,2301059004803573427343),(750,10033394724647446),(752,1750498385116020253),(753,1750498178957590033),(754,213845),(756,8530729728574626),(760,33473005704),(764,33484271257),(765,3416945937627673),(771,14664815962777),(774,54625950),(777,158489),(778,17131724417160),(779,10915890115400217),(785,12885122301066798),(786,10033596720490504),(788,23380213643801),(790,31058927306),(795,1003063837735832412755976),(804,32931145365),(808,41280851924197894279029089185571615894),(811,17213353486002),(816,16796192172697),(817,5444822201351819793),(818,7613589781555332),(819,65392344),(829,33350330548),(831,16383207119558),(835,8776878598490248),(843,11016478686254),(845,33484301977),(846,65885834),(848,33479302816),(849,3417908540879377),(854,8777569961879732),(858,65399016),(870,4293419617457036814),(873,13081709985951),(875,13449173917031486),(878,8989016565060799),(879,2143214871353915362313),(880,34291182782),(881,34291178686),(882,34290130110),(883,4475924120346118292),(885,4087236379032089),(888,4476813809827357),(889,3898157968156863119),(890,30253596825),(891,32945055924),(892,2301077301710274004130),(893,33479301321),(894,31868694688),(895,9998210889430041),(897,4185192337487710217),(898,1876317633397928465),(899,27419548298),(903,146193),(904,30248091278),(905,217873),(906,221969),(908,16317301205045),(909,8635318493604005),(912,215833),(913,19662099986958),(914,61689481),(917,213789),(920,219933),(921,221981),(922,24265906470417),(926,2784589441151505),(927,221983),(928,17549015993999),(929,4294052922707957263),(930,8600951751733284),(931,8600948798943758),(932,17480431529006),(933,2180920628958537521284),(934,10774465837557287),(935,15487425393817),(938,13764308509193),(940,5639677412653593),(941,44898953),(942,217901),(943,1750498386051349014),(944,217903),(945,6838640511356036),(947,14661583975062),(948,204595),(949,8072368135432852),(952,7473267293365391),(953,211767),(954,10346846733),(955,215863),(956,1533938094405071377),(957,59853461),(958,203577),(959,32939009701),(960,211771),(961,213819),(965,8142874722520726),(966,27432946341),(967,28642218644),(968,34120433198),(969,208745),(970,215881),(971,4403685647635739148),(972,8600948530538508),(973,27971638921),(974,8950866207062541),(975,8174475726312462),(976,3418389583510041),(977,1127001570016834108945),(980,61171877),(981,33476144821),(982,5119330199421596689),(984,1750639675707759628),(985,1389292250501490705),(986,33480855193),(987,211791),(988,33484824217),(990,14538715573272081),(992,4006951489216804523),(993,12938336827406),(995,10103214249882641),(996,215893),(997,2183831177381321289),(998,30256766624),(1000,7444104811786046486),(1001,7444245549811274778),(1002,7570346339377648666),(1004,199535),(1005,8316453934678061),(1006,44912261),(1007,13483184274809358),(1008,52501129),(1013,16791486146613),(1015,24202299085329),(1016,34273575071),(1017,13078217174155),(1018,3392346048108444177),(1019,30118296093),(1021,15146924716692),(1022,17139789556377),(1023,16792828323893),(1024,6732746083607690),(1025,64309901),(1026,850137609374258180628),(1027,4601426638418310795),(1028,65389261),(1029,3811454284453059009050),(1030,1750498381620848652),(1031,44912271),(1032,1588262417285523468),(1033,66953411),(1034,1750638641696484369),(1035,1126911498020117295633),(1037,1792762621681473227908),(1038,4087236378506265),(1040,2092772301066222106),(1041,8989152118129817),(1042,211839),(1043,33480354509),(1045,196399),(1049,3876957338484241),(1051,17139791923348),(1052,62740111),(1053,10071468406488602),(1054,66940587),(1056,8597929985077813),(1057,7931148401453193),(1058,11969020128410137),(1059,17549015993497),(1060,8174200038642213),(1061,19257708261908),(1065,2994939356789273),(1067,54017551),(1068,14592593963652),(1069,22992723590),(1070,17142458420356),(1071,2199420568770440624173),(1072,7191366691199497),(1075,41494159),(1076,32945579700),(1078,8174203805159465),(1079,7472842073741841),(1081,3970782161138698901),(1084,3807662936205324825),(1086,8318034482592301),(1087,4602202348973554850),(1089,10106306902646301),(1092,34288012990),(1094,7516303142908367898),(1100,16243074091148),(1103,13082104462348),(1104,3393263744272378002),(1116,34291178174),(1120,33484826837),(1121,1750215465683399185),(1124,30254925989),(1159,3428585057472503337),(1175,17071072446105),(1179,14039186157581),(1180,14595412502537),(1186,27429205005),(1206,16792827275317),(1212,104461),(1213,14040286959636),(1217,2292091768809470489),(1231,33350342324),(1233,7190126110456333),(1237,64317605),(1247,17069842127373),(1276,3716535675418321423),(1301,7258430177813007),(1309,2346093589501885300248),(1315,8601302889474189),(1373,3068228997557279244),(1390,8949358678269480),(1391,8949633556176424),(1393,7258844646351375),(1398,30254925972),(1408,15971963998916),(1409,6344053124525620),(1410,12806291783231),(1411,4493479884934179490),(1413,31455794829),(1416,34290919577),(1425,16930540702879),(1433,1071499418283345197590),(1445,34290903733),(1446,147229),(1447,10104245042033684),(1448,12389946041485),(1459,8953903052777512),(1460,52500105),(1462,34274629279),(1464,7190135111184921),(1494,17549015999641),(1495,29711232693),(1497,101029),(1503,9857678894709273),(1505,8773990363261081),(1509,9998691797842452),(1510,23376050819604),(1513,61165221),(1524,19670831480345),(1528,8986886527348377),(1536,47795855),(1555,8739896604500495),(1557,4087236386372121),(1581,37031556),(1585,1750392832942435871),(1641,15972892217385),(1646,8318861532272685),(1648,4403689498477889548),(1649,8599858836490885),(1650,17136162259097),(1651,10071468409634321),(1653,4185333083704415268),(1656,48846501),(1660,4510297532946265237),(1665,3753621256284446765),(1672,14177430938127),(1677,34290913433),(1678,30255717024),(1679,32808217284),(1680,8601229862164533),(1685,8989225404431522),(1686,49102489),(1687,59091609),(1703,3752809667569668625),(1707,30247039636),(1709,64309909),(1710,66962079),(1712,6677218756628),(1714,34290919649),(1715,60642954),(1717,47270537),(1718,25543128217),(1720,17488091900982),(1721,30255718093),(1723,19661164658193),(1724,7984500744212),(1725,21648183942),(1728,34290916542),(1734,9997661133616145),(1744,62215821),(1746,33065617046),(1753,33193800340),(1756,33347719880),(1760,2180108500249846241806),(1763,2254760801407108962349),(1766,3500820990654745732),(1770,41492101),(1773,5660817893910927901),(1774,16798746210920),(1794,4294123577359228424),(1795,8989158574228642),(1796,17075374762163),(1800,33461973652),(1825,30791802573),(1830,12004201134830612),(1835,14311925769224),(1839,16860746704530),(1851,33484820633),(1852,211743),(1853,12393570708109),(1857,66972859),(1943,25280464532),(1987,2253930516869057101326),(2010,17075360851621),(2094,30239173780),(2102,39917193),(2107,33737496202),(2121,26887393924),(2130,1755508979416629531686),(2137,6626916070092853),(2157,3536811502715556885),(2174,34290130123),(2179,14183095672457),(2180,4263158245243404),(2201,1921998830070982023740),(2210,8600954972960825),(2218,16654588274325),(2219,8811378329066123),(2220,19670830431773),(2222,9575653082669580),(2223,25543124622),(2225,17132664728712),(2226,147225),(2230,16247378778820),(2231,34288008379),(2234,5984022775561750540),(2235,181021),(2236,4439367835577029255),(2237,174877),(2242,8847113526539938),(2243,1088250721305268557792410),(2244,59091616),(2245,44898948),(2246,15489719176334),(2247,33479309472),(2249,19733231705096),(2251,31869458085),(2252,4511953607518925965),(2253,53310635),(2254,66974395),(2255,59853451),(2257,60378767),(2258,47270532),(2260,47270549),(2261,44912293),(2264,34274897568),(2265,59853444),(2267,61429391),(2269,174873),(2271,34274899616),(2274,13768337142281),(2275,17141396750489),(2277,66942647),(2278,33479305888),(2279,25146769567),(2280,8773990497479318),(2281,33484292791),(2282,65400009),(2283,65376951),(2284,15212553781407),(2285,24603868826),(2286,16040145817797),(2287,17556526153366),(2289,17132664728724),(2292,19661701529113),(2293,6697975105284778),(2294,34290909856),(2295,8775505150055093),(2297,4494221511301360290),(2298,33484812393),(2299,33481140917),(2300,146201),(2301,9893138809500692),(2302,16797136956100),(2303,16797136956052),(2305,8989294401258658),(2306,15695473642133),(2307,8777913827689634),(2308,181017),(2309,8597928104982581),(2310,33200881823),(2311,65392839),(2312,19662099985433),(2315,59093197),(2316,33484288183),(2317,34274623647),(2318,9857472864203286),(2322,59095241),(2323,8989020060222626),(2324,30256742041),(2325,27417449609),(2326,66968763),(2329,30256742553),(2330,15212555105970),(2333,9997656972077073),(2335,9998691797842457),(2340,9998210895723034),(2342,65398935),(2343,9575656574951948),(2345,23380884744733),(2347,2254617815286635663541),(2349,19661164658202),(2350,11979542804607061),(2352,34290919640),(2353,13081847360166),(2355,33484826777),(2359,4263157299952153),(2360,739295614647971359761),(2362,3752634020990827025),(2363,59087520),(2364,33481125529),(2365,849633063622406318088),(2367,8989155074337442),(2368,14868009003144),(2369,65392757),(2370,34290913496),(2372,2273154701721233337481),(2373,1951427411780842859825686),(2374,4602449396168492194),(2376,24202295917081),(2377,20438127238),(2380,8989152120498850),(2381,59091664),(2382,26480808582),(2383,61437099),(2384,13078217176217),(2385,24202299088921),(2387,10351428197436934),(2388,27836125838),(2390,66974903),(2391,4402844529298808840),(2392,17075377134292),(2395,33479303328),(2396,14321488071791),(2397,7931148401453188),(2398,6556808622396967),(2399,1748489366777371660),(2400,19657938711054),(2401,33479309520),(2402,310071218169265385156247110810),(2404,11757088458445326),(2406,2263912962891587063940),(2408,12940751165981),(2409,14045656717961),(2410,7568867561991580686),(2411,285751209015182340887686158),(2412,17075374246100),(2413,12389946037892),(2414,13081841052814),(2415,31595798214),(2418,17212682104501),(2419,39131786),(2420,51715725),(2422,171807),(2423,34290105531),(2424,12389946035844),(2426,34290103967),(2428,8847524772546700),(2430,30256763552),(2433,15695473642125),(2434,61429381),(2435,8987851014893218),(2436,34288008375),(2437,9859950664497689),(2439,1750392832129249814),(2440,33479301792),(2441,10104240880494604),(2442,59085472),(2443,7448935515048132113),(2444,38401764895),(2445,59095193),(2446,19598094151760),(2450,33193800328),(2451,4475783382857762964),(2452,24202298038801),(2453,28507736741),(2454,34291184366),(2456,5118802502559740948),(2457,2032968233056112547972),(2459,8314526829172761),(2460,4259572110838493225),(2461,1003063836324677556642316),(2462,3811453721503374023194),(2463,34291182799),(2464,33350342356),(2466,14868010840712),(2467,37558916),(2468,27686410889),(2469,8848352762501812),(2470,16864779538629),(2474,1071499419523797518348),(2475,11757019470249489),(2477,19662099986966),(2478,59087513),(2479,1533938093599765516),(2483,20438651524),(2484,30648912525),(2485,19661701529105),(2487,29174361781),(2488,4602343361617167522),(2489,32664809138),(2490,15284770008231),(2492,8633253144384677),(2494,19735533097489),(2495,55447416351),(2496,13764332950150),(2497,34279889606),(2498,47270111824),(2501,1750498175462418449),(2503,4476100042206569620),(2505,65399021),(2507,31998188174),(2508,159513),(2509,61429389),(2510,6697975103960202),(2511,30255718603),(2514,62740106),(2515,25146780319),(2516,3500820990655270020),(2517,43326090),(2518,16655125145237),(2519,9859944751048721),(2520,21243959942),(2521,161565),(2522,34156429328),(2526,17070931634704),(2527,4404040798633028260),(2528,8953894178684471),(2529,8951423508719679),(2530,31856872068),(2531,23380216818196),(2532,1587452352362197524),(2535,32930613892),(2536,12531135705625),(2537,295536007888346133676176406),(2538,17484860682810),(2541,19662099986969),(2543,34291182751),(2544,34282487967),(2545,1016014860524095028762),(2546,4511425704497870495),(2547,496791068624948602080260),(2549,8527630232802962),(2550,1465024077460194977409558),(2551,17205151229087),(2552,8847524773337796),(2553,27686410886),(2554,4602061611485199522),(2555,15147331820165),(2556,13975596903566),(2557,15212555105962),(2558,4403268670215762066),(2559,25280987295),(2560,15418303788696),(2561,17075377134260),(2562,17075375794355),(2566,15147331832453),(2569,8988400770710690),(2570,28642218517),(2573,14592727393421),(2574,62220453),(2575,4263158245243418),(2576,8811378330675853),(2577,14592727389828),(2580,5851608278916649),(2582,62747819),(2585,8811378329070221),(2586,2183160605466438670),(2587,21243958409),(2588,21243959945),(2589,9575657108677128),(2590,4087445900257821),(2592,181009),(2593,6624298947344396),(2594,62212757),(2596,4258096021049998381),(2598,28494080647),(2599,28494080651),(2601,1921853942472090087977),(2602,62740109),(2603,83597),(2604,62215823),(2605,14321487269511),(2606,62738063),(2609,4494256693794400930),(2610,1443335445625969676),(2611,3418735867608593),(2613,7473132548426298),(2614,8949633556175912),(2617,9575450410227720),(2618,62738054),(2619,62738057),(2620,15489718126601),(2621,34156429352),(2623,65125928),(2625,61165190),(2626,61165193),(2627,47795849),(2628,60378761),(2631,34156429358),(2632,11686650724760081),(2633,62745767),(2634,15406062129703),(2635,16315023724741),(2636,30917873289),(2639,17488091903034),(2640,4511425223462327450),(2641,34123072028),(2642,59853449),(2644,61164169),(2646,8777842682063509),(2647,61172903),(2649,61164173),(2650,48846477),(2651,61688452),(2652,62212749),(2653,11971017158466121),(2654,1425851703757651473),(2656,66962127),(2657,22455852682),(2659,9576824801862156),(2661,9997661137811994),(2662,14595961948688),(2663,14595961948700),(2665,24467488279),(2667,1016014860589587770385),(2668,14588969297037),(2670,5911824375046506504),(2671,25550747299),(2672,3681346702626024476),(2675,8600133716494996),(2676,9997661003594266),(2679,19661164658205),(2680,5118802021523403796),(2681,34279889609),(2683,16930540708999),(2686,4902736164227914764),(2687,66968759),(2689,1750498319345136657),(2692,185157),(2693,17488072983064),(2695,16247378778764),(2696,16383207119502),(2699,34279889550),(2700,19662099984910),(2701,14536653850295825),(2702,65399013),(2705,17143954774676),(2707,28367743155),(2708,8739484290003465),(2709,16868814727348),(2710,14579811492367),(2713,34290916539),(2714,16866929109171),(2717,1736665005568474495500),(2718,3392558803611570697),(2722,32943220404),(2725,1659510224232135193),(2726,65893547),(2727,4402420664750877220),(2730,60378763),(2731,8388202044406922),(2732,1177662016856293062292118),(2733,5444222898795205134),(2736,3212407602299559465),(2740,16861284100275),(2741,2309886060007190008986),(2742,17478938051124),(2743,28367202948),(2744,48846479),(2748,54077071),(2749,16386830994574),(2751,24202295128593),(2753,17274131786894),(2756,5640446100970116),(2759,33484298981),(2761,4367839246761165986),(2762,28360124552),(2765,34290913505),(2766,32137132248),(2767,60395175),(2768,3898157486717340804),(2769,2301059709731463063719),(2770,17139652980377),(2771,17136699139222),(2772,185145),(2774,16655796233877),(2778,3392558538935005737),(2779,13765410058248),(2780,16655125669509),(2781,17556947960994),(2783,34290103467),(2786,2182526809497419281),(2787,4439155627148525721),(2788,8740317007768094),(2789,54085263),(2790,2584130318511991168525),(2794,17548748608671),(2795,17469661794343),(2796,49901219),(2797,13449173369910831),(2798,9575652813709832),(2799,32002907849),(2801,34288024254),(2803,10071464107324433),(2805,6885977045511994415),(2806,33479303327),(2807,9998206727893516),(2808,17139791915668),(2809,5660997938939976221),(2812,11759150042456590),(2814,16796599274132),(2815,32932973188),(2817,32677152972),(2818,22349963628584),(2819,31871047845),(2820,31180518005),(2821,32810025081),(2822,8316453933619245),(2824,53500429),(2826,6626366317419021)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32735,get4 s32735 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32735 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43fc7fa24d997943dc8560db87c5439cd0242cc5be1634e1f0ff860114ac52a69541df38781dd40aea9a996493705b95990cdca3a296885105bc33605b902a65541ef09a8d3224d86c65d6a6128d8853607b50a3351969a9b5502b40a90a2098833a8ef9232267a7060408131428d02a5a190a21b1a612220cc3e2209395428ca763d68e6e395906a4e5508f39b8e5641acd46018502b40a8fd1416c5ea0188c6635ec3fe35e502b416833a0988a7617a81ba67298ea4e580623198cba351814e3949d6a3c083fe40a505b3f4905a8eb93965a181ff65081fe617505b31598ea5a1a63239b8f06018906640ad05a6184f5b63aa6325a14d470b28f59315cd82660433740a816e61794b23518d321b1a6123708c5635f8a6241a968609e89368d1833541ae3d21a59105351cfd28eb994235193953b8c6c63b850671a29bb540ac16e65590663f498ea52c939629d825665f85c240a9942a79996a22e85e1419c16e4e582ca29d9066346a3aa018866605382fa3958fca2e39941419d8ea4e582ca29d8062199814e0be8e523c09982416cd821a49bb6617416f566816e645503f9beabcd200cc32ac941cf2d68b6e35c416f655816e20081ce40ce3963f44803ad281cf69681ce3f4a45a30f8c5e5a184ba4e5906665a44bb63a86a261741cf8ce99826968a7663a96868ac8e7673c8e263f1985e4e58fde062994208580ce073814e018416f5669916200816e12ea39666044bb09e86ce3678fd21ad8d22ad385aa081e3460df8aea12e8d6905bc80205b94b1003c2060034ff30d286f105bc6b68e58fd2348816e931a6de8e88d7609fa9053f4d982374997d05be39666089ca5a198aa617820a1ab816e171973d200c8024e5991666094b29168c3e219985e087973d200c80264598ea52c985e1a98fd21ae93965cf85ba034921ea439cb53f4cab60d24faf5b6aba93ace40e8ea48032008eb21d699153acc8023eb991608fa4363ac4faf64598ea1ae875a56694b208f98aa0829f2e1a9985d3e3c14e0bb48033e39982645a45a30f8c5e4e58fae30f968620088653ebd3d64fd82e652a4eb352d98ee5678eb262b4f8f3679686a69a78663a959a52ca6b639c8e424e587125cf4f7f22e91853d3c14e19a82f9222cfda38a88893b8e532258475f363875d17bc32a26985ed100c8b6100475f0b68ab21b5a5ea1d7a2dd3abc9ee93f421723b821529cceae29c4edf3b78ee2845845276b4ee3112844e78d4edf79ba136111a2813b2c3da71d4eaf3c6896d09be39e09b4a73a0690e69e7a9cd206ca7205588c62064e6b576883294d44c32ac84ca130aa4e32aa7c9393c3da8564e377549fa61109f6138bc4427304e1b73283e685c4e1728f8651384c0a22e0a7cd383c97a25f8ba91c0c7021c1888e0404e032238bfb41c814222440f32fe80f108ec01e010823a7974bbb0b182522eeabdd36fce6e395abdd36dc8be3af4db31459fe5362c49aad342ff0868a7e0bfa4a5361c0068164d7b001a025359c5ba4874cbb01c80eeac44cb761f988a3749881319c41aab8813e0c94b238ac82c62c84c633189f5e87084fe8694c633189f66138a1a9318c5161399f59302ce368fe4bd71a781e92eccd2292685a92e6c0360068165038e9968bb80e12cfc016a114b1709aab4d180c2ce180a6312b7cdd254f4a471c388be6b04a172baa5b1281c6c6423431728183167fc4a07281a0560f49fd9281c3da0f89fc5280e04a70e83f681a494303485ba2b744bf1668b9e12f42d702a81b206b82d66b6a0d90e7c4ee0e78a024b6801a72f439f13bab5a3248af20e7851d13ce31209144ef13b84f280d8a06140850a7f09ab681144f313784e613684e281d9fca6ad9f2913be04a80c894213b84f27c99ab68174a0780ca0361419f21280d2da9e7851b146a04a7f2850e7ca451b2809fc61469f25280c5021419f15147e416280851e1429fc5280e05e1409fe51acd5d25b186ae5d544bf0f083c634ca9ed05dc1765b5426f09b827a0cc84be1aca34526bd5bea36496725996aa5ab86925b24967259869a1a296f1259d6de1a996fd258cd1a0118dc1256d5ba2cf96a9255cf8e8ac490f57296e64e5970a5c7972e096a4e1240c33a098aab2950417754096fa57497465bb86622fd825a05d868e5088d820c39756086973e45f917a68da51a58848d7131aad2329a4cd22aeaf23b842178ea8be6085488b053a49d1f4c29a6b6430b3868e2673c8fd21f48309221cd8e195487f08f90b2157487b108814294f82e229948278ab8e0d1eee1c2352a1b91d7c98a222475b1ae867e1bc471f8bd97991bfc13606b464731e8c7e1f346070019d8a80984327f745fb27889a916dcb16760459733aa3fd127d6061279625160cffe9d684e914acd8636290fd12be68e004a7e5127c68e1a597e9104c68e07a4383004a5e109cc20a171841107fce6a2e341ab0b2969e9b5416b27f8ccd052cdbe71e411f005a5b500cc7020408032317889d042c6c60e0a9fd) (ReplayFast.packedGroup 6 0x4a15177062818e54e516f59b870e5a1516b053815a4e0515b74f9d7e2479d91454e7e2215884e293a865453c0067ce513b2e6a9b144dc00681b512f782a0f210ca1ad219e06e2199fc9448de0a445e0f2113a229251d356251a349437caf2b01508f07da835422e11e78f843287650875a7a58141ac1fa083aa4600350330d199c940be07211aa011405c1722a3a8413f4d46a1c3946d3e9ca7e2a099553d9c20e1b543530d48ea50c2c30a914467719d90853d6c0d603694251fcc7021fc4b3b0168b390c8cd220c8437736383753d1c5427da4ee329f90891cdc9e61cd47ef23887ed2e4cd222e44e9f246a67539fcb02ad140e70f980e537ccd1e37c4e0b22d8e09389cf1e154893937dc40e4644de7613961a064967d1dac63a29941773108175088c7ea3c7872223b82221da4de32319185377e22e86b84767b74d2f3398d2d1cdc22a1cd42df19082de1934d2f9268d2d0c4c31292b4d7fabca2bd0c4c31235a4d2f339881608b8ffa30a874635a4c57242904e2a38bfb8c2a5892a6d83e63683aa5ca494710399c51cbc72e2514a2b6eda76624d46d729f86d526ac94e394495f054a6bd21cc9b62298871253ca9a99e473b1ce855d243c2c60b2965d237e8ce64448d7903a8c522be69aa8e873d220c6da16a471f083871d21bc1521c748671139d75207cbe6580471f1c782ed1f7e27684483da85f47ab4048df51e7c81e05c41df0778d450a4c292072abdd1d7cbae1e7473b92e85591b6c9aa3c5ab3d1b5dc9a5e641b73448a9e8ac825a06d466f1ce884d195ca7e90ea37642246478cf8421178cd321b69645177df2a818891e81d44bb3728dc6269ab050e7c9a696e43771b582da195435772ca22a887a2220d59edd0cacc7a94240331c180310c9cd6a2f38bda703a406972430b28f832507fc8a222541ef9148a3e3a74177064abf1003c00e566406b0d186f1003c06a00381766969685060e2ba062830901ac06a003817607b995606081fe8ce98ea4e5837662a858a0ca43778ce98ea09682c66558a820ca895e617996a40f9942238a3dd0cac8c605498ea0b1986206286a2a3241ff05d806a3f488829164183ad2903101ac00e05d9a5a07b995665e834637a88e64e5818207f81b25a1806a1bc81720e7886e627406b4e5800e05d9a5a06c81ee6558152196806a05c818a74341ff0d181d798a89f26aba68a01d866e041418307b9956003834637a939605488e69198a3298a89f22a98176696975e05c8c8a75c9d869ba83760f89d6505dd9160b2800e05d81ee65581d60609c2206e81fa033939605488c6077a475060c1d600381760608fd1075c00e05d833a098997a9198a3e0c9a62a27c8de682e41832d186ca2988dc6317810248c813105dd91600381ee65581760d1a62a37a88e64e581825a19982650996a9aba5da6734183003834637a939623989f22b38a3a98a81ee655a55a5a1994265a98ea12ea97905dc5e207b99562a0939605d8c565a1998265e8aa21a788c63d1996a06098ea3d6825a3788e7e3af8c3e25389c228a99421f585dd060cfd28eb81fd05dd39617881ee6558a82003923a48c997a07589fe3b8904661798ea1ea817606098a9075c8c65a187dea818aba2198fc6a7f9cf23d64183235aac101ad6120799845003d59a52c81d600381ee655806a0b686ba0d08e220caa62a26082762b588e64e581529f9a20e49c9bcd01ac1d607b995601aa62a4e58152060406b1ba80690ddd9564e5837657282c6243437722b88c264c406b07b9956075800e05c806a1bb88e64e581520dd927204390de6fb4377239a44aaef87622fea7f501ac1ee0758172655939605481b201a8df649c810e0dd9bc901ac1ee07599564e5800e1bb875e27aa44a9fd8646660996a01a985d191dd06916899e9d2a0da191475f4e591165a1437742b9685060c17249c8181061c8de2b541830439bcd003c1ee65581d6003834252c991698a99424e588c20358182239996a6ae8c560b299822a081863949069061ca9e0d087da1d78fa636a8c4234b418393aa5a6710400f07b99562a081d62ad85e248b923652c99165a182520dd8d3e3779396418815235f996aa6088e666097d21a78e763d98e2608298aa8f7994223080d60748186060800d35fc2521f6902e22ba9ae35f8c5630fa6590ddca824e5837665aa982660908e5f4437765f818e0dd973d1d7c8ae40545e30b182ca59641d756681d652c424b1718249075c5e207b99562a4997a075875e4e58152231aafe3f68e2a44898ea159973d448cfd21b3a3ae05fa9fa65041d765e81ee655939605488c6abf8fda38a81d6a969685447ca5a2978649178d59a645997a07b995652c939623185e1443c6fa9cc8c2d43fc04695649370b2a9d107bc7fa24d90fe9ae9979042c1ee04250ff443a4ee43f5117650911665a4fbfaed8c420648fbd443d0fe23a83424e59012443996a52c96866509117100997d443e42e25e88f223a8a8a1f891078c69baa9a3a665)) (q (ReplayFast.packedGroup 6 0x11f943e31e90bd12ec06200293d50d5ebae36a847e1d19841051d3d601840e728ea5f1022c8ba65c40570f892f9002c00a04aa8aa05ca756059a5ce1fe802202280720398c8e052879e20d94f69cda96a34e8aee2c2814641b8d6a33e8992156863a299805666f4147a3f814615a8ffe5b341472c28afe2bb836633ca682156890a18e8bf9039c00a04a81720598072022a5ce9d5a8aa322a96a050884e2a3800e0399baa1ae9a5a20f95025b194220839f567ea847e7e840e720f92e648a96c63e191a5002c00a01880868d98af2401a68e8d281462e691f203983562288c7e3a1a45aa7f954613491361ba84ba158834a07e822e0bb800e3958fca9c298650d5c00aa599766021a68e401a366018a75605c87ea47c80e60098af60d7884e28e91e61ba846e37096c625f89a626791d220c90361ef834a5b482861e183568a2982520ce17e88883e289d40e7518a91d002c0e631e80620028a7212bd2da5b1400b05c87fa03ba68e052943a0228009039c172018883232288da03984ae3a1483332388322f98fc2018943a488a68e6ea81ba2cc8ea9488d43a486930a071883e4b948330188c8e1c0a8ae20c940a488922e01c852a0598bde5b4540b05ca68e12b808a6eaa2da1b2abc5488ce8620f96c520cd40a01840e705c8c8e23b88324888fc203952a74a9a85a41c945153ecd7627d810d533e8eea7fa90d202ec1a01847474b6883e322874620294cd514c6be51493b94a9e45aab892a553de8aa916a96943cd0f26d854f301ca125533e8a688854cb7249c7a733a57a72a54b786ba22a10da0f152ce77e131483f52c883e85654b352c83d6a9ea0f152cdc5e0f49cb152ad13252a93baa47a76a50995c552ac0ba1bf54930aa810d29cca7211b54834d68c8e236883207892224c2878a509946b5ac970606492d1518d22e11b40576ba9abe6e19b8a1e28055502e91e2cccd0e29cc6ea3ed400b4d68a724888b322e0878a00252db4b6940a88983d2845545f847843687654374b597020359411498caea0f152177359be60709c05469d21685f4eab3aa91a649841e302ea7e5039d35a29c81e2039878a73741e3078942b50d9c5d488d22289b52338a0a1d21109e35202d23289b9232202446f11b9429474e26a85e83e2887409b1f191d264b8786026a2751e1c7821e19cd9026c09a0f9a17d514c47a4ed544b0188c7e4b994435ca94420559e31511c8c2231970d510d72a231974548dd23650f81c27c083da7ab543f76883da78d4b332c98b32846535b4d6a28111bc46e7ae84627b2446f11e846e851543b7179cde50dc436724543350ba0ea1389f4950bc4de1439f6d50adef685d8466871540b50292d9486d21a89e5427509a11671783f683c542750983ea0fb9cd9509e2260fc9cb1506e28687484767c05417871a10a10da25d502c3e20f6a0f149dd27677154078db9baaa5b53f78d19baa2baa3654bbc3c20ef8aea004a365482de3e771846a77851d34bb91d2482a18540bcd0e1ba902d4b2d23289e92ca78e480b2029e394f8e26e78b844287251d34bb91d20f9a2822049e35046e1468619dc6046a1794bee1ae782a22a046a21d052d2fa05253d71ba88654eedf06748844e7ab53b7842a25e4dbc44e78a536b0ef83c20099acd4a9d2764a9844e8a384827c153638b7aa9a371502ba9990294a5d2968614a7329ca1854d6e11610da1d14bed2fa0f683e671740e78a3a282846a1d6737a1862cc80e54c4d0ae587530b7c193037ab84367b252ff7249ce211d9c054bee11673683d686045fb24285f94bbe26a73483e685e502f40b9ff5343d2ee343a18a118a1d94bbe1c6898846a85d40670198aae9848dca25fa6e94b6e18282b83ee8564d0f11f847285148fb2278d0e23e52cb202a26d4a9e11e1209ead4a5ddc6113a0ad49dde3e1209d2149ce27a48ee1121139e3148dddc60709eb948ce266203880678b522f1ba91353e1cf867c281c6738522b85f9c7a0719eb93e1c47e1208f853a1ce86862a14611d9eb93a1d22a3a1846a7c2522b87684827b2522760c931a22e9835488e10e10da1c9486e1ce10da111485e27e1209efd29ce0ae10da145276c9da29c520f54095460ea956d2b7d5422b79549482c81277151fb334918139ece7a53251f78c48cf947ce9668d2a3663388d69479d13601851df00984212facb8a2d68be945dd4ce45d92850cfcdd25a4430b0cf8309476d5aaa5195a5475e6561e9a535474dbe6737881273440b7041810e27f80b52d2c9ee35d47176e79b862479a6d01bd5b24b296be5ada8ce5ae40572d2806e1c5aa1201551c70d9a30a83b51c33048645002c00a2df415f2d9a949045c11607087822028b2e05751bf2d8a60546dd2824ed80d653d51af15ea54d1fdcd8e1fd519f54d953a229953127ac0d2467418727a81850c2c2620c251ab64898f61a29869469d31603792c9468d41a467c0d65c35197037936d463d276036949139ed2824ed94fa39e94f5462d1764a58196) (ReplayFast.packedGroup 6 0x51c14600281f2301a45a94f414700281f205187b32d9a32d052c0269c0414707c800aa2c8c861ec8c362138c060d9814a1f781460a847dfa3da76a1f7a73648d47b300281f23018c3aa2c8c8621387661ec414b07c800aa2c8c862138c0605292e69cd80c51ece8f605287de1ec92369da414700f8146836480b1ada53d1ecc12a91541f307c800a057884e00281f2202a9722d9835e321a366a0e8702004801635aa41e1ec81ae37ca5be2eaa3e5213cc8200248377549e2e2479e411dbc88e36e876e9b8480b00281f232187022d9835e8d980120058836069880a1b2a825202c1f20028b668d980120058836a5c81a60578c8632097661f18062213833a40b8eaa2028ade0539be5213c83607c800a2d9a3660048016069a83a9ff875a1bc902e3a4483700281f2a5c8c8605787b33a180c64ca47672d7ab1d176e11678d84328744463842a1c610c9e29107c83a05c41f307c902e5b14357b0a9d7501bc23e01b431f2139c3907cc00a32092d9051e40e73b40ff0c79c39031c1f2485400b002835610781468a39b926e5800a0d58fba4daa31641e846232380c673780b2a44a12603f8ba21ec826a1b644634079f064da8142a428c8aa419cde89e81f2a2d802621a841a4e486b636aa25d051c00a0d58146107cb9eaaaa749051c00a0d580623ee936a051846203140cf2ba8aee47783c5031c0ce00283564da907a0508fba018901e8d5a3164ee90be10783c600980c61768419107c00a0d580628d58fba8c590be40793ba033936a41e81422bf8ba610785db22786ce1ad94aa4eda4f28eb84bb1218ea9051e3568c599ba05180b2a44810603f89fa09a87666af844e68044630d5800a407936a3ee80628d58c8aa418026106846205088968c593ba42f923a07c86b621a93b6121931d118c00a0d5a90a018a35620c81450d5c356002883644c97a68a0976612ea8ee31f9cde89e878e11844bb002883644c92ee0d5a1d65e98c8e8a380625d993e28a09e3a23ea9fe737878a12e9f0602ea3464fd8aea1b0a366a24801611c8daa06b88e260b44bb11d81be3ba931623b93190d5c00a20d91320d5a8ee01897665e9923212e93e21e2846331f92ca21587c664b435720d8062002913221688fa12e92324bba9fe11883c6004a3662db8d6a0d583f6a3d446315b806244c97664f8878a2c98aea2dea3660e5808e1358e360d584620a285daad48bb523ee94a2baa911216c83644c97a6002483720c800aa3a885a20d8172018800a23e8c8e23b94f25209cdd216c00a20d817223e885a2e788320f148fb9d584060099261216cc8e23b94f2018948250a484f7a581c681943cf93c8f6a0f34837002a90620cc01262d480b4c99322374932d1fdc12a9d547eb2708db51e7cc2a2699ced1e1c78ab028b7d0d5c35678244bb6f984427244463355a8860d5c44286b431f75d81be7a541f307c9e3206f9efd07cc1ca0719d21051dc5e1139be5046c07a9e740b73578d6294480b5039e94aa54809b2db8d6901bc5de00340577719e0a0f79be5002c00a01881465d9809a31f8c8a01b80e64d88055039c06e0268c8a31f81465d9806200280e667881421d1811a1bc8d6a9078b6e150a366a52a46a0048016217a73a0c788f9046e76aa4791da0539dc678a847e78f40e75d98062015d232343811a01596c501bc146018800a1ba84ba1ba809a3228c7e0519766018800a07c88da04080e667881421ae885e5018a8e1188d6a2dba94a01b92760d5814e28092e50d5ca02540406f1ba8686280806d039d766039835e01883561f98d6a9078b6e4d58cd62c7a40e2ea41f30268c8a31f81465d9806200281f267881421ae94061188d6a90788fa1d3cb6ea5244639daa91e476814e49d43579daa91e476814e482409b05197660d7800a21583561188aae409852a2bb8b6e2d68c8e317809a67887461088d8e741813e67c897e262874e1fd409b01881465d9800a4f8846240983560d7852a2d68c8e3178af24b288560d7878611b81b2abc82d6aea85e204c84d202687c650d94c91e1d6c64898831118c35600281465d992ca2158062564846267887469318a9a45a9dc51d1c3968d28aee9824463051976600288564b2983e564835601893e2a2484623438c7a35a92322db93561508ce69bca94a8f7859a532878a64b44639daa91e0539dc61189de10d5c00a05180621ba835612ec6be12bd9e2b0643571ba800a05197664b28856018959207c99e205083566a684ae3238d6a2db91c112bc6262d68f52264839a3e08ce62a443573faa76907cc00a1ba8809051c06200291324a58356051800a44c81420189296215885a2a384ba4ed84ae07c96c512bc47e11e90be41c93b907cd2da07c883d051c062002929644c81460d5cc7e42f93d64ed936211f8f21051c00a44c84ae05183566c0a33aa164357018800a05193b6018800a4a5835642f8c7a4b6944912bc062002929644c84ba4ed87464d892a631e84ad1d1e76aa4791da0539442))) (q (q (ReplayFast.packedGroup 6 0x1e98ce60c4481b1aa81e90c4c9ee29e8a860c447a794d9a3e1e98d690a7c5ba0378c2e9cc829d03dccb203d47db3128f4aa6e45cf1ea81750b0c28603491b5078cd8255e417707881764e941ef229894e3d7a2e9078c1764eb817607b8a7a1968d064e08a82078939694da31269788f623983421b9927e4dd938e4b089d61f6875609482c24ce820a17390090b0c2c64e08a822a7867e4d7806205c8d821a7815a682a7a5078c1ee05d8a7a4e08a822a788fe246881a98a93760b08cf69dea9763e4885a27c80ae078938e4b087da3e582c63688fa9216d33a246885a49f42c329e891a98aa99a4dd89ba4e0865a19f935e01881720b2815a14d927e27c8dea02b87a222882c24e3481b07b81760d18aca49f429708f8cf60a545371c3820e3b8a2f699841ef4a8817705d81871bba31105dc17656a818629e995e0d189f219681ee5a381e602b9971061c17656a800e29e8fa619681860038fa6530995e62e820e26f81520bb886e396994a3908f925df8c5224998fa1c28536ae483421b0a3b297e4537083886e65281e62dea8f265c418723f8a7a196867e5309992657881a649806224d834236082ca3bc8e52652894e0619971078c30a09888aa82e419b98a88e659c81e664f417714d865a06681e200381760d189f22b587d20c2826282e88e622a47d305488a226ea62a23987ae079a21262847afae4916e9aa9681066c1e2003853605d819a0d189f22b5865a23981ee65d81e65a4419b078853600381760668a7a0d187a2018817219f815200389f22b5a63629a88e61eb41ef1b881ed1ebc8fe75f870ea35993a36082ca26a893505dc34627c8ad6228a63628f8a7a65987ae626a4a698a88e63e2992e6548f6e05d87d231296751ebc34627c8ad629e867e642a62a239992e6548a4260f45370788a7a564834627c8ad6228800e26e8172018815698a88e6a6787a256582c37848d4e9aa41e30b081e2054800e19685361eb87ff003a21251947af054865a08382ee8848e5a390a75e5b545371eb853653147af0188a7a078867e00388fe0b081523e9853651f8d820b287ae98a949a1c38d6252b88e63a747af51f8d820d087ae28a945914dc06207882c2054800e196820e0bb8e5a3e48c52353848619681e200382c2054820e0bb8e5a3e48c5235383ce390a75e0d095d1078d5ae00382c20788cf608f8535078c9ba2a78a7a19f93de55e81720188d8205581e298a88f60d086e653a97d21a782ce39b9e4a783911a2f28d4e1ff41e3561a99e03588c20788c6e23995950b0ca7a6598db629e995619682c20b1a83e528989a2f5867e64242c329e8db6655865a5289676083834298a992e0358d5e0b0a3b663685c2121806136dca7a5644d632538f5ea484d5f0038fa6083903a353a4f5343c0d6a394aa3348826a1694a1b05da5da41d49cf1d589ce2a8825a3428a1a96a4cf362584026284c5b8fa8e09312cf7a36aaa352eee4323d58cb2375800d2edc91a08480e92e7d49a52b93fe51f806222dab8a35194723948d3298b4b7f58fa7a20f34b7b0b1825223e4b330d0a4ed2b2c00e19683424eb8aca19f8cf608fa77a0a58dd658f4acb4b08bd64d74a7b1bba4ed290cd063ef49c34b0968659b96765a089ba05581e123ec9be37f820e31241df05381dd216c23e0a5481b64994c22f5968d1f5c68e81347af51f869e4ff453755682964f744870a1814e75c913a7c943cf09482c629f820e8fda4390c7c4b6168420314d85a1078ca7a1eb41cb174814e2ee41470519be106fdc36080a055051ce2e723413b226889625e8a362b240f303c80d2036949503cd372037927903bea5250740b33d69719027c09e03c40670199dee0719d19019c1be0729ecd002c14602c8066a448ba6a43800a057a8eea2c837e05f8c2253381f2321813a01886c203b84620b585da4228daa3168cfe1f5912e355998a4ea881a658413b06ca98604e888d02cc0b2019800aa2c81460df836231c8c861c0a34660080622ba8afe2e98b3630e8cfe07881b24229a061b0846236a94264ba974a22e9735031c8c64b440b30518066002a3462e98afe2d9a366005a8ba02e8c3a3218cfe06b40670198146a438e4a002815ea3b94ce07ca91e9daa8f601880b26d0880a476814e7489e2a1219e3d02cc0b2a41a8ee03141f3a448ba202ca9060f394f9031c9c250683ee3774067051800a07c885a32080c60198c860c7800a216814632081f203192e6a7f92ee50940c7a3da76a3219426a5c80c50c7c6ea0c7485b051800a07c8c823218d3e23e80c62cc9b42a5c94265b192fe2168a420f18a732ba8a7123ed2e64ca8c820188b7a4bf941a23e83f2a5c89c12dec7b25094b337c09cda071a2752b7c7663ac4a732bf8c39270c9c284748fb5068dde0fd83ee4bf88fa42289c37ab8476832485b1fe88461e1a2727be847687244337b284327ab47df1f79be5213e1ca7d8891e877407f043a6ce27d807e1ef47df7248432717414705181f331c8009) (ReplayFast.packedGroup 6 0x51f8d463958fca2ae8b8e22e949aa7994ad05bc0f652f408b02293821bb82fe05b93a5079cc3623b87262f790f505bc6e219f935e0b2909a427865a14a8296079816e2f7ac1240e42ff03d939d0a5ca8e2ab852a30d8cea1cca3fa252897e4548dca31dac15079d35e2728a760bf81020b2909a4e3937614a88b22ae8fca39582f610981fa00381d32a38ed5022c67e07982961bb81d2022831a64088ca2e380d63f68e2aaee431b46188a222e88ca409993647f87e2317aa2e0bf876eab8982630d8d79022ca76053865a389a9e605b820e0bb8e563f2808a95141d329d814e19f865a0f3831a2328b8e03591863f28fda3958e2a0be81d20b1817e17996610c6c31a641920648087e2317aa2e23682fe1dbaae230d8d7a60a43cf053865a389816e08382ee3968f923148d4e121431b6418f7e64e42ff31791129c1429705c86ee657814e1679d71079c0f607999861bb867e03d991e48f92420b282fe65180d60c682962a39c8633a873265ba3fa100a7c25a2431b03d865a0038b7a23e968a0958fe263c42ff03d867e64782ca1968e260038a7e0838dfe61981aa396968a3908fe298598f10a5c6e214a41e703d9959063d49a10498d1054c2c6924969a39140f7018815203d884203d8152a60818e19683ce1a0831a07982c60569aba0a59a5e0d1800e37a82fe00387d24ce42970b1815a011a55a6ae829600382fe2df87fd0a5c296916431b0549aba5a3818e0f3815a0549aba03da98229e865a1a0a45a12f831a6978346003a62a37a89ba22887ad0c6c15a6ae93ea884831912fc31a0a1815a6ae891a0838cf6ae4823e05c9d5d0f3ca7a0f3995e054818e03d8046956a98229e865a1a0a45a30f84be5289a5e0d1800e98a8dea22899520b185360bf97ee61e9332624819627345370b1814e4d1931a9f1936512fc31a93798990f3c1526ae8a7a59d431b003829731fa535061c286246829503dc152a6085ce061800e12f83ce27bab360c685ee9308bae2f9834643280f643543cf06385360f385ce054a98219681e765c81e64e9453712f81526ae85360c685ee0d190a914dc3ce0549aba5a344bf0f3818e061800e173815219684be375881a32c9aca1c7994912fc18600381526ae85cea6084be27bab3617ba4c22eb8be645280f645544bf0f3818e061800e19f81526ae85ce196890e1c7853659a43cf0638186003867e173815a0548a7a196871e0f384be1d5834605c8152a609aba06c90ae74347576aea9822a08b9e49f44bf00383ce6ae815a4ff83461e8817245b9d7d0f3c4be0f3881a174971512fdabaa60891a0a18d3e12f471f1bba629173ca7a48485ee173995d17bc152a6081023ab45cf29e81526ae9676063865a17b94a206185ce00345efa6099526ae967627c83462b5a62a0429382228992e42b89ce63645cf0f3859f174972912fd3fe4b0966e5a380d6270418f1bba312063830636d815229ea98298a800e05c84be1e8918a06c95861c39d2a01881564a844bf1bb831a98a8152a60819a063431b8f681510c4c4bea7f41efa169361066d5aa56592a256184024f7418f05481776ae94e9054c1ee29e818e1bb819a05499668c4800e05d82c64eb895e62f417717b818e5a4415306393ae07b86ee8c4800e066815219f819a29e81ee1bba3123e98176003818e17b967a4e187da64397c25298d4640c8e529bf98dd066c18e4eb86ee1d581ee063817695b85ee196819907bd5ae063c18e1e586ee8c4800e1c783120b181ee0c6933a086979a3e78e66a7880610c4c31a173937507bca7a063831a1e5867e05d831200388fe1c782c6173859e4dd870e35081ed206c2c63d941ef2a0938e4d7806245a8d8207b471f17b831a4b0459f05d83120038a7a17388ae19f87960c6818e17b89ee19683461b98172167815a1c782c6a658e5273ca2b2206870e14d9e461a79265206d26a2ee93411c7d2b61c792591e5c31a29e93810c6c18e0c6881a1bba31200381531c38152173a31205d8a7a22b8795206c31a06385ce17b817619686ee8c48d4220688720b181e6255948a8e398cd21cc5ce17b966d206c00e05489ee26f820e0bb8e5a3908f923148cb290c8872079881a633487359286fa570431b063875605d86ee8c4800e1f689b629e88720b18d4265494a20c6a38e636487329e85ee59d47db17b8a7a19680d62de96751d5c5ce29e992d063d2a21f681761bba312003a56e22885ce17b8a7a0638d4223f8a9e56193de53a959626da38e1d5a6ae55b8aaa3dd418f35093d256094de562a38e26d818e1d5956a344825a1aa831a25a8a2296447db21c8a7a05d89ee17b8a9e17386ee95b88a28c4800e23f89be35088aa561a99e56580d61f6487329e817627b85ee2a785ce1bba56e228a31200388fe26f8d4222a94da53880d621c819245d48ab56094de56282520638c5a1d58d0296b48a794d800d21bc2c6421485b3c48e6235145ef05d834227ba31e28fabda1b885ed1e9cd465a6a2b10c4cce6)) (q (ReplayFast.packedGroup 6 0xc8ab6076c00a07680611b9cf1e5c9421f310821d178c8c6a1d44cf1b285e23a084cd1b5c08647c42231c182211a0c0329df467f00c9141180c032957439b00c8399027c1c602745ef2a189d9179c50250b45cf4758f1901ac0f601a423b00c8239167c0f68df456b34591f9158c0328f5455f00ca7d5156c032158455300c856914ec032157453700c855914cc0321a044bf21191bd12ac032434449300c84a9121c0326b5445b00c9e5d109c0320e4441300c89910f3c56e25042231cd82210c7c0321ce42f70f98e110afcd960af42ef3478e7d0acc0329c7427700c8dcd080c03299341e360083be09da5b9076c66651f416f1998009038cc42076403303d8032038998e19f991e36095a6018865a619869a0ffabe63c38f123c18eba39890524e7814e1168c2228a8d460bb995a29a8a7e07e800eaf88e2666199463418a4236b996e30faa1e236a2da974aa21038c032038816e5a4867e64a806256b8a764eb8d463949cf29b5987105bc0e200c865a19f992a01895ae29d93ae0538d463978e563ae8fca3f7994e05b99922718aba99488a222e996665d87e21d8987238083fe116818f1bb800505bc03203895ae4eb8a7619f992a0188d463958fca3f7994e196a3ae2f989f68ea816e35a89a653185520ce82b1038c67e03841032488cb20c640e3063803201880e20bd80f629d8dd2a47a76a64990a25a340e301880e2196810234b960a0038a6e0809546078957a53a8e1e55b42035828202598935e2c898c1080cd8208083feaf98f123988d464b086024d3420358797fe1e99329063c67e063820203882620ce8ece0038a6e018803203d8d820bda91e0c7a769063c67e01880e20ce818d0c9cdd263e42033749925038c202018867e00c80f609f80e2a4f80f636082f6374a91e63eabe63c28eee30b974d0bdc0f647640e319f806209f89ca038981e630935e0a5d10e5be40e319f806209f89ca038956e55192a24439501038c0621968a760b280e235a8be60a582fa0bd906a45a42973608e523958f023f2abe6948932a232982909fd47e51c93de5168d824198a763c48e62351927d080c202374986e56a867e29d99260188d82af98f123988295080c062348a3ae3d5832600388ae1b886ee09f810e05c8202168853a14c8d6a456aa9e320926e113a66d0c9cd228eb8f561b8827e16a85a214e8d6aa418c82322801220c8e9509fc98209fa49a333853a0f185990c7c85aaf9431b9338d6a2f68df1040c67e04099c9074c26a8e8418f06381d22f9a9525b4867a320841a181431334a831d074dcee35a85526d9418f27fa64aa5682ad05bcd4646180e239688ca35a8e422f998d61c49719040c6e62fc853a2c540e332c8ce6615800d00cc0e200c96221548102346a3aa27f86ee33241030078022411408b857a0b20fa9c7d00cc08a040803205b831a1b1853a0c4416f022810200c867e05b818e43183cd063c0325a5800e19f865a0f3914646e910a074919905bc08a040803203d816e06390e20f3418f05b808a346a3aa5a5800e03d865a5d195a6063968905bc16e022803243a83cd05bc08a00c8d1a8ea9696003865a05b832606391260f3c6e294c41031b29b02317810294cab961bb85e5063c2ce094818e03788f90c9d50210496ed05bc65a59495d253a825616e82ca05b431b34c83269269b490bfc90a27886d90b5e85a40a41d31a881e905be43a8fc8425049c256342812504cc22e07440e3018808a05b924649280e204c968d038c16e03898fa56a867e64980f66618a7698c8e6e395829735193a5038c0e2022416f022867e05b957a4a8912644a813253a829655b868e98c8e763b095460ff818a48384890a5c2cea7f92a25518c3e124416f022867e0a580e229d865a042816e4d798c2598814e0b182fa3949cf26bb981d05bc10a2718a7605b92c23518e563f28fde2ae966e23188ba59da9e65a0416f1bb86e205b96c65ff85be1f5416f0ff869605b4297022867e03d923e49081325a2939e03d991e03898f298c8e6e3958f063518a0a4199865042c6ca2d1833a09883328ef8a629928dc631782d5038c6ee042408b018808a0a593de56a94ea1b2867e55e86ee3f89546369956e0ff80e10a5c306022867e03d834a55e95460ff86961b8816f07ba015038c5c21a2a1b1022c06203894c2038808a2a0867e03d94be49f947e27188c698e8935038c08a19f80f603893a66618de264940e30228a8219f80f619689d60a5939e427935e42682ca24d80e23968e564e38e423f28c5e951a9fe22f934e4dda61642587ee00381fa1b8a7ea33a816d0a5c15a19f865a0a588c6abf91863f28fda47b91ea3958e2a6c682ee0b181fa083966200386ca14a8cea05b8d0e641429705687fa05c80f648f92421bb82962cd98f21709d710a5c2960038cea7648d4e75c429703d867e64782ca03d865a08386d640e99463538d4a2f79e19022c08a018416f277872d022c08a49f808a52894c219f816e29d89c6) (ReplayFast.packedGroup 6 0x2ad807e040834a00386f21a182c6018814e05b947e36fa7b51cccfce3908fca3958fc673c82c60838252960ab9aaf7472f2ad807e0d2865658f80321cba37e0cf472f00c8ab601f81020d2800e26ca33a1bc86b64ff96525a4961e44395d1195c07e2ad806205b9661040c65604087560038ab69de87320b1872e086a78e9da8f8a8e59cf24d3a4b64ca472f0409339195c7321d5a33a040800e26c933a08693ae1cbab4a195934d1cbd3ae49f90a61c6c6ae4ca46578ac86aa344825a39c96660c38eee142a7d9164c9b223f807e2a593fe09585b21c6a61e195859238e88a21c2966e3e88be627d87521ef459326c88fe2a5872e90e41031d5807e2ad81024b082c6164a76a8e59d064d3932a43992e5164c1024e9431f01e807615441031d5800e8ce81024eb427f8f98319040c07e4b089b223f8a762ad87964d3825a34481b68ac86aa3af875239b8e722288bca3bb8c1a1db827e27f932a4b983aa164849a0c781024dd8be603987cd040c8a222c877e040938d09fc27e49f47971adabb2427960d074c6b6074476f0da835e0c7475f26c988e64998c26078cbe09686a259947570cb935d0cfc33e5a3473301f92c11cbe61e195a51638e47071449f15151c54630a45ff16b921d159c21a1cb440b0868a45088cc0e088421f22e8192310a70a3f18f6e4128876287821d0e0c8ba0648f610ddccc6415821d088c9fa23b8a8e1c8893a08888529a59015076c22e3398ffa2058f1a154410b0da835e14e407f01f810a076432f2ad82490c9ca76232888a3f741db01f832e0769a5a2ad823627f81ba333a9320c9988e696833a630981ea1496f90c9c1ba0ce89fe333a93269682620c9806232e814e630981e5be83aa759432f01f8ab669682490c9c0320028062093c6664d742372ada93d076c07e0ce86c2696818714c86f101fc07e076804606186ca0dd418701f81da1b289620118566272a55a9ef8dc60c9832e3178382061800e08d824e630990a5dfa412abf424f3d08bf609343836498f422fd88ba638432f4d78bf64d343272ad82cb623824b05b806108dcd7e34989a625f8a8e092a7fa0e0811e08d840aa0181ae9fba7f2217424b25f8d262ca416f14c816d081c32663f41db07685660b2820608289ca1db820a5df824a5bb420707685660b289ca4d3977e38e8ee609f93ad076c5660b2820a076807e0cb820617f46cf374997117fcab6a3d820a1db8249081c6ce09e86ba2ac8d2216aab4e2e482050cbc6ce09e86ba2ac8ab69da8b922ada76a34885aa003823e4eb92e61cc85c636a8bb50b2c1da15989ca01f933a0a582ca62198be1d797f10b2c6ce8eb817e0cb9895076c566272875608285fe1c181da0b298c25df876f38f8e561cb80610b2ca760b28bf619882725bb470729d8ab61c1a7aa0b2866209ca8f51c1cab61789925076c20a29d87068eb800e1db81da641476f29d82ca3d0866223282725c545ff29d8ab69da932a4d793ae0b2a47e2fd8662360869a394934e3c086c209e8d8a17f475715989ca01f933a0a5988e62f97f21a68756621875f44396d51d5c07e4ce85661b0827a1c1a3ae348800e08f989616a820e03581f270747334b9a8ba1719f991cbc66a3e3456715986ba01f872e0118377956a7be3718d263178d7e13296da0dd472f159807e2ad9466a85927e1cb94c643a90ee51694721a987561ae806219a814e002873205c913d1d5d47251686a61ae800e08f821a7cb806219a873b1bb80091ccc2da2ac87111cbd27ea85807e51985661ae8ab209e86ce34885aa02ea3ae2e4800e086949a2329af232ca90635a4713278856a3338c551c1c27a1b08ab20bfcd220bf85a9159d47e1598ab6178c66214c8009159c07e51942ef19a80090a5eada62e421f34486a6af541e79ba83c224282ed076c8ca0358fde6bc8fce32c8f2a390875e35a408b2f9a3ed01fc03207686ba9d38fae078806201f94c65d5987263f82960ea93ae05380d2770836e71d407f37481da1aea74e078808a2728032a6f8a761598706053873201f917e5c5a3aa2f989a63478d6a96ea3e605f87ee3d888ba5cc407f07686ba9d381e21c189ca00ca9be03485e201f821e44398e647398d263687ee27d81e6235407f1ae982a60fa3aa2f988ee08589a6267807e96e47074ca92e6359934d159d8fa61b93a6443974d022d27e05394c251c945a50886a60ea9dca20ca5261b5808909fd32a4b98c2e4d341db018803209f8dd22ad81da1c4992a4d791ee5be91ea1b284ce053873214a98c264181e6159990909fc0321c186c21b286ea09f94c60a5871f96880610a5d8fe16e975509fc06209f87061b080320a580321c4935d09fc0621c186c209f47071c1806200c8ab61c7816e649471f00c800a199992a47b91ea94c47071c1872e1c7806200c829727287126308296607472f1c1871e01880322ad814e00286661cc872e64945e3abfa88217847332e3a882a63472f8eb99051c7d35e01880321c4cab605b4707)))) (q (q (q (ReplayFast.packedGroup 6 0x1a394ed179c2c6989a7b5136e16617985061369f41195d60a51d42930a486551cbd4ba4fe807e4f647274a7807e4e646fb3da83c11b4e326a8c442b16e80de0ea810e71d842aa49980223346cf858a24a0f99cb91a2ce1a89445cb1a285ca16b964d1a2d62616f9639198d55a04098b1162cd1635b429316292aa1a98291195d3524b186a24cb45e315481f614e45974f293be4ec93d24f3a6d606288c2036a3250e0d1aa0e0869260545930ea86a2857458f3638ec6193458b1aa8291159dee27af83d27ac44f35a2810253a44d31a78692535440b0cb952a1a695710e0c6a646a432f0cb868a1a9957d0cbd52e1a495490c6d91e19898b10c4c1f613c42cb2bc84c90a4d30e1ab92ad09fc9ca6bba2ca1be42735d0807e53f424b5d0810253f42375268a1a52b422713284e9088c22e27984b25d7a50214d8596a52421f33981331548132156421b5b89725081c5ba163413314fabf9022c32e022813201f96626429926271821e081808a43f8235081c08a64989c601f966204c990a0878102081808a64989c601f966204c990a086821f630981e2f1935d086c08a01f8ab608d834a0864207081822e279a50209a890a2ab8d32281a2f23c583c5081c08a08d41d31b88009022c1020229696081408b04c810201f832e598992a64281d2630825a1aa87ea641808a623858a4d741d32ad81023d581d106ddfc21389fc504cc2061d5810206d86560cb91ea08d99262ab89c6607821e088813264198c22328bc1087c756195832e0408ab601f81b608d981e062992627182c60d2947e0868252630a86a17086a2232a792a0a9905086c0328d842072ad81d314c81520b241b74138f56339abe20e6856a08984d104cca06279890a5f88ba6497813298341530c08009040c07e003810206d84d608681d2087824a33d815208186be9168c3e31782e606c90ae65c98526398cbe7c3420726c821a0b1a7162ad8206a47825a2f086a20629aee23288ba5998e761b38cbe3b0827d054c07e003810206d84d608681d2087824a0b18ab68e5a91e0628302a0f81521ab9991092eb926bc833e22ea45a3179681087c00e26c81b608782c60928302410424b0038102074a33a087824a06d8cb235a8be601882c608689b205385664068e522329cf2634a2b2653424b08782c6074a33a00381b608684d6040807e29d8ab61adab4a8eb834a08f86f27cb806219686b209c8326526421f074a33a01f969200381b6086810226c8a76587824a5948d1208785925a0829232c892a3e78e6615980610a4c07e457916235a831a2f988da59b840a59d424b074a33a00381b608684d6040807e2ad86b6ad2a3ae0d2823e59b80627cb83261ac41d300381b608684d604089b201f8a760748292011a55a0c4824a1d74313135ab92a1e96610a4c1b60748ab61788235074c00e06d821a135810229d81d20a480463468962956a67e1a1824a237429307482c600381b6086810226c807e29d8732092992a1cb98c22418be6096a506599424b5e5866239481aa73ca6325ff41d306d807e2ad85e259841b7040800e26c807e0a4824a06d963e07498865fc818a6bb8bc21a88bc639d88ca22e989a3b0989662888d21df96d5074e396ad2829506dc24a0a4810200389b201f8a7606d86be363a33a1b48dc29168d020188c3e317814e07482c60b998e6614997242c9731074d61e0e0968106dc292040800e26c8a762ad81d21c982c61e881b6a47818a6bb8bc22f186a239c8e7623288ba3bb8ec21b3827e289a8f509fd95e1e5994906dc00e26c810227f81b6493925261c8bc223288ba653831265d41b727f8cce096810200389b223f807e29d86aa8ac81b6a338ebe39b875222888ca2f28c1a1db83c21e9818a1eba5be09f47af06c97320ea9e8a1ba9ebd1e9d8520c498291e8d8fe47291ce08197fe1ab903e27fa8ce63483126394727003810201f916245796920cf961e594821e27f96820c4966e018807e0c995d10c4e3aa20788e28f7872637c41d30a4824a12c86b6074826a158a4c60c480ce33b83991e5c8d230faab6a3d424b2ad824a0b246cf1b39975092c24a195810200389b21e5832e60798c21a88bc62f0a8ce64288ca644a9e6641479709286560b18292040800e26c88fe29d8ab6018814e05b91ee47a823664a981e1cb98c227f81b608781822f98cce1d499122288d6a96fa3e51dfcc3eaad424b19581022ad824aa7f8c3e0b98c5e018816e644424b2ad873209282351ccc6560b1810229d8ab68eb824a1cbd92a607903e64144971ba99c90a4c10200389b21cb82c61df849651982521cca5220a4a58206297f1125c2c62ad807e040834a00389b200c84960948732948829290886861bc42930838e6e39c8e563908291125c0322ad807e0d284968dfaa15125cab601f81020d290ea43b803200389b223fa33a58394c61bca9a651c86868ac81b6508945aa338ebe39d87520628bc60ea94ae2288ec2125a572528477f2ad82ca00c872e) (ReplayFast.packedGroup 6 0x8a8251e5c022471478f00888d51e1c0222fe478300888011dfc022903476f008890114ac02214a475f0088df11d5c022add4753008960d1cec0222f4472b0088ec51c1c0228f94703008a44d1bec0228c246c70088ca1147c0228c3451b0088b1d012c022012431f0c7815e21f827513bc4ee1478c92146468f715a0a60f7a0c5163c3d6163808219f83eb114a0fe82f83de71b43d711283d673083d272243d70fa83d685a458f00886c616383de83f842a10f868e831458f008a0be114843e163868e82946c70089c6e114843e1639c561a3c3666e641cf0738ef519fc58e1129bf60fa9e1d163dbd276583de76745876f483d26f5457f7169cb210b84461129c8e6f89b4299c45477429cda114843e6fca7367274527860a19e114843e774a73685344f713da13610ba1ed13dc44a10fa0d5136c3e276543db0fb83da77044cf13383ee39344cf82b83e283c44971039271115c022163440f103844a1149da910ac44a1149d9d054c15210a850e36c442b81785267f141b710a84f606d442b7c89f261379f15054c1527cf42d72d7aa690a6c14e0a5dd8e75a847275e427f25d8995074c29662c41bb14c802212581ba1b78d1a0b581d273b8c82adda8ae44c41d309f849606e86de346a3aa0b584561a18062074842a3ed84ce31ca1fa0a644cf043842e0ff8eaa709429b0438c82321a41e22384ce0a6a38a70b44cf49f93fe5268a0e52b429b06ca00e70ba0228079e8e16e878e51a427f12581ba1b784560a6842a5be98c24d7981e598827e51f429b3468f7215141bb115857e0a6845612580620ff84ce1be81ba0988c6600286660188cba4839dbe111a0a5133c29a01883fe12585865bb84ce136a96a80383d27ef45870188456074866654080620a683fe0ea84db1258062133a96a7fa84da2e883c115fd91e0229579115c49695ba622115a3da32181721b79132ab88309151c0221ed91e2022910910ad866125842a1518be627da50a1b7454761984961ba86e2018842a2f989f6907854623b82161efa0da1ca816613345471baa3aa2698c661b8806214bc1720a7442b52f98f25d1842a651445712586ea1b8a56e8e6a62205c852e115841a94f8c6600da89e2bb8b0a926867e33e452f8f686dd12fe0de1119df9125c6b612586ea1b880621338062a5a8fb634884da3218c828eaa56e04384be002842e7f59fc67f49c267f687823aa83f60ff96f5133c4ce0da44db018a96a3ed9fbe8038d3e3218c828eaa56e807a02204384be0fb9c2e80692e6508878623189e9133c1620a7445f0da8061103e1321119e690dac186219436313fa05d02fc0be0d8a20613fa2590d8c0be14584e288540bf7ed9f7a1399f95010c4da50c401f46c840e0d880222c480421b8801e00e8afa2c680be1bb80620d7907e4598372059868e4404363018840e1b8917a0d783620da837216ba0f615fa0a9103c40e46c8b1a0d9835e007803a2be836a13a8cfa94d8166115cc8644c440f01891b20d9836a1038642002865e47a440f46c840e018800a19a9125103d1b22c6835e2be836a1ba91f613a43fb00883669d442f30bc95250c0c446835403f1a0839aadca365008cb0e00f842200881660188af60fea3660c086ee18143fb3218c721c0433332188510c0cb0e00f842244c423394d879a33982310bfc27a1b083310b3e682a2784210a3c28e82984767a8428f120846a7a9422310f9ea5063c18e74484527ad418f112844674d4187061844a1119d89061dd621149fdd054c7067c940fb7669dde0fb9df1017c05e022a3962ad80fa9da805e022810206182228e580fa0a583022ad815201f833e0b18a76018814e3d38e5e3ae82960188ab6a3d837211784560fe818d03ec05e02286b6061826a04082222798062348a3ae33385aa03e828e0c082fd0a3cab61ce4187017808a1ada39601f81020188ab63fc865a00c8186348a3ae4608cb20a39422526832649f428f8eb808a8e58a7601f8062272840e08282ce59b95d203785c60dc828e309852d103e3ae01882ff5b598960c993390b3c20aaa5900a17186b1061ca7601f8ab60cf8296a85a8f6272820a1719009017c05e53a8ab601881861b186b656b91da551853255ea3ae002865e0b395865568f560038a6e40f92a1061c05e53a8ab601881864f792a2551818a0bf840e47695aa34c9d062818dca07b957a31ea8ba0ff8f3d103c26a2fc8b1610385450bfc26a540806243f955a4768372348a4f25e1ab4a16a8f520df9a320bf42871bb80f9061c05e0a18ab63fc950200c955a17190fe476a3ae56180de1bbab6d017cab61b0827a061833a4a893de1d4ab4e13395ae8eb958623280d6540810e0178756171955a9d38f5655e8c8a5518d6a1a68efe161475772d8daa31f9cc51d4c4ce47641871b0a39e06147330f79d6513ec4fa7f1468f0539d61103c26a34881f216a440b5d9896d0d5c40e302429fb0a95760d540b302c92e9095c2560a7432f102832e55844d31349572)) (q (ReplayFast.packedGroup 6 0x7443a30b9831a08180c219081d613280620b28b9a0a742cb8d2839600682c9030c20601882e61ba80c2a0e8392b0640c30c686be07583a20e9a95e0f283be0f080c22ba8b022e896d607499a617e8d590e9c6ea08180620b98fb632083165b543a31ba97f2081827a07580624ce82e6a438fb60a78c72320a8720c583a67a2818a56d431b0b9831a0024327833a12e11d846a7ac980282c42f30bc843e10ba1290bce0ce112a1e10b8d7f2127962a1a89875081c27a07582e65fc936a1d182f2081816230182a231ca8b200d82e291683a25b383265899642172921d0c9c1d64ce818a15986a232d420708180621d181d64da81425fc827a0b9800a0c98136a1b82fe5b5432709e80624ce818e062819258d94d256d96320c9a55258b42f31ba82060bc43eb01c80820ab4207081a31605c8736198420709e834a08143a33208c72007a7261d9a41e72f877e1928baa1be42ff19f83d60fa42070bc812aa5a87a609e82050bcd7f207582e60bf82a200581369e28c724da800a0bc9d66743848276342f307580624ce814e11182f27ee42ff01887460da427b556807e62c41d70b981d601798b209e86c203883420e881720bfa3b23698fe63e68ad206b8c86004a34a44c41d716086ae0d19a5e07546af16086d255686ae23d88a607280611abc19a94d88e6116419b01881ca00340d74ce818a03893c2555955e55486ae03581991b4c2e6119858301798b1119cd2203889ee8e981720c88d764d58c8a94d8cfaa9a8b0a437a6e620291310c6c31a0229559081d7f255698b262f963e519805e0b198865b58d12081445b519933a58f8cf262e440b03881710d4c3520ed43a70e984650e0c4d616042f715b8381095c9d2095405b01682f5100c3e246b43571028355067c366067423b08e801d042c10a0074237116801d066c8c21b44177379938a4af81964c9411328e8e15038c0e240493a605d819a03888f24a8a42e2298b324b081124c1a4de4d3935e9b79339044c5c204488a505dc0e205d93ad066c0e22a2a63649f40e32cc88ea03888f21f88a8a94d8ac625e9105049d4e253994da4ec812653540e305d8a8a40488f22b188ea27c80e25a49976664994e10094c5038d01223a8a8a23c8ac627c886e229806217980e21ab819a0b18e460538e6e395abde08d486f61b961e614982a1009459038ca8a5a0a63691293fe038966d179da224c441df701843e6ff41ab4fc94564f9417790b897e23ca5362a2a44aa6081760038a7e226820e21b80627419aba06a982a6148a1258741ab05381aa0779682644869617941ab641966e19981a9077ca1203588b6077966121bc062226a42e23ca53605d800e25f820e29fa9827419aba4b0935e42b866621b489b90b89f249f806205da42e27c9aba4ffa42e25f9d0605389f22a2a44aa6082c6515945a51f949a52b869622da8c905dc17690b89f22a2a44aa609012066476303280491b6c0f63ff95da33d41cb58f96d6519933a07298b91b3df5e86da1c11a2d4b61a2a0c6112a1bd1a2c42e10fa0fd10dd0fa0009b9210d9abd052c5aa239834205245ab04587e2239a42e25e8e010f9c9a209990b6224414b0508e0225e8ad5045c89a239a98203d8aa6018814205ca536380800e25e89a226789861dc876202b8ac642d8346225a74aa168016a27814a1d086ea31ca46a1b6a41e16a83e63bf88aa222829225688ae22c86ce1a28116352891e89048b33558d4e16f85d23f4a2a1222c88a3558d4e8a648af05387ee7479be20719e1522ad74e4e9994a6a7995d0f9c1720f98ede256888a355974d226c8e60508e021dc90b631e88950f9d0da133889a0f583e60fda0a9226c3d64369c5a0f89c51222de0e72da23a430a235220c89a225897a9cf487f1ca865121edb5e1389a7921dd9966668a65067cb8a067487309a8d2227f8881219c4de42086ee7f044df42084de14486ee811465b6a19a961379a91119cd9a119848280a41177e29d4e7e4811679f44fb81784fa80c460b145914d0bec60a16942e703d82e600c98b10b9c03255685320be887221980329168c3e317933a0b998a10bec032556887600c933a21c88660b18a760188032196814e0be8e5273ca9de8ac97f521dc05e00c988521cc03201f9559219c03258f485b2c98b820f98bbd210c2be21e431b0c695a5207c32e678a262794843a879481b199991d0bdcb2e1e282f5087c9e208745631ad856105bc5ea05b481720c81661ca812a19347db1f6808a56a421b0869411200c4b214e47ff46d815a50d459703c866646d859649540f3499940e036947903bc0f203b47fb67087ee753891e78947ef3538f2d1fac0623aa9cae46786664a296ae606944e1749be11f6d91a19995a1177c5de456843a8069f1e247a02d1f5dab62dba94a0ab47d31ad85628d5a4c51f3c3720019fdd143cd860019fde143914d1edd2de01f92811ebea1652f47a79168c4e108419f3048519008c022067471300887111e8c0222b7479b) (ReplayFast.packedGroup 6 0x17641eb018827a07a42cf10b9dad09ec062111843a675421b4d881ee370a74a262900d080c1720da41d30508f8204e41cb6e3843e112a0e1051c4f64d6405701580f6038806205c8146072ac163208369072c14601581ca320ac15072c05603d8146038806205ca62a34fac166dc8b5a191ac19063c18e79c8d4e786418f3528f31051c05603d80e2018817298aa31234f818e0748146b06418f01580f6038806205ca62a8c48d3e15c814605ec32609e41635d9873ea4b87422bba60a05c9131051d0de958413f301ac0d015c0e201881720d18d3e03d80563228c8294d88a604f81ca05e81626dca3ba0518b5a8d986460238836110884d051cd3e6dc80f644c8422a2782021b6804504fc056322a5363208c7a1ba80e201881720d0834634f80f604f913210385aa4d881b2063831a35381460869dba1129e75086ccf60b38201051c452111926e070a13e84a85d236a92e904fc3460158c8a94d823a2298c8231e86ea038806205c834234f80f617397a6a548b5a3d4852a8d9808e6ea8882086a89204f8862931859a2b189ae126854212d8a3628e8c1e1ce87ea7028596174820610e86cd04fe8922568292051813e17485be9bc82d1051c146081843a019421b8d9808e34f99e2191a4c69a0813e0818452896a2462479f95081de1e7889d1e7849be22ce9e1504fcd3e353813e256821a795a29e204a29504fc5d216f9471015c6ea038806205c83420d180f6015836616a82060b597661d199e2464813ea26a89e14f808e1ca8d3a192413f5d991921d199e28d5a4c61ec81b205083660388d3e2a9813e8d991c219180120068c8e2bf8b0a9a082822af88f62b082b20e8877618e9bba1b1413f5d9919267887468d587b20508d3e03d8aa62bb8af22db84220ac813e836863e0e89bba15185262998abe1f18eaa222847a3a39ee90e8cd56352a25a1149e250b5c20601580e201881720d18d3e03d82d60c98c060a88c3aa278e3209d80450c9cede355831b10a9e1e111a0fd0b5c2060d0805616a81b21ba80e201881720d180f62a1a536912810e31f8c863b7818e355842a895a23e12e9cc1081c34201585aa038806205c834634f80f605a8162074820694d8c8609ecedea218d564454207043942605a806205c8d3e0038cf60b382763b7a886355926e7e0820e39e41d32db85ee9a08645015c6ea038806205c83420d18d3e03d820605a816204381d20d78b6e3d1a6f217b8cee14a8a16437a6e6a24960a0cb89660f08f3a01542071ba80e201881720d0834634f82065d99192003827a0b590dea0e8b66958839a14f87f90b5c2d6777830310f9e1d0b5c2d610f8d5679b42d73559df109ec172114843a49b827a87b8d5686f427b5d9835e34f8c864378a7231ca83a0578b6695887c61e6a36622287ba00485d20f1895a93189ad081c0e2018817234f80f644c8c86437a5369588206111843a3a28d4e83842071fb81d507acd5676b842e77c41d7777842e76741d3043817250985da1f787fea2141cb322a53634f816215c417b05a8c8288a8d4e8a441630388d3e03da44a0588a864378c82958816b8a2a226352a231058e44a2a18a3a01880e205c83420d18d3e03d86ea0589e3a88aa25e49b8d5635385d28a0a29231e8bde7048dc633ba6e6256416323d8062038817291280f60589e0a8888442113880e86ba0f28d58746678a15a5d78a99058c6ea9128a8628e806203881720d0834634f80f6058926ea219e2a78d8d4e31e8bde7908dc633b9c124ffa6e691a8655058c6ea23d88a69128a8628e806203881720d0834603d85d21708162a24a7f626ba982371a55a06ca92611b96a9058c5d2058a74a31e8016836a59a8a241634d8950257486b207a413b050aa9a05e8419035c2fe20f40c30c09df1011c2e601880d6011a83a8d283960e480162bb8422b06404703080e205c80d601882e6011829d049c05223981b1011c2e601880d60da804603080d698a8dfa0588c8631ca8b227b89f21ae813a11640d71ba804701180c203881d601882e605c80d60d0816a0b28746190812505ad33a03080e201881725fc82e644c811606c816a066c18e4ee416b062819258c41270b8a891035c2e61bc40470b986f2035804645c40d704980c20d080e205c816a30183460b997f294f82a291a8016047a44a95d80d60668c8696140d703083420d180d6534416b07582e619097f20b8806231ca83a0c98462111842e779412701881d603080e205a8346321a53622988fe5fc8c8231c83424ce82e643782d613184ca35aa7f6433a44a22081ca035812505ac2a200d90de13240c30c6820607580620b980c2190a7f6a9382ca05a8caa327864e29281d23ed829ea19948e19841d30c682060b980c2190816a32a864e3299d06327a80293381d105ac3a607582e60c68206030827a00782de0e88d8e1be834a05a81d10e9c1d60b9831a08180c21908af2132803600681662bc831a08181d603082e60b78d8e19082ca44c8766))) (q (q (ReplayFast.packedGroup 6 0x3c418f0ba9b921109a01054da2a1149bc5013c04e6a640f3018818e054853e155898625c838e1f2815e25c818e054855614f838e2628d7200c80f20ce831e11484426e19b9e6d89b8a0008812354a3565c983e26ba431f0638152155853e0e3831e00c9b920de82ea8d580010e3cb5a0e6437b06381526dd853e6d79b0615d898a26385a6155897235c834e6ec847a5ba433b063815215580320c7853e03c898a2639a2a68099fa67f9a1268782ea000a35616999ee15d98da0e3880663e9a163548c8a68642eb10f843a68741530ba897226181510bac74e0ba831f03c81710bac9722618152057818e00c81eb07a80610acda1e6e482ea69e41eb07a831e1c58ada0ac845268a431f242959907ac90a07a800e0acc7162b68452677891e68441eb69f9a2a0ba9b9d075c1d669f85066df41d7142852269a41af6779a2a13f99f9063c98625c9ad6054c7ca32287c103cc8ee26189721f0a9521ef40cf25c8a321078ac6033805a03c86eaa2b9b422628a52370800a295891225c8002193842e6b185f2a4f8cce1e040f325c8a321078ac6033800a6a0842e6d08001033c2e612a84921bb815101ec07a83384460c7409f09e84467a9407b118843a0c7405b4bc8059019d5aa55b85c24f7405b027805a2ff8c39016c1d602780ce01e81721ba8c8207aa36629c80120f1805a77e9df27799dde76f83e2aeb405b018817203381d601e86ee1ba809e07a8c3a8d98012005805a29c83c6320815e0199dc27729dd27769bd611c8d560fd96c1019c06205c80ce075807a1bb86ea02781ea30ea36600480160168a720f190de32097660578c861f1a88aa0e80663d1818e22a406719082b2166a5360ce80f21739745016ca720f18c825d9815e32187c6a22a83a9c9a41e339879e9bc854296f859a06b83da016837a2079e3e7988666a35405b77c9bda77a806601643db7709dca7749bd60fd89650dec46a3aa9bea95e9bdd0ceddee7929dce95e9e010a8d2864c8805e01f8291075c09e01e86ea31c81d607ac79a2c48c39075c07a033817201886ee0758c8207a80c20278c7212f86ea0c78daa29c8c3a2fb833a0a8805e0f0849e5bc433b15b857a0f09d96771842e76f431f1189de610b9da50a8cdaa37690624178efa3ec8c4611c80fa7669de214085d5027c0622d88b5e2d38b662ba80ce01e81721bb86ea321a72606380c215c809e0a8834668f823e0c785465d342a30189a063fc82aa15187c64b894465c9409f018834209c809e00240cf01e817230183da0c183420ce846e0de8c3a2d98b4e9c9818e09c82a2033872e1c980d283685866f8437b301837911bcc060188c3a2d78b4e2d9807a05c87664df86ee11b43db0f680f63018c3a2d98b5e15c83da3018c3a2d78b6268f807a0d1a89e0a843db01e86ee301ac0e301807aa2c8c8231c86ea4d88c8605088960a880260f6449b4df817674c9d3a7449d1e7498daa0fb97510f6c1720188a7230e83c62d7876611b81764df9d1274c83daa3d446f05a818e11183a73a28d4e355a13907dc57217881f613a80450a7c86683942974df84b901ec07a3018c3a0338b5e2d38b661d98316b05974d03cc08a03c9582232929103cc8c622f928d01ec29e01e80620a581723208c860579766126a88a1f1ac2211b92f66f39d6a0a28eaa0ff80f10a7c0620a5852d027c49ea4483a501ec0620a581720a78b668d982962d9a83a0d78a721be85ea01e85d2150a7de31c81720188c866eaac2275a9bce7439d820279d8d174c1720188b6630ea83a0058c0231c8c82321a7261d69baaaabac22b0584bb05d9d0d0a5c03231c817201885d232086e229c90de14ca45a0a58d6aa9589e235d8d2290683c20c5ac2212e429731c853291681721b880f6018ac220a5a91d174c032a0e44bf42284be10e842e76d45cfa4a98f1172c316a3d4597353a1f115fd0920fb83f215f458308b8ff515cc5523ff8045159c62e18aa331151c0c250983a715183ee10b83a5151c54610e81d60fd9bd1151c3a60fd9c55149d4021a693e513dc4b201141d70759e09136e12a793844689744cf17990ae4b044c70b38ede0fb83f66f494261149c6d12ec95a75e44b788a8442782446f812a00e10e9d71113c5d266143d3816a006113846e0f4a9527f7449f133849e111843a0e983e2829449f07583da136449b057a88a0ab447b6dd83e26c1445b11ea059113c45a81641bf06fa96611b844e11ee04a1149d71113c44eada446f816a0060f79c4906fca0206f844e116e0060f8a095113c00611487f61cc9bcd10cc98e26189161d842f30bc9415088db824c0844a088442b1a2883e0f583ca1a383de10fa0bd103d21a103843e112a0d1103e1ea10ba1310f2dc5610f9c6d088c2226e0431b10c82790b3c31a44840c317680c210e82cd0e9e0c6777844686b43a376c83d2775432787da28e10ba13d0b5e14279d84468a442d36e49a1e1119ad104ecaa62428a8604e427b7469d1210b9d2107ac06207a8d56) (ReplayFast.packedGroup 6 0xa27855213241ab03b80ae34c8d26267897e6ae806202180f61a083820b881aa8cdaae253da85a227819a06bc05605d41ab01880f644c82f205c86ea68e40ef038810a02b897e2679aba018808603d817203b8d8e1afa45a167806a0678c128db814208687022af8b722d688921ef810e015937e05d81a9067c0f61afa45a02b897e9fdab3903bc19e0d180ae25f899e1ba81ee06ba5362b1a65628e8dc6015806205c80864df9aba018808603da98231e81b205d87be74d810e03b81dd06bc19e0d1806205c9aba0218abe015a982912937e06c817604381ab03b9bc9067c06205c80f612b418f9a08cee94f8b6e44c415b03d840a44c415305a80ca10f85961ee40f3038805902bc0e205c9abaa6081b2021805605d80e2016806203d937e0189d36748843e02b9d1903ac1aa49f40cb032a25a352a24d032cd56353a2a502bdd06adf40a7607935e0629661010c042859408727b80869618a3a0caa659021cc8a942404b02a8049013cd9e013808602ba769013c04e49f4087013808602980ca0d0a31e28e8a36988805a8c4abda27b80461d68cce08e8c8a31f8d6a35d87062698c6630740cb029808627b92a24ce92c2032a5363d58ce6228934e68f8d6a8ac870a08c87222eb8e726b993763ca938e2748791032c0e24a8939608389be0b18062b0890221eaa999029c0860b9804e01892a20028046093939e426875201f934e0d2871e16e92e5021c08602992a24b0807e4e740a701880ca02184d601380f64b0834202940cb03880624a882ee1bb80864b080624a882ee14c80ca8e7934d032cd9e03286a60a840cb16c80864b080624a882ee14c82da1ae8ab2013820a135801e1c480e9021c0620948086032a6224a8866a08280f24d386aa0c3939d03cc05e4e740cb021804e01880ca4a88fee19a871aaa540cb13580f6029e3124e5823e05c92a2b08aa75021c04e36783060d289ee03d8aa6135806211980e201681721ea86ea0438292079a8921d182ce03585b24b3404f018804e69789e60218d2e032805e01192a24d3807e0bb80a64b040cb021804e0188d2e2799a5e4a693360bb85320328d221ada3ae1bbab8d032c04e69780620218d2e4cd929a0bb853269692ba279934a029c6aa4b9894616b83721b8a0f5021c04e6978085013c04e02980af01593a5029c04e021cd9e9da404f01389fe4e783469ae8dea018ac2205c80f602b87aa31f938e058a99a4ca8c42798404f04092a1000c90a0038002013890a03c8ae22938a320cc8059013e972000c90a245804e029804e24280f22b88152056854207a815224280f22b8804e05685421c580ca0d78086018843e000a35604a818ea52831d063c12a8d580860d78aee8db867a10c415b24280f22b881520568efe013415b1c581d60114153032804e24280f22b889122458032018842615780021109a1267793562479a29032c04e24280f22b880ca3bf8ad9032c90a24580a7023853e091404f0329b766d7804e0b9887a1399ab66f1404f0329b5e6dd890a03c8ae26eb8a4e28c804e217898a2639b9206380028d585a66c1857602982b2a709565029e3566c1819e6dd8576018835a24280f22b89bae1bd9ab60548b42325815a17a8e9a3b68ed23a883ba0298bee8db9a51067c9122e18b826ef9bb22d6819d029db0602980f226289720ed83b2120847a6ef81ce2fa9bb1056cc9615da85aab89bbe6948b8612080a60d48bee94f40cb01380ca8d58002056818f0638061056c2e6018854a153844206b40cb2428916056808e032803209140cb018898a26385a62938a3224280f22b8804e21780ca0ce834e15d82121149b8620498d9084c90a03c8ae268498da1c398d1056c04e05684861d382e9056c04e2938a3224280f22b8885e018ab2a262898e169890a03c8ae205680320b98f520a29b6a67f99b669a9b6e204878a08494850a2c28a16c83da0de99f90f6c4e215d9a610dec90a03c8ae26d599b26d688121e294850a2c90a03c8ae20a2837a08484e23f49b550dec90a03c8ae269c9a7666888121e298c90a2c90a03c8ae268499de0848fd1056eb2a262898e1698a562948a4e28c80ca0ce834e15d815a43c8452677828a21d415b24280f22b893c651b8fd20569a110d3d9fe1149b610cedb5211499f9032daea11499ed013c35e2958a52021804e03283da10986528d5812a0c7e68e10c40cb021835e2958a5224589862638492194831e8d5812a2bb804aa52a68e032404f018a96624280f22b8898a25c837a000833a1249ab635c834e10f9b626e19b8a6e78d52107804e12999bd013c492013441f0fd83e266f94f26ba434f2628972a598d720de80026d7834e6e485f6649433b0de8002a59808624280f22b883daaca841e6eb9b7669e9b5e2b69bb2674abfe1e2828a0ce85f651e441f018842610f83390f6d0061569ad50dec0860d7a35604a9616ab88aeea5284310cec90a03c8ae240187150c7ca56294a73619442eb24280f22b881e903cd766)) (q (ReplayFast.packedGroup 6 0xac885600c86fa046814a02c943603a804e0559e467938806792414b180972a4b988c25c5411b00680f65d9800209f86f204683429619baa28d8896047c856b0884ce0819bca0f79d15046c01a215a8021938142ab540f700686f207a857203a949203540eb256abda0c940af0068bda348809a44c857207da49a2ec8bf246085a23eea90609084b20098419026e3663d4808e15684b200c40770069e0e886845288f40332d6835e8d98f520048756a41801a8d98016106803227b803e1ba8bb20bda89100fc01ab06403390c858a00f401b1bb801a018803201d82e6a0e854e15282f1006c01a018407302b90da01c8eca71640730fc8e05006c07201d86ee18186ee01c801a01d850e0b9401b14c86e21bb809a020807600c801e0b980f620c8b9a1ca96a2221801a1f3a8f5026c07600c861a73d908e279819d01cc072026807600c801e0b980f61b8805a31c833aa47a8f60dca0c6840847283d409b04680731d9807200c801e0b986ee016884a320a72630c84aa026877e03a8d76a958976326a86606d411b01c803200782e603d86ee1b8805a0cea8f69daa91e0dc85ae1719ae21eb826e0fa80b6062838501cc07600c801e1bb86e20168c8231c8c3630c833a0478072540829a5b140730b980f60dc9d6205391da0468071047c0f69da92a206380ea040411b00c801e00682ed01cc1aa7f1404b01c8122012409b00ca80a03aaa6901dc2e614c8612046809a01d411b14c803218486ee153814a108811e0068cf62428622046411f0b9803204781b5052c0322bbaa8a37b854e1bb8622184811b0b9865a06d89320b740eb00c801e15a89e20a240b70cf9689026c6120b986ee152830101dc6ee0a7406f01393ad00ac0f601d802a988809a05c805a117402b011806200a866a01595a900ac02a0e580768c48cf603d807602d805a2a28ad220ba6ba8c4806d02dc0f601d80620da80b600aa6d201d80f613a8ffe020831102dc0768c48cf501dc06201d8df62a1891a0d1834201a80f60388056229a44a23980b6016867632286ea31f84c607a81b2256824e12640b701d83462e682a205c409b00a839501dc02a0e5834608f80f615c834608f802a03daa6a094402b01d80f600a8df6038805601180628d48392003937ea9d95a901dc09a00ac02a0078aea2bc80b500ac02a2d48b5668f80760d1823e03d857101dc0f601882022a28ace25c807500ac40a04683460d08aee2ba806a01880f644c86ea8db81ea0b3817a06680e2052804631a80ea12685c600a8959046c11a2dda31203da62a0388161046e3122bb806203d811a44ca36e0668056052a53e1088e2200d8b3e05d80f600a8245046e31205ca62233d407701880f62a986f20748fb500ac9ee0c8401b27f801a348a4f209a85320be8b960a1401b006803200a9cbe0978c921bba3c500ac01a00c807601893560468dee00a86ee2cfa64a973842273b8c82181411b00c801a14c807627f8cce0078cd2337851a04686ee0ab411b2428032007822a24c86ee1b882ba26682661ca82bd02dc782016407714c8032006811a2b989fe33382e6a448aa200a82aa69686e201d895a1de407700c801a04689fe333a91200a82aa0c58032006811a00a8076ab782aa0a982e619680b500ac2e61bb81b5006e4ce00686ee992401b0b9803235a8f5200682ea3f5401b9338d169268d6a2fc89fe00c84ca8aa802a00690ba0ad433b30d85290ccd11e8cd432b1ae864102ec0ba9d842f70cb808a0bd98f10c9d50201f97450c7ca8e25440d30c7918e03491950c7d1a21ed430f9e098f90c1c5264fb42f300182f236143030c083067cf84e2811430713985167c842e37529d46755a57a75040af43683ee02b40bf0b88c6211080bd0c0e0320d89f250bcc60a82842ef1e8810d0bac2aa0a742e30b88b050a7c4fa0a784de7f9429f14484e60a742e30b89e061389e250b8c51613f9dfd0b7c60e184861e21042b330aa95215442a35a88e6901ec07a11842931938a5ea6f913205c866e205428b3338519008c02295440df51180c622f92dd02cc0b2037937a034949d084c326084843e112a0dd094c04214d8045031d70e0319701071d43a0f2844a10b9ca1037c0b23d680de49f41c307181c26fd844a6f4424f3488b49026cb5a026422707d822601142470119cbe010423308c824686f8452777424710e830108cc4b686b42135178325082ca360e241eb13681ea114844a76941eb4dba109079c406077c12a9738571075c9fe1e341cf14e804506adc260fd9fd9067c0061819aaa405418f03d804e4e840af0f883f671440873a98f261e2885901ac0f2102808602b8d2601a819e06a897e03d91320638a860d541ab03da96a04e818d067c06a02b899e6ae806202180f636386be916859e06794f6050821a41c8a8691a8abe7048f46224817a03bc176066406b02b8d32349898a03d8aae03b81aa36386be916806a07391329fd82dea198551073cd8e03d821a9d28a8691a8036) (ReplayFast.packedGroup 6 0x10896d204cc1bea3d40cb00180622dba94a06f92e654084ce0539d0d001c7f600140af0328169001c4062dba9661b5a972049840a00286b64bb8062001ac1602b40eb01a86be002405304d805102cc15204b8d8e074408b002806a022832e0b8820e1958305022c062022814e28b92c64ab86924ac4077025800a12c8062089813e01d86ba69680ea0199ae2476820a01fa3566198326487998d01dc00a02584b2089854214f807602c81c66b8956e741810225f8131071c07608981c656a85be54041c701d80b204080960898542071822b5d980ae33085ba53041c715085c216f9766330942102cc00a02584b208998f266185be5d14077002809612c813e01881e608286ea01d80b263c968a1a8986502cc00a06aa35615080b215084b25d98cc2040956e551859254040b313c97663304067019807e02c413f0168096150853e002806210480021ec813e1ba862a18b8822071831e003413f00287b2016815604f8a5e08a413f016815604f8a5a08acc865d98851089c0961508062088cd6a3208031025c04e02580620b280bf0178099025c00a02f80961d1811102fc062013809a01782ca018804e0268102a0e80623d4800a8d293568d4801635a804647687a602f401b0068331087c01a0ca421b0068291084c01a15f420b0068231081c01a12f4203006825107fc01a09141fb006854507dc01a13140c300680c106fc01a06f417b0068179066c01a06641ef006849d07ac01a07a41e70068459077c01a1a241db00682cd074c01a08641cf0068429035c01a03541130068111072c01a21f41c700685dd06ec01a11541b7006849506ac01a3fc419f006a7dd05ac01a05a407b006807903fc01a03f4197006a6f1063c01aa6f4043006804105fc01a4034177006a37d05bc01a088416300699b9057c01aa244157006a7f5054c01a91a414b006851d051c01a44c413f006864d04ec01a194412f0068641049c01a1bc409b02698b1001c0060f4410b042961e1a79871042c69a1a59691036c01aa2499e207a40b363c94be1709985022c4d255e400b006800a02c808a55e40b3006800a0188666197955a5699502017956e04280da1a186ca53a9546483a6320ff8e7239d9cf23bb8ec23f18a26122848e02c817e0658c3e5a59596996959a29681fe9c2410b006800a0188666569805e476950204286f21b792a2483954655b83ce4f789fe09882ba06e815e416410b006800a018866656992a244991da197955a56b8d82017956e5518376565811a56188ca1a486ea09593de1db8109046e3aa2f989f658088e21d78b6a35a410b07694ea6319599027c01a09e831a10e801a02741076a3842e6a140f700684ed01bc06a01b40ab006a69202a86fe44c40ef038813d03ac01a3eb40df0409985031c0de03192d62329721036c01a01a800a022806a569805e55b957a01881ee55183fe185920e852408b018808a20640cb00681520328d5610f87b902cc7da01840af01897425b092e253f8272092805e29d814e57396ea0b1818a096818295f88ca23181fa1b99711029c14204d9072049408f006836900dc01a15c40230068572006802244c803202b841aab88036015813a02c830aa27403700880ae00c801a44c841a009a53e2bf83c600d83260da801a6bd80d500dc01a44caae2066841a00d8016a16814202984ce05b808e56a8c8a05e40af006802202b836902cc01a44c85aa02c40af006802244c803202b80e2015834204580b306c80ed02bc01a00882ce44c803202b82d66908d4e011974e4e995aa200814e4da83a102bc01a002844a1149dba1428d4e011998656a807e040822e0d2409300682d21128452679403b00684ea0734023024802200680ad008c01a0088c8a31e840a002816600682121038026005803600e8122a4187f2088886a614828e1208476112a151008c01a00c8092051840a00280b203a8026005803600e812204b8d4a088986e5d393a606281925a39972008810665280da07140b30068092051803200280ea352974e19e80b103ac01a07240b300681c605183f61a240af0208571026c66a569409300681dd023c36622387f21dc83f900cc03235a404f006800900cc01a00ca9660428bce2f6827e01389e2460856a34882261a086fa405404f0068032a5985720208bce2f68c7a0138092023801a079409300681f615c822634d8241023c01a10d827e15c810a14e808e93381d6345820a52c86fa1f98825023c01a07da9b215c404f006857207d8bf2a6c40330068be62f68032322804e348a3a6026913266e85724608d6e25c81d202388562a4408f0248749013cc8a00680322f98bce2f6804ea52913207d96d240087960e68cae089404f92680322f98bce2f686ea0f0a56e8b1808e02b804e05296d650892e65c586725d140af00681be035408f00688565d98369013c01a01397669028571013d43603785b500cc10a2f98bce2f6852a02ba49a31e8c8a0f080f6a54a3663d49766023821e))))) (q (q (ReplayFast.packedGroup 6 0x2258eb6004402732388a23ad817a9da80b6476a91e66182c60538a76060401b31f8c7a41ca8aa06d801a066804e9da8f360704017018800e0008022007800a00a83661afa5de8b7a3961e980b214a81aa25f89a62678c7e31e80260058c922da87bead0402b007800a0b69a5a01896da2ac80060038002008814200a812a05ca73634ea682242a94100ac1da47687aea3d807e113401f0038002056800200380620388172023800e038800201881720d0811602980131338199003c05a038800a00481261ad80ea001800e01680020188c82a3d801e03081faa4381ed007cc8231ca8b200740130038012a2c800a1ba818e001805a00080620ce8c72320801f9cb801ba47a76a476a8f6053801a133819201f996d006dd1274783ee74c4013002800e1ba818e001805a000806201e833a31c8c82a47a76a476a8f6081814e11c80f9003c01a003800a6d080121ba812d004c01a004800e001805a000884620a884a018a80a007805e026804d007cb9a130834a128a83600d401b003800a01680026d0806204980ce006862a18ba332041804d006c00e0028832004801e001805a0009b4220e801a0728082080401b9a58039004c0020169b42003800a004801a020812603a875a1588412001884a018a8ae2e68832033872aa198d9218b853a9588b5e24b822e0528c820a08f16172401b0498412016806214d80ce1594013003800a6d085620008412001805a211884a004823615482762d78cda242858224fa80225e897e1e18c723208baa20c83bd004c00e0029b4215880060168002211884a973a8ae20c812200482aa16086ea020800a158812e06e8c9201891da01a8c8204097460e983be0844013002834aa2786ba087a5ba32481a1003c05a000883a212802a9aea58694d913a09d400700080620888006016876630c8c82003801e011877e73b8d76278aa6a08f8041003c006321805a31c8c829078cfe30c8766018800a000800e69681d6a2b81b20d984ce027400f01882223398cd60018c823218c720168c321d9800a000800e00687521e3851a383936a0ef8012009816607e8031006c0620888ce608e400f907810e27d87a21ef802e94e4007000804a0068046015800607c804e002a33a003803d015c062000804a002a33a1ae804e003866a078832655b954617f95ad006c062000804a002875200686ba1db81e201380560c982fe043811a8ea80aa0e740570188002012800a00686ba1db804e1d481e20888ce605c836e085832601c83d631e80564a895464f782c27189c5211f9c71015c00a1ae81e2000810203485ce714401b000804a006804d012c366a2b814500fc002018804619a80f655195ae55b86ea17f9501006c002018801a00f834a061403f000801a05180620888ce2001800a0758c12105a86e06684ce3cdaaf6322a41d006c006000806219e8b9a012812a5b4816e04684cd001c06208880020138006a2b88322e6a76200383be0068ce600c807207383d63228c7a05088961339eaa7a883de6fe403354081025d1401b07f8046163866a540400f00280621d480bd001c04e002a33a018809205880061ad887206a400705180624da82fe25681861ba81e9000c0625d98006015803e00380021ba84128d580e61b5806e00282261ec801a054885e2f880322db9ab6191a3664708c1610582be004819ea0081a627f879e0ad8c8a0f9811e133ac220319d2d01bc00e678805600186ea003a35600f8342501806203b86d6039976603880320458542054a58632284ceb089d1e7459bca74d9d2a74c9d260288086100400f00f800601897661b5806e46483460d080e227b800e0168cce00c86ea2db9ab63bf815e065a36600483c6166808901bc03e1b580061ba800a089812d015c02a0e4809500fc03e0158b66a0ea97201d839a00f805600280061ec80ad015c03e0028006015806e02bc6ea065406f0158b6e8d9801600f800a4d58f4600197661918d3a9a0819e0d285821ba8151015c03e0028006018976600086ea0158392a5987f69d5817204b815602b817e0c7806b03791d9015c0061ba800a018809601d839a156838e04b80b22bba356108a4c60099af6a3d91da9daa91e6b8814e0ea9bd677483f6770403f0188006038817201680560d0806a1ba803e00186ea01880e205c805a015937e0d0806a00a806e16a80a68d581ae931830e749406f018815e158830d00fc0da0429925001c06e00180625d9803e01680ca00280760448c8621483362978139032c06203c803d01bc13200a87b20328006018a35667880561d6940616a806e5d9829695b80e60888c7e32281be03f9ab61f58136114a66e49b41377599d8675f9d8a7639d0e6f380860eb41330018096104800a0498636000814218c8a661ec87d24da80ca2a4800a05d800602587d201d806207981320e38222b05822a6b841332db8ce6a528131032c0620019766215812603aa35667887461d6862603888da23b9406032839a0888aee) (ReplayFast.packedGroup 2 0x3804a004801e00286be8b78d8e14a815631f8219005c1469da80b6a47a8f6062816ea1c80ba07340130058062007800a050800e000802200a80060068012009812a05ca7369738d3a9a0933e080890a1048a8e1da40279da80b6a3da91e03581f6062837e066401305080263228052)) (ReplayFast.packedGroup 1 0xe0008012007800a018804e077800600691da005866a696821e13d8065006c002)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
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
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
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
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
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
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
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
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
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
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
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
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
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
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1752:=zl 33 0 [32,35,37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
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
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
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
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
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
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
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
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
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
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3059:=zu 59 0 [58,63,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3289:=zl 63 0 [62,59,55,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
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
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3561:=zb 24 5 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3583:=zb 27 2 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3610:=zb 30 3 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3649:=zb 34 4 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3660:=zb 35 5 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3679:=zb 37 5 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3691:=zb 39 2 (by decide)
  have Z3694:=zb 39 4 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3737:=zb 44 2 (by decide)
  have Z3741:=zb 44 5 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3774:=zb 48 5 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3795:=zb 51 2 (by decide)
  have Z3797:=zb 51 3 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  intro h16 h62 h64 h78 h88 h92 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u87 := (R u120 (R u96 (R u88 (zu 23 1 [22,31,55] (by decide)) 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 (zu 23 1 [21,31,55] (by decide)) 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 (zu 23 1 [19,31,55] (by decide)) 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 (zu 23 1 [31,7,55] (by decide)) 88) 96) 120)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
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
  have good : Claims4 f s32735 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 53 0 (by decide)),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk1.1.1.1.1.2.1⟩,⟨Z1045,(zp true [11,14,62] [] 0 0 (by decide)),Z1045,Z1045⟩,⟨Z1949,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),Z1949,Z1949⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z189 u72 72),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),(R Z189 u72 72)⟩,⟨Z1318,(R (R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u84 84) u126 126),Z1318,Z1318⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [28,35,59] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2999,(zp false [3,39,54] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z463,(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z463⟩,⟨Z1490,(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),Z1490,Z1490⟩,⟨bk45.1.2.2.2.2.1,(zp false [5,29] [40] 1 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3339,(zp false [5,24,39] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [7,21,38] [] 0 0 (by decide)) u72 72) u86 86),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.2.1,(zp false [18,51] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3589,(zp false [6,29,51] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 1 (by decide)),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.2⟩,⟨Z1105,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z1105,Z1105⟩,⟨Z1987,(R (zp true [22,37,62] [] 0 0 (by decide)) u87 87),Z1987,Z1987⟩,⟨Z2807,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2807,Z2807⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,26] [32] 0 1 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1342,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z1342,Z1342⟩,⟨Z2204,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z2204,Z2204⟩,⟨(R u64 Z3059 64),(zp false [5,9,18] [] 0 0 (by decide)),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z509,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),Z509⟩,⟨Z1513,(zp true [14,25,62] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk109.2.1.1.2.1,(zp false [6,29] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3434,(zp false [5,29,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨(R u96 Z813 96),(R (zp true [7,26,35] [] 0 0 (by decide)) u72 72),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1779,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1779,Z1779⟩,⟨bk49.1.2.2.2.2.2,(zp false [20,53] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3641,(zp false [9,17,24] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [7,26] [32] 0 1 (by decide)) u72 72),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.2.1⟩,⟨Z1167,(zp true [11,28,62] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2028,(zp true [25,26,59] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R u120 (R u88 Z2879 88) 120),(zp false [3,18,39] [] 0 0 (by decide)),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z302,(R (zp true [21,37] [16] 1 0 (by decide)) u86 86),(zp false [18,29,51] [] 0 0 (by decide)),Z302⟩,⟨Z1381,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1381,Z1381⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z559,(R (R (R (zp true [7,13,19] [] 0 0 (by decide)) u72 72) u78 78) u84 84),(zp false [29,51,53] [] 0 0 (by decide)),Z559⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨bk45.2.1.2.1.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3488,(zp false [6,9,30] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨Z906,(R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u72 72) u126 126),Z906,Z906⟩,⟨Z1849,(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),Z1849,Z1849⟩,⟨bk49.2.1.1.2.2.2,(zp false [29,30] [46] 0 1 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3691,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,26] [32] 0 1 (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1301,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1301,Z1301⟩,⟨Z2062,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z2062,Z2062⟩,⟨(R Z2968 u62 62),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z357,(zp true [26,37] [32] 0 1 (by decide)),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z357⟩,⟨Z1423,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1423,Z1423⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,29] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z3260 u128 128),(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z618,(R (R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u72 72) u126 126),Z618,Z618⟩,⟨(R u96 Z1604 96),(R (R (zp true [19,22,59] [] 0 0 (by decide)) u84 84) u87 87),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2479,(zp false [17,29] [46] 0 1 (by decide)),Z2479,Z2479⟩,⟨Z3540,(zp false [6,18,54] [] 0 0 (by decide)),Z3540,Z3540⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1885,(R (zp true [21,37,62] [] 0 0 (by decide)) u86 86),Z1885,Z1885⟩,⟨Z2652,(zp false [53,54] [46] 0 1 (by decide)),Z2652,Z2652⟩,⟨Z3756,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 54 0 (by decide)),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.1⟩,⟨Z1068,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Z1068,Z1068⟩,⟨Z1962,(R (zp true [22,28,41] [] 0 0 (by decide)) u87 87),Z1962,Z1962⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,6,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(zp false [17,29,39] [] 0 0 (by decide)),(R (R Z193 u72 72) u84 84)⟩,⟨Z1322,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u86 86),Z1322,Z1322⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.2.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z475,(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),(zp false [24,29,57] [] 0 0 (by decide)),Z475⟩,⟨Z1497,(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),Z1497,Z1497⟩,⟨bk45.2.1.1.1.2.1,(zp false [5,33] [40] 1 0 (by decide)),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨Z3375,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u72 72) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1752,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1752,Z1752⟩,⟨bk113.1.1.2.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3595,(zp false [6,51,57] [] 0 0 (by decide)),Z3595,Z3595⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 62 1 (by decide)),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.2.1.2.2.1⟩,⟨Z1115,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z1115,Z1115⟩,⟨Z1991,(R (R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1991,Z1991⟩,⟨(R u120 Z2816 120),(zp false [3,17,18] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z262,(zp true [14,37] [32] 0 1 (by decide)),(zp false [18,20,53] [] 0 0 (by decide)),Z262⟩,⟨Z1352,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1352,Z1352⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3067,(zp false [5,9,29] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),bk43.1.1.1.1.1⟩,⟨Z1517,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1517,Z1517⟩,⟨bk109.1.2.2.1.1,(zp false [6,53] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3451,(zp false [5,30,54] [] 0 0 (by decide)),Z3451,Z3451⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1784,(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),Z1784,Z1784⟩,⟨bk113.1.2.2.1.2.1,(zp false [24,29] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3654,(zp false [9,17,57] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [7,41] [32] 0 1 (by decide)) u72 72),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk65.1.2.2.2.1.1⟩,⟨(R Z1172 u24 24),(zp true [11,35,47] [] 0 0 (by decide)),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2044,(zp true [25,35,37] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2893,(zp false [3,20,29] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z310,(R (R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u86 86) u126 126),(zp false [18,39,51] [] 0 0 (by decide)),Z310⟩,⟨Z1386,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1386,Z1386⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [7,13,37] [] 0 0 (by decide)) u72 72) u78 78),(zp false [29,53,57] [] 0 0 (by decide)),(R Z587 u16 16)⟩,⟨Z1585,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1585,Z1585⟩,⟨(R (R Z2381 u78 78) u126 126),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3495,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (zp true [7,38,62] [] 0 0 (by decide)) u72 72),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1858,(R (R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1858,Z1858⟩,⟨bk113.2.1.2.1.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3710,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z158,(zp true [11,37] [32] 0 1 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),Z158⟩,⟨Z1306,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1306,Z1306⟩,⟨Z2076,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z2076,Z2076⟩,⟨Z2975,(zp false [3,29,33] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R Z375 u16 16),(zp true [26,62] [32] 0 1 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),(R Z375 u16 16)⟩,⟨Z1433,(R (R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1433,Z1433⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,53] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u64 Z3270 64),(zp false [5,18,51] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u72 72) u84 84),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1611,(R (zp true [19,25,59] [] 0 0 (by decide)) u84 84),Z1611,Z1611⟩,⟨(R Z2485 u128 128),(zp false [17,53] [40] 1 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3559,(zp false [6,20,51] [] 0 0 (by decide)),Z3559,Z3559⟩⟩,⟨⟨Z991,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨Z1889,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z1889,Z1889⟩,⟨(R u120 Z2660 120),(zp false [3,5,17] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3761,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 57 1 (by decide)),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.2⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1975,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),Z1975,Z1975⟩,⟨Z2734,(zp false [3,9,39] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(zp false [17,29,57] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1326,(R (R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u86 86) u126 126),Z1326,Z1326⟩,⟨Z2176,(zp true [28,47,62] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.2.1.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z489,(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z489⟩,⟨Z1501,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1501,Z1501⟩,⟨bk45.1.2.1.2.1,(zp false [5,53] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3394,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),Z3394,Z3394⟩⟩,⟨⟨Z756,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u72 72) u87 87),Z756,Z756⟩,⟨Z1768,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1768,Z1768⟩,⟨Z2522,(zp false [20,29] [46] 0 1 (by decide)),Z2522,Z2522⟩,⟨Z3610,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z3610,Z3610⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 63 2 (by decide)),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.1⟩,⟨Z1159,(zp true [11,25,59] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1995,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),Z1995,Z1995⟩,⟨Z2827,(zp false [3,17,30] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z272,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z272⟩,⟨(R Z1356 u92 92),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk43.1.2.2.1.1,(zp true [37,59,62] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z3092,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z3092,Z3092⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u72 72) u87 87),(zp false [29,30,54] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1525,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1525,Z1525⟩,⟨bk109.2.1.2.1.1,(zp false [9,18] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3456,(zp false [5,33,54] [] 0 0 (by decide)),Z3456,Z3456⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,28,62] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [21,22,28] [] 0 0 (by decide)) u86 86) u87 87),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.1,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3672,(zp false [9,20,29] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [7,62] [32] 0 1 (by decide)) u72 72),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.1⟩,⟨Z1270,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1270,Z1270⟩,⟨Z2049,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z2049,Z2049⟩,⟨bk113.2.2.2.2.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z344,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(zp false [18,51,54] [] 0 0 (by decide)),Z344⟩,⟨(R Z1409 u92 92),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,9] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 Z3213 64),(zp false [5,17,29] [] 0 0 (by decide)),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u72 72) u78 78) u126 126),(zp false [33,51,57] [] 0 0 (by decide)),(R Z591 u16 16)⟩,⟨Z1589,(R (R (zp true [19,21,37] [] 0 0 (by decide)) u84 84) u86 86),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3503,(zp false [6,17,18] [] 0 0 (by decide)),Z3503,Z3503⟩⟩,⟨⟨(R Z934 u86 86),(R (zp true [7,47,62] [] 0 0 (by decide)) u72 72),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1873,(R (R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1873,Z1873⟩,⟨bk113.2.1.1.2.2.2,(zp false [30,39] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3716,(zp false [9,29,30] [] 0 0 (by decide)),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z162,(zp true [11,47] [16] 1 0 (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),Z162⟩,⟨Z1310,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1310,Z1310⟩,⟨(R u120 Z2081 120),(zp true [26,38,59] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2987,(zp false [3,29,54] [] 0 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨Z406,(zp true [28,47] [16] 1 0 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z406⟩,⟨(R Z1438 u32 32),(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3317,(zp false [5,20,29] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u72 72) u84 84),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u96 (R u88 Z1653 88) 96),(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨bk49.1.1.2.2.2.2,(zp false [18,20] [46] 0 1 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3569,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z3569,Z3569⟩⟩,⟨⟨Z998,(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),Z998,Z998⟩,⟨bk109.1.1.2.1.1,(R (zp true [21,59,62] [] 0 0 (by decide)) u86 86),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2668,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z2668,Z2668⟩,⟨Z3773,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 57 5 (by decide)),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.1.2.1.1⟩,⟨Z1101,(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),Z1101,Z1101⟩,⟨Z1982,(R (zp true [22,37,38] [] 0 0 (by decide)) u87 87),Z1982,Z1982⟩,⟨(R u120 Z2763 120),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [14,21] [16] 1 0 (by decide)) u86 86),(zp false [17,39,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1338,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z1338,Z1338⟩,⟨Z2200,(zp true [35,38,41] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨bk107.2.2.2.2.2.1,(zp false [5,6,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z505,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z505⟩,⟨Z1506,(zp true [14,25,38] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk109.1.2.2.2.2.1,(zp false [6,17] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3417,(zp false [5,29,39] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨Z775,(R (zp true [7,25,37] [] 0 0 (by decide)) u72 72),Z775,Z775⟩,⟨Z1774,(R (R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1774,Z1774⟩,⟨bk49.1.2.1.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3633,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [7,21] [16] 1 0 (by decide)) u72 72) u86 86),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.1.2⟩,⟨Z1163,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1163,Z1163⟩,⟨Z2018,(R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z2018,Z2018⟩,⟨(R u120 (R u88 Z2870 88) 120),(zp false [3,17,54] [] 0 0 (by decide)),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (zp true [19,41] [32] 0 1 (by decide)) u84 84),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1361,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1361,Z1361⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3102 u92 92),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,11,41] [] 0 0 (by decide)) u72 72),(zp false [29,33,54] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨(R (R Z1541 u32 32) u62 62),(zp true [14,35,62] [] 0 0 (by decide)),(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨bk45.2.2.1.1.1,(zp false [9,33] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3463,(zp false [5,51,57] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨Z894,(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),Z894,Z894⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u86 86) u87 87),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3682,(zp false [9,24,30] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [11,19] [32] 0 1 (by decide)) u84 84),(zp false [17,18,30] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1281,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1281,Z1281⟩,⟨Z2054,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z2054,Z2054⟩,⟨Z2946,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),(R (R Z350 u72 72) u87 87)⟩,⟨Z1416,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z1416,Z1416⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,24] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3248,(zp false [5,17,53] [] 0 0 (by decide)),Z3248,Z3248⟩⟩,⟨⟨(R Z614 u92 92),(R (zp true [7,14,28] [] 0 0 (by decide)) u72 72),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1594 u32 32),(R (R (zp true [19,22,35] [] 0 0 (by decide)) u84 84) u87 87),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,20] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3522,(zp false [6,17,30] [] 0 0 (by decide)),Z3522,Z3522⟩⟩,⟨⟨Z960,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1881,(R (R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1881,Z1881⟩,⟨Z2648,(zp false [51,53] [40] 1 0 (by decide)),Z2648,Z2648⟩,⟨Z3733,(zp false [9,39,57] [] 0 0 (by decide)),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z166,(zp true [11,62] [32] 0 1 (by decide)),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z166⟩,⟨Z1314,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),Z1314,Z1314⟩,⟨(R u120 Z2089 120),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R Z2994 u126 126),(zp false [3,30,54] [] 0 0 (by decide)),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [35,37] [32] 0 1 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨Z1468,(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),Z1468,Z1468⟩,⟨bk107.2.1.2.2.1.2,(zp false [5,18] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3322,(zp false [5,20,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [7,21,26] [] 0 0 (by decide)) u72 72) u86 86),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,⟨bk113.1.1.1.2.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3578,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z3578,Z3578⟩⟩,⟨⟨Z1005,(zp true [11,14,38] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨bk109.1.1.2.2.2.1,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,5,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3795,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 53 1 (by decide)),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk1.1.1.1.2.2.1⟩,⟨Z1063,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z1063,Z1063⟩,⟨Z1955,(R (zp true [22,28,35] [] 0 0 (by decide)) u87 87),Z1955,Z1955⟩,⟨bk113.2.2.1.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R (R Z190 u72 72) u84 84)⟩,⟨Z1319,(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u86 86) u87 87),Z1319,Z1319⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk43.2.2.2.2.1.2,(zp false [3,39,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z470,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z470⟩,⟨Z1492,(R (zp true [14,22,25] [] 0 0 (by decide)) u87 87),Z1492,Z1492⟩,⟨bk45.1.2.2.2.1,(zp false [5,29] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3357,(zp false [5,24,57] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z724,(R (R (zp true [7,21,59] [] 0 0 (by decide)) u72 72) u86 86),Z724,Z724⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.1.2.1,(zp false [18,53] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3591,(zp false [6,29,53] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 7 (by decide)),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.1⟩,⟨Z1112,(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),Z1112,Z1112⟩,⟨Z1988,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1988,Z1988⟩,⟨(R Z2809 u56 56),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z247,(zp true [14,28] [16] 1 0 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),Z247⟩,⟨Z1343,(R (R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u87 87) u126 126),Z1343,Z1343⟩,⟨Z2205,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z2205,Z2205⟩,⟨Z3061,(zp false [5,9,20] [] 0 0 (by decide)),Z3061,Z3061⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),(R Z510 u78 78)⟩,⟨Z1514,(zp true [14,26,28] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,30] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3436,(zp false [5,30,33] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨(R u96 Z822 96),(R (zp true [7,26,37] [] 0 0 (by decide)) u72 72),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1780,(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1780,Z1780⟩,⟨bk49.1.2.2.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3649,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [7,28] [32] 0 1 (by decide)) u72 72),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.2.2⟩,⟨Z1168,(zp true [11,35,37] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2032,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z2032,Z2032⟩,⟨(R u120 (R u88 Z2882 88) 120),(zp false [3,18,51] [] 0 0 (by decide)),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z305,(R (zp true [21,37] [32] 0 1 (by decide)) u86 86),(zp false [18,29,53] [] 0 0 (by decide)),Z305⟩,⟨Z1382,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1382,Z1382⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z565,(R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u72 72) u78 78) u87 87),(zp false [29,51,54] [] 0 0 (by decide)),Z565⟩,⟨Z1572,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1572,Z1572⟩,⟨bk109.2.2.1.1.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3489,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z3489,Z3489⟩⟩,⟨⟨Z907,(R (zp true [7,37,62] [] 0 0 (by decide)) u72 72),Z907,Z907⟩,⟨Z1850,(R (zp true [21,26,37] [] 0 0 (by decide)) u86 86),Z1850,Z1850⟩,⟨bk49.2.1.1.1.2.1,(zp false [29,33] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3694,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z3694,Z3694⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,28] [16] 1 0 (by decide)),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.2⟩,⟨Z1302,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1302,Z1302⟩,⟨Z2064,(zp true [26,28,62] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨Z2970,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),Z2970,Z2970⟩⟩,⟨⟨Z360,(zp true [26,47] [32] 0 1 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),Z360⟩,⟨Z1427,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1427,Z1427⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z3261 u128 128),(zp false [5,18,29] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,14,62] [] 0 0 (by decide)) u72 72),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u96 Z1605 96),(R (R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u84 84) u87 87) u126 126),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2482 u128 128),(zp false [17,30] [40] 1 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3553,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),Z3553,Z3553⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1886,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),Z1886,Z1886⟩,⟨(R Z2653 u56 56),(zp false [53,57] [40] 1 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3758,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 3 (by decide)),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.1⟩,⟨Z1088,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z1088,Z1088⟩,⟨Z1965,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1965,Z1965⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(zp false [17,29,51] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1323,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u86 86),Z1323,Z1323⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.1.1,(zp false [5,6,18] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z477,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),(zp false [24,53,57] [] 0 0 (by decide)),Z477⟩,⟨Z1498,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1498,Z1498⟩,⟨bk45.1.2.2.1.1,(zp false [5,39] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3388,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [7,22,35] [] 0 0 (by decide)) u72 72) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1754,(R (R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1754,Z1754⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3598,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z3598,Z3598⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 62 3 (by decide)),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.2.1.1.2.2⟩,⟨(R Z1116 u24 24),(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1992,(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),Z1992,Z1992⟩,⟨(R u120 Z2818 120),(zp false [3,17,20] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z263,(zp true [14,38] [16] 1 0 (by decide)),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z263⟩,⟨Z1353,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u64 Z3070 64),(zp false [5,9,30] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u72 72) u78 78),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),bk43.1.1.1.1.2.2⟩,⟨Z1518,(zp true [14,26,62] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,53] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3452,(zp false [5,30,57] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,28,37] [] 0 0 (by decide)) u72 72),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk43.1.1.2.1.2.2,(R (R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u84 84) u126 126),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.2,(zp false [24,33] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3656,(zp false [9,18,29] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [7,47] [32] 0 1 (by decide)) u72 72),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.2.1⟩,⟨(R Z1173 u24 24),(zp true [11,35,59] [] 0 0 (by decide)),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2046,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z2046,Z2046⟩,⟨bk49.2.2.2.1.1,(zp false [3,20,30] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z320,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),(zp false [18,39,53] [] 0 0 (by decide)),Z320⟩,⟨Z1397,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1397,Z1397⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,5] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [5,17,18] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [7,13,38] [] 0 0 (by decide)) u72 72) u78 78),(zp false [30,33,57] [] 0 0 (by decide)),(R Z588 u16 16)⟩,⟨Z1586,(R (R (R (zp true [19,21,22] [] 0 0 (by decide)) u84 84) u86 86) u87 87),Z1586,Z1586⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3496,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z3496,Z3496⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u72 72) u126 126),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1859,(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),Z1859,Z1859⟩,⟨bk113.2.1.2.1.1,(zp false [29,53] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3712,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z159,(zp true [11,38] [16] 1 0 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),Z159⟩,⟨Z1307,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨Z2077,(zp true [26,35,62] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z2976,(zp false [3,29,39] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(zp true [28,35] [32] 0 1 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1435 u32 32),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨bk43.2.2.1.1.1,(zp false [3,54] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(zp false [5,18,53] [] 0 0 (by decide)),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u72 72) u84 84),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1614,(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1614,Z1614⟩,⟨(R Z2486 u128 128),(zp false [17,53] [46] 0 1 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3560,(zp false [6,20,53] [] 0 0 (by decide)),Z3560,Z3560⟩⟩,⟨⟨Z992,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1890,(R (R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1890,Z1890⟩,⟨Z2662,(zp false [3,5,18] [] 0 0 (by decide)),Z2662,Z2662⟩,⟨Z3763,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 57 2 (by decide)),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.1⟩,⟨(R Z1093 u86 86),(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1976,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z1976,Z1976⟩,⟨(R (R Z2755 u56 56) u62 62),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),(zp false [17,30,51] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1327,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),Z1327,Z1327⟩,⟨Z2177,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z2177,Z2177⟩,⟨bk107.2.2.2.1.1,(zp false [5,6,30] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z495,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z495⟩,⟨Z1503,(zp true [14,25,26] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,54] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3395,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z3395,Z3395⟩⟩,⟨⟨Z772,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u72 72) u87 87),Z772,Z772⟩,⟨Z1769,(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),Z1769,Z1769⟩,⟨bk49.1.2.1.2.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3613,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [7,11] [32] 0 1 (by decide)) u72 72),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.2.2⟩,⟨Z1160,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1160,Z1160⟩,⟨Z1996,(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1996,Z1996⟩,⟨Z2830,(zp false [3,17,39] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (zp true [19,26] [16] 1 0 (by decide)) u84 84),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R Z1357 u92 92),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3099 u128 128),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,11,28] [] 0 0 (by decide)) u72 72),(zp false [29,33,39] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1527,(zp true [14,28,62] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨(R u109 Z2328 109),(zp false [9,20] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,(zp false [5,33,57] [] 0 0 (by decide)),Z3458,Z3458⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u86 86) u87 87),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3675,(zp false [9,20,57] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(zp false [17,18,20] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1275,(zp true [11,37,62] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z2050,(zp true [25,41,59] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,20,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u87 87) u126 126),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R (R Z347 u72 72) u87 87)⟩,⟨(R Z1410 u92 92),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 Z3218 64),(zp false [5,17,30] [] 0 0 (by decide)),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z593,(R (R (zp true [7,14,21] [] 0 0 (by decide)) u72 72) u86 86),(zp false [51,53,57] [] 0 0 (by decide)),Z593⟩,⟨Z1590,(R (R (R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u84 84) u86 86) u126 126),Z1590,Z1590⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3506,(zp false [6,17,20] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨Z936,(R (R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u72 72) u126 126),Z936,Z936⟩,⟨Z1875,(R (zp true [21,28,62] [] 0 0 (by decide)) u86 86),Z1875,Z1875⟩,⟨bk113.2.1.1.1.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3719,(zp false [9,29,53] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z163,(zp true [11,47] [32] 0 1 (by decide)),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z163⟩,⟨Z1311,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1311,Z1311⟩,⟨(R u120 Z2083 120),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2988,(zp false [3,30,33] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [28,47] [32] 0 1 (by decide)),(zp false [20,30,54] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨(R Z1439 u32 32),(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨bk107.2.1.2.1.1,(zp false [5,17] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3318,(zp false [5,20,30] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R Z665 u78 78),(R (R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u72 72) u84 84) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u96 Z1654 96),(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2505 49),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z999,(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),Z999,Z999⟩,⟨bk109.1.1.2.2.1,(R (R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u86 86) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 Z2671 120),(zp false [3,5,29] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3774,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 2 (by decide)),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.1⟩,⟨Z1102,(R (zp true [11,21,37] [] 0 0 (by decide)) u86 86),Z1102,Z1102⟩,⟨Z1984,(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),Z1984,Z1984⟩,⟨(R u120 Z2772 120),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),(zp false [17,51,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1339,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),Z1339,Z1339⟩,⟨Z2201,(zp true [35,38,59] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk107.2.2.1.2.2.1,(zp false [5,6,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [41,61] [32] 0 0 (by decide)) u62 62) u126 126),(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),(R Z506 u78 78)⟩,⟨Z1507,(zp true [14,25,47] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk109.1.2.2.2.1,(zp false [6,18] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3418,(zp false [5,29,51] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨Z776,(R (zp true [7,25,47] [] 0 0 (by decide)) u72 72),Z776,Z776⟩,⟨Z1775,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z1775,Z1775⟩,⟨bk49.1.2.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3635,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z3635,Z3635⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [7,21] [32] 0 1 (by decide)) u72 72) u86 86),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.2.1⟩,⟨Z1164,(zp true [11,26,62] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2020,(zp true [25,26,28] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u120 Z2872 120),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(zp false [18,29,30] [] 0 0 (by decide)),(R (R Z298 u78 78) u86 86)⟩,⟨Z1362,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1362,Z1362⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,11,47] [] 0 0 (by decide)) u72 72),(zp false [29,39,51] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨(R (R Z1542 u32 32) u62 62),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1542 u32 32) u62 62),(R (R Z1542 u32 32) u62 62)⟩,⟨bk45.2.1.2.2.2.2,(zp false [9,51] [40] 1 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3464,(zp false [5,53,57] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨Z895,(R (R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u72 72) u126 126),Z895,Z895⟩,⟨Z1833,(R (zp true [21,25,37] [] 0 0 (by decide)) u86 86),Z1833,Z1833⟩,⟨Z2574,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z2574,Z2574⟩,⟨Z3683,(zp false [9,24,39] [] 0 0 (by decide)),Z3683,Z3683⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [11,21] [16] 1 0 (by decide)) u86 86),(zp false [17,18,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1284,(zp true [11,41,62] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2056,(zp true [25,47,62] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z2949,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),Z2949,Z2949⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),(R (R Z351 u72 72) u87 87)⟩,⟨Z1417,(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),Z1417,Z1417⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3252,(zp false [5,17,54] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [7,14,35] [] 0 0 (by decide)) u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u96 Z1599 96),(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2435,(zp false [17,20] [46] 0 1 (by decide)),Z2435,Z2435⟩,⟨Z3524,(zp false [6,17,53] [] 0 0 (by decide)),Z3524,Z3524⟩⟩,⟨⟨Z962,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z962,Z962⟩,⟨Z1882,(R (zp true [21,37,38] [] 0 0 (by decide)) u86 86),Z1882,Z1882⟩,⟨(R Z2649 u56 56),(zp false [51,54] [46] 0 1 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3735,(zp false [9,53,57] [] 0 0 (by decide)),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z167,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z167⟩,⟨Z1315,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z1315,Z1315⟩,⟨(R u120 Z2092 120),(zp true [26,47,62] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R Z2995 u126 126),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [35,41] [32] 0 1 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1471,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z1471,Z1471⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,20] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3324,(zp false [5,20,53] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [7,21,28] [] 0 0 (by decide)) u72 72) u86 86),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.1.2.2,(zp false [18,33] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3581,(zp false [6,29,30] [] 0 0 (by decide)),Z3581,Z3581⟩⟩,⟨⟨Z1009,(zp true [11,14,41] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1939,(R (zp true [22,25,62] [] 0 0 (by decide)) u87 87),Z1939,Z1939⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,5,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3797,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 53 2 (by decide)),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.2⟩,⟨Z1065,(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),Z1065,Z1065⟩,⟨Z1956,(R (zp true [22,28,37] [] 0 0 (by decide)) u87 87),Z1956,Z1956⟩,⟨bk113.2.2.2.1.1,(zp false [3,6,30] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z191 u84 84),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(zp false [17,29,30] [] 0 0 (by decide)),(R Z191 u84 84)⟩,⟨Z1320,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u78 78) u86 86),Z1320,Z1320⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk43.2.2.2.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z471,(zp true [35,62] [32] 0 1 (by decide)),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z471⟩,⟨Z1493,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1493,Z1493⟩,⟨bk45.2.1.1.1.1,(zp false [5,30] [40] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3359,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u72 72) u86 86) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1731,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1731,Z1731⟩,⟨bk113.1.2.1.1.1,(zp false [18,53] [46] 0 1 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3593,(zp false [6,29,54] [] 0 0 (by decide)),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 62 0 (by decide)),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),(R u65 Z34 65)⟩,⟨Z1113,(R (R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1113,Z1113⟩,⟨Z1989,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1989,Z1989⟩,⟨(R Z2810 u56 56),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z258,(zp true [14,35] [16] 1 0 (by decide)),(zp false [18,20,30] [] 0 0 (by decide)),Z258⟩,⟨Z1350,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z1350,Z1350⟩,⟨Z2206,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z2206,Z2206⟩,⟨(R u64 Z3063 64),(zp false [5,9,24] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),(R Z511 u78 78)⟩,⟨Z1515,(zp true [14,26,35] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk109.2.1.1.1.2,(zp false [6,39] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3437,(zp false [5,30,39] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (zp true [7,26,47] [] 0 0 (by decide)) u72 72),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1781,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),Z1781,Z1781⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3652,(zp false [9,17,29] [] 0 0 (by decide)),Z3652,Z3652⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [7,35] [32] 0 1 (by decide)) u72 72),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.1⟩,⟨(R Z1169 u24 24),(zp true [11,35,38] [] 0 0 (by decide)),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2038,(zp true [25,26,62] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u120 (R u88 Z2885 88) 120),(zp false [3,18,53] [] 0 0 (by decide)),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z308,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),(zp false [18,29,54] [] 0 0 (by decide)),Z308⟩,⟨Z1383,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1383,Z1383⟩,⟨bk107.1.2.2.1.2.2,(zp true [47,59,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z579,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u72 72) u78 78),(zp false [29,51,57] [] 0 0 (by decide)),Z579⟩,⟨Z1583,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1583,Z1583⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3491,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z3491,Z3491⟩⟩,⟨⟨Z908,(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),Z908,Z908⟩,⟨Z1853,(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),Z1853,Z1853⟩,⟨bk113.2.1.2.1.2.2,(zp false [29,51] [40] 1 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3707,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z139,(zp true [11,35] [16] 1 0 (by decide)),(zp false [17,20,29] [] 0 0 (by decide)),Z139⟩,⟨Z1304,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Z1304,Z1304⟩,⟨Z2067,(zp true [26,35,37] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨(R Z2971 u62 62),(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z366,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),(zp false [20,29,33] [] 0 0 (by decide)),Z366⟩,⟨Z1428,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1428,Z1428⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,39] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z3262 u128 128),(zp false [5,18,30] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u72 72) u84 84) u87 87),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u96 Z1608 96),(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2483,(zp false [17,30] [46] 0 1 (by decide)),Z2483,Z2483⟩,⟨Z3555,(zp false [6,20,29] [] 0 0 (by decide)),Z3555,Z3555⟩⟩,⟨⟨(R Z986 u84 84),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1887,(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),Z1887,Z1887⟩,⟨(R Z2654 u56 56),(zp false [3,5,6] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3759,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 9 (by decide)),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.1⟩,⟨(R (R Z1089 u86 86) u87 87),(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1967,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z1967,Z1967⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(zp false [17,29,53] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1324,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u78 78) u86 86),Z1324,Z1324⟩,⟨Z2155,(zp true [28,47,59] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.2.2.1.2,(zp false [5,6,20] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z478,(zp true [37,62] [32] 0 1 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z478⟩,⟨Z1499,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1499,Z1499⟩,⟨bk45.1.2.1.2.2.2,(zp false [5,51] [40] 1 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3392,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z3392,Z3392⟩⟩,⟨⟨Z750,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u72 72) u87 87),Z750,Z750⟩,⟨Z1755,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z1755,Z1755⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3599,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z3599,Z3599⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 62 4 (by decide)),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.2.1.2.1.1⟩,⟨(R Z1119 u24 24),(R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1993,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1993,Z1993⟩,⟨(R u120 Z2819 120),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z267,(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z267⟩,⟨(R Z1354 u92 92),(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u64 Z3071 64),(zp false [5,9,39] [] 0 0 (by decide)),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,11,14] [] 0 0 (by decide)) u72 72),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),bk43.1.1.1.2.2.1⟩,⟨Z1519,(zp true [14,28,41] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.1.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3454,(zp false [5,33,39] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,28,59] [] 0 0 (by decide)) u72 72),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk43.1.1.2.2.2.2,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u86 86) u87 87),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.1.2.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3660,(zp false [9,20,24] [] 0 0 (by decide)),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z88,(R (R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u72 72) u126 126),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z88⟩,⟨Z1254,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1254,Z1254⟩,⟨Z2047,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z2047,Z2047⟩,⟨bk113.2.2.2.2.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z323,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),(zp false [18,39,54] [] 0 0 (by decide)),Z323⟩,⟨(R Z1407 u92 92),(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,5] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3153 u126 126),(zp false [5,17,20] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z589,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u72 72) u78 78),(zp false [30,51,57] [] 0 0 (by decide)),Z589⟩,⟨Z1587,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u84 84) u86 86),Z1587,Z1587⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3498,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z3498,Z3498⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (zp true [7,47,59] [] 0 0 (by decide)) u72 72),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1862,(R (zp true [21,28,37] [] 0 0 (by decide)) u86 86),Z1862,Z1862⟩,⟨bk113.2.1.1.2.1,(zp false [29,54] [46] 0 1 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3713,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z160,(zp true [11,38] [32] 0 1 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),Z160⟩,⟨Z1308,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1308,Z1308⟩,⟨(R u120 Z2078 120),(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2982,(zp false [3,29,51] [] 0 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(zp true [28,37] [32] 0 1 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1436 u32 32),(R (R (zp true [14,21,22] [] 0 0 (by decide)) u86 86) u87 87),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨bk107.2.1.2.1.2.2,(zp false [5,6] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),(zp false [5,18,54] [] 0 0 (by decide)),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u72 72) u84 84),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1617,(R (zp true [19,25,62] [] 0 0 (by decide)) u84 84),Z1617,Z1617⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,54] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3561,(zp false [6,24,54] [] 0 0 (by decide)),Z3561,Z3561⟩⟩,⟨⟨Z993,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨bk45.1.1.2.2.1,(R (R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2665 120),(zp false [3,5,20] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3764,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 57 3 (by decide)),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.2⟩,⟨(R Z1094 u87 87),(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1979,(R (R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1979,Z1979⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),(zp false [17,30,53] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1330,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1330,Z1330⟩,⟨Z2178,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2178,Z2178⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,6,33] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z500,(zp true [41,47] [32] 0 1 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z500⟩,⟨Z1504,(zp true [14,25,28] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨(R u45 Z2312 45),(zp false [5,57] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3399,(zp false [5,29,30] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨Z773,(R (R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u72 72) u87 87) u126 126),Z773,Z773⟩,⟨Z1770,(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1770,Z1770⟩,⟨bk49.1.2.2.1.1,(zp false [20,30] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3620,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zp true [7,13] [32] 0 1 (by decide)) u72 72) u78 78),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk1.1.2.2.2.1.1⟩,⟨Z1161,(zp true [11,26,35] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2006,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),Z2006,Z2006⟩,⟨(R Z2839 u87 87),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1359 u92 92),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,11,35] [] 0 0 (by decide)) u72 72),(zp false [29,33,51] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1536,(zp true [14,35,59] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨Z2329,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z2329,Z2329⟩,⟨Z3460,(zp false [5,39,53] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u86 86) u87 87),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3679,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z3679,Z3679⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [11,14] [16] 1 0 (by decide)),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.2⟩,⟨Z1276,(zp true [11,38,41] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z2051,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z2051,Z2051⟩,⟨bk113.2.2.2.2.2.2,(zp false [3,24,29] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z348 u72 72),(R (R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u87 87) u126 126),(zp false [20,24,57] [] 0 0 (by decide)),(R Z348 u72 72)⟩,⟨(R Z1411 u92 92),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2241 107),(zp false [3,20] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3220 64),(zp false [5,17,39] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z602,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u72 72) u87 87),Z602,Z602⟩,⟨Z1591,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3517,(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z941,(R (zp true [7,59,62] [] 0 0 (by decide)) u72 72),Z941,Z941⟩,⟨Z1878,(R (zp true [21,35,37] [] 0 0 (by decide)) u86 86),Z1878,Z1878⟩,⟨Z2626,(zp false [30,54] [46] 0 1 (by decide)),Z2626,Z2626⟩,⟨Z3721,(zp false [9,29,54] [] 0 0 (by decide)),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z164,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),(zp false [17,24,29] [] 0 0 (by decide)),Z164⟩,⟨Z1312,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1312,Z1312⟩,⟨Z2086,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z2086,Z2086⟩,⟨Z2992,(zp false [3,30,39] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨Z429,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),(zp false [20,39,53] [] 0 0 (by decide)),Z429⟩,⟨Z1466,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1466,Z1466⟩,⟨bk107.2.1.2.2.2.1,(zp false [5,17] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3320,(zp false [5,20,33] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z688,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u72 72) u84 84),Z688,Z688⟩,⟨(R u96 (R u88 Z1659 88) 96),(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),(R u96 (R u88 Z1659 88) 96),(R u96 (R u88 Z1659 88) 96)⟩,⟨bk113.1.1.1.2.1,(zp false [18,29] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3574,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),Z3574,Z3574⟩⟩,⟨⟨Z1003,(zp true [11,14,25] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨bk109.1.1.2.1.2,(R (zp true [22,25,26] [] 0 0 (by decide)) u87 87),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2678 u84 84),(zp false [3,5,30] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3793,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 8 (by decide)),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.1⟩,⟨Z1103,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z1103,Z1103⟩,⟨Z1985,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),Z1985,Z1985⟩,⟨(R (R Z2785 u86 86) u126 126),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(zp false [17,51,57] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1340,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1340,Z1340⟩,⟨Z2202,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z2202,Z2202⟩,⟨Z3047,(zp false [5,6,54] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),(R Z507 u78 78)⟩,⟨Z1509,(zp true [14,25,59] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk109.2.1.1.1.1,(zp false [6,20] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3432,(zp false [5,29,53] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R u96 Z809 96),(R (R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u72 72) u126 126),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1776,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1776,Z1776⟩,⟨bk49.1.2.2.1.2.2,(zp false [20,51] [46] 0 1 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3637,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3637,Z3637⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [7,22] [32] 0 1 (by decide)) u72 72) u87 87),(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.2.2⟩,⟨Z1165,(zp true [11,28,35] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z2021,(zp true [25,26,37] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u120 (R u88 Z2873 88) 120),(zp false [3,18,29] [] 0 0 (by decide)),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u84 84) u126 126),(zp false [18,29,33] [] 0 0 (by decide)),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1365,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1365,Z1365⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72),(zp false [29,39,53] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨(R (R Z1545 u32 32) u62 62),(zp true [14,37,62] [] 0 0 (by decide)),(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨bk45.2.1.2.2.1,(zp false [9,53] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3465,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Z3465,Z3465⟩⟩,⟨⟨Z904,(R (zp true [7,35,62] [] 0 0 (by decide)) u72 72),Z904,Z904⟩,⟨Z1837,(R (R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1837,Z1837⟩,⟨Z2575,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z2575,Z2575⟩,⟨Z3684,(zp false [9,24,53] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),(zp false [17,18,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1293,(zp true [11,47,59] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2058,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z2058,Z2058⟩,⟨Z2960,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z2960,Z2960⟩⟩,⟨⟨(R Z352 u87 87),(zp true [26,28] [16] 1 0 (by decide)),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R Z352 u87 87)⟩,⟨Z1421,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1421,Z1421⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3255,(zp false [5,17,57] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨(R Z616 u92 92),(R (zp true [7,14,47] [] 0 0 (by decide)) u72 72),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u96 Z1601 96),(R (R (zp true [19,22,41] [] 0 0 (by decide)) u84 84) u87 87),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2457 u16 16),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3531,(zp false [6,18,29] [] 0 0 (by decide)),Z3531,Z3531⟩⟩,⟨⟨Z982,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),Z982,Z982⟩,⟨Z1883,(R (zp true [21,37,47] [] 0 0 (by decide)) u86 86),Z1883,Z1883⟩,⟨(R Z2650 u56 56),(zp false [51,57] [40] 1 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3737,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z176,(R (R (zp true [13,21] [32] 0 1 (by decide)) u78 78) u86 86),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z176⟩,⟨Z1316,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z1316,Z1316⟩,⟨(R Z2097 u72 72),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2997 u126 126),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z459,(zp true [35,47] [32] 0 1 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z459⟩,⟨Z1477,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z1477,Z1477⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,24] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3326,(zp false [5,20,54] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [7,21,35] [] 0 0 (by decide)) u72 72) u86 86),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.1.1.2.1,(zp false [18,39] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3583,(zp false [6,29,33] [] 0 0 (by decide)),Z3583,Z3583⟩⟩,⟨⟨Z1042,(zp true [11,14,59] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1943,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1943,Z1943⟩,⟨bk49.2.2.1.2.1,(zp false [3,6,17] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3799,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 53 3 (by decide)),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),(R u1 Z18 1)⟩,⟨Z1067,(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),Z1067,Z1067⟩,⟨Z1959,(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),Z1959,Z1959⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(zp false [17,29,33] [] 0 0 (by decide)),(R (R Z192 u72 72) u84 84)⟩,⟨Z1321,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u86 86),Z1321,Z1321⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [28,37,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z472,(zp true [37,41] [32] 0 1 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z472⟩,⟨Z1494,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1494,Z1494⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,30] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3372,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [7,22,26] [] 0 0 (by decide)) u72 72) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1742,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1742,Z1742⟩,⟨bk113.1.1.2.2.2.2,(zp false [18,54] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3594,(zp false [6,30,57] [] 0 0 (by decide)),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,(m.conC 6 (by decide)),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z35⟩,⟨Z1114,(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),Z1114,Z1114⟩,⟨Z1990,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1990,Z1990⟩,⟨(R u120 Z2815 120),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z261,(zp true [14,35] [32] 0 1 (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),Z261⟩,⟨Z1351,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1351,Z1351⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R u64 Z3065 64),(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z512,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z512⟩,⟨Z1516,(zp true [14,26,59] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,51] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3439,(zp false [5,30,53] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u72 72) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1782,(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1782,Z1782⟩,⟨bk113.1.2.2.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3653,(zp false [9,17,39] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [7,37] [32] 0 1 (by decide)) u72 72),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.2.2⟩,⟨(R Z1170 u24 24),(zp true [11,35,41] [] 0 0 (by decide)),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2043,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z2043,Z2043⟩,⟨(R (R u120 Z2887 120) u128 128),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z309,(R (R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u86 86) u126 126),(zp false [18,30,39] [] 0 0 (by decide)),Z309⟩,⟨Z1385,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1385,Z1385⟩,⟨bk107.1.2.2.1.1,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [7,13,35] [] 0 0 (by decide)) u72 72) u78 78),(zp false [29,53,54] [] 0 0 (by decide)),(R Z586 u16 16)⟩,⟨Z1584,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1584,Z1584⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3493,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z3493,Z3493⟩⟩,⟨⟨Z929,(R (R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u72 72) u126 126),Z929,Z929⟩,⟨Z1856,(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),Z1856,Z1856⟩,⟨bk113.2.1.2.2.1,(zp false [29,51] [46] 0 1 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3708,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(zp true [11,35] [32] 0 1 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),Z141⟩,⟨Z1305,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z1305,Z1305⟩,⟨(R Z2072 u56 56),(zp true [26,35,38] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z2972 u62 62),(zp false [3,29,30] [] 0 0 (by decide)),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),(zp false [20,29,39] [] 0 0 (by decide)),(R (R Z374 u16 16) u24 24)⟩,⟨Z1429,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Z1429,Z1429⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,51] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3263,(zp false [5,18,39] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u72 72) u84 84),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1610,(R (zp true [19,25,47] [] 0 0 (by decide)) u84 84),Z1610,Z1610⟩,⟨(R Z2484 u128 128),(zp false [17,51] [46] 0 1 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3557,(zp false [6,20,39] [] 0 0 (by decide)),Z3557,Z3557⟩⟩,⟨⟨(R Z988 u87 87),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1888,(R (R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1888,Z1888⟩,⟨(R u120 Z2659 120),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3760,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 57 0 (by decide)),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.1⟩,⟨(R (R Z1090 u86 86) u87 87),(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1973,(R (R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1973,Z1973⟩,⟨Z2731,(zp false [3,9,30] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(zp false [17,29,54] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1325,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u78 78) u86 86),Z1325,Z1325⟩,⟨Z2175,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z2175,Z2175⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z483,(zp true [38,41] [32] 0 1 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z483⟩,⟨Z1500,(R (R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1500,Z1500⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,53] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3393,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z3393,Z3393⟩⟩,⟨⟨Z752,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u72 72) u87 87),Z752,Z752⟩,⟨Z1756,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1756,Z1756⟩,⟨(R u113 Z2521 113),(zp false [20,29] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3601,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z3601,Z3601⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 63 0 (by decide)),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.2.1.2.2.2⟩,⟨(R Z1121 u24 24),(zp true [11,25,41] [] 0 0 (by decide)),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1994,(R (R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1994,Z1994⟩,⟨(R u120 Z2821 120),(zp false [3,17,29] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z269,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z269⟩,⟨(R Z1355 u92 92),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3080,(zp false [5,9,57] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u72 72) u86 86),(zp false [29,30,53] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1524,(zp true [14,28,59] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk109.1.2.1.1.2,(zp false [6,57] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3455,(zp false [5,33,51] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u72 72) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1807,(R (R (zp true [21,22,26] [] 0 0 (by decide)) u86 86) u87 87),Z1807,Z1807⟩,⟨bk113.1.2.2.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3671,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u72 72) u126 126),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.2.2⟩,⟨Z1255,(zp true [11,35,62] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2048,(zp true [25,38,41] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z341,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(zp false [18,51,53] [] 0 0 (by decide)),Z341⟩,⟨(R Z1408 u92 92),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,6] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3211,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [7,13,59] [] 0 0 (by decide)) u72 72) u78 78),(zp false [30,53,57] [] 0 0 (by decide)),(R Z590 u16 16)⟩,⟨Z1588,(R (R (zp true [19,21,28] [] 0 0 (by decide)) u84 84) u86 86),Z1588,Z1588⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3500,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Z3500,Z3500⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u72 72) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1863,(R (zp true [21,28,38] [] 0 0 (by decide)) u86 86),Z1863,Z1863⟩,⟨bk113.2.1.1.1.2.2,(zp false [29,57] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3715,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z161,(zp true [11,41] [32] 0 1 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),Z161⟩,⟨Z1309,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1309,Z1309⟩,⟨Z2080,(zp true [26,37,62] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2986,(zp false [3,29,53] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(zp true [28,41] [32] 0 1 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),(R (R Z379 u16 16) u24 24)⟩,⟨Z1437,(R (zp true [14,21,25] [] 0 0 (by decide)) u86 86),Z1437,Z1437⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,9] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u72 72) u84 84),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1624 u87 87),(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨bk49.1.1.2.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3564,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z3564,Z3564⟩⟩,⟨⟨Z997,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z997,Z997⟩,⟨bk45.1.2.1.1.2.1,(R (R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u120 Z2666 120),(zp false [3,5,24] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3765,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 57 4 (by decide)),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.2⟩,⟨Z1100,(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),Z1100,Z1100⟩,⟨Z1981,(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),Z1981,Z1981⟩,⟨(R Z2757 u56 56),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(zp false [17,30,54] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1333,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z1333,Z1333⟩,⟨Z2197,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z2197,Z2197⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,6,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z501,(R (R (zp true [41,61] [16] 0 0 (by decide)) u62 62) u126 126),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z501⟩,⟨Z1505,(zp true [14,25,35] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3401,(zp false [5,29,33] [] 0 0 (by decide)),Z3401,Z3401⟩⟩,⟨⟨Z774,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u72 72) u87 87),Z774,Z774⟩,⟨Z1771,(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),Z1771,Z1771⟩,⟨bk49.1.2.1.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3632,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [7,14] [32] 0 1 (by decide)) u72 72),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.1⟩,⟨Z1162,(zp true [11,26,37] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2017,(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z2017,Z2017⟩,⟨(R u120 Z2869 120),(zp false [3,17,53] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),(R (R Z296 u72 72) u86 86)⟩,⟨Z1360,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1360,Z1360⟩,⟨(R u43 Z2225 43),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,11,37] [] 0 0 (by decide)) u72 72),(zp false [29,33,53] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨(R Z1540 u32 32),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,29] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3462,(zp false [5,51,53] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨Z883,(R (zp true [7,35,47] [] 0 0 (by decide)) u72 72),Z883,Z883⟩,⟨bk107.1.1.2.2.2.2,(R (R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u86 86) u87 87) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3680,(zp false [9,24,29] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [11,14] [32] 0 1 (by decide)),(zp false [17,18,29] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1278,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1278,Z1278⟩,⟨Z2053,(zp true [25,41,62] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2942,(zp false [3,24,39] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (zp true [25,61] [16] 0 0 (by decide)) u62 62) u126 126),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R (R Z349 u72 72) u87 87)⟩,⟨Z1415,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1415,Z1415⟩,⟨Z2242,(zp false [3,20] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨Z3237,(zp false [5,17,51] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R Z612 u92 92),(R (zp true [7,14,26] [] 0 0 (by decide)) u72 72),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1592,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u87 87),Z1592,Z1592⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,18] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3521,(zp false [6,17,29] [] 0 0 (by decide)),Z3521,Z3521⟩⟩,⟨⟨Z959,(R (R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u72 72) u126 126),Z959,Z959⟩,⟨Z1879,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z1879,Z1879⟩,⟨Z2628,(zp false [33,53] [40] 1 0 (by decide)),Z2628,Z2628⟩,⟨Z3724,(zp false [9,29,57] [] 0 0 (by decide)),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z165,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),(zp false [17,24,57] [] 0 0 (by decide)),Z165⟩,⟨Z1313,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1313,Z1313⟩,⟨(R u120 Z2087 120),(zp true [26,41,62] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R Z2993 u126 126),(zp false [3,30,51] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),(zp false [20,51,53] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1467,(R (zp true [14,21,37] [] 0 0 (by decide)) u86 86),Z1467,Z1467⟩,⟨bk107.2.1.2.2.2.2,(zp false [5,18] [40] 1 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3321,(zp false [5,20,39] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R (zp true [7,21,22] [] 0 0 (by decide)) u72 72) u86 86) u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 (R u88 Z1665 88) 96),(R (R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u96 (R u88 Z1665 88) 96),(R u96 (R u88 Z1665 88) 96)⟩,⟨bk113.1.1.1.2.2.1,(zp false [18,29] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3575,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),Z3575,Z3575⟩⟩,⟨⟨Z1004,(zp true [11,14,28] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [22,25,37] [] 0 0 (by decide)) u87 87),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2681,(zp false [3,5,39] [] 0 0 (by decide)),Z2681,Z2681⟩,⟨Z3794,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 0 (by decide)),(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.2⟩,⟨Z1104,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z1104,Z1104⟩,⟨Z1986,(R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1986,Z1986⟩,⟨Z2787,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [14,26] [16] 1 0 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1341,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z1341,Z1341⟩,⟨Z2203,(zp true [35,38,62] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3052,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R Z508 u78 78)⟩,⟨Z1510,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1510,Z1510⟩,⟨bk109.1.2.2.1.2,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3433,(zp false [5,29,54] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z810,(R (zp true [7,26,28] [] 0 0 (by decide)) u72 72),Z810,Z810⟩,⟨Z1778,(R (R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1778,Z1778⟩,⟨bk49.1.2.2.1.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3639,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z3639,Z3639⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [7,26] [16] 1 0 (by decide)) u72 72),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.1.1⟩,⟨Z1166,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1166,Z1166⟩,⟨Z2022,(zp true [25,26,47] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u120 (R u88 Z2876 88) 120),(zp false [3,18,30] [] 0 0 (by decide)),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z300,(R (R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u84 84) u126 126),(zp false [18,29,39] [] 0 0 (by decide)),Z300⟩,⟨Z1371,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨bk107.2.1.1.1.1,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3105,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z3105,Z3105⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u72 72) u126 126),(zp false [29,39,54] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨(R u96 Z1546 96),(zp true [14,38,59] [] 0 0 (by decide)),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,57] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3467,(R (zp false [6,9,27] [] 0 0 (by decide)) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z905,(R (zp true [7,37,59] [] 0 0 (by decide)) u72 72),Z905,Z905⟩,⟨Z1838,(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),Z1838,Z1838⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3688,(zp false [9,24,57] [] 0 0 (by decide)),Z3688,Z3688⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(zp false [17,18,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1296,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1296,Z1296⟩,⟨Z2060,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2060,Z2060⟩,⟨Z2962,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z354,(zp true [26,35] [32] 0 1 (by decide)),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z354⟩,⟨Z1422,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1422,Z1422⟩,⟨bk43.2.1.2.1.1,(zp false [3,29] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z3258 u128 128),(zp false [5,18,20] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z617 u92 92),(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u96 Z1602 96),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2476,(zp false [17,29] [40] 1 0 (by decide)),Z2476,Z2476⟩,⟨Z3536,(zp false [6,18,30] [] 0 0 (by decide)),Z3536,Z3536⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1884,(R (R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1884,Z1884⟩,⟨(R Z2651 u56 56),(zp false [53,54] [40] 1 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3741,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R (R Z188 u72 72) u84 84)⟩,⟨Z1317,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84),Z1317,Z1317⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2998 u126 126),(zp false [3,39,53] [] 0 0 (by decide)),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z460,(zp true [35,59] [16] 1 0 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z460⟩,⟨Z1489,(R (R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1489,Z1489⟩,⟨bk107.2.2.1.1.1,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3328,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z696,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u72 72) u86 86),Z696,Z696⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.1.2.2,(zp false [18,39] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3585,(zp false [6,29,39] [] 0 0 (by decide)),Z3585,Z3585⟩⟩,⟨⟨Z1044,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z1044,Z1044⟩,⟨Z1944,(R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1944,Z1944⟩,⟨bk113.2.2.1.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3800,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
