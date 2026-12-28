import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34111 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 220447) (lf 13081949796364) (lf 3589)) (node (lf 61174441) (lf 28505337940) (lf 61174441) (lf 61174441)) (node (lf 30789700229) (lf 8949634914874408) (lf 30789700229) (lf 30789700229)) (node (lf 27576901) (lf 13769697693760) (lf 27576901) (lf 27576901))) (node (node (lf 13766479907972) (lf 212309) (lf 7329778860313636) (lf 13766479907972)) (node (lf 32123999911) (lf 8948808133663768) (lf 32123999911) (lf 32123999911)) (node (lf 31864494795) (lf 7190829151060012) (lf 31864494795) (lf 31864494795)) (node (lf 121453) (lf 28364553770) (lf 121453) (lf 121453))) (node (node (lf 14588969297028) (lf 211867) (lf 9019454172193834) (lf 14588969297028)) (node (lf 16255308313) (lf 20433661976) (lf 16255308313) (lf 16255308313)) (node (lf 108179) (lf 14179598638126) (lf 108179) (lf 108179)) (node (lf 16807945813) (lf 17622165946428) (lf 16807945813) (lf 16807945813))) (node (node (lf 33311) (lf 53577292) (lf 8176268602279996) (lf 33311)) (node (lf 17062196767) (lf 7050089782607902) (lf 17062196767) (lf 17062196767)) (node (lf 113307) (lf 54059086) (lf 113307) (lf 113307)) (node (lf 34560925375) (lf 8175711867140104) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 99979) (lf 208171) (lf 17623358165004) (lf 99979)) (node (lf 8245948290520738) (lf 6132958833949720) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 14112034313) (lf 14041353328680) (lf 14112034313) (lf 14112034313)) (node (lf 60132005) (lf 15418964099136) (lf 60132005) (lf 60132005))) (node (node (lf 12336655) (lf 215393) (lf 8175440747327524) (lf 12336655)) (node (lf 91699) (lf 7893826718952472) (lf 91699) (lf 91699)) (node (lf 6020685853485730830) (lf 14179329154092) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 122479) (lf 31730751500) (lf 122479) (lf 122479))) (node (node (lf 6564361) (lf 13770107686936) (lf 9020278805920810) (lf 6564361)) (node (lf 8471737899) (lf 6133921711937566) (lf 8471737899) (lf 8471737899)) (node (lf 48729) (lf 17478134069294) (lf 48729) (lf 48729)) (node (lf 66973427) (lf 17624993693812) (lf 66973427) (lf 66973427))) (node (node (lf 10276865685341188) (lf 13425310200886) (lf 9023992073611324) (lf 10276865685341188)) (node (lf 34276212383) (lf 14040009054238) (lf 34276212383) (lf 34276212383)) (node (lf 32815693) (lf 63608) (lf 32815693) (lf 32815693)) (node (lf 17347441217) (lf 8388192490790920) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 51712645) (lf 198973) (lf 8316175283941390) (lf 51712645)) (node (lf 49633963) (lf 6415121007530008) (lf 49633963) (lf 49633963)) (node (lf 31329718981) (lf 17477328762920) (lf 31329718981) (lf 31329718981)) (node (lf 60657319) (lf 8951425916250184) (lf 60657319) (lf 60657319))) (node (node (lf 14179607584390) (lf 209261) (lf 9023164218658852) (lf 14179607584390)) (node (lf 8470687271) (lf 13214570020888) (lf 8470687271) (lf 8470687271)) (node (lf 13040393805) (lf 28499814446) (lf 13040393805) (lf 13040393805)) (node (lf 34288279215) (lf 17620549042212) (lf 34288279215) (lf 34288279215))) (node (node (lf 14868143221896) (lf 26213933086) (lf 8317829383233586) (lf 14868143221896)) (node (lf 8809175004832922) (lf 7189590321421342) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 114327) (lf 28502960186) (lf 114327) (lf 114327)) (node (lf 6777925770114281528) (lf 8313700577454088) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 5299825683971458054) (lf 13770118172736) (lf 8601230923323460) (lf 5299825683971458054)) (node (lf 17071677) (lf 17475986579486) (lf 17071677) (lf 17071677)) (node (lf 6345578553394901072) (lf 7895892329801782) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 67501248) (lf 11704333781004) (lf 67501248) (lf 67501248)))) (node (node (node (lf 52252295) (lf 206149) (lf 8601223675566094) (lf 52252295)) (node (lf 8468057615) (lf 7893139524179992) (lf 8468057615) (lf 8468057615)) (node (lf 61709003) (lf 45146156) (lf 61709003) (lf 61709003)) (node (lf 31333126312) (lf 15421648453716) (lf 31333126312) (lf 31333126312))) (node (node (lf 40708755) (lf 211321) (lf 7331290957248550) (lf 40708755)) (node (lf 6697699689188502) (lf 14176642702360) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 25469513) (lf 7894516866514990) (lf 25469513) (lf 25469513)) (node (lf 17343763025) (lf 17620550615082) (lf 17343763025) (lf 17343763025))) (node (node (lf 57768090) (lf 26217603116) (lf 8317005554812984) (lf 57768090)) (node (lf 25819444396) (lf 6556821374921758) (lf 25819444396) (lf 25819444396)) (node (lf 59093717) (lf 27701320776) (lf 59093717) (lf 59093717)) (node (lf 6849983639570143324) (lf 6907837511914504) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 14107824679) (lf 17481641819208) (lf 14107824679) (lf 14107824679)) (node (lf 17618139969720) (lf 27424495656) (lf 17618139969720) (lf 17618139969720)) (node (lf 117443) (lf 13768892387386) (lf 117443) (lf 117443)) (node (lf 206093) (lf 12667215434764) (lf 206093) (lf 206093))))) (node (node (node (node (lf 9735) (lf 204069) (lf 16243057784844) (lf 9735)) (node (lf 7931189803) (lf 30115950688) (lf 7931189803) (lf 7931189803)) (node (lf 8036632260609156) (lf 7894516061208616) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 30722629) (lf 14044572457024) (lf 30722629) (lf 30722629))) (node (node (lf 3938827) (lf 221525) (lf 6274522567693348) (lf 3938827)) (node (lf 32123997839) (lf 26883428376) (lf 32123997839) (lf 32123997839)) (node (lf 31867642573) (lf 13767010193452) (lf 31867642573) (lf 31867642573)) (node (lf 15195216429) (lf 15352396292104) (lf 15195216429) (lf 15195216429))) (node (node (lf 14433815) (lf 219519) (lf 9019866489057322) (lf 14433815)) (node (lf 10985779033821208) (lf 22590017566) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 6128983214411523140) (lf 14591914453038) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 13097123365570644) (lf 16795923703876) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 49689) (lf 55674452) (lf 8177093236006972) (lf 49689)) (node (lf 17062190623) (lf 7894514719031326) (lf 17062190623) (lf 17062190623)) (node (lf 128723) (lf 30120394836) (lf 128723) (lf 128723)) (node (lf 9024756340350174) (lf 7331424369671176) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 68101) (lf 202035) (lf 17624163474444) (lf 68101)) (node (lf 88621) (lf 6766277536267288) (lf 88621) (lf 88621)) (node (lf 14114132489) (lf 8951009304419368) (lf 14114132489) (lf 14114132489)) (node (lf 27577895) (lf 25802367040) (lf 27577895) (lf 27577895))) (node (node (lf 4866635143709463558) (lf 197987) (lf 6697971986495524) (lf 4866635143709463558)) (node (lf 25146779283) (lf 7049676660438040) (lf 25146779283) (lf 25146779283)) (node (lf 28105870991) (lf 23116963884) (lf 28105870991) (lf 28105870991)) (node (lf 17074804303) (lf 34418262028) (lf 17074804303) (lf 17074804303))) (node (node (lf 23360025) (lf 15419375140888) (lf 8319477576945706) (lf 23360025)) (node (lf 25685227187) (lf 7048715393062942) (lf 25685227187) (lf 25685227187)) (node (lf 60999) (lf 27428165686) (lf 60999) (lf 60999)) (node (lf 64868023) (lf 12937530972168) (lf 64868023) (lf 64868023))) (node (node (lf 10280714512909316) (lf 14594749278262) (lf 8177093504442430) (lf 10280714512909316)) (node (lf 34275686063) (lf 14177450105886) (lf 34275686063) (lf 34275686063)) (node (lf 58043085) (lf 7471893155181622) (lf 58043085) (lf 58043085)) (node (lf 17346916977) (lf 8389841758244872) (lf 17346916977) (lf 17346916977)))) (node (node (node (lf 13491068014725) (lf 201023) (lf 8175712672446478) (lf 13491068014725)) (node (lf 49633957) (lf 7470652178059288) (lf 49633957) (lf 49633957)) (node (lf 29180138121) (lf 7189592200469548) (lf 29180138121) (lf 29180138121)) (node (lf 16270021193) (lf 7895482965728332) (lf 16270021193) (lf 16270021193))) (node (node (lf 7689) (lf 211313) (lf 9023576535522340) (lf 7689)) (node (lf 25684176563) (lf 7261744967225368) (lf 25684176563) (lf 25684176563)) (node (lf 15187877449) (lf 45676590) (lf 15187877449) (lf 15187877449)) (node (lf 17486886575278) (lf 14526159816742) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 79507) (lf 17480961031198) (lf 6697974670850104) (lf 79507)) (node (lf 16794286651) (lf 24469072926) (lf 16794286651) (lf 16794286651)) (node (lf 8670640303869078) (lf 48822330) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 32831035) (lf 6625950216243208) (lf 32831035) (lf 32831035))) (node (node (lf 31052354215) (lf 15419385626688) (lf 8600957656027216) (lf 31052354215)) (node (lf 17331157561) (lf 23129511976) (lf 17331157561) (lf 17331157561)) (node (lf 17622443342040) (lf 15417622970422) (lf 17622443342040) (lf 17622443342040)) (node (lf 201607) (lf 13078728558604) (lf 201607) (lf 201607)))) (node (node (node (lf 19149321) (lf 216393) (lf 9018489146722324) (lf 19149321)) (node (lf 10633247847109646) (lf 8948670694709272) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 105037) (lf 7049404466883628) (lf 105037) (lf 105037)) (node (lf 28628523) (lf 28486725716) (lf 28628523) (lf 28628523))) (node (node (lf 7400970914441363) (lf 217465) (lf 9020140830095398) (lf 7400970914441363)) (node (lf 8668436978551958) (lf 7895888303269912) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 30253883085) (lf 7472854154121262) (lf 30253883085) (lf 30253883085)) (node (lf 12956660217206864) (lf 16383602121778) (lf 12956660217206864) (lf 12956660217206864))) (node (node (lf 16530959) (lf 51207214) (lf 8600954434801720) (lf 16530959)) (node (lf 8740697631) (lf 7471615056047134) (lf 8740697631) (lf 8740697631)) (node (lf 59093657) (lf 52490312) (lf 59093657) (lf 59093657)) (node (lf 6849983638762731580) (lf 9018899852973064) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 14103628297) (lf 15420585984076) (lf 14103628297) (lf 14103628297)) (node (lf 104131) (lf 44097576) (lf 104131) (lf 104131)) (node (lf 118467) (lf 7895892866672698) (lf 118467) (lf 118467)) (node (lf 211217) (lf 15965762901004) (lf 211217) (lf 211217))))) (node (node (node (node (lf 83589) (lf 200999) (lf 15968447265804) (lf 83589)) (node (lf 5372024290913567754) (lf 51181680) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 27041351) (lf 7261747114709032) (lf 27041351) (lf 27041351)) (node (lf 64344805) (lf 7473268886903872) (lf 64344805) (lf 64344805))) (node (node (lf 44899979) (lf 217431) (lf 7330053738222628) (lf 44899979)) (node (lf 50683561) (lf 30104666136) (lf 50683561) (lf 50683561)) (node (lf 16245767640260) (lf 7262022529488940) (lf 16245767640260) (lf 16245767640260)) (node (lf 6561611424266754092) (lf 28363475980) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 48050839) (lf 11841667356696) (lf 8175716430542890) (lf 48050839)) (node (lf 25952604825) (lf 7048440515153950) (lf 25952604825) (lf 25952604825)) (node (lf 32940337861) (lf 15416548180014) (lf 32940337861) (lf 32940337861)) (node (lf 64349396) (lf 16798746208360) (lf 64349396) (lf 64349396))) (node (node (lf 20003) (lf 99952) (lf 8319479992864828) (lf 20003)) (node (lf 25954186927) (lf 8950045889560606) (lf 25954186927) (lf 25954186927)) (node (lf 128667) (lf 34146942036) (lf 128667) (lf 128667)) (node (lf 8989227831901374) (lf 7331836686534664) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 5511685) (lf 219447) (lf 6696319766251534) (lf 5511685)) (node (lf 8199099917) (lf 7469964983286808) (lf 8199099917) (lf 8199099917)) (node (lf 31325523653) (lf 15415742873640) (lf 31325523653) (lf 31325523653)) (node (lf 62771943) (lf 17480549988416) (lf 62771943) (lf 62771943))) (node (node (lf 23529856647) (lf 199017) (lf 8386821859342372) (lf 23529856647)) (node (lf 12806297306258) (lf 12802255254552) (lf 12806297306258) (lf 12806297306258)) (node (lf 32132402831) (lf 17477865631788) (lf 32132402831) (lf 32132402831)) (node (lf 6597218146260130862) (lf 14522665423892) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 24870465161) (lf 17480959458328) (lf 9023439901874218) (lf 24870465161)) (node (lf 25684698795) (lf 11840985782302) (lf 25684698795) (lf 25684698795)) (node (lf 114393) (lf 47767606) (lf 114393) (lf 114393)) (node (lf 17345866297) (lf 17610473216008) (lf 17345866297) (lf 17345866297))) (node (node (lf 8033879178167428) (lf 13426116558906) (lf 9023167708319806) (lf 8033879178167428)) (node (lf 34275683999) (lf 14589768017950) (lf 34275683999) (lf 34275683999)) (node (lf 48719) (lf 8949636793922614) (lf 48719) (lf 48719)) (node (lf 17346912833) (lf 8601222870259720) (lf 17346912833) (lf 17346912833)))) (node (node (node (lf 37556871) (lf 213313) (lf 8175850111400974) (lf 37556871)) (node (lf 16243074880676) (lf 11565305712664) (lf 16243074880676) (lf 16243074880676)) (node (lf 8177095005538440) (lf 24472742956) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 6489413298765219880) (lf 8952251086848076) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 41485) (lf 218023) (lf 9018903879504934) (lf 41485)) (node (lf 25684176551) (lf 13764328984600) (lf 25684176551) (lf 25684176551)) (node (lf 29663823) (lf 7893829671742510) (lf 29663823) (lf 29663823)) (node (lf 17343766125) (lf 14525087119402) (lf 17343766125) (lf 17343766125))) (node (node (lf 41760395) (lf 13770111881256) (lf 8316455798995000) (lf 41760395)) (node (lf 11126791401141292) (lf 27421874206) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 31765077) (lf 27699223616) (lf 31765077) (lf 31765077)) (node (lf 66975419) (lf 8314800089090056) (lf 66975419) (lf 66975419))) (node (node (lf 8104385361822854) (lf 17480969944128) (lf 9023448223373416) (lf 8104385361822854)) (node (lf 50691773) (lf 6415535471877160) (lf 50691773) (lf 50691773)) (node (lf 54885) (lf 24460193846) (lf 54885) (lf 54885)) (node (lf 209815) (lf 17614231324684) (lf 209815) (lf 209815)))) (node (node (node (lf 22722974343) (lf 218445) (lf 8316176089247764) (lf 22722974343)) (node (lf 45962895) (lf 6767377047903256) (lf 45962895) (lf 45962895)) (node (lf 10891856397) (lf 8949360573836332) (lf 10891856397) (lf 10891856397)) (node (lf 62248651) (lf 17484844949600) (lf 62248651) (lf 62248651))) (node (node (lf 18977855382532) (lf 201607) (lf 8177090283216934) (lf 18977855382532)) (node (lf 8739122713) (lf 8951419473799192) (lf 8739122713) (lf 8739122713)) (node (lf 30119664844) (lf 8950597792862254) (lf 30119664844) (lf 30119664844)) (node (lf 30729779) (lf 16246164740152) (lf 30729779) (lf 30729779))) (node (node (lf 15277104901262) (lf 47793718) (lf 9023579219876920) (lf 15277104901262)) (node (lf 8740691487) (lf 12528183700510) (lf 8740691487) (lf 8740691487)) (node (lf 63069) (lf 28507678796) (lf 63069) (lf 63069)) (node (lf 6886012574028577854) (lf 7331012052807688) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 44387977) (lf 27431598156) (lf 44387977) (lf 44387977)) (node (lf 5840188786643076100) (lf 6556822717099048) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120483) (lf 15418158792762) (lf 120483) (lf 120483)) (node (lf 211225) (lf 16241715602444) (lf 211225) (lf 211225))))) (node (node (node (node (lf 83591) (lf 197931) (lf 16245742149644) (lf 83591)) (node (lf 31590275755) (lf 34142485624) (lf 31590275755) (lf 31590275755)) (node (lf 8106588688450694) (lf 13766476468264) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62245573) (lf 14594330372160) (lf 62245573) (lf 62245573))) (node (node (lf 13904191757451) (lf 215387) (lf 6626916047021092) (lf 13904191757451)) (node (lf 45701288) (lf 34131213336) (lf 45701288) (lf 45701288)) (node (lf 106063) (lf 14041890199596) (lf 106063) (lf 106063)) (node (lf 16317982808236) (lf 28369254412) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 48053911) (lf 13424765463576) (lf 8175853869497386) (lf 48053911)) (node (lf 13219017609368) (lf 11566107873310) (lf 13219017609368) (lf 13219017609368)) (node (lf 8600134121530564) (lf 23386447918) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 126583) (lf 16799286225004) (lf 126583) (lf 126583))) (node (node (lf 85667) (lf 83580) (lf 8390123615475772) (lf 85667)) (node (lf 25954184863) (lf 13765133242398) (lf 25954184863) (lf 25954184863)) (node (lf 25475661) (lf 34150087776) (lf 25475661) (lf 25475661)) (node (lf 17347443297) (lf 8598474091169800) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 18098693) (lf 207161) (lf 6626363338413070) (lf 18098693)) (node (lf 14645746213) (lf 10878110940184) (lf 14645746213) (lf 14645746213)) (node (lf 31325523593) (lf 22581141544) (lf 31325523593) (lf 31325523593)) (node (lf 64872167) (lf 14045648296008) (lf 64872167) (lf 64872167))) (node (node (lf 11978432910470) (lf 209257) (lf 8177090014781476) (lf 11978432910470)) (node (lf 8527424342803602) (lf 7190826466705432) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8389164252630158) (lf 25815449646) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32139746991) (lf 16246159497252) (lf 32139746991) (lf 32139746991))) (node (node (lf 12664958429320) (lf 13770109259806) (lf 8316180115779634) (lf 12664958429320)) (node (lf 25145726619) (lf 23395327006) (lf 25145726619) (lf 25145726619)) (node (lf 108231) (lf 25818595386) (lf 108231) (lf 108231)) (node (lf 6777925770117435480) (lf 8313288260590600) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 7394316839) (lf 15419384053818) (lf 9023992342046782) (lf 7394316839)) (node (lf 8950050334530718) (lf 15414401744926) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 114383) (lf 8950049110786102) (lf 114383) (lf 114383)) (node (lf 17345856065) (lf 11701380979724) (lf 17345856065) (lf 17345856065)))) (node (node (node (lf 39657095) (lf 198981) (lf 8319473818849294) (lf 39657095)) (node (lf 14910510631) (lf 6556133374842904) (lf 14910510631) (lf 14910510631)) (node (lf 104011) (lf 27425544236) (lf 104011) (lf 104011)) (node (lf 31333140680) (lf 17482160601164) (lf 31333140680) (lf 31333140680))) (node (node (lf 13380115) (lf 202101) (lf 8316178505166886) (lf 13380115)) (node (lf 33201942195) (lf 14039205845016) (lf 33201942195) (lf 33201942195)) (node (lf 15192072781) (lf 7260785847333934) (lf 15192072781) (lf 15192072781)) (node (lf 17343766097) (lf 15971283161130) (lf 17343766097) (lf 17343766097))) (node (node (lf 49624725) (lf 13426112888876) (lf 8175855748545592) (lf 49624725)) (node (lf 25953662637) (lf 41476126) (lf 25953662637) (lf 25953662637)) (node (lf 25473561) (lf 50393152) (lf 25473561) (lf 25473561)) (node (lf 17346914925) (lf 8174200038640648) (lf 17346914925) (lf 17346914925))) (node (node (lf 7661178405) (lf 26886332488) (lf 9023998516062316) (lf 7661178405)) (node (lf 50690745) (lf 24471694376) (lf 50690745) (lf 50690745)) (node (lf 6381115388755739682) (lf 7261199774810170) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 200969) (lf 15965226028044) (lf 200969) (lf 200969)))) (node (node (node (lf 27022135941) (lf 216399) (lf 9023436949084180) (lf 27022135941)) (node (lf 62742183) (lf 7893276963134488) (lf 62742183) (lf 62742183)) (node (lf 5984586550283113540) (lf 7260785578898476) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772907) (lf 32567408) (lf 62772907) (lf 62772907))) (node (node (lf 40184453) (lf 215421) (lf 9023439365003302) (lf 40184453)) (node (lf 16255315481) (lf 8952244107526168) (lf 16255315481) (lf 16255315481)) (node (lf 43603) (lf 14042159683630) (lf 43603) (lf 43603)) (node (lf 64874163) (lf 16246165788732) (lf 64874163) (lf 64874163))) (node (node (lf 7824008685366414) (lf 51216448) (lf 8316593774820412) (lf 7824008685366414)) (node (lf 8471211551) (lf 7894102402167838) (lf 8471211551) (lf 8471211551)) (node (lf 114397) (lf 53540940) (lf 114397) (lf 114397)) (node (lf 34560931575) (lf 9019861925654536) (lf 34560931575) (lf 34560931575))) (node (node (lf 61166245) (lf 27700031566) (lf 61166245) (lf 61166245)) (node (lf 30789702341) (lf 8949360036965416) (lf 30789702341) (lf 30789702341)) (node (lf 8530729332999330) (lf 17479744679994) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 220441) (lf 15967641956364) (lf 220441) (lf 220441)))))) (node (node (node (node (node (lf 5637) (lf 198949) (lf 13494268229644) (lf 5637)) (node (lf 61166217) (lf 28505339988) (lf 61166217) (lf 61166217)) (node (lf 8036632798268098) (lf 7050091124785192) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27576869) (lf 8950600208781376) (lf 27576869) (lf 27576869))) (node (node (lf 13766483841670) (lf 214357) (lf 8174203796737060) (lf 13766483841670)) (node (lf 25681548943) (lf 24467500056) (lf 25681548943) (lf 25681548943)) (node (lf 31863445189) (lf 7191378906877996) (lf 31863445189) (lf 31863445189)) (node (lf 16806894187) (lf 14522662278152) (lf 16806894187) (lf 16806894187))) (node (node (lf 77335) (lf 213375) (lf 6627329169190954) (lf 77335)) (node (lf 10981929802813464) (lf 17475181277208) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 109141) (lf 8951010109725742) (lf 109141) (lf 109141)) (node (lf 16808995413) (lf 16246166313022) (lf 16808995413) (lf 16808995413))) (node (node (lf 49695) (lf 54085198) (lf 8317006091683900) (lf 49695)) (node (lf 8470158879) (lf 7190827272011806) (lf 8470158879) (lf 8470158879)) (node (lf 114379) (lf 54063182) (lf 114379) (lf 114379)) (node (lf 34291445439) (lf 8316449356544008) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 83603) (lf 216367) (lf 16386939738124) (lf 83603)) (node (lf 8245123388097674) (lf 21246262296) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 14114132549) (lf 14041354377256) (lf 14114132549) (lf 14114132549)) (node (lf 8601235784829092) (lf 15418965147712) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 20725263) (lf 217441) (lf 8316178236731428) (lf 20725263)) (node (lf 10770410849977362) (lf 12527377345560) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 6020685853350202382) (lf 14179330202668) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17075330639) (lf 31733897228) (lf 17075330639) (lf 17075330639))) (node (node (lf 14955029) (lf 14044985595928) (lf 9020691122784298) (lf 14955029)) (node (lf 8202774059) (lf 23126890526) (lf 8202774059) (lf 8202774059)) (node (lf 45639) (lf 25012237366) (lf 45639) (lf 45639)) (node (lf 64874167) (lf 11288257239048) (lf 64874167) (lf 64874167))) (node (node (lf 10280714513697314) (lf 13426115510326) (lf 8317006360119358) (lf 10280714513697314)) (node (lf 25684700831) (lf 14040011151390) (lf 25684700831) (lf 25684700831)) (node (lf 59095765) (lf 66649208) (lf 59095765) (lf 59095765)) (node (lf 17347437153) (lf 8599298724896776) (lf 17347437153) (lf 17347437153)))) (node (node (node (lf 43330181) (lf 203069) (lf 8386544028643342) (lf 43330181)) (node (lf 62216875) (lf 6766964731039768) (lf 62216875) (lf 62216875)) (node (lf 29178038921) (lf 23398997036) (lf 29178038921) (lf 29178038921)) (node (lf 8671741968485542) (lf 15420035743816) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 3938825) (lf 197999) (lf 8390120394250276) (lf 3938825)) (node (lf 8470160935) (lf 13214572118040) (lf 8470160935) (lf 8470160935)) (node (lf 15187877453) (lf 30110433326) (lf 15187877453) (lf 15187877453)) (node (lf 17486886587598) (lf 17622159654948) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 14868143220872) (lf 26213937182) (lf 8319478650687538) (lf 14868143220872)) (node (lf 8809175004828826) (lf 7893277768440862) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 126663) (lf 30113579066) (lf 126663) (lf 126663)) (node (lf 6777925769845846072) (lf 5851894024521736) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 5299825684776764422) (lf 14044996081728) (lf 9023443391535172) (lf 5299825684776764422)) (node (lf 17071673) (lf 21238968350) (lf 17071673) (lf 17071673)) (node (lf 34553049809) (lf 14592989243446) (lf 34553049809) (lf 34553049809)) (node (lf 34560655552) (lf 12254091692044) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 6977933276680327) (lf 209221) (lf 9023436143777806) (lf 6977933276680327)) (node (lf 14914706983) (lf 11840180475928) (lf 14914706983) (lf 14914706983)) (node (lf 53843595) (lf 45150252) (lf 53843595) (lf 53843595)) (node (lf 31332602024) (lf 8952252160589908) (lf 31332602024) (lf 31332602024))) (node (node (lf 47000211) (lf 213369) (lf 8175715893671974) (lf 47000211)) (node (lf 8668436978558118) (lf 14176644799512) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 29663817) (lf 13217524908078) (lf 29663817) (lf 29663817)) (node (lf 6633810031209926736) (lf 17622161227818) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 29577262228) (lf 26217609260) (lf 8177092699136056) (lf 29577262228)) (node (lf 97855) (lf 6767927609027614) (lf 97855) (lf 97855)) (node (lf 56994505) (lf 28506630216) (lf 56994505) (lf 56994505)) (node (lf 6849983639570143292) (lf 7330049980126216) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 14103629321) (lf 14183643782220) (lf 14103629321) (lf 14103629321)) (node (lf 35395) (lf 27692932136) (lf 35395) (lf 35395)) (node (lf 117411) (lf 8950599403475002) (lf 117411) (lf 117411)) (node (lf 208141) (lf 12942094390284) (lf 208141) (lf 208141))))) (node (node (node (node (lf 69253) (lf 207141) (lf 16380497262604) (lf 69253)) (node (lf 5370334616419582986) (lf 30115952736) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8036632797480068) (lf 13216719601704) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 30722597) (lf 14044574554176) (lf 30722597) (lf 30722597))) (node (node (lf 11278859) (lf 210263) (lf 6485628801799204) (lf 11278859)) (node (lf 8386960790473870) (lf 27420301336) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 31867640517) (lf 13767012290604) (lf 31867640517) (lf 31867640517)) (node (lf 16805829165) (lf 15971274248200) (lf 16805829165) (lf 16805829165))) (node (node (lf 40185491) (lf 221567) (lf 6697972791801898) (lf 40185491)) (node (lf 25952612009) (lf 6415121812836382) (lf 25952612009) (lf 25952612009)) (node (lf 6128138514200037396) (lf 14591915501614) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 13097123769010260) (lf 17620557430852) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 25461273) (lf 58769443) (lf 8317830725410876) (lf 25461273)) (node (lf 5730834862954798110) (lf 13215375327262) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 108187) (lf 55631956) (lf 108187) (lf 108187)) (node (lf 9024756340341950) (lf 8175849306094600) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 3412485) (lf 205107) (lf 17624968783884) (lf 3412485)) (node (lf 8199099941) (lf 7047752515075096) (lf 8199099941) (lf 8199099941)) (node (lf 5912387943877872708) (lf 7895890450753576) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29150759) (lf 17480549982272) (lf 29150759) (lf 29150759))) (node (node (lf 23529856651) (lf 200035) (lf 7331290688813092) (lf 23529856651)) (node (lf 32664022707) (lf 7471889128649752) (lf 32664022707) (lf 32664022707)) (node (lf 32132931215) (lf 23118012460) (lf 32132931215) (lf 32132931215)) (node (lf 17074789935) (lf 14522663851022) (lf 17074789935) (lf 17074789935))) (node (node (lf 5047131659050690568) (lf 26212360216) (lf 8600952555753514) (lf 5047131659050690568)) (node (lf 25685227179) (lf 7189452882466846) (lf 25685227179) (lf 25685227179)) (node (lf 36375) (lf 27696602166) (lf 36375) (lf 36375)) (node (lf 17487962426550) (lf 14311925749768) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 30780246661) (lf 15419383005238) (lf 9021518440865854) (lf 30780246661)) (node (lf 34275686047) (lf 14177451154462) (lf 34275686047) (lf 34275686047)) (node (lf 113365) (lf 7894105623393334) (lf 113365) (lf 113365)) (node (lf 17346916961) (lf 8600947992350728) (lf 17346916961) (lf 17346916961)))) (node (node (node (lf 69127) (lf 205119) (lf 8316450161850382) (lf 69127)) (node (lf 62216869) (lf 7892864646271000) (lf 62216869) (lf 62216869)) (node (lf 31327621769) (lf 7893279647489068) (lf 31327621769) (lf 31327621769)) (node (lf 16270021161) (lf 14183622024268) (lf 16270021161) (lf 16270021161))) (node (node (lf 41487) (lf 213361) (lf 9023988852385828) (lf 41487)) (node (lf 24878343847) (lf 7472851201331224) (lf 24878343847) (lf 24878343847)) (node (lf 21274185) (lf 34136980526) (lf 21274185) (lf 21274185)) (node (lf 17486885526702) (lf 16246160021542) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 79499) (lf 44123688) (lf 6909080904955960) (lf 79499)) (node (lf 16793237037) (lf 25005945886) (lf 16793237037) (lf 16793237037)) (node (lf 111193) (lf 34140126266) (lf 111193) (lf 111193)) (node (lf 33355323) (lf 6696318960945160) (lf 33355323) (lf 33355323))) (node (node (lf 31052353159) (lf 26222846016) (lf 9023170124238928) (lf 31052353159)) (node (lf 33849913) (lf 7189454224644136) (lf 33849913) (lf 33849913)) (node (lf 17622443342032) (lf 8952248134058038) (lf 17622443342032) (lf 17622443342032)) (node (lf 203659) (lf 14315683858444) (lf 203659) (lf 203659)))) (node (node (node (lf 19157513) (lf 218441) (lf 6485626654315540) (lf 19157513)) (node (lf 10633247847107598) (lf 23393754136) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 14649955909) (lf 7190141956287532) (lf 14649955909) (lf 14649955909)) (node (lf 29152811) (lf 17483234342996) (lf 29152811) (lf 29152811))) (node (node (lf 76309) (lf 219513) (lf 8175853332626470) (lf 76309)) (node (lf 8668436843023510) (lf 14588959565848) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 30253883081) (lf 13767278628910) (lf 30253883081) (lf 30253883081)) (node (lf 12956660217204816) (lf 16795918985266) (lf 12956660217204816) (lf 12956660217204816))) (node (node (lf 5155429569463331854) (lf 13426113413166) (lf 9023166903013432) (lf 5155429569463331854)) (node (lf 17062723131) (lf 7893827524258846) (lf 17062723131) (lf 17062723131)) (node (lf 56988313) (lf 52492360) (lf 56988313) (lf 56988313)) (node (lf 130687) (lf 7330599735944200) (lf 130687) (lf 130687))) (node (node (lf 14107824649) (lf 15420594372684) (lf 14107824649) (lf 14107824649)) (node (lf 100933) (lf 44101672) (lf 100933) (lf 100933)) (node (lf 118435) (lf 14593522968634) (lf 118435) (lf 118435)) (node (lf 198933) (lf 16240641856524) (lf 198933) (lf 198933))))) (node (node (node (node (lf 99973) (lf 202023) (lf 16243326221324) (lf 99973)) (node (lf 5372024291182003210) (lf 34142485616) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 54366919) (lf 7472853348814888) (lf 54366919) (lf 54366919)) (node (lf 61196997) (lf 14182011411520) (lf 61196997) (lf 61196997))) (node (node (lf 53288587) (lf 218455) (lf 8174478674646052) (lf 53288587)) (node (lf 50682537) (lf 39903256) (lf 50682537) (lf 50682537)) (node (lf 16247379040970) (lf 7473128763594796) (lf 16247379040970) (lf 16247379040970)) (node (lf 31869737645) (lf 28364526604) (lf 31869737645) (lf 31869737645))) (node (node (lf 41758355) (lf 13423423281176) (lf 8316453919946794) (lf 41758355)) (node (lf 25818393768) (lf 7259546749259806) (lf 25818393768) (lf 25818393768)) (node (lf 29181184661) (lf 15416549228590) (lf 29181184661) (lf 29181184661)) (node (lf 32946899156) (lf 16386966215788) (lf 32946899156) (lf 32946899156))) (node (node (lf 22051) (lf 83576) (lf 8389848737566780) (lf 22051)) (node (lf 25954186911) (lf 7191377027829790) (lf 25954186911) (lf 25954186911)) (node (lf 8811378329097370) (lf 58777696) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 131713) (lf 8176261622958088) (lf 131713) (lf 131713)))) (node (node (node (lf 9705989) (lf 198969) (lf 6626088460504078) (lf 9705989)) (node (lf 14645746219) (lf 7892177451498520) (lf 14645746219) (lf 14645746219)) (node (lf 27030030985) (lf 15415743922216) (lf 27030030985) (lf 27030030985)) (node (lf 64869095) (lf 7262026287585352) (lf 64869095) (lf 64869095))) (node (node (lf 27824823943) (lf 201065) (lf 9020140561659940) (lf 27824823943)) (node (lf 16655125669538) (lf 12802256303128) (lf 16655125669538) (lf 16655125669538)) (node (lf 8389164252632262) (lf 17477865633836) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6597710727469374510) (lf 16246155302932) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 24870464137) (lf 42810398) (lf 9023577340828714) (lf 24870464137)) (node (lf 25684698779) (lf 11840987879454) (lf 25684698779) (lf 25684698779)) (node (lf 111303) (lf 47771702) (lf 111303) (lf 111303)) (node (lf 16271069753) (lf 6483700898339848) (lf 16271069753) (lf 16271069753))) (node (node (lf 15690632610948) (lf 13770116599866) (lf 8601230118017086) (lf 15690632610948)) (node (lf 34275679903) (lf 8951420279105566) (lf 34275679903) (lf 34275679903)) (node (lf 65119) (lf 7190830493237302) (lf 65119) (lf 65119)) (node (lf 17346904641) (lf 9023435338471432) (lf 17346904641) (lf 17346904641)))) (node (node (node (lf 39654023) (lf 215361) (lf 8598062579612686) (lf 39654023)) (node (lf 89647) (lf 8948395816800280) (lf 89647) (lf 89647)) (node (lf 8177644761352328) (lf 25009615916) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 6489131342348980264) (lf 27411931212) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 41481) (lf 219505) (lf 6627328632320038) (lf 41481)) (node (lf 24878337687) (lf 8950594840072216) (lf 24878337687) (lf 24878337687)) (node (lf 13040392777) (lf 12530330135598) (lf 13040392777) (lf 13040392777)) (node (lf 15195757137) (lf 14525355555882) (lf 15195757137) (lf 15195757137))) (node (node (lf 49102491) (lf 26216554536) (lf 8386824543696952) (lf 49102491)) (node (lf 11126791401141292) (lf 27690310686) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 23374361) (lf 28504533056) (lf 23374361) (lf 23374361)) (node (lf 65922747) (lf 5992768952880136) (lf 65922747) (lf 65922747))) (node (node (lf 8104935117636742) (lf 14045667956808) (lf 8601373194116200) (lf 8104935117636742)) (node (lf 34544647869) (lf 7893279110618152) (lf 34544647869) (lf 34544647869)) (node (lf 58981) (lf 17479207811126) (lf 58981) (lf 58981)) (node (lf 218023) (lf 11704602217484) (lf 218023) (lf 218023)))) (node (node (node (lf 27017941639) (lf 210255) (lf 9020138414176276) (lf 27017941639)) (node (lf 62742187) (lf 7048852026711064) (lf 62742187) (lf 62742187)) (node (lf 14651005453) (lf 6768204365984812) (lf 14651005453) (lf 14651005453)) (node (lf 62248619) (lf 30097338464) (lf 62248619) (lf 62248619))) (node (node (lf 18977856170500) (lf 211325) (lf 8317827772620838) (lf 18977856170500)) (node (lf 16257413687) (lf 15413593292824) (lf 16257413687) (lf 16257413687)) (node (lf 30119664840) (lf 7473129032030254) (lf 30119664840) (lf 30119664840)) (node (lf 64875251) (lf 16795920558136) (lf 64875251) (lf 64875251))) (node (node (lf 15281266963606) (lf 48842298) (lf 9023991536740408) (lf 15281266963606)) (node (lf 17062723119) (lf 8949358694788126) (lf 17062723119) (lf 17062723119)) (node (lf 63051) (lf 30118297676) (lf 63051) (lf 63051)) (node (lf 6886012574026480702) (lf 8175436989231112) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 61166247) (lf 17482178690124) (lf 61166247) (lf 61166247)) (node (lf 5840189336398889988) (lf 6767928951204904) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124611) (lf 15418159841338) (lf 124611) (lf 124611)) (node (lf 214297) (lf 17616110380044) (lf 214297) (lf 214297))))) (node (node (node (node (lf 99975) (lf 199979) (lf 17620136927244) (lf 99975)) (node (lf 25144678027) (lf 34142485628) (lf 25144678027) (lf 25144678027)) (node (lf 102985) (lf 8950596987555880) (lf 102985) (lf 102985)) (node (lf 62245541) (lf 14594331420736) (lf 62245541) (lf 62245541))) (node (node (lf 20208141) (lf 207763) (lf 8315765919867940) (lf 20208141)) (node (lf 50420908) (lf 7049401782529048) (lf 50420908) (lf 50420908)) (node (lf 6020685853485732934) (lf 14041891248172) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 31871047852) (lf 29979867148) (lf 31871047852) (lf 31871047852))) (node (node (lf 48049799) (lf 13425302336536) (lf 8316591358901290) (lf 48049799)) (node (lf 25818386584) (lf 11566109970462) (lf 25818386584) (lf 25818386584)) (node (lf 7755433910044820) (lf 17478134063150) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33354359) (lf 17623916806252) (lf 33354359) (lf 33354359))) (node (node (lf 87715) (lf 99964) (lf 8601229849581628) (lf 87715)) (node (lf 34276212407) (lf 13765134290974) (lf 34276212407) (lf 34276212407)) (node (lf 32817757) (lf 61552) (lf 32817757) (lf 32817757)) (node (lf 17347443265) (lf 9020686559381512) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 18106885) (lf 210235) (lf 8386131711779854) (lf 18106885)) (node (lf 14641547789) (lf 8947708622027800) (lf 14641547789) (lf 14641547789)) (node (lf 29180138181) (lf 17477328756776) (lf 29180138181) (lf 29180138181)) (node (lf 62770887) (lf 14045649344584) (lf 62770887) (lf 62770887))) (node (node (lf 14177456166022) (lf 199021) (lf 8317827504185380) (lf 14177456166022)) (node (lf 93751) (lf 7261195211407384) (lf 93751) (lf 93751)) (node (lf 8389164117101710) (lf 26889195566) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288291535) (lf 16247770109988) (lf 34288291535) (lf 34288291535))) (node (node (lf 14863981684872) (lf 14044987168798) (lf 8316454993688626) (lf 14863981684872)) (node (lf 33737762475) (lf 6415534129699870) (lf 33737762475) (lf 33737762475)) (node (lf 126675) (lf 26892341306) (lf 126675) (lf 126675)) (node (lf 6777925770117435448) (lf 5991532002289672) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 5298136284355380230) (lf 26221273146) (lf 8177094309748804) (lf 5298136284355380230)) (node (lf 8949980942916766) (lf 8952244912832542) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 130783) (lf 7895342573983798) (lf 130783) (lf 130783)) (node (lf 17343758913) (lf 12938336279564) (lf 17343758913) (lf 17343758913)))) (node (node (node (lf 43851399) (lf 200005) (lf 8389842563551246) (lf 43851399)) (node (lf 8468059663) (lf 6767239608948760) (lf 8468059663) (lf 8468059663)) (node (lf 20748875) (lf 27693980716) (lf 20748875) (lf 20748875)) (node (lf 31333140648) (lf 15420841050190) (lf 31333140648) (lf 31333140648))) (node (node (lf 13381139) (lf 205173) (lf 8597653483974694) (lf 13381139)) (node (lf 24608853655) (lf 14039206893592) (lf 24608853655) (lf 24608853655)) (node (lf 25469517) (lf 7471892081439790) (lf 25469517) (lf 25469517)) (node (lf 17343765097) (lf 16246161070122) (lf 17343765097) (lf 17343765097))) (node (node (lf 49362068) (lf 14041878648867) (lf 8316593237949496) (lf 49362068)) (node (lf 50690747) (lf 41480222) (lf 50690747) (lf 50690747)) (node (lf 31765065) (lf 50395200) (lf 31765065) (lf 31765065)) (node (lf 17346914877) (lf 8314937528044552) (lf 17346914877) (lf 17346914877))) (node (node (lf 5513169417) (lf 26894721096) (lf 9023998784497774) (lf 5513169417)) (node (lf 34544646841) (lf 25008567336) (lf 34544646841) (lf 34544646841)) (node (lf 118501) (lf 7472306008916026) (lf 118501) (lf 118501)) (node (lf 208137) (lf 16240104983564) (lf 208137) (lf 208137)))) (node (node (node (lf 27022144137) (lf 218447) (lf 5992772710976548) (lf 27022144137)) (node (lf 50159247) (lf 11977619430424) (lf 50159247) (lf 50159247)) (node (lf 5984586550283113484) (lf 12804937511980) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 65918635) (lf 34124394608) (lf 65918635) (lf 65918635))) (node (node (lf 55915157) (lf 217469) (lf 9023989120821286) (lf 55915157)) (node (lf 8739115545) (lf 20432609304) (lf 8739115545) (lf 8739115545)) (node (lf 109267) (lf 8950872670771246) (lf 109267) (lf 109267)) (node (lf 65922739) (lf 16247776401468) (lf 65922739) (lf 65922739))) (node (node (lf 15897) (lf 52512328) (lf 8386962519522364) (lf 15897)) (node (lf 17062196791) (lf 12803060560926) (lf 17062196791) (lf 17062196791)) (node (lf 113363) (lf 34144844876) (lf 113363) (lf 113363)) (node (lf 34560931567) (lf 6697968228399112) (lf 34560931567) (lf 34560931567))) (node (node (lf 31321313957) (lf 27700033614) (lf 31321313957) (lf 31321313957)) (node (lf 28641168005) (lf 7471891276133416) (lf 28641168005) (lf 28641168005)) (node (lf 117349) (lf 7191381591232576) (lf 117349) (lf 117349)) (node (lf 210207) (lf 16242520911884) (lf 210207) (lf 210207)))))) (node (node (node (node (node (lf 9733) (lf 199973) (lf 14318905096204) (lf 9733)) (node (lf 8175441434724488) (lf 17483252431956) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 7473132551373956) (lf 7190828614189096) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 28625477) (lf 7473131447949376) (lf 28625477) (lf 28625477))) (node (node (lf 13766483841668) (lf 217429) (lf 8314941286140964) (lf 13766483841668)) (node (lf 32123999887) (lf 25004373016) (lf 32123999887) (lf 32123999887)) (node (lf 29717011141) (lf 7261747651579948) (lf 29717011141) (lf 29717011141)) (node (lf 16806894157) (lf 14525078206472) (lf 16806894157) (lf 16806894157))) (node (node (lf 8139287) (lf 215423) (lf 8175441552633898) (lf 8139287)) (node (lf 10985779033828392) (lf 17475181279256) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 15726848581) (lf 7895891256059950) (lf 15726848581) (lf 15726848581)) (node (lf 13097123769017444) (lf 15971289976900) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 25461279) (lf 54101582) (lf 8598481070491708) (lf 25461279)) (node (lf 17062194735) (lf 7261196016713758) (lf 17062194735) (lf 17062194735)) (node (lf 114331) (lf 54065230) (lf 114331) (lf 114331)) (node (lf 34291441343) (lf 8386818101245960) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 99987) (lf 197939) (lf 16799258171404) (lf 99987)) (node (lf 8245948021818506) (lf 6414433812757528) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 10890807817) (lf 8950871865464872) (lf 10890807817) (lf 10890807817)) (node (lf 118375) (lf 8952249476235328) (lf 118375) (lf 118375))) (node (node (lf 20733455) (lf 218465) (lf 8597653215539236) (lf 20733455)) (node (lf 10774259678340642) (lf 12527378394136) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 28105873039) (lf 8951009841290284) (lf 28105873039) (lf 28105873039)) (node (lf 17075330607) (lf 32804497420) (lf 17075330607) (lf 17075330607))) (node (node (lf 7656974857) (lf 14182424550424) (lf 8317828309491754) (lf 7656974857)) (node (lf 8471209515) (lf 6556134180149278) (lf 8471209515) (lf 8471209515)) (node (lf 61017) (lf 25817546806) (lf 61017) (lf 61017)) (node (lf 66973415) (lf 11700575672328) (lf 66973415) (lf 66973415))) (node (node (lf 5263725831013024772) (lf 13770115551286) (lf 8598481338927166) (lf 5263725831013024772)) (node (lf 34275686071) (lf 14040012199966) (lf 34275686071) (lf 34275686071)) (node (lf 59095757) (lf 66649212) (lf 59095757) (lf 59095757)) (node (lf 17347437121) (lf 9021511193108488) (lf 17347437121) (lf 17347437121)))) (node (node (node (lf 51718789) (lf 205117) (lf 6697969033705486) (lf 51718789)) (node (lf 31855040165) (lf 7048439709847576) (lf 31855040165) (lf 31855040165)) (node (lf 31325522569) (lf 6556273498151980) (lf 31325522569) (lf 31325522569)) (node (lf 119401) (lf 26876108872) (lf 119401) (lf 119401))) (node (node (lf 7693) (lf 205711) (lf 8601226628356132) (lf 7693)) (node (lf 5588619561984091158) (lf 13214573166616) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 21274189) (lf 45670446) (lf 21274189) (lf 21274189)) (node (lf 17486886587566) (lf 14522670142502) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 15482395) (lf 21918971934) (lf 8600953629495346) (lf 15482395)) (node (lf 8809037429298330) (lf 11978426833950) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 102039) (lf 48816186) (lf 102039) (lf 102039)) (node (lf 128635) (lf 5992631513925640) (lf 128635) (lf 128635))) (node (node (lf 24607806119) (lf 14594751899712) (lf 9023993147353156) (lf 24607806119)) (node (lf 17331158585) (lf 17475986583582) (lf 17331158585) (lf 17331158585)) (node (lf 9022690991124688) (lf 15417619824694) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 67485888) (lf 12666410125324) (lf 67485888) (lf 67485888)))) (node (node (node (lf 70153) (lf 213321) (lf 8601361114520590) (lf 70153)) (node (lf 14910508559) (lf 11840182573080) (lf 14910508559) (lf 14910508559)) (node (lf 54367883) (lf 45152300) (lf 54367883) (lf 54367883)) (node (lf 120427) (lf 28486721620) (lf 120427) (lf 120427))) (node (node (lf 47001235) (lf 214393) (lf 8316453383075878) (lf 47001235)) (node (lf 8668436978558102) (lf 14176645848088) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 29672017) (lf 13217525956654) (lf 29672017) (lf 29672017)) (node (lf 12956660217206888) (lf 14526162962482) (lf 12956660217206888) (lf 12956660217206888))) (node (node (lf 57768084) (lf 17477875334188) (lf 8319479455993912) (lf 57768084)) (node (lf 8740697655) (lf 7049402587835422) (lf 8740697655) (lf 8740697655)) (node (lf 56994457) (lf 30117249096) (lf 56994457) (lf 56994457)) (node (lf 6849983639570135100) (lf 8174474916549640) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 7661177353) (lf 14595952257100) (lf 7661177353) (lf 7661177353)) (node (lf 101059) (lf 28498241576) (lf 101059) (lf 101059)) (node (lf 120551) (lf 7473130642643002) (lf 120551) (lf 120551)) (node (lf 197903) (lf 13079533868044) (lf 197903) (lf 197903))))) (node (node (node (node (lf 71301) (lf 208165) (lf 16792815695884) (lf 71301)) (node (lf 5372024291182269986) (lf 17484863044704) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 101959) (lf 13216720650280) (lf 101959) (lf 101959)) (node (lf 26511909) (lf 14044575602752) (lf 26511909) (lf 26511909))) (node (node (lf 11279883) (lf 213335) (lf 6626366291203108) (lf 11279883)) (node (lf 45963945) (lf 27688737816) (lf 45963945) (lf 45963945)) (node (lf 8318658068976836) (lf 13767013339180) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 6561611630829422636) (lf 28358748172) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 41759383) (lf 13421544225816) (lf 6909079025907754) (lf 41759383)) (node (lf 25952611993) (lf 6555859302240286) (lf 25952611993) (lf 25952611993)) (node (lf 6128983214411523092) (lf 8951422426589230) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32946899156) (lf 16248990390376) (lf 32946899156) (lf 32946899156))) (node (node (lf 49729) (lf 58803808) (lf 8388199470112828) (lf 49729)) (node (lf 5733016363415923758) (lf 13215377424414) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 128715) (lf 55636052) (lf 128715) (lf 128715)) (node (lf 9024756338244798) (lf 8316586795498504) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 9703941) (lf 208179) (lf 5992632319232014) (lf 9703941)) (node (lf 6051088909) (lf 7188490004479000) (lf 6051088909) (lf 6051088909)) (node (lf 5912387943877872648) (lf 14591109146664) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31247911) (lf 25802371136) (lf 31247911) (lf 31247911))) (node (node (lf 27824823947) (lf 207203) (lf 8175715625236516) (lf 27824823947)) (node (lf 32662972051) (lf 7894101596861464) (lf 32662972051) (lf 32662972051)) (node (lf 27836386959) (lf 17477865627692) (lf 27836386959) (lf 27836386959)) (node (lf 6597710796861000782) (lf 14525079779342) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 20574972553) (lf 26212364312) (lf 9023165023965226) (lf 20574972553)) (node (lf 25416263339) (lf 7259821627168798) (lf 25416263339) (lf 25416263339)) (node (lf 6165082517612825622) (lf 28501911606) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 16271600185) (lf 15961199482888) (lf 16271600185) (lf 16271600185))) (node (node (lf 11842341913732) (lf 24470413366) (lf 8319480261300286) (lf 11842341913732)) (node (lf 25683648159) (lf 7895889108576286) (lf 25683648159) (lf 25683648159)) (node (lf 113357) (lf 12806279689270) (lf 113357) (lf 113357)) (node (lf 17346916929) (lf 9023160460562440) (lf 17346916929) (lf 17346916929)))) (node (node (node (lf 10228231) (lf 209815) (lf 8386818906552334) (lf 10228231)) (node (lf 62225069) (lf 11565302566936) (lf 62225069) (lf 62225069)) (node (lf 8177645701663940) (lf 11980303785004) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 15194165801) (lf 15420572614732) (lf 15194165801) (lf 15194165801))) (node (node (lf 6665) (lf 215409) (lf 6626366559638566) (lf 6665)) (node (lf 24878343831) (lf 13764325838872) (lf 24878343831) (lf 24878343831)) (node (lf 15192072783) (lf 6556823522405422) (lf 15192072783) (lf 15192072783)) (node (lf 8953285932850350) (lf 14523744937002) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 95899) (lf 44074536) (lf 7331293373167672) (lf 95899)) (node (lf 16794286637) (lf 25811255326) (lf 16794286637) (lf 16794286637)) (node (lf 25473621) (lf 26893914176) (lf 25473621) (lf 25473621)) (node (lf 66975475) (lf 7329637663262728) (lf 66975475) (lf 66975475))) (node (node (lf 6415535501558918) (lf 26222850112) (lf 9023445002147920) (lf 6415535501558918)) (node (lf 11267803901884472) (lf 11842330056744) (lf 11267803901884472) (lf 11267803901884472)) (node (lf 17622443339984) (lf 24460189750) (lf 17622443339984) (lf 17622443339984)) (node (lf 205711) (lf 15964957591564) (lf 205711) (lf 205711)))) (node (node (node (lf 9808654857) (lf 212301) (lf 9018901463585812) (lf 9808654857)) (node (lf 45962919) (lf 6415533324393496) (lf 45962919) (lf 45962919)) (node (lf 10354461197) (lf 12530059602988) (lf 10354461197) (lf 10354461197)) (node (lf 62773995) (lf 30096285792) (lf 62773995) (lf 62773995))) (node (node (lf 18969802318852) (lf 221561) (lf 8598065800838182) (lf 18969802318852)) (node (lf 94777) (lf 14588961663000) (lf 94777) (lf 94777)) (node (lf 30253882057) (lf 13767280726062) (lf 30253882057) (lf 30253882057)) (node (lf 12956660216680528) (lf 14525090789432) (lf 12956660216680528) (lf 12956660216680528))) (node (node (lf 25677346447) (lf 14044991363118) (lf 8601229312710712) (lf 25677346447)) (node (lf 8740695599) (lf 12528180554782) (lf 8740695599) (lf 8740695599)) (node (lf 48733) (lf 34143796296) (lf 48733) (lf 48733)) (node (lf 17347436095) (lf 6627324605788168) (lf 17347436095) (lf 17347436095))) (node (node (lf 44388005) (lf 27431592012) (lf 44388005) (lf 44388005)) (node (lf 11428729413) (lf 44103720) (lf 11428729413) (lf 11428729413)) (node (lf 124651) (lf 14593526114362) (lf 124651) (lf 124651)) (node (lf 205077) (lf 17615036634124) (lf 205077) (lf 205077))))) (node (node (node (node (lf 71303) (lf 204071) (lf 16244131530764) (lf 71303)) (node (lf 25144679083) (lf 42793080) (lf 25144679083) (lf 25144679083)) (node (lf 52792967) (lf 7895065817026600) (lf 52792967) (lf 52792967)) (node (lf 61196965) (lf 14182014557248) (lf 61196965) (lf 61196965))) (node (node (lf 44906123) (lf 210267) (lf 8315216164049956) (lf 44906123)) (node (lf 25815505064) (lf 39907352) (lf 25815505064) (lf 25815505064)) (node (lf 16247378252996) (lf 7895341231806508) (lf 16247378252996) (lf 16247378252996)) (node (lf 31871060172) (lf 28366627852) (lf 31871060172) (lf 31871060172))) (node (node (lf 48049811) (lf 42807320) (lf 8386822664648746) (lf 48049811)) (node (lf 25818393752) (lf 7470652983365662) (lf 25818393752) (lf 25818393752)) (node (lf 32941386437) (lf 8952247060316206) (lf 32941386437) (lf 32941386437)) (node (lf 32946899156) (lf 16799258171475) (lf 32946899156) (lf 32946899156))) (node (node (lf 26147) (lf 61507) (lf 8600954971672636) (lf 26147)) (node (lf 34276212411) (lf 7472852006637598) (lf 34276212411) (lf 34276212411)) (node (lf 113245) (lf 58781792) (lf 113245) (lf 113245)) (node (lf 17347443321) (lf 8316999112361992) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 18094597) (lf 201017) (lf 6696457205206030) (lf 18094597)) (node (lf 14641550861) (lf 10878107794456) (lf 14641550861) (lf 14641550861)) (node (lf 31327621831) (lf 8952246255009832) (lf 31327621831) (lf 31327621831)) (node (lf 61198023) (lf 7895344989902920) (lf 61198023) (lf 61198023))) (node (node (lf 27829018247) (lf 202089) (lf 8175853064191012) (lf 27829018247)) (node (lf 16654588003474) (lf 8949632767390744) (lf 16654588003474) (lf 16654588003474)) (node (lf 7825252091006094) (lf 24473267246) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288293583) (lf 14522669618212) (lf 34288293583) (lf 34288293583))) (node (node (lf 29165431433) (lf 51199006) (lf 9023989657692202) (lf 29165431433)) (node (lf 25684694683) (lf 11840988928030) (lf 25684694683) (lf 25684694683)) (node (lf 126681) (lf 47773750) (lf 126681) (lf 126681)) (node (lf 16271061561) (lf 6624438387743752) (lf 16271061561) (lf 16271061561))) (node (node (lf 15691169481860) (lf 14044994508858) (lf 9023442586228798) (lf 15691169481860)) (node (lf 6768549873409182) (lf 15414398599198) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 48671) (lf 7894517940256822) (lf 48671) (lf 48671)) (node (lf 17345864289) (lf 9023985094289416) (lf 17345864289) (lf 17345864289)))) (node (node (node (lf 43848327) (lf 220481) (lf 9020275047824398) (lf 43848327)) (node (lf 8468059687) (lf 6133920906631192) (lf 8468059687) (lf 8468059687)) (node (lf 8177645701663880) (lf 25814925356) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 6489412817325690920) (lf 27412979788) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 18702438766600) (lf 199029) (lf 6697697377021990) (lf 18702438766600)) (node (lf 25683650215) (lf 7895338547451928) (lf 25683650215) (lf 25683650215)) (node (lf 15187876425) (lf 12530331184174) (lf 15187876425) (lf 15187876425)) (node (lf 17343766121) (lf 14526160865322) (lf 17343766121) (lf 17343766121))) (node (node (lf 49100435) (lf 26216558632) (lf 8597930777802808) (lf 49100435)) (node (lf 21732013667372) (lf 28495620126) (lf 21732013667372) (lf 21732013667372)) (node (lf 25473609) (lf 30115151936) (lf 25473609) (lf 25473609)) (node (lf 65918651) (lf 6626087655197704) (lf 65918651) (lf 65918651))) (node (node (lf 8104935922943110) (lf 14595423774792) (lf 9023997979191400) (lf 8104935922943110)) (node (lf 50691769) (lf 11979766914088) (lf 50691769) (lf 50691769)) (node (lf 54887) (lf 7050093540704314) (lf 54887) (lf 54887)) (node (lf 220075) (lf 12666678561804) (lf 220075) (lf 220075)))) (node (node (node (lf 22722974341) (lf 213327) (lf 9020275853130772) (lf 22722974341)) (node (lf 50159271) (lf 7189589516114968) (lf 50159271) (lf 50159271)) (node (lf 12502469133) (lf 7049679344792620) (lf 12502469133) (lf 12502469133)) (node (lf 65920747) (lf 17484844953696) (lf 65920747) (lf 65920747))) (node (node (lf 40184467) (lf 212349) (lf 8319477040074790) (lf 40184467)) (node (lf 7664849433) (lf 15413595389976) (lf 7664849433) (lf 7664849433)) (node (lf 30119663816) (lf 7895341500241966) (lf 30119663816) (lf 30119663816)) (node (lf 65923827) (lf 14526165583932) (lf 65923827) (lf 65923827))) (node (node (lf 15281266963598) (lf 51213370) (lf 6909218880781372) (lf 15281266963598)) (node (lf 17062723103) (lf 7190414955148318) (lf 17062723103) (lf 17062723103)) (node (lf 38427) (lf 53534796) (lf 38427) (lf 38427)) (node (lf 6886012573489609790) (lf 8316174478635016) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 48583333) (lf 14596229081166) (lf 48583333) (lf 48583333)) (node (lf 5840189336935760900) (lf 7893828866436136) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124579) (lf 8952248670928954) (lf 124579) (lf 124579)) (node (lf 217369) (lf 12943973445644) (lf 217369) (lf 217369))))) (node (node (node (node (lf 75403) (lf 203051) (lf 16248963387404) (lf 75403)) (node (lf 31590276779) (lf 5921852599843864) (lf 31590276779) (lf 31590276779)) (node (lf 14112034373) (lf 7895340694935592) (lf 14112034373) (lf 14112034373)) (node (lf 64342725) (lf 8951424842508352) (lf 64342725) (lf 64342725))) (node (node (lf 9434640309031940) (lf 211297) (lf 9019453366887460) (lf 9434640309031940)) (node (lf 50420904) (lf 7190139271932952) (lf 50420904) (lf 50420904)) (node (lf 6020121941324106766) (lf 8950872402335788) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16317982808236) (lf 28371355660) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 6414433838244998) (lf 13216056901656) (lf 8386960103603242) (lf 6414433838244998)) (node (lf 95803) (lf 11566111019038) (lf 95803) (lf 95803)) (node (lf 8600134121530516) (lf 23386452014) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 31780407) (lf 17623919951980) (lf 31780407) (lf 31780407))) (node (node (lf 91811) (lf 66668158) (lf 9023442317793340) (lf 91811)) (node (lf 25954180767) (lf 8950595645378590) (lf 25954180767) (lf 25954180767)) (node (lf 24422989) (lf 63600) (lf 24422989) (lf 24422989)) (node (lf 17347441265) (lf 8177086256685064) (lf 17347441265) (lf 17347441265)))) (node (node (node (lf 39129733) (lf 212283) (lf 6627325411094542) (lf 39129733)) (node (lf 14645746189) (lf 6133646028722200) (lf 14645746189) (lf 14645746189)) (node (lf 31327621829) (lf 22581145640) (lf 31327621829) (lf 31327621829)) (node (lf 62770855) (lf 14183085153352) (lf 62770855) (lf 62770855))) (node (node (lf 14179603649670) (lf 203117) (lf 8319476771639332) (lf 14179603649670)) (node (lf 8470687283) (lf 7472301445513240) (lf 8470687283) (lf 8470687283)) (node (lf 107089) (lf 27426068526) (lf 107089) (lf 107089)) (node (lf 34288291503) (lf 16383598451748) (lf 34288291503) (lf 34288291503))) (node (node (lf 14868143221908) (lf 14594742986782) (lf 8316592432643122) (lf 14868143221908)) (node (lf 6697975103968410) (lf 6556271619103774) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 108183) (lf 27429214266) (lf 108183) (lf 108183)) (node (lf 6777925770117427256) (lf 6624850704607240) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 5299825684777029154) (lf 26221277242) (lf 9021519246172228) (lf 5299825684777029154)) (node (lf 98881) (lf 21237915678) (lf 98881) (lf 98881)) (node (lf 114335) (lf 8950873744513078) (lf 114335) (lf 114335)) (node (lf 34560918209) (lf 17612083832844) (lf 34560918209) (lf 34560918209)))) (node (node (node (lf 52240007) (lf 202053) (lf 8600948797657102) (lf 52240007)) (node (lf 14914706987) (lf 7189452077160472) (lf 14914706987) (lf 14914706987)) (node (lf 28089931) (lf 28499290156) (lf 28089931) (lf 28089931)) (node (lf 16042568028328) (lf 17482429036622) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 13383187) (lf 207221) (lf 6697972254930982) (lf 13383187)) (node (lf 33199842983) (lf 8950869717981208) (lf 33199842983) (lf 33199842983)) (node (lf 29663821) (lf 7894104549651502) (lf 29663821) (lf 29663821)) (node (lf 15195230801) (lf 16383600024618) (lf 15195230801) (lf 15195230801))) (node (node (lf 57750676) (lf 14041901471788) (lf 8598068216757304) (lf 57750676)) (node (lf 49641133) (lf 41482270) (lf 49641133) (lf 49641133)) (node (lf 23368217) (lf 34141699136) (lf 23368217) (lf 23368217)) (node (lf 17346910781) (lf 6485625043702792) (lf 17346910781) (lf 17346910781))) (node (node (lf 14103629349) (lf 26894725192) (lf 14103629349) (lf 14103629349)) (node (lf 67470013) (lf 25813876776) (lf 67470013) (lf 67470013)) (node (lf 120549) (lf 13219135520826) (lf 120549) (lf 120549)) (node (lf 198925) (lf 17614499761164) (lf 198925) (lf 198925)))) (node (node (node (lf 11565309168772) (lf 221519) (lf 6485353923890212) (lf 11565309168772)) (node (lf 62750383) (lf 11977621527576) (lf 62750383) (lf 62750383)) (node (lf 5984586550283110412) (lf 12804940657708) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 61707947) (lf 34124396656) (lf 61707947) (lf 61707947))) (node (node (lf 28628560517) (lf 219517) (lf 6626916852327466) (lf 28628560517)) (node (lf 16257413673) (lf 20433657880) (lf 16257413673) (lf 16257413673)) (node (lf 108227) (lf 7473266470984750) (lf 108227) (lf 108227)) (node (lf 8813030826419378) (lf 16795921606716) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 17055257) (lf 52528712) (lf 9020281221839932) (lf 17055257)) (node (lf 8471207455) (lf 12803061609502) (lf 8471207455) (lf 8471207455)) (node (lf 113355) (lf 28508203086) (lf 113355) (lf 113355)) (node (lf 34560931519) (lf 6909074462504968) (lf 34560931519) (lf 34560931519))) (node (node (lf 31317117577) (lf 15421668114516) (lf 31317117577) (lf 31317117577)) (node (lf 30791801541) (lf 7894103744345128) (lf 30791801541) (lf 30791801541)) (node (lf 28627557) (lf 7472856570040384) (lf 28627557) (lf 28627557)) (node (lf 217375) (lf 16792278822924) (lf 217375) (lf 217375)))))) (node (node (node (node (node (lf 5639) (lf 202021) (lf 15968178829324) (lf 5639)) (node (lf 87595) (lf 30115946592) (lf 87595) (lf 87595)) (node (lf 8036082504795268) (lf 7261197358891048) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 28625445) (lf 7895343916161088) (lf 28625445) (lf 28625445))) (node (node (lf 71179) (lf 218453) (lf 8385310030842916) (lf 71179)) (node (lf 32128196263) (lf 25809682456) (lf 32128196263) (lf 32128196263)) (node (lf 31864494789) (lf 7472853885685804) (lf 31864494789) (lf 31864494789)) (node (lf 16806894125) (lf 14527762571272) (lf 16806894125) (lf 16806894125))) (node (node (lf 14430743) (lf 217471) (lf 8316179042037802) (lf 14430743)) (node (lf 10985778093510680) (lf 6133646834028574) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 15725791765) (lf 14591912355886) (lf 15725791765) (lf 15725791765)) (node (lf 13096848487663700) (lf 16246167885892) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 33305) (lf 55658068) (lf 9020693538703420) (lf 33305)) (node (lf 17062194719) (lf 7472302250819614) (lf 17062194719) (lf 17062194719)) (node (lf 108235) (lf 34145369166) (lf 108235) (lf 108235)) (node (lf 34290392767) (lf 9020136803563528) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 6836920372497540) (lf 199987) (lf 17623895037964) (lf 6836920372497540)) (node (lf 8245948290253962) (lf 6555171302161432) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 14112033289) (lf 14178793331752) (lf 14112033289) (lf 14112033289)) (node (lf 29151847) (lf 25801318464) (lf 29151847) (lf 29151847))) (node (node (lf 10615537167) (lf 220075) (lf 9019865683750948) (lf 10615537167)) (node (lf 10774259140674578) (lf 8949357889481752) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 32132931271) (lf 14591643920428) (lf 32132931271) (lf 32132931271)) (node (lf 15195741743) (lf 34415116300) (lf 15195741743) (lf 15195741743))) (node (node (lf 14955017) (lf 14594741413912) (lf 9021515756511274) (lf 14955017)) (node (lf 5660817894048289818) (lf 6767240414255134) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 45591) (lf 26891292726) (lf 45591) (lf 45591)) (node (lf 66973367) (lf 12662652016648) (lf 66973367) (lf 66973367))) (node (node (lf 10280713976038404) (lf 14044993460278) (lf 9020693807138878) (lf 10280713976038404)) (node (lf 25684696735) (lf 8950870523287582) (lf 25684696735) (lf 25684696735)) (node (lf 115421) (lf 7190418176373814) (lf 115421) (lf 115421)) (node (lf 17347428929) (lf 8319473013542920) (lf 17347428929) (lf 17347428929)))) (node (node (node (lf 51726981) (lf 197951) (lf 7331287736023054) (lf 51726981)) (node (lf 31859235499) (lf 7259545943953432) (lf 31859235499) (lf 31859235499)) (node (lf 31329723081) (lf 6767379732257836) (lf 31329723081) (lf 31329723081)) (node (lf 15194181193) (lf 26876112968) (lf 15194181193) (lf 15194181193))) (node (node (lf 21241357) (lf 209263) (lf 9023439096567844) (lf 21241357)) (node (lf 5588619561984085014) (lf 7191376222523416) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 13040393801) (lf 45674542) (lf 13040393801) (lf 13040393801)) (node (lf 16455422287022) (lf 14525086070822) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 81563) (lf 26213939230) (lf 9023440975616050) (lf 81563)) (node (lf 96829) (lf 11978427882526) (lf 96829) (lf 96829)) (node (lf 126615) (lf 48820282) (lf 126615) (lf 126615)) (node (lf 33356411) (lf 6485212726839304) (lf 33356411) (lf 33356411))) (node (node (lf 24606232199) (lf 15418975371328) (lf 8319482677219408) (lf 24606232199)) (node (lf 17070649) (lf 17475986585630) (lf 17070649) (lf 17070649)) (node (lf 15491736383696) (lf 15417621921846) (lf 15491736383696) (lf 15491736383696)) (node (lf 199555) (lf 12941289080844) (lf 199555) (lf 199555)))) (node (node (node (lf 10760713) (lf 214345) (lf 9023985899595790) (lf 10760713)) (node (lf 14914706959) (lf 11840183621656) (lf 14914706959) (lf 14914706959)) (node (lf 8247326714725514) (lf 34136456236) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29153899) (lf 17483234336852) (lf 29153899) (lf 29153899))) (node (node (lf 47003283) (lf 215971) (lf 8386822127777830) (lf 47003283)) (node (lf 8668024526163094) (lf 8951007156935704) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 28105874121) (lf 7261747920015406) (lf 28105874121) (lf 28105874121)) (node (lf 12955629021876304) (lf 16246163167282) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 81439) (lf 45696558) (lf 8389848200695864) (lf 81439)) (node (lf 8740697647) (lf 7190140077239326) (lf 8740697647) (lf 8740697647)) (node (lf 59093705) (lf 52486216) (lf 59093705) (lf 59093705)) (node (lf 6849983639568037948) (lf 8315212405953544) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 14107824677) (lf 14595960645708) (lf 14107824677) (lf 14107824677)) (node (lf 102083) (lf 30108860456) (lf 102083) (lf 102083)) (node (lf 124647) (lf 14043770296378) (lf 124647) (lf 124647)) (node (lf 206095) (lf 14316489167884) (lf 206095) (lf 206095))))) (node (node (node (node (lf 75397) (lf 197927) (lf 17617452562444) (lf 75397)) (node (lf 5372023466279846922) (lf 51179632) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 20746823) (lf 7191378370007080) (lf 20746823) (lf 20746823)) (node (lf 62247653) (lf 8950875086690368) (lf 62247653) (lf 62247653))) (node (node (lf 40705675) (lf 214359) (lf 6696735035905060) (lf 40705675)) (node (lf 50683565) (lf 28494047256) (lf 50683565) (lf 50683565)) (node (lf 15146256012484) (lf 8950597524426796) (lf 15146256012484) (lf 15146256012484)) (node (lf 6561189211801688108) (lf 29973563404) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 40185479) (lf 13422886408216) (lf 7331291494119466) (lf 40185479)) (node (lf 24878338713) (lf 6766965536346142) (lf 24878338713) (lf 24878338713)) (node (lf 6128982939130169364) (lf 15416546082862) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 64349412) (lf 16386429344872) (lf 64349412) (lf 64349412))) (node (node (lf 18979) (lf 58820192) (lf 9021518172430396) (lf 18979)) (node (lf 25954186935) (lf 13215378472990) (lf 25954186935) (lf 25954186935)) (node (lf 104091) (lf 55638100) (lf 104091) (lf 104091)) (node (lf 9024755801373886) (lf 8598061774306312) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 18092549) (lf 214327) (lf 6625951021549582) (lf 18092549)) (node (lf 14641550885) (lf 7258858749180952) (lf 14641550885) (lf 14641550885)) (node (lf 5912387943877871624) (lf 15415740776488) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 27037223) (lf 17480549986368) (lf 27037223) (lf 27037223))) (node (node (lf 27829018251) (lf 209251) (lf 8316453114640420) (lf 27829018251)) (node (lf 32664020627) (lf 12802253157400) (lf 32664020627) (lf 32664020627)) (node (lf 32132404879) (lf 23118016556) (lf 32132404879) (lf 32132404879)) (node (lf 6597710796861000750) (lf 16246153730062) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 24870465173) (lf 26212366360) (lf 8601227433662506) (lf 24870465173)) (node (lf 25416259227) (lf 7470927861274654) (lf 25416259227) (lf 25416259227)) (node (lf 111315) (lf 30112530486) (lf 111315) (lf 111315)) (node (lf 17345866345) (lf 16236078438408) (lf 17345866345) (lf 17345866345))) (node (node (lf 15691170269858) (lf 26220224566) (lf 8600955240108094) (lf 15691170269858)) (node (lf 34275684015) (lf 14589766969374) (lf 34275684015) (lf 34275684015)) (node (lf 49759) (lf 12806282834998) (lf 49759) (lf 49759)) (node (lf 17346912865) (lf 8390116636153864) (lf 17346912865) (lf 17346912865)))) (node (node (node (lf 10231303) (lf 211265) (lf 9020137608869902) (lf 10231303)) (node (lf 31859235493) (lf 11565304664088) (lf 31859235493) (lf 31859235493)) (node (lf 7614145052117128) (lf 8948810818018348) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16267907625) (lf 15420575760460) (lf 16267907625) (lf 16267907625))) (node (node (lf 21240329) (lf 216433) (lf 8315216432485414) (lf 21240329)) (node (lf 33200369331) (lf 13764327936024) (lf 33200369331) (lf 33200369331)) (node (lf 25469519) (lf 7471617203530798) (lf 25469519) (lf 25469519)) (node (lf 15195757161) (lf 14524550246442) (lf 15195757161) (lf 15195757161))) (node (node (lf 41760403) (lf 51204136) (lf 8175718309591096) (lf 41760403)) (node (lf 21723960603692) (lf 26885001246) (lf 21723960603692) (lf 21723960603692)) (node (lf 23374409) (lf 27430787136) (lf 23374409) (lf 23374409)) (node (lf 66975467) (lf 8174062599686152) (lf 66975467) (lf 66975467))) (node (node (lf 8104935923207842) (lf 26222852160) (lf 8601235755161704) (lf 8104935923207842)) (node (lf 25954187961) (lf 23397948456) (lf 25954187961) (lf 25954187961)) (node (lf 52837) (lf 17479207804982) (lf 52837) (lf 52837)) (node (lf 207763) (lf 16239836547084) (lf 207763) (lf 207763)))) (node (node (node (lf 4758337233296296964) (lf 216397) (lf 6627326216400916) (lf 4758337233296296964)) (node (lf 50159275) (lf 6556270813797400) (lf 50159275) (lf 50159275)) (node (lf 14651005509) (lf 12530062748716) (lf 14651005509) (lf 14651005509)) (node (lf 65919723) (lf 30097334368) (lf 65919723) (lf 65919723))) (node (node (lf 9716662359303172) (lf 199555) (lf 9020278269049894) (lf 9716662359303172)) (node (lf 8739122729) (lf 14588962711576) (lf 8739122729) (lf 8739122729)) (node (lf 28105611464) (lf 13767281774638) (lf 28105611464) (lf 28105611464)) (node (lf 124531) (lf 14526164535352) (lf 124531) (lf 124531))) (node (node (lf 25677344399) (lf 26218127406) (lf 9023441780922424) (lf 25677344399)) (node (lf 8740695583) (lf 12528182651934) (lf 8740695583) (lf 8740695583)) (node (lf 47691) (lf 27702369356) (lf 47691) (lf 47691)) (node (lf 6886012574028586078) (lf 6697693350490120) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 48583335) (lf 27431596108) (lf 48583335) (lf 48583335)) (node (lf 11427678725) (lf 34135407656) (lf 11427678725) (lf 11427678725)) (node (lf 120515) (lf 15418156695610) (lf 120515) (lf 120515)) (node (lf 206101) (lf 12943168136204) (lf 206101) (lf 206101))))) (node (node (node (node (lf 75399) (lf 208167) (lf 17618526308364) (lf 75399)) (node (lf 25144153739) (lf 51181688) (lf 25144153739) (lf 25144153739)) (node (lf 54365831) (lf 13766473322536) (lf 54365831) (lf 54365831)) (node (lf 64346853) (lf 7895893671979072) (lf 64346853) (lf 64346853))) (node (node (lf 53302923) (lf 212315) (lf 9018903611069476) (lf 53302923)) (node (lf 25815505064) (lf 39909400) (lf 25815505064) (lf 25815505064)) (node (lf 16247379040964) (lf 14041888102444) (lf 16247379040964) (lf 16247379040964)) (node (lf 31871060140) (lf 28368203788) (lf 31871060140) (lf 31871060140))) (node (node (lf 41758343) (lf 51195928) (lf 9020141366966314) (lf 41758343)) (node (lf 24878076056) (lf 7892865451577374) (lf 24878076056) (lf 24878076056)) (node (lf 32939281045) (lf 23385399342) (lf 32939281045) (lf 32939281045)) (node (lf 64342228) (lf 16799283079276) (lf 64342228) (lf 64342228))) (node (node (lf 84643) (lf 99960) (lf 9023167439884348) (lf 84643)) (node (lf 25954184879) (lf 13765131145246) (lf 25954184879) (lf 25954184879)) (node (lf 25475669) (lf 58783840) (lf 25475669) (lf 25475669)) (node (lf 17347443313) (lf 8387367857063944) (lf 17347443313) (lf 17347443313)))) (node (node (node (lf 9710085) (lf 205113) (lf 8385307078052878) (lf 9710085)) (node (lf 8199096845) (lf 10878109891608) (lf 8199096845) (lf 8199096845)) (node (lf 28104298121) (lf 22580092968) (lf 28104298121) (lf 28104298121)) (node (lf 61197991) (lf 14045646198856) (lf 61197991) (lf 61197991))) (node (node (lf 27829026447) (lf 204137) (lf 8316590553594916) (lf 27829026447)) (node (lf 16655124874386) (lf 7050088977301528) (lf 16655124874386) (lf 16655124874386)) (node (lf 8389164252632206) (lf 25010140206) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34288293551) (lf 15349719267364) (lf 34288293551) (lf 34288293551))) (node (node (lf 29173822101) (lf 13424767036446) (lf 8175442626375730) (lf 29173822101)) (node (lf 33738815147) (lf 8948671500015646) (lf 33738815147) (lf 33738815147)) (node (lf 111255) (lf 34139077686) (lf 111255) (lf 111255)) (node (lf 17345860153) (lf 7328125834763272) (lf 17345860153) (lf 17345860153))) (node (node (lf 85543) (lf 14594750326842) (lf 9023580025183294) (lf 85543)) (node (lf 8950050334534830) (lf 15414400696350) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 115423) (lf 13218599698486) (lf 115423) (lf 115423)) (node (lf 17345864257) (lf 11289062546444) (lf 17345864257) (lf 17345864257)))) (node (node (node (lf 52236935) (lf 222127) (lf 8599299530203150) (lf 52236935)) (node (lf 6319525391) (lf 23125317656) (lf 6319525391) (lf 6319525391)) (node (lf 8177645701662856) (lf 26888671276) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 31332864681) (lf 27412983884) (lf 31332864681) (lf 31332864681))) (node (node (lf 75283) (lf 200053) (lf 8175441015762982) (lf 75283)) (node (lf 25683650199) (lf 14039203747864) (lf 25683650199) (lf 25683650199)) (node (lf 21273161) (lf 8949360842271790) (lf 21273161) (lf 21273161)) (node (lf 15195755089) (lf 14527771484202) (lf 15195755089) (lf 15195755089))) (node (node (lf 49100427) (lf 45172268) (lf 9020143246014520) (lf 49100427)) (node (lf 21732014455340) (lf 30106239006) (lf 21732014455340) (lf 21732014455340)) (node (lf 31769177) (lf 50389056) (lf 31769177) (lf 31769177)) (node (lf 17488499299514) (lf 7329775102217224) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 86569) (lf 15420057501768) (lf 8601373730987116) (lf 86569)) (node (lf 67470015) (lf 8948810281147432) (lf 67470015) (lf 67470015)) (node (lf 58983) (lf 7190831030108218) (lf 58983) (lf 58983)) (node (lf 222127) (lf 12941557517324) (lf 222127) (lf 222127)))) (node (node (node (lf 27017941637) (lf 215375) (lf 8601224480872468) (lf 27017941637)) (node (lf 45960847) (lf 7471064494922776) (lf 45960847) (lf 45960847)) (node (lf 14649952781) (lf 7190416834196524) (lf 14649952781) (lf 14649952781)) (node (lf 62772939) (lf 17484844955744) (lf 62772939) (lf 62772939))) (node (node (lf 55913107) (lf 213919) (lf 8601226896791590) (lf 55913107)) (node (lf 16255315497) (lf 15413596438552) (lf 16255315497) (lf 16255315497)) (node (lf 108115) (lf 14042158635054) (lf 108115) (lf 108115)) (node (lf 64349875) (lf 15971287879740) (lf 64349875) (lf 64349875))) (node (node (lf 15281266961550) (lf 50415168) (lf 8175856285416508) (lf 15281266961550)) (node (lf 8471211567) (lf 7471889933956126) (lf 8471211567) (lf 8471211567)) (node (lf 6237280849675981850) (lf 53538892) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 6885977045520137278) (lf 8597649457442824) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 44386953) (lf 27700027470) (lf 44386953) (lf 44386953)) (node (lf 28642218693) (lf 12529524829224) (lf 28642218693) (lf 28642218693)) (node (lf 100003) (lf 17479744675898) (lf 100003) (lf 100003)) (node (lf 218393) (lf 13081412923404) (lf 218393) (lf 218393))))) (node (node (node (node (lf 83595) (lf 207147) (lf 16798721298444) (lf 83595)) (node (lf 6556273527833738) (lf 6062590089247768) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 9816541705) (lf 14041351231528) (lf 9816541705) (lf 9816541705)) (node (lf 64342693) (lf 15418962001984) (lf 64342693) (lf 64342693))) (node (node (lf 73231) (lf 213345) (lf 6627328363884580) (lf 73231)) (node (lf 50419880) (lf 7260508016634904) (lf 50419880) (lf 50419880)) (node (lf 6020685853485732878) (lf 14179327056940) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 31869474988) (lf 31193878540) (lf 31869474988) (lf 31869474988))) (node (node (lf 78361) (lf 13426107645976) (lf 8598066337709098) (lf 78361)) (node (lf 8471737907) (lf 8948396622106654) (lf 8471737907) (lf 8471737907)) (node (lf 8600133718083732) (lf 17478134067246) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33353271) (lf 16799551514734) (lf 33353271) (lf 33353271))) (node (node (lf 84517) (lf 66684542) (lf 9023579756747836) (lf 84517)) (node (lf 34276212399) (lf 7895339352758302) (lf 34276212399) (lf 34276212399)) (node (lf 32815701) (lf 66649200) (lf 32815701) (lf 32815701)) (node (lf 17347441249) (lf 8317823746088968) (lf 17347441249) (lf 17347441249)))) (node (node (node (lf 43324037) (lf 219451) (lf 6697694155796494) (lf 43324037)) (node (lf 45438629) (lf 22588444696) (lf 45438629) (lf 45438629)) (node (lf 28104297097) (lf 17477328760872) (lf 28104297097) (lf 28104297097)) (node (lf 64868007) (lf 7895894745720904) (lf 64868007) (lf 64868007))) (node (node (lf 14179607584394) (lf 207213) (lf 8600951750447140) (lf 14179607584394)) (node (lf 7664854567) (lf 7894513913724952) (lf 7664854567) (lf 7664854567)) (node (lf 10892384841) (lf 27694505006) (lf 10892384841) (lf 10892384841)) (node (lf 32138698415) (lf 16795915315236) (lf 32138698415) (lf 32138698415))) (node (node (lf 7612489329617032) (lf 15419376713758) (lf 8177091893829682) (lf 7612489329617032)) (node (lf 8809175004832938) (lf 7048852832017438) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 126687) (lf 27697650746) (lf 126687) (lf 126687)) (node (lf 6777679273082794040) (lf 7328538151626760) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 5299825134215644166) (lf 26221279290) (lf 8600956045414468) (lf 5299825134215644166)) (node (lf 8740698681) (lf 21238964254) (lf 8740698681) (lf 8740698681)) (node (lf 115297) (lf 7473267544726582) (lf 115297) (lf 115297)) (node (lf 67501280) (lf 11429454825484) (lf 67501280) (lf 67501280)))) (node (node (node (lf 43855495) (lf 204101) (lf 8390117441460238) (lf 43855495)) (node (lf 14910510607) (lf 7259820821862424) (lf 14910510607) (lf 14910510607)) (node (lf 54368971) (lf 30109909036) (lf 54368971) (lf 54368971)) (node (lf 16042568028328) (lf 15421646356564) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 39660179) (lf 203659) (lf 6909078489036838) (lf 39660179)) (node (lf 25683644055) (lf 7473263518194712) (lf 25683644055) (lf 25683644055)) (node (lf 15192072777) (lf 8949635720180782) (lf 15192072777) (lf 15192072777)) (node (lf 17343765073) (lf 16795916888106) (lf 17343765073) (lf 17343765073))) (node (node (lf 29577262228) (lf 14044990838828) (lf 9020280684969016) (lf 29577262228)) (node (lf 50690733) (lf 34132786206) (lf 50690733) (lf 50690733)) (node (lf 31765017) (lf 27432884296) (lf 31765017) (lf 31765017)) (node (lf 16807942717) (lf 6626362533106696) (lf 16807942717) (lf 16807942717))) (node (node (lf 7661178377) (lf 26894727240) (lf 7661178377) (lf 7661178377)) (node (lf 67470009) (lf 26887622696) (lf 67470009) (lf 67470009)) (node (lf 124645) (lf 8950049647657018) (lf 124645) (lf 124645)) (node (lf 203021) (lf 12254897001484) (lf 203021) (lf 203021)))) (node (node (node (lf 13764332424324) (lf 211285) (lf 6626091413294116) (lf 13764332424324)) (node (lf 62742159) (lf 11977622576152) (lf 62742159) (lf 62742159)) (node (lf 28105348805) (lf 8949635451745324) (lf 28105348805) (lf 28105348805)) (node (lf 8812479994762410) (lf 34124396664) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 55913093) (lf 210303) (lf 8315766725174314) (lf 55913093)) (node (lf 16257413657) (lf 17475181273112) (lf 16257413657) (lf 16257413657)) (node (lf 124627) (lf 14179597589550) (lf 124627) (lf 124627)) (node (lf 125557) (lf 17620555333692) (lf 125557) (lf 125557))) (node (node (lf 25443865) (lf 53560908) (lf 7331843665856572) (lf 25443865)) (node (lf 17062196783) (lf 8949633572697118) (lf 17062196783) (lf 17062196783)) (node (lf 128733) (lf 30118821966) (lf 128733) (lf 128733)) (node (lf 34560929471) (lf 7331286930716680) (lf 34560929471) (lf 34560929471))) (node (node (lf 48583305) (lf 28505333844) (lf 48583305) (lf 48583305)) (node (lf 28642216581) (lf 12804403786792) (lf 28642216581) (lf 28642216581)) (node (lf 30724709) (lf 13769696645184) (lf 30724709) (lf 30724709)) (node (lf 218399) (lf 17616915689484) (lf 218399) (lf 218399)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14b64df28aa4db0cb8c2a0d76487477903146cdefe30487c67b89f4a9198eb63988e1646c91b63e58f9a42190be1ab87ea11e84622349f3e9219ec5935c3229329e7e28a92ba7b881b2378857e153904a3e390b246aa4d610e9f221f18c1201c8a0e38387e639988363309f39935ca2a4ae9ee215f8322378a4ca79f81b2153904a3e390660eb83f27ce8e66934e3ca18364cb28a832e021a4ca7cf8c360da64cf478904d92fc32a0f0857e92f64cb7958d020218a2a4ae832e0da8c2a3108c3e7c8892223b9f467b89f3a3999aed92fc8ae004854d923c3a2640c02a111492f29b85d1248c92e2be892128ac32e1148496124847e7cf9efe7959ec63348116640a48e7c887ca31083660eb83da0fa83f21499eae7b89f3a3148a2a79fa4be93288123f0a4b1932cbfa1f28a0628b9f463af8e6638591ae46c8f923e5916645e8caa3488836234880d92cc7ca92c881592fc32606b81c67b5864615f842240e91be414854592cc04e2d688c62494fc300b882a0808ad622a4a2b7ce8bfa1f28cd27959efe11481d6018a4b292f9ed63f088d220388162b18a2a22a882a90682c53f0cdee0458cd20c9813a3ee8fc23e38f9e40c917e1088d2218e869215b8e2a6a781ce2d482c592fdf463af9e7e01881163348452743a4be348a4c704e917e930d1363f064bf1f288d2203881692ecac692dcb5628e64b301887ca045832619181b210890323e38fba3f5813a07888d22818815920e48240c64af3ef90bb46f90b9923de5601a84967cf88ee30287c61249efe11f9ec664081163348326114832e92b83662ef8c3e7d18ebe348917645e8f8e3e5903242e84221fa863a1918a0e7b5a48e79f64af795806a1259f3e23b849211f9ec604584520cb83da0fc9eae7ce8c5292ba4833e3a48192bdf3e7958c0a1f1811633483267bf903245484222ec863a1918dde7b5856e92ac1c607382b5640c1163348326114832e007805202380867c89e7e1f18c0a23b813a3ee8fbe3e38f9640c90ba10887ea18e86462839ed67d198d737b856d4aec3ea0cb843a7c892ba0d797970219e7e7958052007801a1f1832e2ee8bbe2fd8c2a30d8c3e7ce9f3e7d188ee28387ea42c90ba3e38f9640791523ef97967b19893045846a04e579711184a613984e21369f4279b9eae3338c4e02783222ec8386378857615a9ed54aec3ea4adc32e0d6443b0cb808e3108361053d8924ae84b21329ec679b814e048843d053ccf27d08ce67cf8cfa33d8cca7439d1210e98920539eae1319f12198866a7b58b264ad990263552b74ad857e0dc9ee25e583ea1009e9a7ce8c0e3678d1e0d1a4a745e992b46f900d640c71e1d19902595830a2d39929053ccf233e843a624814e7d08ce67cf8bca4ae80b60e883e67ce8d9e64b414f7d09d1279b896e13399227c48d56053993a1d59655928cc0e01b8351927ccfa04b8449926cdee196856d925c65a7bf649337b856e0078369923c1c615b648b1ec86c1921cce634e64833ee813991fde6e7d0812233c844591ec65215885660078bbe0da4d3f2d18ac22e34d3734d8bba34f64771268d2d91ac32602784ae0df4ff73308c628f99f4639884027b841834808ff505fc17e00a818171ecdee3895c6791a9c6671b898a71e5c6726e89a2719548317e85e617f9481919defe7d287927b863af8eba46591ccf523ca8f5a715646f0ce82920a6856d91ac9c626b899672563af8eba39e368a3a9919e3ae8e9646354a80d26b4645f0268c520df579b5e68c9a64563af8eb8db6367a3b58ebe3ae36aa3b1916ccb20fc8c1e128645704b8b25914cdee7cbcc22386572f0498b25434c122339844d3ead1ca47390a5331ccc65889732325972d3e9d1d24758fa63ea90d23fb885a29582557b0d1a243456375a796b632496b1211d63612c9f422119f2d58ddec62119ec1331ccc658d8c9258c4cc73268c9e5de4cc33318bb6330644f2db89f62b08a91912c2020ae64472db89d222f8969910c28e0b849732dc897190fc3220c7832683d643b140a43190dc8822188a9190cccf2363642f19885722f6844d3aaccf61114ea73aa8ea62fc642b8fa82f2909c2a201348af3148381228c8ae29988a1908c32e907cc420da4cef33b8cea2c9641b0a4829601364172b58281904d13e903d1ee440640b47b913d901c32e0cc8409900cb762a48ef22c94f072dd8a923c18b2543dcfaa43d63ff2dc882622f89ce25a497320989718fec8262db89d625a63f73a88f198fccb6e2768b4a2e24d973a88df615b4d9333c844d19fcd962f28d910a1c43e111829a33d8cfa2c942730a18a6e09c465f197812a112467b19f8b2219e63ef3348d19358cc4e3358d618fac2260a782f18f9cc2232c63e30a982e58f7d32e4c98bf18f6cabe17c8e798f5cdae369a3212b6cada0c683025db4adb5c683067104a4327c8a422b68a198f4c28e0b963cf54a9ab21789a658f2de7e0919ee18f1c0860da63c30c984ba19084198efc1c615a63bb0c78349) (ReplayFast.packedGroup 6 0x36382ce24c815195cc33a2f28bda0ea802e15c656f7d09f128f0ccd68f0656b7b58349959c14e7a6831e958c342954c14e7a69ed70199e55414c31e30583453e5ccce3464ba740c901e10684162ea800e0df488340391be218d0861a741cb045814e7a69f120c781ca107841633486427cf849a7bf41cb401814e7a680667c4831e7439d1240e8f96414a5527ab83520d08ba62fd8c0e3018c1a0eb83b27cf9f3a7c89ee21268cc232d9efe21888822f38bd631986422a481ca7b5858615241cb16681ca15a655f309862618d859a167826e31ae4362a48c6a32f4a2b3088a29956cac62a44f8f0539e9a2fd8c163e3655731b814e9559e99954e5527ce8c6e401814e7a68066955c31e0d483422fd83ae32d6553401814e7a6a54f019a54b0c78c060d4654703083a5950cdee8ef516b46f916994fccda34b42ab0ab82aa013653b0c9901e40c837e003841d3e4d0223e4903694de52e10765333af999194bc116795652b2968e7a4459202470652740e902691a65233359f41636e3ca181589b626838a636651f18e869d946de567cf87ca7c8892223b9301945cc6293765130c8857e152650f30d8d2d942c1da1a7823e1de8629941df3e3af86a9940c4a60c885820de8376315809e7d0850a79b63c71f18c1228387e9245c32e8f1490724589062c9504b47790493fcc6421a74faf3eb8ff193fcf021db64f3234a4f10d9c32e30a836593ecc3693dc32e0d964f32818a0e93bc8167c864eb02e8a91939c7ca20564e30308a91937cf0236264d746291b5934df2224888ee65e64cb02d83a1926cc6e7ce649730f835f0cb835d924df46460c1c66354fa33e89181923d1de407647f0cb808e310836591ecc6232d641f0df809e79b57972348139409cf96409515f2ec8fa245754b71f380ba2588c7620c52db9259ec54aeccd210651bb34a91af3378ce22c943972fc804e0e591ad46cde567cf87ca7c8892223b92d946bcbf20138e5245bc236174504f00e842e15b4f8f7d18a2b37b8e1d14bd022077d1e240d414f05383da077436b0f6832e136836a0d88bb62eea48d0dac01600683a22f284450d6c4da11041df28a843a7c8832e0d797960d6414f9329e7e28a92ba7b8832e7ab83220779f4630f852e7c485820539efe0d7836a0eb83f2006801e0239f3a7958c523e38fd60de90223e49036413916e7b191ae9269ed546bc1b2151516f04584263328cd234b9f3d3f5c4aa45b9ec53e3df22795863a6359ed61929ec61128ce633c9f3e2489f4223b8d9e6ba414f14b9f120779f4630f8a2a0cb814e18e863e9249ed5053c32e28a9eae14b9f123f59ec645b92ba7b8877e16081de7d18c3e0c89e5646b814e13984e27d09e6e315809e0e1901e3e390821a7847a7cf8ce634b51af28a81de7d18c3e415c32e00683693e6cf9a415414f0cb8c3e1118ce6053516f12984c6130a47d3f5ca2a4ae9ee214b9f121df9eae0c884aa1909e5604584621a78416195e486420452f0779f4628a852e7cf86567bf8fd67b1846645b808e79591ab7c8892223b98b145bc1de7d18c3e28a91630cb83693f5c1de7d1852e1959efe30f9eae28a832e137814f0da9f3e0cb801a02384467959f222488cf223b847a0539f41195df3e30f8a2a0cb836a006808e7959f2224888ee62c846a7b184de195843d14bc1de7d18c3e7ab83229329e7e28a92ba7b8832e14b9efe1e8836a1b0805218e86527b581b215f85464128f8e3f590738f281d914bc52e0779f4630f8a2a0cb9d0e74490727b18ce61378442111866a19b812e2c98b5a34e50731189e55385d04a477906514be4ca28a92ba8f2827252b41df7aba4ca79f8a2a4ae9ee20cba4d67b581de15d85827c48e1614b9f3a0fc8c2a10e83627c880522839e5646c87ae14f4f9f9218fb914bca2a9359ed615d92ba7b885827c48e167bfa4ca14b8ebe3ad9f3e7d28c361eb8d2e3399ec67b89e568f28272118878e52d4e170cba47914bca2a4ae9ee23998bfe9329e7e0f08c5214b8caa20d907238591ba3e78fde28a92ba9329e7e79580628f281e541cca062839f22211c7ca0238c42204452f28a92ba7b88e662ffa4ca79f832e4598f9246b8e162838845077deae9329e7e28a92ba7b881de0eb83f27ce8bfe3998c5214b8a062839f221f2808e310881220d8caa45b8f9a41b907114bdeae28a832e14b88477c8808e907452f9329e7e01c87d61f181de0fc9f3a3148a2a4ae9ee23998bfe0eb832214b8f8e407837a41c906a41b8f923e690b646b916e1f98e162118ca141ce4d27b8484728a92ba7b88e662119f3e34398c5211cc3634b8cda339884514bc7c62ff90b245891aa1fa8ca214b8e15077e4ca79f8a2a4ae9ee210e9f221f18c1201c8a0e9379f3a3998c520f0a4e238581de4078f8e42c91621fa8ca214bc8d23428d367cf41df7b883c231483220de88ae129801279f9ee214b877a182a3ca41c81de3e78fdd938c3c2314832246a91ae3e38f92407906a0de860a129877a)) (q (ReplayFast.packedGroup 6 0x7d0811a13f9e6d289c33a31a85967ab859222b85764b69f123f598860539e9a01d8c1a0c784e61389f4279b8c56027838640791de401834a0eb853d205cf8e7bf8c6a1659eae1649f1222b8552167859a15d833a0539e9a0c79f3e11ca5ba401900e47791be40790323efa5a27959ec620591aa3f5814e7a69e560199efe7cf847215d87ca0228a2696c820210d861e14a4a277bf814e7a69f3e11c8a2e97a9f45205c14e7a6833a22b8c6a166859215485967ab8f8e7cfa5ba40191de4079e56019831e15d9efe11c90327c4a5a27b1901644d90c2303859e7439d1210b91b21309e6e2058a069079f221f2808a289a4ea01348170539e9a0c78c6a15d8f8e7bf847296e900647790321659eae1649f12407a5a27b188ae10a842e0ce8552795900e46f8fbe93488d223b9f221f2808a205880a0138c263f064d30539e9a019831e04e800e93483820eb8539934cc527ce840214e51b30539e9a0c78c6a15d8f8e7bf9f3e11ca5ba40191de40c85967ab85927c4901e9689ec622b842a10b833a166855279580664059136430900e46f8fbe16791b294ca4d296cc14e7a6831e022804e025a5b20e18c263149f3994cc14e7a680667cf8c0e7bf8a069079f2228ba5327d165bb3e39efe0539e9a11c8c0e0c79ed5907c7c623b87e93e3cc6a165859222b863a3e3865a7b1a4aa9079e5518dcc2218d641f0539e9a7c49eae12a806690764ab22b92db9779e5531ac8ae0539e9a96e9f3e31a847211792d931ae5ba7cf814e7a68c6a9799f4630588ae18e831e795806696f9efe19687b27b18cd2045a4aa10865bf0539e9a795806696e9f3e31aa5e67d18c1622b863a0c78ebe96f65eb3af98c9976e48640165bb22ba5da0a6a5b9979c33a37b8569976cc6a975c33a37d856996ec8ae0ce814e7a69d0e744a5ba23489067c89e563068076975a5de97665e344d90c1977c14e7a6845a11b92d9976c14e7a6a57f0c7813a95f8fbd975c10e04581127b19e6e1218ce6974c4e211165bb22b863a0539e9a0c7a5ba114849a1219efe1a19ec67958066045a5d297384223328cd67d0a5d67cea5ca40391be42186aa961cd2a2ed8c2e3629f463c0a585975cc1e34a65d30539e9a01987aa40e91be403a5ca7ce840214e84f60629e6d973c14e7a6831e12984fa9488419972c14e9529e99971c31e0d465c30ce8bbe15a65bf0d4900e46f90861aa65bb31a833a15a8bbe2f68d3931ac8ae0539e9a31aa5aa7bf865a96ddec696bc45a795658f0539e9a7439d123069f22942c90634c4c6b0719e7e22b855e06b863a31a9efe9639f3e942a48a7d14fdf3f7835244d9015942c14e7a6806e0c78c160d4900e40491be46290863f6a509963c1c679f81ae0cea58e08f862a18b87aa0f785221499f127ab8fd6621658f0539e9a0c7a4a2404918a3f6806e0764c6b0539e9a0719e7e01b88ae00b863a0ce8f8e19686527b19f1231aa41d92ad03a46f900e0d283ae189648b30b8e1d907c14e7a6831e0d4900647790324ae841a1059f3e335811a1269f4279b84fe6214c6b12984aa7ab83de0e64a2b3348116072a4861074637100863522be48a22b877a1ec87be7bf9f4a31a9f3a100a41e166859e28aa4aa7d1656b3088e1d92ac14e7a6831e7439d123058eb61ab908646f900e0d48076330a4367c8641f0cea4aa1584c6b22b87be7d287b27bfa48a0ce8c6a159856237b81c67d19e7e397a58d31ac14e7a68c0622b87b27bf87aa7c4a48a0ce831e15d85967ab8c520eea56a40191de407903231a8382968809e7b1812279b4c6b0539e9a0c7901e40c837a96884a61319ec63649f4118dce2618d8b562b28c6a28d48af96b85967ab85927c48576922833a0539e9a0c7a41e15b98d67d18c1622b9ed77b5835122bcbda0539e9a0c79006477901e96d9f3a31483ba22b837a02784a612a9e6e7b1812211365b72f38bbe1008cb5907e5ae1659eae1649f12167859a15da48a0539e9a0c7801e01281ae071855a79f806e96d9f469078e2a28181e23f6918a4048f8e0d4641f0539e9a0c78bba2fd8c220d49f3a4018c520ee91de407a41d96dc14e7a6806e0c78c160d49006403901247791be462901e3ef8fda0788a062839f2296c8bba3099f3a31483ba907e41e0de84aa7b165b30539e9a0c79d0e744881620488d290d9f3a0ee88ae003813a79565af922833a0539e9a0c785661588dee06b81c67d19e7e305806e0d490124628fda076823e18a648b114a5aa9229efd96ac14e7a6846e79565a71389f4279b8c560278385968c4aa190841a1058baa0038385967ccd2348641f0ce814e7a6831e907844e00e812215c9e6e15d809e0e0641f0539e9a0c784a6138a41d966c7aa13d8539965cf027d04f973678f95964c82a013658f3778bda2ef814e7a6831e305806e0d4901246291b640391be3ef8e0a3af9f3e34a8d2e23484867959ec6962c11604e65873ad9f49960d03a95fd1be403835195ac14e7a6831e95a657b0ce802e15a6577) (ReplayFast.packedGroup 6 0x28ac14e7a683b2114831e7c484aa16085667bf91aa47790069584567114814e7a6831e1269f3e28a9e550b7c0927b8814e7a683b2114908e0b785527b18f927d0801e0db908a159849a7cf8c0e0c79e56019834a40291e241a86527d280927b8814e7a683b21e59071159df4a13d801e11480927b8814e7a6a4663f79f3a3188d8a0539e9a0249ee21148fde7ce84f600785520ce9e561288066307856640291e241a860a3989f4637b8bf200d80424d1876205c4f930249ee20539e9a0ec84520c78cd612c8c563e48379422c4f642442df13d908e0db801e024814e0b7908a7d0909394588af10288ad422c0927b8814e7a683b21549ec6114831e33584b228e91de401908a538878e7bf83461268c0e7cf508b0249ee21789971414c17202c8a910b7df4a13d908e15d86660249ee20539e9a0ec801e1549ec6114833a1e582de8f28ff618e86527bf90529509f45414d0523ad90121a8918a4224ff707189630ce85610b7dee21e584f60539e9a0ec836e7439d12538948612c840a7d095823188d8a3638f0e3c2895e2588b2642494520b78a923fd957e3d795893fdcace3fd9585424c3062d3957d199c6660b68769423c0927b8814e7a683b21eb852651f90922d3908d424dd122e5908f0249ee20539e9a0ec90830c497cd41cc0927b8833a1828606398a4928f24fdf0c78c0639b8346182900a4789069007c01e7954fc304684ae1074f8f7d18ebe1ab4edb0249ee21e3869d28ec4b228e4c6b06b81c601b4a3b315a53901bc14e7a69e7e01b907122bc7ae14e48170ce84ea16a839d007ccca1549ec6114814e7a6831e01981160079f3e1268cda7bf9f4215990064779032108841e8f0863a12984b27c49eae16aa571159c4520249ee20539e9a0c783520d08c060ec9f3a9559ead078ce66182401f053855234084a27a68c0e0198bda114833a0c7801e28186ba15b81ae0719e7e3f781e1155cb4628e401f05385527a68c0e7b181160198cca2f78bda2ee84520ce831e15588ae007835240191de40c842218e856d155c14e7a68c0e019a57d154c4520249ee20ce814e7a6831e12084867bf9f3e7958c0e019835240191de4078552165855679f88161a9856522bc8d223ba4ed205c14e7a6831e30380660d4901246291b640391be3ef833a2ef8bda2f98dde37b844e7d1801a0438ebe384a4f204e46a70ce904e15d9e561209efe0249ee20539e9a0c784521219f3e30380660d49006477901e16590124628fda40291e241a833a1138d922ee8bca7d086a67c4877e20583ae0f38cb67ce481702498da7b846a715d9e7e0539e9a01980927b8831e16a9eae0ec8c560e0801241c467790d8cb119cc33a16a857290b8bce00a83a9166c31e0ec84c60de45970539e9a13684de7ab9f120eca501155c1c611484827bf84867cf9e56154814e7a6831e30380660249ee20d4901246291b60ce856e6358bbe2f38bda3779f463af8e123828a0639982027ce801a113851a32d45530539e9a0c78c0e01980927b8835240391be421863a1989f121df869d024dd1222b8c6a166859216585527c49eae3e38092186a3e2155867614786a612a84c27b19e6e19c842e05c801628946a70248676147855692a9d1231a859222b859a8f887be7d2861a1de8f8e7bf85967ab9f12154857618e88167b18672121842e7cf8eba1a9908228991de005908e05c87160b49e6d289c2022d582c1205df120539e9a0c791aa072d1de0729e5519de4aa7448c6a16488ae16680928f887be7d2861a1de8f8e7bf85967ab9f1215d863a0ce8fd619d9ec62058fc240d91e242487161c682d23b69e6e13f9f41205d4aa59082fe6258b4e2e546770ce8c6a1659eae1649f123f5a4aa74488ae16680928f887be7d2859e19d8f1628982d279b84e218d989e33c8815289d64259b84e6205ceda7d04637048a5d1155e4aa024877a3e39efe31a85967ab85927c4857622b863a0539e9a0c79e7e01b869e421908246f91de40391aa92883527b19f3e2fd867219d8486339a58d024cf8e31a85967ab85927c488ae1548556167859a15d833a20592da4309ec60539efe18e9e9a0c78a26401900e47791be40790860249f4618d8fd662184e69694637121a505024c14e7a6831e7439d1218d9f3a0ee8c520de83823f58096121842e946804e0248c3a3874a270539e9a79f806e0c79d0e7448a25430c14e7a69e7e01b9efe0c79d0e744845646a91de4018a270d4a5ca3059f3a18d9f45205cf8e7bf8c6a1659eae1649f1215d814e7a6831e2058a2611484867b19e5612a91aa47781c9289c8163e39efe22b814e7a69d0e7448a267c890c27b184567449d0e22b8f8e2058a267c890c27b18c6a1659eae1649f127bf85760539e9a0c791aa4779006954a5ca7ce840295750c330c867219d8ce69424a273e39efe31a85967ab85927c485760539e9a0c78c1a01d8a267b18456430900647791ab407903296850c3053a5c67a64fc30539e9a115831e8f08416))) (q (q (ReplayFast.packedGroup 6 0x25c01e11480927b8814e7a6831e7bf80967b184867cf9e5630380660d4900640391de46f901e45e908616581e27d08cce1a99f463af8f963468d227ce8da223488ee7d29f221e4863a1ab80927b89d0e744877a1df9f122208a3a2e8c21a16b876928ecc261f2a436201880e2b2808a09f48833198df216c8efe39547930539e9a0259ec61219f3e303831e11480927b89efe79580660d4900e46f86a67d18ebe421878e1a846a737b814e7a6831e11480927b89efe0259ec61219f3e3039e560198352404918a3f6801e08f833a22087921df9f1219886a5220cdee0539e9a0c784520259ec61219f3e3039e560198352404918a3f6801e08f833a18e86a72059e7e1a981da06b8571205c33a46047930259ec60539e9a0c784527bf84867cf8c0e79580662208351199cd5a79b41e30259ec633c80927b8814e7a6831e1149efe1219f3e3039e56019835240191de407859640391be4219d120789f4a1999f121df8f8e1149efe0259ec61219f3e795814e7a6831e30380660d4900e46f90869478dee0249ee20259ec60539e9a0c784521219f3e3039e56019835240191de40785960ce904e113466733c833a1988f021138d8a19f812204b8c7625a41e30539e9a0c780927b88c0e019835240391be421879228e41cb3988e09025c0927b8814e7a6801e08f84527439d120259eae0ec8a2a2e8a56679b900640284f647791e241a81ca149840a2059f4231881e27d2a466181861215d8e621999f463128cca3348d8a3639f3e3c2895e2e98b25312c096024814e072840a1149eae7b89e9a0eca56640191de2059f420789f4a007823e40291e241aa4661848e627d18c2237b860615d8c6240c840e0ce831e79584a20458cda1088bf218e804a15c4ba73088d2a2d4a45128eceba1ab48173358a39078c1ca14980927b880967ab8a2a3c08f81072c4527bf80927b8814e7a680967ab83b2959900a478906a28a8ba279b840e007823e07284b27d081e27d2908a0e4ccda12841e31e486123988e6e7d19f3a308a479072c4527b8814e7a683b2959900647790320c7a5360539e9a0c79ee20ec845295990064778ba618e900a478906a4078a2a2e89e6e13d8cca2ea8cd60de9f4215d97aa072876e362877a1eb8c621849f4a39b9f39072c4527bf9ee2959900e46f908640291e241a8f027d2a4661848f521ab40970249ee20539e9a7bf84520ce831e02581e20f39f3a31b8d5a2059e6e7c4811a12d81c9078c01e08f8452959900640291de478903241a81e20e484ea13ca56d0e4c33a0539e9a0c7908e0e7802e02d8bce31e857279b9f4218e811a33584be10940970539e9a7bf84520c783ae146a56640191de40c809631e83927d09e6e154ccd612f82df046841d025c01e08f9efe0eb84520539e9a959900a478906a07890064778fca40c851a149833a0c79d120ea802e02580b60309e6e04682de7c4855212f9f42258863a1088cca3348d8a3639f3e3c0896a7d288be4244553046814e7a6831e105841e18e8cca335876a95d9f410b7c11a1b184b640d41e30249ee215d85aa181877e7c4401f114833a1549ec60b79eae00780b613b81e27bf908e1498c4a0e483a9078c1e21549ec694b8f91312c1e20b79eae00784ee1549ec60249ee216a9f121599efe1df9971078c33a0b79eae00780b613b8c4a1549ec611480927b881e27bfa56640391be42183920ea85aa7c4877e3fc439302d908e312809295990124628fda40191de40c8bce0e48c7a7d08cd631a833a0539e9a0c7857218ea52e108508f312a56640191de40c833a0e8839a31e85aa95b4d5b13b8c6e0f9a4c9312c0927b8833a0539e9a0eb83ce92683a1078c5527b19e56045814e7a680661269f3e3348c0e0b79eae00784ee02d84520249ee20ce831e0d2900640291de478903241a842218e8c4a7c486ee12e86ce7d08c7a0eaa4ca16d83e67ce8d5a63581e27d14d5b744803a07382e605c4c4b1549ec61269f3e33484520539e9a0c79e560459032108863a46182de7ab801e13b80b60ce85aa1e8839a0ea876e0f98bce3128c7a3b59f3a15c9f42367803a356893205e401f0b79eae00785527b1833a7449e6e42384a612d84be7c49f4216a8c7a20583aa0eb85260f9802e0308d8a3639f3a25a8f0222f90c27bf865215850c30249ee27d287924249f3e3ae8db6714509311480927b8a56640391be421879296186ad423c5527b1811a0b79eae00784520ce814e7a6831e3e49efe423903613a85aa959900647790323f2841e1058cd618e9f4231e8d8e20583aa24c852602581520b3876940dc4520539e9a0c79035423c0927b8814e7a68f927bf82de7ab85527b184520c783ae0f39f3a31b881640ddf12072c64210581ca40c4f931549ec6114814e7a6831e1269f3e7958c0e3348066960841d0b7c5527b184520249ee20539e9a0ec8a2a0b79e6e2e8c09e12b831e2e8837e2e78baa0d1a5da3f04ba30c7901e40891de478900640d83462e88fc1) (ReplayFast.packedGroup 6 0x2e8cc623c44a3b90291e928ad14e3ff4a23452914e47548af0888e4e17248833cd88633a38ec91e5c21a8f847932db8d3d1e2c2a20b9434b01d83491e1cac62d58a351dfcb521fb8a351abcc8231f8a911a9ccf236246a33a8869f3938f1519ccbfe3978ca1198c332320a545073cbda2f881ce15b45bb475859b4538fed159cc1e32d435b1148d2d0d4cc2e34b42df0c7864a11792b9053cbce38740972f68e1d024c582315859901bcc2e34e401f0539e9a79580660b7809600780920c7806e18e8662194a5de7b18342045900640391de46f90323ef908697384223328cd23359f3e7d097967bfa58634c86a22eda4de919406f0b780921599efe96aa566401900a47791e2407906a16e9ec60d49f4a919806e15d907101bc2de0ce85667bfa5aa9599006477901e16e9ec60d49f4a404918a3f680927b8835a3989f4637b881615c81ae01b435b1599efe96a82de9599006477900a478901e16e9ec60d49f4a41a80923fd835916ec2de025801e0ce814e7a6831e137843e110803a0488bda33c857219c9e6e7d085767ab84ca02783750d4c0960b785667bfa5aa959900647790320d480961eb801e14d45b731e8d89165c12a2c9456702587a216e435b7b8a3ca1e586110d4c4fa948814e7a6831e12984f6107811a79b42df02580927b8814e7a683b20f39eae1599f39025c0964b680960d482de1de863a7c4801e0249ee20ce814e7a69d121ad829a7bf869e42191be403a5660ec83ce7ab9f3a16d8d5a79b82f20b496450d4c2de02583520eb877a18ea56640386b646f88627bf435300797920249ee20ce814e7a683b20f39eae7ce8c6e0e9802e15a8bbe32d42df7c4801e0249ee21e198a9078cc7a33c99020ea40977c4801e0249ee20ce814e74480960eb82de10281e27bf877e96aa56640191de407835263992b21909ec6165835a10f988e95c802a00681221be85b690a964d0d4c3ae0cea5aa959900e46f90860249ee21df814e0b7840a00786a67cf83523fc9ec51a9c3ae96aa56640391be42186a67b186423b646a7148809205382de1029f3a007833a0d6843e33ca5720489f4215d9e6e36784ce62641e307880967c482de7ce80920079ee20eb814e7a685626299f4a1e28fde62a86ee1489885078c14e7a6833a00780960249f120b7840a0789f3e96d835333983590b7c3ae00780927b8833a0539e9a0f99eae1608fd60b783527bf86a67d2878a41c46a700785610d4c33a0078fd60249ee2160814e7a6831e96aa56640191de40791aa0de9ec6315a5027d08cf211040977c480960249ee20539e9a0f39f3a0079d0e74483527cf8c1e34b8d362f68ce23378b5a91b8b25025c14e7a680967b1a5ae1a9409700780927b8833a0539e9a1a9809616584423399e5611d9f3d025c33a007a49e02580920539e9a40891e2455947e8f281c6205856e7d18bda3778df637c8c16110929a0539e9a0c79d1213684e21399eae7d0896e31597c63c88bb235497dd1a9c01e5e440970259f3e024801e0ce8272071856e199cbbe2f68d2d16ec01e1b045ab3078c6e0f98cb5158c7ba1b042df0c7906641b91de462901e404837a0dd8b9e000834d025df120539e9a0c78c0e0259f3a0d482de41b918a40481e20d143530539e9a303801e0249ee20ce831e0eb83b27ab8c6e3569e6e07883527b18cd204684b6107903a46f900e7b54353136843e00a83a10b7c0967ce81e20539e9a303823e7c480927b8833a0c7834640191de40790321589ec6334835215d85827ab8c6e0f98d5a0e79e6e12982dd158c23e7c4801e0249ee20ce9d12165843e110802a006803a01081222f68cf215c9e6e7d0857608884ce181a42a62286d259041e305381e27a643531e18605025c14e7a68096078c47679540970249ee20539e9a0f38c0e08f831e0d1900a478906a09c80927b8814e7a683ce0ce81c620585627d18576399860d007c0927b8814e7a6831e114801e08f8096120849a7b19f3e7958c0e334806604581e27ce83ce0d2900640291de478903241a841e10883527c486ee1b386050d4c0961209ec67958116114814e7a6831e1269f3e334806630380927b881e27ce83ce0d290064779032108863a10784a640391be45e801e1e883527c885ba3e5a3ee7d08db67d28f021db85aa22b45bb2e8814e7a68066303831e0249ee20f3834a40391be3ef900a478916641a823e04e8d0a16e9f4637b8c3a2058e2a288827d16ec14e7a683ce3038e663ac860e3289f4a15d8c4e965876d0d4c14e7a68066303831e0249ee20f3834a40391be3ef8665078c1e202584827b19e56045814e7a680661269f3e3348c0e00784520249ee20c79d0e744835219487a21599eae0ec834a401900e47791be40c8fbe10784a62e885ba7c8866723b813916ed79628e45670ce85aa31b83e613a839d0d4c0961209ec60249ee20ce9f1228a85667ab84b619941e302584827b1801e0249ee20ce8a6a2a38df209f81c615ba3be19485ba28a9ead)) (q (ReplayFast.packedGroup 6 0x28d51e308d91df02b8a91473cb462e251cb08a804d468c08a92c518f9168cc1462cb3690a51733ce9e7d440cf3a4404fa72ae8fa50a1c3360a1515b38f9e99454cf3a625434b30683493f0c3223f045631268561078c336078514f337a475153c3c691743770c88375152c32a15345470ca8549107c32a151437f0c8837d0e1c3220e1437b0c883790c9c32610744170c98415108c326108441b0c98419109c32610947e31f187e11f9c7c61f947eb1f187e9287c9f228743470c7834524ecb6224e4a1b27c8a19284c9f22844b832d78b813b8cb663b842d72da82d53b9cb663b94edf2d98edd3bbcb663bb49472d88945250cb6225049372d8893524fcb6224f434f0c7834d0d0c31e0d051274539125435d14e43550b747890b5402d1e240250df46890dd447d1ce447513747391c9448d1ee44850db47b90d944ad20244a50774809075426d09a46351334269171431d09a4314fcf44d8fcd425d18a425506f462906d3f6d18a3f64bb347791522ec512f4568bb12bbd1322bb512b44a8aed448d12e2bb4a5b4488a59447d11e29651274498a59446d11a296653b31483830c88381432cb5e4324a332b18b5228c65370a3a3db08682e53bacb663ba63c738ea3d92e8cb762e8478b2de87891e1c9f61e1407301ca3c5154c32615446370cd8635932c33293264432dea441434c336434643b31ea4393aac3363aa63f72dda3f5365c33a3654d930cd8d91201c7ca20148131f2881137ec9fe37e465f0cd865d074ca0207443630cb83610e9c3320e943ab0cc83a910fc33610f4b972db8b952e3cb6e2e34b8b2db8b890e8c3320e8439f0cc839d0e6c3320e64a3f27d8a3d28dc9f628d48cf1f488cd202c7ca202480f1f2880d25acb7225a4b9b2db8b9920cc7ce20c444f0cd844d110c336110444b0cd8449111c336111496f2dc896d259cb7225949772dc89753c8cb763c84f132dd8f113c6cb763c6456f0ce856d15cc33a15c456b0ce85698efc33a8ef42ef2de82ed0b8cb7a0b842e72de82e53c5cb763c54f1f2dd8f1d7c4cace7c44d5b0cc8d59927c336927436b11f83698fccace8fc63eb2dea3e994cc04e354821609d652f2d38b932db8ace2e465231a382c1947c1d60ae651b0a382321d682f32de82f18f4cb7a8f4650b2d682b9941c02e080650322f89250bacb7a0ba64f346f8e79934cb769344af31d88af193bcc22386a4eb2f38cb5934c2321d8a3d12e8ce4a2e864bb2a38279928cb722098a917c4cb6e92850cf7c490cd438d14e43864b744391f992acc2a32e64a32d289da2e3649b2a288a990acaae3d5a429924c5ee38e8e79919c5c63b264372d2a42f274891990ad1ea3b2641f4718e713eacfaa1e6640b21b81058fbd1ce43363e33a091c247fd2022d991fe3b8507b3a58b661bd8e3e3b84c4b31290798f2c5ee8f0ce3a3a0469f2de87621a74a1727c8a157d1cb6e2e45f433258c9e6445f3f20788597c8cdda4729f1347391991a8cb761a85ee309c827608886257b5ca8a09d4feb7b08fe9795ce823519e56474510f453910d7b1cb6e2b48b917abc0ba05e50e748090e579fcb6638d9e7d3acc3363ac5e9b1c298e579fcd4a3758eea293ce0a464458f2938a4a1634a3327d8a311dfc9f61df5e6f3278ab6035881e2658859795cdd6467d1a246747971d58b761e55d132de8795743cb7a8f8590387288e67eb58e70dc858d411d1a241151eb39e85c717191e9636cd2242858d75938e79627cc92216589b2a28a8617258972cf9101171d1ee47145c31708a8e17151033a38e3627c8aa23819101423d08e39c588f07d82222b282795eacafe2c086815e5c9f23818a1931acb7a31a46a31d286a13e4c95605f4af32c08af23e45103286910244391ee45391c648191fa39c8ede3678ec1593e40e471558390682b94d1ce3622052db27da4b94aece8e37752b32d3828e2de821a2b4a3d22e4929b1e982c137bcb5637b4d6f35b91b546fce0a4705117480911629651b73908e4a2fc51b32dd904e1d08a8e3c550af27da4b542ad0ae42a51ab07582bd461d20e43cd1a243c51833248d0a8c851572de87568f8514b2ad8c923a051070a38f95432caaa26f8b81430cc6e32e509f90682c1424c156013508f2948859422cb7a4224a7f29f8a8e422c7268f8455727d8555400d0ae400458b162905f473905d3f9d1ce3f95087342a3b141cd1fe480909e1e650672dd87423c58b220b9504f2dd87428f450373a78e9a2fc50332dd8ea21d58f2128cc7ee28c501f3078d2d403c8b224a4fff27d8a31042d14e452410704180160424ff33188fef3078cb93f7cd423754fd735b8d7a2fc4fcb3a486923b24f972de87323e4c2320b94f8f0a382c13b6cc4a4404eb33398445382d20247f4def07d82bd377cb6638f870e3b84d5307c81ea0134d3f20988a9348d1ee47a4d1b4418eca47391f1217c85e44091ee4324c83473910531ac74608ca3e1220cb663a38f362208ee2319d1ea312d1ee4814ba70868279) (ReplayFast.packedGroup 6 0x6d28e961bd907a47f9206482897a90391363f9911e2858e8209588421f58c8a03288a26b567df17681d618586229e78a429c58e369f78b369d5831254767df38d9a5e41e920a44d8e7a9d7ce066c4423b9d796a906fc1be08e6507005a5059f6c0869f5cc3e45867d39f487121bf96c19f4d6761c09999444d1121bd870e59e51db3ce8d4a8db51131c186ee1c296fd3f8d5f20bd97753ebc01a00e8201290caae9f4483b27c883a43f911290391163eb91c6095884239f4a1f022a4e520fceea46f8e8120ec9f22908a1e20f82563f88fae44591da20e483f20f884e44591c239f67d32a88abe57467cf2ce8a1921ac88e21a8a919f2cb2e28667c75768ab273067c354782f65aa67bf5a882f654567bb54482f65a767b757982f65da67873cfa7859ecc9ce24767af0c495299eace3e47fd1fe2e067a755082f65b567a35bc82f6556679f9e5a79b3da8f3e6cf67976c98f3a6cc67935aba78f0bd95219e2c2fe54967872cba60d9e0e70254a677f54b9e430bd96b978ede3a3af9e419decc926b1675f2cfa75d9ddc7da28564b792d88619d1e746577675f9d78e3638e96e59d7caa29d596b99cec2f657847f71fda73a18886b60a681d618585da0b08afe2ca8b4e9d797aa1a1a3be0718bda080801a1498522111675f1c9a7529d7a7736c496aa0bf951d93cce8e93c8ee19d7caa29dca7769d58e3638ea75e0bf96e59ddcaa269a8e3a9d882fe5ae67732a8a75a9d59b2d9dbc10a2e0676b39ea7672888b819d8e75654b675f38d8e3a553675b38d8e3a6e56757381a60d1fdc6b6185872a3a887f68ef8df21ef8f159d4e75251b830657a67530c4a74b0bd976d9cee73a18886b60a6861614985229d282c13aac6823aa86799d2c29a2bf97aa1a1a3be0718bda080801a111673b18887261caa7422d3a73a9d2a74f3ca8f566cc674b9d296065e282fe73a674b3cc9b299cee73a6cb8f3e6d267470bd97619d0c29a9cfc6b60b0673b73996020bf97859cdc42a1a167332d682c110cc4322fc670b6d085da54a9a8e6999b466c6820e2d98e3e41e89f22a98b3e481920a484a40e3f9911e2858256206883e0329ad29cb82f69c2828e5ad672f2d3a72b0c49b299c2c10a54a82f65ada70a54a9b1a2a982e629b889e25e8b820b09b2a9c9c7b67d167232cb8b819c7caa29c6ce062cfa60d9c5db222a88e062cfa60e9c4ce3a69b670f3d48f2a6cf670b1e782c19c1e6e23819b4a3ce9b399c0c2f65ad66ff7d1879e29b82e59becf2e6cd66f78f1a6f346f90798d3da663819a6983ac7b61e7a0ea283a34d9bbce0a41e458b38f858a48266eb2c88afe0ae66e74718d223b2868e0af60eb1ed879e83a66e36c69b223ca9b1d9b1c0f6187822290547f70a6a6b11e1c7f607f8785226e6c622651ff47f91399b7ce0639e66db00680fd9b5cd4a3ba66d33528dd59b3cc8a376650f339a50d9b2ce961bf8ee19b1c08293966c31f48b2520ec83a39f66bf1a38ec99aeca8e0bc65d31bfa5d19adc73e3c5512f44ba5e21f866b33a886819abc51236366ab13c8d8d9a9c6023258e859a8cb5a2c9669f1cd90363c5669b00583a59a5d0c640666932b4a68135acd7635a8bf19a3cc32203668b0a8815a0b8668720c8a919a0cb4e7d150df4798ec123eca1243788f999fd64e39c512b3a4912999ed126475667708492ba38f911e48263e7308814e8f96673231892937acdea387666f3a88f2199ac8262596667088828123dcae623d666344da3ee7a6665f142a431996ca6a2a38275995cc3a20466532079e7d95fcb2e2a689a61f6a57d993c08a204664b2048c322496647055816201365772d6a575423c0d6327908d990ce3e9584fdf04f8fde25d663f22f897598ecc429396637086a44198ccaf60af662f2a3828198ac21a0a06627087a531988c7d6285661f3508f21986c7d637f8ffd2a1ca8625d66171d882e5984d0f24838ee9217c7da2ce885e285660f6358a19982cdf68ef660792d8ec196de5b64836603059a44197fcb4e0b065fb2a382e597dcb4e2b38b8d97ccb1a24a65ef39387623c865e702880fd972cf523a38e3697265df1d5a5db3a88f15974cd4a3b965cf3a38edd972cd463b765bf020892196ecae63b74a5b2969ec221651cf2b091cd96dd0f224f65b33a38e363b74ddf37791be8f165af0a982f196ac07a03f48cf33b895e23363c317ca3c1969c82625a65a3231891d965c082202658f324908d472c23647264139048a11961c8f2437d0de442658325091863b9657f285a40e44f8b8195dc28e0ae50f743d91a595ccb4e560589f207989d95bc226013656738da5633a38ee1957cb1e25d65573428dd1954cc3a20365475938a1138bc8be2594e2338b8bbe38865432d38b8d92ccb2e3d58e062e0a41228664770a3a45f2d582b9916ce963b8642b3938f1545bcc26203438b0e285d10e3c38e45b5e9b7a68e71908c08e9085e9b294885579fc8b624d5897022880d480cd4a1c28ee9201cc2620151ef01e8082)))) (q (q (q (ReplayFast.packedGroup 6 0x9e883129d8688f11da119a22c23a18b68871bc86ee59c6883139a8759d9e7663a0687f66184126a1687733c844103ac0ea038804d84dc3ee4ad5fe3a1da136117845a7f8613784d846a7e1687787fa11211d9fbda18d96a17c94d5a0dcc360d7681f2d18ac27d167eb26d89ca56b672f1ef8622a18a836511a7ea54c9116a0d8622a189446a07a72e54b952a185950638e823a17695262cd8f562aba87644f91424368d2244d8e7a4528dfe5448ac628c8ffe54587d626c8d0a23c8ae6a1ecece1a38f8d9fac622a18952aa07a72e54b8f56185950638e8e8e9fa913a3828ee21c2852253567eba18862254ba81e9cb8b3654a8f562aba7e9a1dc9ca2e068735ad8f565ae686f6d08f326d1686b3da9b39a19c8b66c350373c68f1e3929035a18e81e0c4a72d916ce36916685f2cc8b81a16cbc62fa8e1da15cbc22f98e1da14cb3226c8b81a13c166056804da12d6b638e9691a11c0860238a35a10cbd22f78d8da0fcbba363683b0ea8e4a31e8f21a0de81e0c1a72da0ccb563ff682fa0b8d0e34298b1a0bdaf2a0acd1263268272d587f5a08c33a0cd867a4b9681f08ea81b2b08b461ef9f45a05c29a0b0661b2d0a619a04cae624d680f0bb8b1e2a28975986ce8e3428ac22d19f463c9879225e88b697292064368d2223ca61a3b05093089a4768f4828e0ba81fe08b9091a02ce1e30e8a35a01cafe2c086859fecf2a3a38e7a46f8edd1dfcac61df672f1ec8622548823a0bd96ae9c1cb563e3660b1a59b2d909c6869828679475c2260bb82ea08ba425377d1b63c7423b20191d69fe823a0b2c2f65ab42b70ad8b020b2423b201a7fa08e91d66ca9b121859a5e6cb8dde6cc8b3e381a72e8f1a7064719ae63488b5a9fc87f61a39a86a00ce923b2672f0a38f269cb67074138a8e0a3a3c64718d229c18e8a2d887b60ad67073b08d0a6c94ddf2cf8e063ca8e8e8f18dde47196ae34888623b0868e9fca7069ffdae634598bd35bd0363c58d6e3c648f73b0813623d67fb0c491d59fdd13240667f30a3a7ef2d682bd475c8061888616176952a548951e541952e2908b2e38e8f563818e7a475810a9facb8227295259f9ce9647f67df0a982e99e1ca6e2a288a59d8c3065134e272f68e250a7ce369e142270a782260b9672f44582b99c5e6961f867071af828e0ad66ff39e85c63b466e30a382bd29fcea229f8f1599ec95627865fb22d893d95bcb1a3c6652b08ba56d8d2cd368ec60eb2a88ab656550673de90657c7c52634d50674459f4629a8a6e41951172c08afe1d0a5fa2d8c7423c54a5b2d8881e2964e7f6cf8c926b648fb3a48d0a3b3484305b82e9201c23a2d3a7e6176862208ea6fe9d8a7de9fa86169fba52a3888b3a2348b4e2e49f4629a88fa1e782ba2c88f1699e87da2108e065ae86f29cba7061e7a0ea201a361210caa227c8e3a28490fe90391c639f8e7a21096ba3ca96bd210cb6a08486f2445a34a210880a0209f1d99ed69e6b59ada381a6e194acb4e9f9a6fe2d385da99ea52a381a77d94ac2122da8b4e2e58aa227c8e3a9bf85da9c582f654b951627495265468f52207a5299c5cb929ee667b2e48b962a889f238e96ba511969e5a88e0608389d258d96a69c58b62207a6799fbe6fe2d387f65a582f654267eb08ea6fe5aa86229be67e71ed82c99f7c62208ea6fe9e067631859a6608ea6fe185a76269667732d382b99bfcb4e0a382be1eda6fd9d8c23a2d387f61859a465a488fa1ed879e7d18e2269aa34e29a82ba2c88f1669ba6e33ca87028dc48fb2d382c91fdc29a1ad82bd0bfcb3a1f688f908ec23a9b886161fd969218586221fd9a5e0bf95051fdc6221fda6e207585da9d8a77238e8622176a7de9c7a7e33d48f566c967df6cb82fe54b67639d896a99f0c31251c67635ae8e3a9c78f565ab423b188a6e208ea77d9cbcc926ce423b08e8f7a1888b4e9b887f607586161769f462a58b929f08b3e3818a1a90391c69c596360bd951232495259c5ce8639f8f5238e9a619c3d6b29c2c2f654966fb0bd951d9b8d1b208e662338ea71d6e6c6ee104a24146cc7be1ec8fe746c8afe3e34b5f64a8fbd1fdc6221fda78120ecd163b347f754aa72e1ec8f8d08ec7f6188861608e9b4254a9b1a6998b3e6d1a6fa6a38aa6075907a481a40e28587d69c2423b08ea70e6d2823a1858f3a6e686161888b5e08e8b4e075a70654b8f267d18a962b3a7169b88b66176820e20e9ad508ecb5e18587f618881d6176823a6c79a929c58aa227c9b4a69a952e2d9907a0839206482a40e44d8fe64478e82095881a32280ca2109ad67c48ace6bc88a62cea6219c5ce3a38d9ba508ecb5e075862218585da9c58e369c7a76208e8abe547423b17681d69c58e369c78b4e696951e41e820e4828fe609582f6034823a6b18ace7d187b63e3676317681d638da71e9d84b5f18587f618881d61768a429e78b5e6918e3a6a4a71a9d8c7f66a04b5f1858622075a79e1768a429f79b1e6cb89f22d78b2e69a8e3a9d8820e) (ReplayFast.packedGroup 6 0x4f882f67c4925e4fd8f7a9a453c72d380420b3803644081764b78bde2f494264f093ee7c48b924f18f7a05193e63618d4683254272d3924a1f287d224a93dd502cd4682f53ef2d3910249287ca1f493c224a80420b3803605d89de71993c6051a0ad440d2de4928bd22f093ee32c93ca50293e250993c2440540b4fb88064cd53cb1f287d290d51033d487caa6a8026012804200d8b6a2d3a3824f293a62cf8aa2324a3aa8df8f7a5028e364408e7207591c21fd8e0a4da870295963831f287d290b54271f287d290d93dd201d32e4f088054fbcace275a5414f0c7caa6a8e064c448072f08bd232c92de3d48d0a2d088d21f2a9aa4928b6a8eca39e8e08f7a3248c9650293c24a88e8e0bd81d62018ec2490a8ba479822238292ba4d252df49287ca2f98bd22f0941e508a9a60bd8b4e38693fe4958e062b48b8e4b789d62748cb24ed93da1f6a3828df8d1632792c214992a54b7cb4e0bd92567b18f7a5099422507a9a64ff8e062f08be6386924a2f780422f480360b381764fb8d86051a0c28328d564b7a9ae4f69f1232c93b682e8c9e14892a5a6bcd1614792c1a6acac22d18ffda69c7ca2f98bc22b08b469ad69a3381a3a9a67cf528ec699b1f68d1680a69977f5a129a62c7ca2f98bc22b2a6b73878ffd4fdcbd22f78d8601082ce00d81762f08cb24fd53eb3ab8b25492cbc22f78d2e34a8d021f287d22f486be2d682b60b0891e2c8829aa639f12274924a3de9f4629aa6b5492c0420b3803605d8bc22f48cb207587ca2f78d860bd924a7b1a1063c993ea4fdd42e50894364fd93be324a0b54facbc22f48cb22da93c2a65933e4faa98aa6693fe3249401a66cbde2f98bd22f0a606381a3dd4f0d3aa4ed93c245493b9a65ca9e2ad94014facbd22f78d864cfa98a4fa941ea6493fd4fac0420b3803605d8b6a82d93f245493e9a64ce06981698f0c1931da62ce963a3937da61c7ca1f48929a60c0f6a5a5f433259f41a5fcd8a25d697b0fb8361a5dc3060bd9251492cbd22f78d8601082ce00d81762f08cb24959262a5c924a82dcd46051a0b59ade6b63c469734968c9249053af4eb940da5bcb2e47f696b1f287ce2b588a5848e7869055fcf8489fcda59c33e84a84727f5466b19a8b25a58cb7627e87cea56ce4ea5661072b2a105a57e95e3dc8f4e50c695f4e68f3e4e8694ba528f5e2fca94650b695b0888a91a55c2321744d331218d31a54c65215b694f458852693d694b2fc9412a51cf6a3d49415502d3e64f087da50250cf2649f3e4338dd9a50e8b634a8cde3c4693f2a68b81981cb3e9818a19955c9ba9554ed32d18a3528bca2e2044ec73b18ae23b469133438dd192ccaae92c68cb0488cf2a3266f32afa6f28f05d6f1a5a761751c88a2475627351962574de91274d9a223ce9a1d74dcf3e3d19a2d747dd6e74d9d1e11c9d45a4edcda73c8f3273d69370ce83361a2693333f8bf1153c322153692f02a80f9771c3361128bde0135d53771845a754692b31b839d77dcc2a0fe807e0d85d6f75b847611b9df575dcbca34c5d6f75b847a75d6927190a761a48cc6e159691f5c387da5c046ab3348325195c42219586a9a46cd46680691731e839da44da3e68d8f6a68a690f02d8399333ccce347690b01e810178ec0aa0e65e3331b83a13aede3a3ae8eb678c6907a41963e1c197f1a41c7121c29615a40cc7a0e868ff3dc8f5a73b68fb3358325313cc4e32968f302784caa3c68f728ba8b1a3ccc560df68ef02d85d1a3acf3e73768e70488d91a38cca644c902d50ee8de58b831250e68df0c182f6525616b31ea4c90d0c0660d05e977a583ce0f29f157a5e16a0f59e9506fc25a06f68db016a3b9a35c0c202d8969a34cce61218635929cc0ea33a4a634766af3368c7a255a6ada33c0668ee68cb1428445a31cd563b968c3207898e24e53cb4f393ca01368bf38d8f3a3b768bb2b482799adcbdea10a6b636168b73368d29959cf2a95968b32228c2602088110bfca9e0bf68af2aa898e2e041c3070811e01368ab2aaa8a72cd8b81974ce9697468a308c87320bb66632ad8c92998688f483921243c810a24d8a462e0645f07da45d887cde294461fb0208c26222880d875c30651261af1478d8984cc4e6111610707d8a357a7deb2850a1060ef9e9d7ace1320ec83ca7ac61337b983b686b521f0c4921d844d7d232497bd7d0c6ee0dca1d55e6d7927d0979a6545fdf00e85697efc96a3635f877e19fde87e846e7ef5fdf115845a7f75f87844a1321189f85848e122855845a802612311884567e55fcf8879fce11ba12184ae12aa239fc61179f8da23c46aa23612b804a15e116a2257f5dfd6118846e84a5fd77f584567e7689f0478171a26e89aa27a236118a025a27c46611e9fc9a26e2f2885846a80053af5048c924eb52ab322803600987ca4a992aa03e88a632492a146dc03200d91b58bbdfea39ba01d88ce232192863e88862338bb864688c6897140839da24da665ec8c9669867a3807845a88b6763)) (q (ReplayFast.packedGroup 4 0x2a7885d34ccce634c520338f920129fc75629f67c7290a7c5444e7d23b591118f0cabe8f0693f3d0a9b1a25cb2ea4f4a2f30e8a2d985cc6215965a331ea89506fc0a606f613333ca13184dc07e84d60eb2afa0e9140cb5a968434b08ca6150c7c31e0d241e314081e137dcdf22f68bce3638df63c869bb2d99151a6dc21a4224ed32b08ed1a6cce961b58ee1a6bc61a088a8b99adcd46a048ee53b8ce363b849bf43289be9acd146956d19e376643727da559635ce066358a1190bc98e2078935233c12623351eb38d91ea218486702b886620c63df0a982e18e0c7ca2f98bc22d5a6b5841c8b6a3060cb8328f663d59399832d39e3dc942d82fc69223e60af2bf82c14b1d2be4b193e23449421806d3123819335509cbd22f08cb5502cbc22f98bde2f4a3dd4fdcbde2f08d2e4f953f39db91f9346ca9a2cf8e063d58d1a28653ef8c2a33623ba0194b0c68e0ad52bf4af8d0a34592c14afd3da34392bd4f9cb5aa6153c71ad829a1caa6b14f0ccb24eba39d4b7d206492cd223b051032d5a105201cbe62f08e1e44092de4928bde2f48b4e4f193362018d0a2e48f7a3618f7a01082ce00d81764f993c24fc943205194094f9e0c20b487ae8d953c744093c6) (ReplayFast.packedGroup 3 0x292ce762928e85a7fc9aa324885da7ed33a35469f738d8d46a7cceea461a5f9951cb3a2a88c921f6a5463a1512b0a29129a64caa2a64438b1d78e4e088861e0e269ef4a2928e01369eb08780e609d69e72938dd1a78c1f60ae69df07d90ad220c6d61a48881a76c74e7434e272ee8e25a75ce4e3908569220ce362ce8e0622069d32b389d62e369cf3428d1659869cb2d087da635661f3a2a61da71c30251c69c32998b8da6fc2321d6a3d19ddcb3a9dd69b33258c9252267fb0c0831a51964a711da4a59f4ce369fe429f2ab829d23ecb4223e66a72afa6a5233cafa233485f))) (ReplayFast.packedGroup 2 0x74c2160746a232978a7a09e64bb29aa4b9a87cbc62f58a1e32da785a86c33a0cc85cda85ca7627f856e1735ed72999ed5a84c31a6c46a0f4c7931a3546a0b2b5827609e80f61896a070c0aa030c696ad795cad644081f621f8275448cf827d14e8727c8b3a4484e7738d9e55)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(7,14317711826952),(27,16868142848172),(28,22280833894933),(36,10351841726713381),(37,64345828),(58,3500750622851404937),(65,26887663753),(66,220001),(83,64343780),(95,27694546063),(96,211743),(111,12528190827145),(112,3500503850672786564),(114,6705903566475282489),(115,31590016667),(116,12252776573075),(119,201515),(120,16448427742887),(137,49888915),(142,28504847017),(156,24736245896),(161,4006951485453719178),(167,2292093904227692564),(170,6838640511356036),(173,96404),(178,30106239001),(181,10066995192540174),(183,5372130188567533093),(184,21381065870),(185,25543128214),(186,25543128206),(187,25543126158),(188,13078081645710),(191,2093475991198667276),(199,20075359784997),(201,10492233332577802),(208,20072003291661),(209,20079520534565),(210,34273574554),(211,20079519484420),(212,32945591468),(214,31871060013),(215,30646816933),(216,15691170269828),(217,31316855428),(218,44912293),(221,10347922430381574),(222,10351222040580135),(223,10351220965264902),(224,10351222039006726),(225,10351222040579590),(226,17548074373785),(227,8668436978553479),(228,8425239284634788),(229,300148345282963164646997562500),(230,12530342776454),(231,15829952975015),(232,15828877659782),(233,15829951401606),(234,15829952974470),(261,10488934797694474),(262,10492234943715371),(263,21035958691346),(264,10492234943190538),(265,10492234943714826),(268,2236207379969595496098),(270,26486067365),(271,12805221734026),(272,16105367754923),(273,16103756617354),(274,16105367230090),(275,16105367754378),(320,27971127435),(331,153383),(337,21043475934259),(338,21043474884114),(339,20217631100425),(340,20493313791503),(341,16797808044692),(344,34556181178),(345,31870799016),(346,32528492178),(347,32529540754),(348,16655125669522),(354,6903987312525075478),(355,10913279717174822),(357,4511425704497862283),(358,219929),(362,62247591),(365,17486886558887),(366,193305),(368,13081444705446),(369,195449),(397,31452124815),(405,2237519158301447690),(407,16105769883291),(408,26757124263),(409,63822508),(410,2309849960702910756523),(412,6489730302651714600),(413,2273154984022456765078),(414,13081982624938),(415,34154060974),(423,17626477194911),(424,34426681015),(425,17486885510315),(426,10492439491008010),(427,8142874722520726),(479,28642218644),(481,55939717),(482,25543126155),(484,59091664),(485,34274623129),(504,11406618723912196),(505,11406619797654020),(506,11406619798702596),(509,29578589844),(513,30250205727),(514,14595962014340),(515,15695473642116),(516,15696547383940),(517,32932193941),(524,15833181032070),(526,3507191623456684013613),(527,605636461957543821868088),(528,14250479009434),(529,28506688165),(535,1876493624525727752),(536,6849983777411741756),(537,15833180768905),(538,4439755275993715350),(544,2292234983700726331),(550,1097695851433646593772681),(552,15970888681608),(555,8985096327357593),(563,4313266632893740175),(573,920352631426940247319026221),(574,6849983638351935547),(577,4511953607518947994),(581,30646815381),(584,31730014916),(587,8670293210001062),(589,11759150178276422),(590,11757088458443790),(591,11759150178276366),(592,11759150178274318),(593,11759150042745870),(600,25012299410),(601,16383207118022),(602,14321487285390),(603,16383207117966),(604,16383207117454),(605,16383071587470),(623,2309826278947338313),(644,11970670340647492),(645,11969020535539732),(646,11970670340647444),(647,15696548432533),(648,193377),(649,6625265192346756),(650,219935),(651,16863167064708),(652,32805067465),(653,15147331848340),(654,195425),(655,16797136160916),(656,15421656855129),(658,13238136269230136),(659,196465),(662,558200063828146558086152),(671,17626462254751),(673,17005708940430),(694,30115183736),(699,7570346339377648666),(700,34283548319),(727,150285),(728,9024756340327071),(736,12393708111573072),(738,17622442815696),(739,30256771280),(740,34418833609),(741,34418833616),(742,34418831568),(744,17626477220583),(745,14868144796308),(748,7011619336587609122),(786,196411),(787,6489131755068493864),(793,196477),(794,49114783),(800,215893),(816,61182120),(817,13766485398046),(819,6561189349643294764),(827,8425243860378778),(838,2256100635178203156),(840,213885),(844,31869474987),(845,62232748),(847,8177645703238280),(852,6836921314907270),(854,61165199),(856,6597218146119605291),(858,4602202692574348450),(859,2365785021154449776290),(868,16448965138058),(869,34291410578),(887,2365785303046307806370),(890,65923812),(891,28637738137),(893,8988741414250158),(894,17212950832818),(898,211839),(901,160563),(904,125652),(905,64345812),(907,16383207119558),(925,605636461781207494991416),(927,17481623728745),(929,7516303142908367898),(937,8847113526539938),(938,1755833985655236539530),(940,16309915047562),(942,9023998540970557),(945,13378874294458428),(948,30254925972),(950,196437),(951,13449243308649582),(952,13449243308651070),(953,13449243308645438),(954,13449243307596862),(955,13449173917031486),(961,1206236493492571726492822),(964,17626477227246),(965,17626477227198),(966,17626477223102),(967,17626476174526),(968,17557085609150),(995,57768095),(996,16452052139151),(997,25952075418),(998,204595),(999,153357),(1000,208749),(1001,3479087575113048270856),(1002,13273313110947896),(1003,28494080651),(1008,10492233063878159),(1010,6849983638758523451),(1011,207631),(1013,4602202692570930850),(1014,204565),(1015,1739743749591474253111311),(1016,8952244919663712),(1017,17626462255263),(1018,168729),(1019,16317849112744),(1020,16455825723560),(1021,25012299413),(1023,16797136956100),(1024,221983),(1026,201509),(1027,16247378249803),(1031,31871062700),(1033,203559),(1036,17556546614943),(1037,4620674419198098594),(1041,217903),(1042,199475),(1043,34276195990),(1044,1163753641890540521332362),(1045,30646815371),(1047,215863),(1049,34284602015),(1051,204601),(1052,13484419343480888),(1053,211771),(1054,26268053304887),(1056,30108831769),(1057,2365587066995849880141),(1058,25953123990),(1059,1778637373695376494727721),(1060,7507628380734623),(1061,204607),(1062,208751),(1063,7753918713498756),(1066,222017),(1067,32805857940),(1069,201541),(1070,203589),(1072,16042292236455),(1073,208709),(1074,12393710260369481),(1075,1182631054819825848840),(1076,16311526184591),(1077,219977),(1078,213837),(1079,7426444391873566812),(1080,219981),(1081,211791),(1084,217935),(1085,189263),(1088,55937177),(1089,50687647),(1091,219989),(1092,6556823548657215),(1093,17626469597855),(1094,7498148007314492438),(1095,7588219999861902358),(1096,17485003862208),(1097,7732335187937758230),(1098,3811507764698901149215),(1099,276136600307386213720409092),(1100,208745),(1101,215929),(1106,6777925770116633144),(1107,33750894781),(1108,2292234987463289364),(1109,34274623126),(1110,5588935808879710742),(1111,7335878509758284834),(1112,30646815364),(1114,203625),(1115,16039071025796),(1116,2292093699007478831),(1120,1116621703383083115647548),(1121,196431),(1122,1155123526658519496760),(1123,8213791069264554),(1127,217969),(1128,1116585245166032083297414),(1130,29577262101),(1131,8354875116201114),(1132,34276209311),(1133,17556679805063),(1134,4277449768890374298),(1135,196473),(1138,6838365632402564),(1139,34418830032),(1141,6838846670838916),(1142,2365477362054419741743),(1143,4439367835568378503),(1144,4439367835577029255),(1146,605636534121101682309176),(1147,15147331818117),(1151,605636479971047367548990),(1152,13449243306257967),(1159,13422886437416),(1170,7516516384420976732),(1190,17690484113050),(1194,3898090006608138792),(1196,30249664153),(1197,23129574020),(1198,13449243309403679),(1199,14044990863981),(1200,75837),(1201,27431622765),(1206,32805065364),(1207,6904026835098589276),(1233,1173624313787088927804),(1259,15420057506400),(1264,591072403952642679733540960),(1265,34276210354),(1266,16248049867459),(1273,61971139),(1274,1201717365877137086182554),(1275,4403830242407389756),(1276,13414054902149200),(1277,53839532),(1282,99960),(1289,61179560),(1294,15415752863784),(1312,6415121025106489),(1325,32130567823),(1376,7753915220167812),(1417,1903046626415036092446),(1421,26885018142),(1427,193365),(1483,4511425704485265035),(1509,6129301867162806804),(1510,13767024890412),(1514,15212555105970),(1571,28636704409),(1572,9436912354597380),(1573,15695473642133),(1574,13700725567154),(1575,3027449752200131940872),(1589,605618015212231013468216),(1590,195393),(1593,2861373215735853896214),(1600,4258024128515438630),(1610,203557),(1766,2364611967298905595437),(1817,27702431825),(1822,32943220915),(1859,25550470806),(1860,25550470809),(1863,16247776430125),(1869,17484857541166),(1873,4205109735787696777),(1876,9022546548644389),(1883,4041780437443705389),(1885,16317580155052),(1905,3356741605425482884),(1917,31317904009),(1932,16035036089990),(1934,12530342776457),(1936,41482265),(1941,14665352819350),(1947,22556249461289),(1951,11759150178277958),(1957,4186036773160776233),(1958,910662335332033865887814212),(1959,4185825808144715817),(1963,14182967221898),(1964,4185825804378198565),(1968,217929),(1969,34418833561),(1973,26749511816),(1976,7613041099483272),(1988,59087561),(1991,31863177897),(1992,13273319565480016),(1995,32946901716),(1999,5912387943879447048),(2000,1097344459367994927898153),(2001,34418833624),(2017,6626916879590445),(2031,2208609392785905769614),(2035,7331291516149805),(2037,8315216164059693),(2039,32528492171),(2040,8315766739854381),(2054,28505338485),(2091,65894554),(2093,2199346890149040528927),(2095,3507191622838208725563),(2098,26222854753),(2106,14595412521561),(2113,11758256690336270),(2116,13766475698728),(2120,8176613294420616),(2122,8316453934626861),(2124,32123213450),(2125,45173385),(2138,16447352950415),(2155,8953285932843693),(2165,6414433824042008),(2174,31326309001),(2183,10774465837557287),(2188,4186038427002631731),(2235,4618313341031708684),(2258,4620285047109380204),(2259,24458340918),(2272,56732355),(2283,4620287392188786801),(2286,10280714513697284),(2287,32528492181),(2288,13238136266059289),(2289,13238136269205017),(2290,6777925768231022121),(2291,13218607067193),(2292,49888918),(2293,4259573757019726396),(2294,25543128217),(2295,25140472974),(2296,605636480078045203430456),(2297,64344776),(2298,25543124622),(2299,215881),(2300,34418825929),(2301,17626474052795),(2302,15489718391438),(2303,27836912270),(2304,1216004116748851499054230),(2305,15967659050632),(2306,14389124083849),(2307,213845),(2308,12428067177802308),(2309,13837351070856),(2310,13353362459780),(2311,7498501710496714840),(2312,51730597),(2313,3429363253768696981),(2314,17626477198519),(2315,11759152459977801),(2316,16454879108267),(2317,8670639898856598),(2318,32132126375),(2319,22860613667),(2320,41757838),(2321,15489719176334),(2322,7755151098061956),(2323,16935246204054),(2324,32944531635),(2325,4511425704489727115),(2326,13449243308358715),(2327,55915673),(2328,26883452937),(2329,6795940444041689148),(2330,10351220562611727),(2331,63530651),(2332,17480550775417),(2333,55918228),(2334,32139233448),(2335,51728549),(2336,10525355843785732),(2337,199467),(2338,64349421),(2339,199463),(2340,6777925769841634857),(2341,32928518309),(2342,8177645701639816),(2343,27295045803),(2344,8670227180917398),(2345,2021455024095250957),(2346,16042560671909),(2347,166669),(2348,4406374609231892),(2349,6147422235541944380),(2350,33200091796),(2351,5522757997423781415),(2352,207629),(2353,12847524401648644),(2354,15828877659791),(2355,201523),(2356,66940575),(2357,204661),(2358,31317905573),(2359,9058839049109166),(2360,4439367835572841607),(2361,15696548432516),(2362,32676104360),(2363,32944531624),(2364,605636534121242342489144),(2365,30645766788),(2366,31853726340),(2367,4638122701690072238),(2368,16247379041997),(2369,28494080647),(2370,53818516),(2371,31854778021),(2372,10774259679127079),(2373,9058839049895598),(2374,24607800974),(2375,57750549),(2376,57750589),(2377,10527142423055887),(2378,6836922120737924),(2379,67224265),(2380,1995748863672387177604),(2381,49888921),(2382,10351428197436934),(2383,32140282028),(2384,59093200),(2385,1182775452100950528568),(2386,20080191621636),(2387,20080191621645),(2388,16863704746628),(2389,12956661828607053),(2390,14962169425743952),(2391,16383070516878),(2392,13449243309435966),(2393,26267918594622),(2394,64349417),(2395,17626474059454),(2396,7929837080611972),(2397,53821076),(2398,32528492167),(2399,4510276845343252),(2400,605636479688402410175502),(2401,6146716136868451396),(2402,9434640316897796),(2403,910662335332034484363104776),(2404,3627909143811658884),(2405,14595962014345),(2406,25684168847),(2407,6561611423455139883),(2408,16448427479207),(2409,14321487286926),(2410,13764335571590),(2411,13081841052814),(2412,13449243309437550),(2413,13483184410629134),(2414,13449243307596875),(2415,16245767606917),(2416,30783661714),(2417,20079520532996),(2418,13449174320472655),(2419,13449243309436014),(2420,13449243306260015),(2421,33736451730),(2422,17626476149947),(2423,17626476148383),(2424,207685),(2425,13764333998724),(2426,11835482077740),(2427,17557083483807),(2428,17280321821380),(2429,59089097),(2430,11759150178277902),(2431,59078810),(2432,27824827527),(2433,1182847721010469317140),(2434,15406063711789),(2435,605581067610519321735188),(2436,11795577819421758),(2437,32140284584),(2438,2079100252196304100941),(2439,17556533999215),(2440,2310249382204698132),(2441,1995748863674132533380),(2442,14868144796296),(2443,17002750096008),(2444,28369302676),(2445,41759374),(2446,14595961211524),(2447,16383072373902),(2448,13449243309407287),(2449,3500961729889246852),(2450,2032968233056112577156),(2451,15696547383957),(2452,11759150178277961),(2453,16864778488452),(2454,33191962760),(2455,16454879106703),(2456,3885349735820743971396),(2457,14868151087752),(2458,16383207118025),(2459,17556546616507),(2460,16247378249867),(2461,605636533169198143663647),(2462,16454074603663),(2463,6147421822285566040),(2464,67224280),(2465,1163827537165161588665478),(2466,27824827531),(2467,16313948932740),(2468,67224217),(2469,166693),(2470,15829951401605),(2471,1211282219134160185159330),(2472,8811376985609370),(2473,6777925769848181273),(2474,16455422287015),(2475,16455819415183),(2476,12428894635348048),(2477,1807026913035714494762046),(2478,16999253881998),(2479,6852130092830222428),(2480,8811378329093786),(2481,27025822361),(2482,13449243307570735),(2483,12963877776316496),(2484,6633810993684193327),(2485,6886012573490379823),(2486,13764332950150),(2487,3470298135244037990968),(2488,29577264788),(2489,1782364085323434727893084),(2490,128660),(2491,28398357083703),(2492,2310319753499799065),(2493,2310319755110411801),(2494,28494047263),(2495,310076423789508079160162360),(2496,41480217),(2497,55933087),(2498,39903263),(2499,41496688),(2500,17479207809655),(2501,10315903189158404),(2502,1182847685960851025940),(2503,2310249386641485844),(2504,12393708110522960),(2505,7931631046589113),(2506,58781721),(2507,50688681),(2508,53835930),(2509,4510297602473679514),(2510,8951419473799199),(2511,29578589850),(2512,57770683),(2513,14589775378516),(2514,15414400696345),(2515,17484845742713),(2516,30106267768),(2517,605618015212231013462036),(2518,8952248132759136),(2519,7895884685961824),(2520,15418168782906),(2521,605581067188650991722552),(2522,605581067610863456788536),(2523,15102904762413136),(2524,59061396),(2525,11968745252885012),(2526,7472847048200788),(2527,41496700),(2528,41496696),(2529,15969947823752),(2530,20430504479),(2531,30104666143),(2532,30106267744),(2533,17484845740640),(2534,34125181537),(2535,34150089337),(2536,4618312379886754341),(2537,7893827538960438),(2538,605636479231831417322551),(2539,39907425),(2540,7754814358917828),(2541,15414409093216),(2542,26885042248),(2543,27421913164),(2544,10878110974494),(2545,15421656838740),(2546,11970671011736084),(2547,11970669802986004),(2548,2292234987870138424),(2549,32928516740),(2550,32928516757),(2551,25550470798),(2552,30098651769),(2553,605636407174237379394619),(2554,14039199818264),(2555,27563996308),(2556,27563998868),(2557,185125),(2558,15414409069080),(2559,7895341239425632),(2560,6849983638758520891),(2561,15212555105962),(2562,8636830859766420),(2563,8388131031955086),(2564,11760047558270534),(2565,57768123),(2566,30254924473),(2567,67224277),(2568,25550734906),(2569,28639065748),(2570,11836422675021),(2571,27425563245),(2572,32805857988),(2573,31854776485),(2574,4602480794114018950),(2575,16454885153966),(2576,32132138670),(2577,15147331832453),(2578,24469106206),(2579,3735817413582200452),(2580,12393710260367437),(2581,125635),(2582,125603),(2583,12393708110520397),(2584,6415533341962798),(2585,17482429012555),(2586,17346654817),(2587,34125181025),(2588,21240267294),(2589,16448965138603),(2590,3508850144804965242972),(2591,7894104549644843),(2592,32126884011),(2593,11978411898423),(2594,14594481679512),(2595,3534861210083680886346),(2596,24471720502),(2597,24206461151824),(2598,8316593791073325),(2599,11978436058758),(2600,25952075406),(2601,12393711870980176),(2602,12393711870976073),(2603,12393708111568457),(2604,31328406153),(2605,32140282060),(2606,15486618512532),(2607,13449173917819502),(2608,11758256689549838),(2609,6886012574018337839),(2610,32123213455),(2611,10280714513697293),(2612,62215823),(2613,14321487269511),(2614,10280714513697289),(2615,15415751233567),(2616,5318195439232651304),(2617,16448965138063),(2618,7890181238616688),(2619,4438239733014404743),(2620,20218434833935),(2621,16867596249737),(2622,10492576929961482),(2623,8952241020531265),(2624,16447352950406),(2625,4582072343223623208),(2626,13766483055238),(2627,12530342776463),(2628,6633810856246812717),(2629,16448428265639),(2630,3717096917742968366),(2631,1958964517782580133918),(2632,31870767271),(2633,4041780437427452459),(2634,16036111405223),(2635,11567326368388),(2636,605607921918219961953244322),(2637,17205151221402),(2638,17484845740144),(2639,26267917517371),(2640,9024755801114828),(2641,15419369124465),(2642,2236279510273802961521),(2643,30652320388),(2644,16655798593170),(2645,8668436978551967),(2646,4601497422166322841),(2647,17480969945697),(2648,17552508808857),(2649,16243074030117),(2650,15969947562632),(2651,605636479971046829891646),(2652,7050295146500632),(2653,30115967007),(2654,15691169469060),(2655,2346959973270007929998),(2656,15969947570841),(2657,31733160643),(2658,29583836825),(2659,58820127),(2660,2310249455769659924),(2661,8316453934651437),(2662,2180251026703606110732),(2663,2365587066789154579052),(2664,2365586926258362830933),(2665,59091651),(2666,32808217284),(2667,15487834337940),(2668,3608801138037805592),(2669,25953123993),(2670,4477021459884564),(2671,48062111),(2672,30256767175),(2673,10878110958104),(2674,605618015211955730813496),(2675,6062586482432542),(2676,30256766665),(2677,34290362002),(2678,25144671894),(2679,32805857945),(2680,29583815833),(2681,13484425798539344),(2682,14870424922247),(2683,2851421384130754590),(2684,605636407630808374082574),(2685,605636461779557018795022),(2686,4582493523708284030),(2687,2183723905202792456),(2688,30106223134),(2689,58801217),(2690,7085277397200020),(2691,7891833462525024),(2692,30120388673),(2693,3807595047698377874),(2694,16929735394966),(2695,1959036892734725892744),(2696,28368253588)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34111,get4 s34111 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34111 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x438a70a3428b4233894c21cdaaf21eba2e5530cb425e6a70a34288d234d8ce21af90e216c81d612194c2614c29a3a88685530ca423428b42a37aaf239394c25e58c8298754c357486026154ce30b38f7e33850e316c979a9c28d0a0758b42234823a44aaa9a3df852634da2da61494c21cd872a43854c38cd823a8b682ce8d985220b4a0c2530829a3a88686048a13205c8f2202d8e4e87b85829e954c30bd94c1614ca421a38ec647e910e5e59b1144ac5b238850e344a90e23a4a9926e050e344a85f23a4a9925744ce3a9f8fe116cd79a9e3a81e1ef85b1252c2f652948f32528b2516ce81e07fa70a34285b223c8ce2a6aa2da91fa18a1eba3660b4a0c29c99f6209383ca51f4ce323c8b5607fa81e3de85b21eea816ab180969c28d0a338a276147844e1284ce3ab180962d0ab2a4b787020b08296112a99662948f327d8b5607f8b6ea078f7a1e4897a16ca70a3428b422348d3683ba9aa1f58c323388d2a2038cdea748b260a6851eac18d0a2d0ab2e47e91f6438919e23c8dda22d8c9661445b32d585b2a059e29338cc323388d2978ac5b2a078f7a07f8b569c28d0a2d088d2ac29f1e78aab321b192deabb956aa74a8664376b33a078f7a0b3a36614882d2830817ea74aaee1c0871265b6b0b9c287aeac26b2f3b08e926a56b2b025a7da0b08296112a9966336b0b2058096234a0ee3428526148a7da110a99687f98a5ac1d2de66ce61a1c0871266c6aefa6a880e3098e7e8e76a9f4b79b31aa6df1e8ec6a7f0b392de1b187021f086b69d86a773078cb26f5cbca34a5b9f021820163dcb4263d8e066539bd66e79ccd6fbca6a29b85c963dcb422da9beea9d8d1665698f60a2aa99a9ddbeea649cce6f587024b76997345a995025cbba025677b2d3a7371afa81524ec14624e60efabda4895e6eb06abbab0a83b97999c9c0a203e60ef83b82b54b7ce8e4b760ef3428b4e1fd88d21af8d3683b823a9c987b62b3a3b23308e069dea3a183bcd0a83b8f7a8b7a0f28ec8246381951d83be0ee3819b2262e9a82a9fa73583bcd0a2daa0eeaa7579bac2aaeeac1ab2a2d3979a0af8b2208e85da1fd862ea9dab273de873690a6a77436ab26aa88b42a9d9beeab38e366cf579b08e8b4e23486be9c987b64368d362b3a3b23308d165e6a3a9acaeb0aac1ab2a0ad6a9b1c0995aaa6994dacac6be2348d364369526a9da0ef83b82468b66b272a88abe5756a9738eaa95ac8ce923a39801ac7e17a0f29f4dac6e082028ab178b2a1460f49ee97a0c2460939e81ac4c2f653160838ad82d28206b0f1258d35aafeabe548422b17085d208a856d8d2c6be9d7a349ac2ce22ac1eb069e3556b0bd9569ac1c5b20ad5bef3a48e8e6fb45b31eea81d16bc5b216b8a91ac0ce4e3c7512b55685f26d550df3a4912a4376aff3a48e8e6fa52df4b7a565298ca622c968df0b3a762a378e92325aa523b06af3abc954217b9495abecc2e30c8a3dabdcbbe2f68d29abcc5f218097e9838e0e20909ee9530d4c21a59559abbc8d2aa88d361de9a8a342aae683c82b6342aaee1eca2ddabbc2465486aeb1ed82b5ab9c7ba0ad6ae39ba8f219bece069be512b2da9129ab7caa22ad9c7dab6e88e3ba6ad73398441a17c982a176ad330d9161ab3ea3639e6acb10b8685ab1cc3e93d6ac33b69795aafc6025f36abb30b8e19aadc82e25d6ab32d58b25aabcb72209a4356e7c7026e7680b2d590afa0290adaaace060bf6aa71caa3f5aa8c6be0ad6a9f542951e54c828a3a48702aa6c8d6481a565aa4ce06696492f29a892da9ec72a1f05b9f9598e8e3199b9da8aea2a8945b9f1a5883923dce0623d5b5b1caa5d96a2ea7aaa49aae086a9b64139b5a6c98e3a94d86c62cc9b3e26d8aae47f8e966a25b5b086904ea6d910694d86c66e29b5a6e78b322ab8e363a589b647f6a9738d9b9daa4db260c495254d7d106698535b4d6935e0136a8f3a391fda9edaae6cea78aa9e9b25aa2ea6e9c76a7b2abaa8aa9e91fa042aa8daa2caae2d082b607581f6aa2aa8f26da85daa2d13e90397966c56a8702a8101235cd229038b422a88e0628488d63a1641326987da9048b819e2e78a5ac6a832d5aa559e2e78a6c9496f25b897620989e9a9fd1e61c08e0a9596a7b1a386b61af9a8a2d08e923b3aa7734598c160bc0d260b50db3819b15235c8d63b048f734890da2d08d1623d6a7307d82b5a9bc1d60ad6a6b2b2a9dda99c4121936a6354985f26986a5f07da552a96d1ee09d6a570a686ba0b06a531718a49a93ce0695169ff660a9fe65d6a4b1e698da3b16a4726e8d4e97e90f695565fb353a5f9a90c0160068171987cd0a2d0919a47ca5569878ec134fcace2758d3d7c8df223a06a3f07b81fe0136a3b39caa371718ec19b3e6ce1026a331d48ea289e6a2f6ad8e066a967371a588f989ec29a1aea73589dc2960b061ff87fa23689e86468bc61ff89da22618fa1fd89dc64a190a275a8ae20e399a25da89c7ce27e8a91954d1022b2a552a77662729ba625) (ReplayFast.packedGroup 6 0x2da98269eea1ea3429b4a6a4870222c608382082c22c58a9122cdb4a6c79a9222c9ad587ae17a8b283b287a6083abd8e566f5cbb66f55f4307d81d68d258f73308e222da88d234d92b663d98261eb81029eea82eac6a0828d6a39e8a1857a8d35dc79a48f7a32ba8de07d81f21ee8cc282c81d62d38ad22e382ce23482820879dc689d935a1eb851e05c89dea2d8e7e354535b07c81f607a81d64d6a63a1c39b3d771ccc22da88d234d92b663d98269eea82eac7ab1539fc3324a592ce4b99f424b84caf82ca6923dea8de32b852603d80ca07588d23a18e222da8d3663d87ae1488406a0b8e7ea7fa0828d6a39e1c1a34d66dcbd22f98e56a894caf66da0b2a378ff607c81ea07588d23a18b4e2b48b8e25ea6923de82ce0a0821ea3ba9d2a5a8cae1499dc54facbe62f787d24fa5dc72348d3663d91621eb83e6a0b964e9b38b3a46582c290382965309dc687f9a91a5ac21e07ca406a5a909da3bcad20a0821e07c8b4ea3ba9de4278bd72f18bd632c69df2f08bd232c68ef9018ad20a0821e07ca6923de8b4e2e38522a3b89dd66dc7ba9a448cb1f488ca354564f6c89afa59399b5a37eae69a460836c8964e8209ac582ccb4e9d0a9ae07c81ea075861a62382222b482822d38b8e9a48f7a2da88d21eea8de1eba61e02a8102225a9de34d853263d84ee9eea82e325a0b1a77c33289d851e3548bd20e869973819b2198edb3a6c59b3e2d0a639a5fc2962c58222a86aa264788d518d2db165f4a34a6b368df2b4a692a6b81ea088861aa378281a3bc2c20a5a41a05ca8b5a37c7ae0f8a61da2dcbd21f38bde1f4a97d9eed7da5f291525f760b38d682d282c58273248c966099832454983539fcc9239f9ac64549ad563dd8f66ce673b3279ac98d2c0d626b8c9e21760c32f18bd632d4fdf830a34a3f785b29ce9b2e1de9a8a38888d29d78d0aaa682b6075a7ba176861a6c4a62269767bb1f0a2e61cda7b9a19c5ee697673b3f7a0c28d285b26cb877a6a28b429d78d0aa1985da186a75a9ce82b5a19c7c21b1aa9d983caa298367bb69785ee5f360c38309b2d9d5c136812673b075a71e6c460c33f785b2830861a1768b428d282b60759b126978aa238ea755235cb6a0a28e9223560c38d28fde16c877a2348e229d79a8a3df8d0a9ce829a1ca8ea21a1a7a68d982d2830812213899861c19a5e08882b6393a8eea8367a71218d359cec77a6a28d0a3f7a34a6c49a863a4aa6ea6466fb028817198ee5662a8aac18d2c7ba3f78e226cb877a2349a8a342a349987c5d21708e4615b4fdf16caa7216c87b24408acaa778c3a2d5a98a07d827209e80820878b563f755831edaa713f7ce1e2fa95813a1c1f6440862209c80f6020a55122cc7da26a8c922a88b6a0a28e963b89206482920e4848e868fb919e28a88b2215881a2958fde0b5408f023a639956c80a02282b5447c0d67d64aef4478aed90dc5f269a62cf38d8e961c0a3e189bcbba2f28cb587bc08693d60ef2258cc1838c086ab46083324a3597c7cbba2ef8ead7a5c1c615b45b316c99b17a0c82e2a45e2b32491716d4c39a0e780be1ab59b7051a9f5203c87e47b880d66cc2ce9df420b2af820a09558a704b844d20ac82a90d58578d782d282e57fb33984495e6c6be34d4ce37a0a0e116cc5b2338a6f95e5cf7aa9e564f1c0870e6d451f7325982545bcb220b050e395691f5338c5b25e68b569e3a74223481fe1e48dfea6a90e2a078f7a2d5a70a3428ce25e5964ea078f7a45b564f3259556a74964d5e5e47e23481fe1e490e2a078f7a07b8b5634daaf630c86be15ba8b634a880e339a9d221f87be1eb851e5938c965e586027a599b254c579789ba2ce88ca20a8ac84ba65b564f5f7a61a5f15557325a111338c8d207f879237fa9aa438a81e3dea70a3429f1e3388e6645bc7ae8d682f6542870254c50e321e916d338c8d20b3a70a2d581fea07a72e7c78d0a14887ae820817ea74a7ba2038c92309a2c916cd79a16c8ce2438912b2d3a741438ce225e58b4e9c290e23de8b92330a3aa0bda9b1438cb42075a70a34290e2176912a2da8e363a391524b78702ab38abe55550e338897962d3a70a34281d6234964e438a3b28b68f7aa058d0a2d08b6a5fe50e3234a70a3428e2259397962d381d66158f7aa0590e1615cb4e2e4a2e633081068ea9f6a093a9b1438c8d234d8d0a2d0851e44a92de1c090e15fed7fa45492de1c0955618097f55e5cb4e9c28d0a07588d2388964e5e5a3b23dea8163428b425fe92de1c0852243857fb34291295e5c8d27c7564f1af8d361eea3b1530caa25e5512b55a8e92a64a739438cb6a45492de1c499b5338e70a342912a33890e21efa3b1438cb425e681d69c285b24388d0a6158e92593829a3a28ce217688d234d86be530872a1218685593ca426f4955a5fe9796593a6a5615e9923b095d261591f244da6a5530e8de53086c61c792de9d6a71e73154c30a68d361af82c2121a805338d12a438a70a3428ce2aafa2d9338d12a)) (q (ReplayFast.packedGroup 6 0xa22862997ec98697e60bf3d8a0bd233cb1e23367cb2a6a7c9ab7ca9aac56a972abaadd9ddca9e9dd69eb2b5a9e9629ccfa62966772688dd54aac7ce4aa508f2ad908d2d9cb6699d669f393a69d82fcb4282f4cffaa5891d2a1ca863c748c32308cfd67fc14605099fdad5cc7a1a96b5301280260806b4f3a38ecdad2ca0227f85699adceea294a6b5ad1dc5a3d79c4dad0dc5e3cc9c59acfeb366d2ab3b3d79b3dacdcf463cc9b39aadc8beaad6b3300d80421f3817225a427f03d827d6efdbbe543485b324885909fcad69e1827d9b0cdfea9aaa2d87ac9fa9b045fb17ea1e9acbc1d68d66b2b9068b25ac7c92a24888be27951e34788101ac6e3c6543635b0a6a359aa4ea9269a50bf3f690bdac5cb2e28469cb3a48d0ea7241ef07b81fe472a61d28dc7fe28d6b0b42d9165963c0d29636b073818e7199ac8be273a669878ce4e1cd8f1d134c4121345f3b7cea1720eda1e126fcc9226f667f99f8a1998bca6a98b63cb325a3c9901cbd690164e730ca4e5a4dc29aa4d564f593812a111485b0328859abdc5e617f954128bcfaa45246e30228a2d1b7c6de1b8657f6bda57e6c86af3426902dabbc55660e63e338da3e1abac0864ad6acf402834da8fc55656352dba8f92d9ab0c33a0cd8679aa7c086ab158e708487066396a9b30c8c2e3ff50f735390f53fac2563fa9f3daa5cc3234b6a3b3a38e36a8e6a8b2f28d2da9ec29aa9e6a7f38eaa89197cce61976a7b1ada731a93e5663b694c1a87cb1e0b06a0f2f88d2da7fe47e24a69cb1a58ecda70cf7e1f066df2a8a6dda5ace061d250e32ada9c93b1d0e23b15bc3016834d6d8dbc26d89bcd992e64a24768ef3818fc91b8c6e266668df272a4b19f3cc1a9716653075a71d25fc0b605c482f1f6882e25fa6519eec1d6530cb3e530676b1fb91019d0e50696a66cf3ea8a49964cb3e3f25c6f9649c6e327983d964cc96324981d961cb4a274a9c238b65472748b8d1fec7faa6a47b71e187b6a8f65332cda5232aba76943dcdd643d894182ce572087a44d564c9a22719591570d59a26595c1603d19a375483b2538a911d2c9aa23545b317985fe541455782c883a2b4874a07d91022d38b8e1558dfe1f5830225e85b2603a9e20ad829a1a39aae69c9a9a99891f223e9ab5603cad207d88d24408b4e2e3855630e880e1f287862b48276087980d1d2c5b20c0874a6a9580f38798072faa57147dd10295481f60208271446c53aa8c853d437cc9247d474b1d2a0b220ea69216c8f812dacc96324980520bc82e96448f71f6a5911d2ca0616c8302a8b830220ea0b22ce89f22b48b4e2e3897a16c9ab66ab8d0a235874a69c9a9a437a9d222d9aa11d2e0b220e8ad22d38b8e25e85b20c0874a6ab88d66ad8d0a2ce8aa227c8b6a23d91c66928e3a084a53239c9a9a44697ba322a9d220680f62299aa21f588b6961a591235cb3a1f68c927a6474b0c0883a82c8b3a2a88a062b48b4e2db85b20888e4ea8b874a176827a0a081d6a5f8a1a32091f26ad9aae342a5223b1474b16c8a0620ea0b20c0aa2e0888b3a27c8ad22d38b8e25e9ab69b3a546342874a69c88d63a490de471a99222d8a4a0758c9609e861e603474b3938ea21d288f63c89196350a5559b3c5b298ec3026ab48f70a68aa290388f69f398aa075a359603d806a74980d20ec30220e65932a88b3a284655f18797cd94cce3a32585ee7c864573259a898d6c6ba0b15e9b2ad9e998a1cad607d8786a7a91021f2a2858d3db123819b2d636d8da1e6634b38ea6fd8c2c7da8c262ff1a387998a1e41a917483b16c9aa91a6cb421a6883982cc5b282c4b8b2b389d62e25e9b284910a9039ec24719e9982cc30282c61eb3258a4986be2fe23ba00982cc2f6543608338199817d0cac215550db4369b39771cace20989d62275bdb1f3a5916efc5f269251230a6a5fd34fcb4e448489b27588262b3889a34f5b631f69bd963dce4e1d78f21609ce8e3a49bbd593e4560a15583179a71d4d6ce3a1798e79454cc1e32c4fdf1ba86de6e54e7f3818ec932bce4a3c848b336498a60a58b2520bd0f2442414f2ed814d1edd1ca20a45b316c8fde9a48b4e20b87b6a05a69220b958218885da82c8b4e2b48b8e25e8f7a2da935a07588b2a748cae9ee964e3258aa239f8d0a9c7a9924548e3a3a49b6132bea966c5a71e6ce48b32da88b26098cae2a88e7ea9391526b6535b9a4aaea20b4e7f6d2a2ce6a44caf6c89ac66a08ab68b348b3aa59ace2ad9b16a729b3920bcb4e9d0a0b22d38ad22e3a6923de8b6e2348caea3781d607a81f607c882e22c825a039886e22599b61ee87ae820935a63da2761478e7e01358f72da88d24ada7baa0b8c9687a9e1a1ab83a54d6e2764d648b39a48caea3781f62b481f220b82821ee88d2a878ad20a0821e2d3880689da53120be8de07da0b23fd81f20758cae9a48f7a2d38ad22e38b6e0b388d233087ba771825a63da2767d0851e27781029be882e02aa08222ca94e2ed8bba0b0a1ae95748b3) (ReplayFast.packedGroup 6 0x53e6923c98f7a950897a6ac8b7e4038856053961f5c388d66a751d333084021018271403dbf61559701053cad22d3a6923c98f7a950897a6ac8856440aa5e053a9e21f582b60889ee20a686c2146876a59e8d426a68c92998980d206e6923de881a6ac4b6b2b49c11215cdfea9aa0b1206cad29a48f7a95089d24bb8b4e6fe9aae3c992ee25e8b7695c8222393a962206853614eaa56187828209e80e20f881eaa5f8d52a8588c6626481b0e28b6a6a88e4e0e2875e40385da702a6c225e8a4a474919e3758d4263d8b12a56881a2159a99403c222174828209e893b02aa909215d1c247490e67b0919e79b8856376961e1f58d02403893995ce6c26ad8f2695c9a4943dc14a43d657338e9a9a6a88c9239c91d27b0919e79b8dda37597ba3438d4e62a851a65c5bfb2b48aa22ad93826fe9c1344081f605387fe95c82755c5dc121559715ab8c5565a66a272dd828e94d821a0b8815a3bf8166a89abe5602d61e60585566025c0b1d9a5355c3dc0a155970d626cb762c9a4023be8d96626572f6c18d4e66356c382096b959ee65aab85677806932d047c176047972d049c12605e55835a4a84a5ae96b656096a91b6c3024a146d31b486da5b086ce59d46db1b286da59e64af92b8139a56cb76a56486770c87da6ff46df71b97d67298c9a71c46d31b486dd053cb4e9508ad207daa6aa0291ee954814e37989d22196c733269ad1b1bc3025ad411f047828e05d6a8b2edaa89a8bce260d460b3a8b9ab120cc86e02b8831219cb4e2b491028e0a80a47b88662faa0b195cc21e95c5bc33059bc1820ce065aa5e574369b35478e08266441fb0889e5662381f607e861e4788275161c64a12a85866666c6bb19a4421da6c67088821a1da6c633528d5664f48f30b688f1b17c6a2ae1a8763c463d7b17a3d68c48d9e8c56c5f8c6a32636ea331b16e2ae85983b28746c5715599e9b14ec5239b8e628ca6c538d08e668cb6c4f0f283be83f6c4b87083b28556c470fca4d9b10cf526896acb01382aaab26c3f1cd8e4e22b8d963c56c3b2dd87363938a922c48f15385c60e385abf9b0cc266b0c6c37124a135b0cc07a0ffa725196c65a15b6c2f3038476a3363df086a3dd96dcd56052a5b63b76bbf351abbe9726c2b35189a23a3a5564649e7f4398e0a79f8a523b7594f3458d0a6536c272d2a545b08c7261f06b7f17c9149a99ca6a7d14c4b1bf9eae312a6c98afcc623628bba32d5eaf3a48696a994af31e887ba1eca2bd254c69e2c88349070cad2070ab7d1e2cad208c8b6e39387620d28af2adf878a2c58b8e2a489527ab6c1f03083a1070c1c20b965432b4a541b06eba244e47471d1a535b05c2328f46c1308780e69056c0f8cea166117a22d9aee6ba3c86c0b3a38f2e3b7512f1f1912db01c4461c8844919ccdb619c65279498fc1a4cc9fa27f8b0e2c4a931a7dcc262044b9b2b48b9921ac86a33068ff412abf96e4db92a3fa9f63da8f3a71244233348421832c6620e980be2a459cb83293925058f5a50459c767299c66888f5a67059c73d98f5667159cb68e9a263dc99c994ccf5694c6c0357c95ee3ca95e984ac02a00680f97f5e12a7f5847a1199f81369cda63336bff2238cc1afecde2152434f301834dafdc3b20d3400f0df800e0c96bf32b59bda01380e62276bef1af8f8d210c73a2105187461a8c5afacad62d68d521e7651b05ba519af9cd520ae6be3a9a910230e81f62d58aca09c880e1e46a0707da475a09c1f6a0941db62a830e52b41b306c81d99feea065a683066aa54539fe94520c1957dad0df0e213a30d6e4db92ad08f4a3dd9ce9ad0dcda3d39cf5a7de8fe7158f3e70f68ff3d0a8fd6e4eb427104987261a9f55f2d7da5f597d25f7a9ba5f25b8b6e29b91af7dbd61596bdb07caaa161bd86e3da8f5661c586f61b8f5e61e6bd75e28f325e167672aba765113c1221135b8b3d58f526e26bd33ca8f527386bcf2a88aae6c4671338da711432caae32490ca2888e71af2c21a41341c30a0827a028807a0706bc701f83659e5e79694d696f048843d9e5c7429e687429e56113555a1123279acd660d98265b8e96a5b6a5b3c88f7d07ecaca07eaa59af0db423d9a86e1d09ab1aefd1862506bbb0a282121bc82d5aedc9b66afc9c26af48532fe8c522148dba3296bb3300854e1f890b640866e32d3a6e1aebccf61126b2b09c828207c8a7a2a0821eaca6bab2de828e87a6ba707c82b5ae8d0e6382893dae7cf7aa076b9b186988dae5cb4e9cf479f94da6e21e78ba5135c3721356b933cf8f2a6cb6b8f0a382e99a1c6ae9a16b8b1de85b28f36b8733d844138ac9f627f8e29639ce3a17b98e59cfc28e9cf6b833938f2124fc94224f8a5296e49473ba91862516b7f08682edadecea23c4441b33584ba1066b770a68a25adcc0562fe88eeadbc84e1f844170468415adac0b202e8a9209b862933eccfa1116b670a080aa0f883a1ad8cf7a1f06b5f08d85c9aadc16aaad6b5b00c803e05c6b172cd8f5ea72688b))) (q (q (ReplayFast.packedGroup 6 0x2fd825a74f819a74542df07c8dfea9a932e35488c62c9892a2048bb62fd83aa90f825a5cb9e1d096c25a37882de4ca9ad26d083465cb8c8e4019e263418bb10b7dd723679d79096ddd23679dcd07ec03200f8179047c80e07e825a0a3825ea9a96c2047425f95089da2b48e22a1581f62da8beaa02411f2b4814e203a6929508b4e3de81fa27689d20e2825a0a382de2c88b162dd825e0ac8626474821e047963680f818a82e425f0ad81f20978cc2a778bd50b7d6ba1a49695097d6368ca425b2b4a6929508b4e3de814e20381fa27689d20e285fa0ae81f207a81f6388825a2c48b1a3bc8efa365a5365b0825e1298e220b085621b0848224a84521468492a7d8cc6895a03e85fa39e8a2a35e045806692082dd097e5360ae81f607c853614e817e11483ae0b084921588482a61892a04c8812a7d825e2f189de9008d5203085d61b4a36620ca1d9096cad29a4a5422d38f7a07e89d20ae81f638881d6053880e276838a17e8f2619482c21a3825a79596c294d878a1b1aa921798e3a1e690a2429a40e44d914a6b594c26b1425b0ae81f22dda1ea14e8bd614d82c2120856212483ae11489de096861e16b8de520ce0a688f8c52334a52516bcb763c08efeb1a85ae2c9ab6a231817916bde2e7529d7e76f9e3e3348d9e929425b0ae81f22dda1ea14e8bd614d82c2158849207a825a0a080e20f88f9e39385d2173aa1616b856e2f388313e7cb763798f02b1a817a2318b267799e2e78f85e63679a61379e53658d425b0878222096ac66a0e84092f5cbd610084060a0ab2a231a625277e25680fa17e8e7811630380668ee8b5e04e465307d8e221299c0a194853e3308cc611482c2124856212096c280fa17e8e7a2560198cd2045813a235cf9e0c9465314686c20b0438b3c9829a1e5aa5644685360e2a45e27782b9097c1f2097825a901a62507ec80e17e81fa1e596a107ec65220385fa0538b7607e88d5194c80e17e814e17996a26949c0a1e241fb9a48f262d3a5422b489f607daa6aa02900e37f82ba379828e07e8651235c8d620385fa053a6923c990da1a496a26b8a5363818b3e1b198da3f250db235880e17ea6923de8f262b496ea6f29c0a1e2853a6d3886e23cce3a99448d717e9af1203c302053462709d827a23c853a18982ba9ba8b1663da95a35e88311d4cd0e43346535ba974a5d096ce5c986ca1a485e6324a6cd17ec14e9a48f7a17e81f62b488d24408b4e950aa6a30e880e09d8222086abe21768dfe9a48f262df85564039ee20ae82b60a6868e1b0851a1b496369b345fb9a48f262df8556234814e9508f7a2b48b4e17e89d62358e22194853a3309c0a8208cc643681f22028751436e0822349ee296587538df969e1f696a9194ce223c9875214d8652474a35a21b88f2088ac661b4a08258da35d23cc2760ff827921bc21a2e983fe09d465338888d225e8f262dd81d607c880a194886e94d821aa89a4423be88f22f18be234a930e3819e2e7848d0a1f693b121bd0da21b465307a81f22dd8222393a962187aa1a0a0a97e03883e201388ca17385d289d989a19489fe15b50db15d95811d4c8d225e9c0a146838a21ba9ce1798752277c1d656047531468d363609c0a47489de0ffa65a4369ed625d8b1a2c78f220af87521b050db36084f659e49df58da2c9235c5fa9a48f262df85562b48b4e4ccaa265ae45fb9a48f262df8556234814e3de8b4e95089de23585fa15d85e638e90da587aa0a6c781d63c992c25609b0a94d9c0a91086c6478813e97e90fa0a390aa8bf82c1587e6929508f7a0538f2623585fa4368e3a179881a9a4a5423de814e3c98b7e15588d617e90da23489de15daa0a075961e5609afa702a44247896cb04faa45587cd0a17996aa1e5a5361b1aa4a1a49a81436ce3a179857623489de3c990daa8281d66c592c32cea60d17ec5fa4b0828e0d29a614b0c5fa9a48f262df85565ac45fb9a4814e2358f262df855617e92c25aa828e702a4420d2999e04faa466df52c35d8a4d26e145fb9a48f262df855617e96ba0a3834a69a45fb2a8a6923de814e23588d295089de3c98d0a38185fa1e5828e0d2aa0a075a6063a49a4517ece069a48f7a05388d295089de3c98b7e15596929b1911a584969617e85c682f48d79a48f262df855608682225a4821a9a48f262df85565ac821a9a48f262df85565aa8e3a179821a15596ba206cb3a2a8881921bd6d25b296e25b68e06235481b3428e069c7a6fe07592c1053e5429a48f7a2df814e7c489d6206900e21b9ab1403e9ea2b4a3821e19806a02486f2df8ad29a4a5423de814e7c489d620688563c98e22403855621baa0a086969921bcf262dd8222393a6c609d853a83b886e7028a925c5980a3259e21403c14e9a48f7a7c49a9d206cf2607581f66ac9a9e6ad85562069c265c29c223428796a648e926ec481bab8821a702a44265c813ea919aad053cad29a48f7a215a54225e8f262d38b7e20689de4bbaa266ac9aae403814e07d961d) (ReplayFast.packedGroup 6 0x218caae38d8ae62b791fd20bd1d2a819b111a6ca066bf9b2a6619ae68d39aca355882d187d1d2187a5361b182b6a81868ea84831a6ca84826cb461f0c691d2086828e6cc9b2a934aa0a6979aca38e85e60ae8ab62ca8b5a2d59ae66cb9b121f68f5a63544d30c69aa1074cf326ad4163474a5361b1821a910828e05b82de05681623b581d2134931e4c69a5e3548e3e6cb8e8e164a562481920a3489136187876e6aaa5766b9869a62f86ba37b879f6caabce9d79359187c21a4748162134a44205682de4c7931a354a53607485921b19a5e38f9b2e958920a44d9206348a40e09d9b122cf9b2aaf3a75e9b7886292485da1a397ce09ca7f203d911a6b94593ae49b29134c1621348f3eaf0a535163d05e16344d3a81831a13481d2058821a910815a0b7a5361b1859269292f26ac9aa638f8d522ab8b2ea829a9a6ad89c2aa3459313481d2058821a910815a0b7a5361b1879e164932e6999b1a3548e3e2a68b2e47f89c226d9ad21879aed164c4d23d38592086a44205682de4c489c226d8d526b1861e6b84f4f058a5361b1879e3b892120428aaea258b822e9cb366c7479fa6d81623a39329164c4d2086a44205682de05b89c226d85924b49976afa9979187cad61e7459313489c226d8ba60588e36074a6ca187920a69391362b585912e9e9b6086a44205682de69d92eaafa9a791e7cb5a1e7461f26d89c225e84d2058821a910813e94d86c641e920a483913641185922998ad6aed8e7638b90a662b45930588e360748ed6086a44205682de2de99b6354879e2e98b5a176a6de6bc44d30748162086a44205b813e94d86c64b392e20c692eea6d92e641e920e484904604282764c3a89627089b64bd92fe99a8e7635084d24ab42772d581f62b2879d074d1d218781d20c69319074c61e05891d23d393b231a8162086a44205682de474a5361b1828e587931e6a18d523a58ba609d9b2a1768592957aa06074abce013a3e203ba739587c31a18753b3187816247493b23d3cf4e3d09b294ecc61e47493b20c69b294eccad618791d24ec831a6b253b31878c6a05891d24ec8e960c69a854ecc16294d86c63b8920e467861e058821a910816e474831a66193b26c98c929b453b32719b25429cd42134461f31aa5361cc816247486c66aa9a723a59ab23cf8ee2484810a1878aca2b59aa66a689c2a25461f058a5361cc91d26aa821a910815a0b792f24bb8d526ac8f3e2ab8c6a69c8e961b1828e2e98276176861e164a3e25ee81d2327804e03b9a99058d61e0589aba93493b1058c1622b5821a91090a605682de94d904e4ce8d525b2c7aa2e953b35878162086a442429815a0b792ee4ec561f058821a91090a605682de474877a0c6931a6cc8d52934aa09058d0a6474a536058933a4c687420c692ed429d1d294d933e4c7874239ec31a4bc4163086a44205682de3548162587a4d21e5a5361d08e7a429967b0c69ab5429e5361d087969348e7a42990cb0c69ab1429e5361d087969348e7a2cd831a9b09a9a6928e3a4329aad39ed1d294d86c66b29aaa6a19a5e6ca9b2e2ad869238e85e61e690a644d8e7a37faa6a9d7561f94d874247495826ca9b2e3d69aa9560ebc23d59ab63dc9b41058d1d26cc9ada6d2ab3a94d91d26cc9b4a2cd831a6ae8aaa0a387a237ba7f26c89af6904a9966d14157086a442a6f815605893b3354aa094d1e4422de803601099b6a6f81794cace966a452c33818e3693c51d34ac8fc1446ca1a23d8e7a0759aca1768ad22e950dba2b8d5644e90e6382a5ba90b50a317fa2ad2a1e56e2a1491f2d289d2247500f01f82713f0e6920538f81097c25ea9a4f9f1eba22d39dcb5aafb4de79898281365cf269a44d071bf8d563a58eed32bc95619f4c8f2d6aa55321cb5aa878929070c21a0704bd7a01a8152ece9d66d64bab5e983060c4960e94d94792dacb6a1bf87121c2961a44197e12dad7ae61a98020c186ee58f91065fc49df0ce833217048c73ce8f3e617483f3d18f2e6194833300ab6d1e2c2a63a887561a146d32eb8381003cc5633584b20034653923a48691a8baa3f04627888a1c612ba09117ec5fa84083c67ce45fb0cf83d27ce45d71b98d563d08e3620f45af0e7a91632b45638cfa22e12ca1d10bcc76605b8f222c68b2225d8a8a0bc44832cf8e064d1438b03da4150d1eb463d58f6a71442df087a601096c9a239d414f047814e9a48b4e950825a4cb93260d189da2da9ad26c68a9e0b79b422cf8f266a38fca0c091fa5ad910e0a3a51e2864347047814e6bbac6e0478ad26d093269a49b363de8f262d3879694d9c0a1e2aa26b1a998e5b29b050b7c796b1b425b0968ad237faa6a9a49e560478f262d3880e5ad821a702a44204f93266bb9b42663aa26a919b05096c11e053ac6e95089d22768ad20478dfea9a932e9a49e563de8b4e2dd87960a3a5360869c0a910878a0ae8f023bf8efa14d853a3fd81f22f584520eb82c2158848212481fa0b780e202e80b62a4a43e321a932)) (q (ReplayFast.packedGroup 6 0x2b39f122b88ae659a96562d3a6822d0a9d25999662a738f7a596966e986a5ca3a3965e4818e064924ae77c482f62df8ae252e85565324ae32b98ae23ca8ba52b8cae26334ae72b899626548f2e6574ae32b98ae262a4ae738090662b996663c982f642f4ae738090662b98d960bd8b29430ca6a3c450bf9a494c9429cb4a7b14d973658e0141de8469f55063938a685411c4e2a5b4fb72cf8fb53fec21e0a04e531c286f662245cb2f38e5215bc56e1724fd31c787c1380ce02632483301788313edca9e2864fb3b139ea93d3c07a0804f3302288093bad8de1bd98f93b8c73a4244a2b4188a2aaee4e036318f5662f4b630bb82ea2a38b222d84d070e7a90e0e68bd200591d5312c7da7c94ba73ce99552cad4ce3d494c52bac4a614c4ae759a8f525984ae32b899563db995d2b8cf5a3d89951291cb4e2e54a170be94c9265d516345952d25fc4f2a4049470f18c52213805e302abb21538d12a38493f0268c520f18381079ca0e0794263029826203e48bba2c8406222aa6a04148ab0f990c1037d0c63ed80dd215c0de3ec8fb642d91321f88d12329482301fa9791fcc0829a347e70258d39079d0be079479f0a3a7711a6e55220245d713b897d164d0024858ffa43c8146351893d140cc1a1f9a6960c744d796a82b9134c30e05595210e2c34a2c8a5ed06ae52a2a441631868e4e174415794d821a91086c604f91d2058815607c81ea074931e4c69afe991998606a9aaa441a9b64139a5e6a19b3238f8e963558eee48390f241184d65f3a72e0e29aca07ec81e265894106ac1d247481aa6cb8f5a6ca41ab07491d2055931e4c6821a91081ea07ca64666181f66c481626bfa5361b1828e07e9aca06a897a2629ae62d685021fc84d26cc8d56164802a46882c26cb8d021a38b3e3a38ece3198ee5164cad66619afe4c6817a6f680a2b0488aa1768c8a6caabce17544d305591d207481f607584d106ac1d24749b2e47481620749afe16488222948a4607e81564c7931a086a44207a81f2991998607d9b124c581d604f8b3e1a69b323558e8eae8a5b63f490fe22d88ba2858a1a3048e0244b806a01781a91a6d1d205581f60749b1229481fa6b2821a075a4d2697869a9c79b291a6c5da177a41603d97cd164c1d24748156086a44207d9b120589afe075813e1a6894243aa40e1649b2d1a6d1d2074821a91081626bf931e05581ea07c931a991998607d81d63559b32134e4d2697869a6cb41fb07491d2055931e4c6821a91081ea07ca64666181f60589afe075813e94d86c6207899607e9a866cb8e921349b329349a5e1a6c69a471879d1a6db1290385935309b29134cd5696041fb1e58c6a6cc9a5e3558e3e9848941074c1d205581f6474869a07481fa134899ea25831a05581d644fa40e215a7c9074c1d2134815607d81d6086904e26785926d141fb086a53607e904e25141fb560a535074c4d205581f607a81f2058821a910813e94d831a26781fa2b892f26a9a64665c8d56074ac1aa254ae3acda5361cea9b644184d2267815607d86c62b89b1a6a39a662a68b2e3a5a7a92b8c99e3b58aae9c48862660882f2678d5696d8eea2b8a88d07ed2ee1ce81f9134c162134882e0588ae66c3815607d9afa2cb8a9a94d86c6441a9b66959a7e38f8e962ba91fd20bc1622b99b0e055930a4c181f66be8b2e2a6882e6b081d625e89b66b785021f58a1643f8e0a0c69aa2441a9b66959a7e41e8aeb3cc9b092b9c1622baa535140c1ea07c8502afc482f058a53620b8ae66c38aeb1d084d12b9c16220b815627081f66be8b2e2aaa5361b18ed66c28ae63a391fe38f9a560c687326a8482f94d882e2b987425604ae794d89479e6abc120bc15607d861e075821a910813e94d86c6a2b913a41d90e6382a8c22ba8ae620ba9b6413873a2519b4aa319991251d106251a57e6a5999639d9eae633482f20b90c9251e642a31996920bc15607d898e075821a910813e94d86c63b885921d0967a05581f607591d292c869ba849aa5164db2292c9b49055c162474821a055a9b641382762ca85926b69b326c39b466a59b226d28aaa187898e9e5a9963a4a896904913e6bd8d229afa7f1164c1620558b2a086a5361ce904ea6d9106474a44204f86c62e99afe6ca99866b29a8620b869a6cb8592207a75a3558e7625198be2ba8c492e9c21a055827694d873a413a9b64418162474a44204f86c61878ba62aa8d066c19a7e9e5a7123a589c247f4d071b18ee2663abc26998e3e4364ba7055827618781622caa5361cea9b644199766939a766b59ad238f9ac23cca5361b18d562678d06218a88d2cae5362b596c9187cb2e2e9415705891d2086a44204fa5361b1828e1879aa26aa9ab24bb92f23d38e363cf8ee26a6815665c82ba2678d562ca8862ab64ee33cf8aae2638862a3090e643c913a4838b822b88ee13d3d1d21879aaa94d9582086a44204f861e0589aa24749aaa6aea4d2a829a9a3d390e644e898ea2a9ab53d3e10695d9a9d) (ReplayFast.packedGroup 6 0xa528b362e0913e34896763f253174ed941e50394224ff898e3dca896381931644f522f2d5934aa62922d4d2c3164c749432db863a27e8b4e4d289424d1c28e4fa50f32b49345250d2f225083024a049434d292f24c2965a4ee94324a1881e2648f4a3b98d4648390f20518941596d34a4bc930a3db96ce49c9292a4f8d46483919e59656cf0c092f14d2d2f25b393ba4ed8f6e05392424ee8abea6993be4ea82fa381a59249c91f293491364d693495b3d6ce4bc56db863a04e116a2615b3c14e2d3804200d96ce53dabaaa6996da05e87668f48a6e9a08f260c3925e496925649392321a4a97238185e61b2a6cd5b6e442ae38a6e3bea6815b3c14e009803603fa9de4c28be60108bc205da9a638696ce0be92864a3928249e80d23248e067d556cf2f98bc2386a9de497925a48692564938146a5c8e0682e534708693455b2c316496567b2b1a38159ace064e24ed33b4a7daa6a565f3b28d22907565b324a67548fc31248f56534c28bde0108bd200d8a121ce814a3558d9a05e83aa81da08615fa06d587e9667f552ff086804200d92fd560cbde2f98eae2d3aba93b9c6d63b954f708c804200da9be05ea4413b9ce963518ee5533c7ca1f48b5a24653b33a8932b2db8b4e0a6a1e94c5cd2296453070feabc54bfe53691092f71ce81794b9c7361f052d37e29fc21179ff54acda2a1b39be94abd8763da98694a6dffa39ba03d492c4ee93251d3883864a89c51ab46b901d468e4162b5a49944bc8ee807511b30f9c79432c47e2084d673358d65284c73a28481560c494d5284c73a28499852caca124468b2a2848742432a74e1c987321ce86c62ab8b3644b999a66f89ca38faa8d44bd0ca2ca8a121d0a74e1ce8e926658b362ab86c638d89ca47f4e73125ac45284c73a664924a2844b2b1ce9989284d1aa1cc873a1d086c62849a6268d9a0e3ca8aa24b085f24744a134688e9244b929a46a87321ce87423d48b2a66b9a1a67d8e3a2a88b3e3818d0a9818ec207591fa47c910e44d8a129b7a3ca39ca3c61f585da5eb8c8a09f95012cad1aa3d491a23a4912e4a6873a1b1a566481a40e3488b2a5308b3e38181d63b2868e9b84b2b3d499e62d38b2aa7499f944bd12e1ce99754a6d12e1ce9f1267786c6468912e1d0873a7c499e246a99d63cea45a4818d224ab99d22cfa9ca4a652af1b191a244b87421ce9f1267891aa6758f3a916920e467879225e89d26738d46a44929b39d988546ad12e1ce828e2d399da4a68b9144bc73a1d0912e68f873a1d0912e68d92ae46a99f669092133d4a96946ac73a1d0912e46a92b254051ab2d287321ce874244b99ae38e9a3632489c64ab8a9e27c820e03485f22969a062748b962e38f261e98a668f0a4463e982da46a512f1ce912e4849a2e3ca9a31484d12e1ce8f2e3ce9a3944bd2ae1cc873a1b1912e69899aa669a56638d91be4b3512f1ce912e68c873a44b91a241e920a44d92ae68b8e068f191d34ac94f544bd1a241e920a44d8e3e44bab7e484512f468907a482a3ee44d92069038e3e4ab8a9e49287321ce87421b191d268e8c9245285daa18821a2b4a8ba98a81d603289c69dd912e7cf8b4a9519a01474d1a241e920a44d8e3e4ab92ce1ce91d253e52cf2a78c92ac152af49291a21cc873a1d09a0e6679a1a4b392ae4ac94ed4b3cf2e68552af38f907a4829136adf9a11492c7aea0752131ce998d468c7261ce996d44bd9f667b99e6a9399f13cccf320ae511b1ce998543fcf2a4b043230c88c5645750eb0a3a731432c73a66450bf2a691fd3baceea837824e79e4eeb09182427b64eab3aa84462f68569074c1d252b4e032078992351a812a2f4a57654855664b48b7186a6651d1ce0a4398d46268a6b50b5c4fe14d428b3ba9f1222d8ae20a282d662a83020538b4ea748746295993a652966e8f790be04f9886a919965295df120b58b4ea7498aa0c0874629590be14d4a570c090ca5954747950897a0538ae2598995a64b993e94d87468f790be69886c604f988638fac62a7c459379f91e50b5c2d67c4814e2d387f6a09a9d207590ea64d993a64ca9ba64942d77c482d50a2ceea7c488b6380828a0b5cb7e2b8995264b85564ac96610a2df122d3a9d2950897a0538ae243a98ee64d993a64899324ac965605187020a28592aef8a560b550eb2df8ae243a90feb0a995e4ac855659a50ff0538b7e2b899624ac855659b50eb2df8ae265092b21559659432cae20c0966ab0a965942fc21aa764eeb64588b62df8ae20538b4e950991e25e8eea62a92b26469652644855664189d2097990a6438592051a9ba075a9ae1fd98d2aee98e93bac77a380cfc222d4d971798ba72a88e068d248b722d81d92b9c4fe13eab8d261c30250f48b762b9f1262c8ae64198ace2b88b4e441a9d22e3897a2e9996665799566518e36ae588b663e8eea3a5898696d813e621873aae34ba763090662b88ba6658ac2a6504ba741998ce2d38ae262d8b2b3a38d0a2d0a5ca4818d22a1e4ae7)))) (q (q (q (ReplayFast.packedGroup 6 0x3fa525f2c2a97d22cccf222c52532a8a67d41ac14aa9149bf3da89bd385d5925704bff3ca92dd183eb32047400b3998bfe385860e002aace41a524f6c992470c183125ac8156549523715596bd487c11692b512b306a7160c7497f02a897d43ce3a286383d27d950ef1db8a121dd50db144a169420e14e8508e5e8524f87acfa79e6ca4ef35498e8b54c952e54a9512546881eaef4a372d48a3520fd85e20f9869366cb7a2c98a7a0b94cbf9fa95e626e95a92b1c336006804204891d50d7c35e4ad8bba0068449260c6be411898129fc79651f97de5ed97d69bc97b127ed08251f49831e8ab8d20bc50aa39479708ca61d0bccbbe93a42a736082f105dc766360816e2a182f23bca6b9051c82e505411f05182a605d811e1e59409218c5564f547972f78be62fb8bd22f083064f585561b6e94a50342a7a9e82a505dd12a0a941470a9811e0b3940a4c28be60108bc200d86da1e5939e4e4932aa698ea2386938a4e88e063ca81760518f8283347970c0811d1b6c30604742a71b692e9047d40a04786da0a992362af89824dc926a0a38b4eaea8e8a1e5936217f88620d2937ea6993423d6936e38ea71a2cf8e069b781d69b948631b682a649a898256093711e5d26a1b689820a993722d3828e2de89fa21842a70a989824c742a7047926aa6982a6009804a2d3a449047d26a2de821a047879629f8ad24a44a7f1e5926a047a9b608689822de940a4e4941a3d08c6a744935666d86c61798a962b293fa4b094151e5d26a1e5811f49a898250286da4dc811e43c498f43b920a380498349a8ac64bf8a7e50286da4c2898232f92364d991064d08e3a17c898e4df8b369d98c924dd4cbf1c9a7de260804200d817a00980fe2df940a4c28bd22f0852213b851e32f921e48c89e626783627ce4983502898259ea019260d67a366940a4c286b63e1925e49392524918982a9ba4b13e1cd9a4418a7e502930a43693525018e3a17c8b3694889823e150db366940a1ad910629f930a2cb8aaea9b8a1a90391c644fa3c6a1792524d34d9b29f940a1b6930a48d8d9a4df8b3659e936e0a391064d08e3a17ca5229838982075a50a4da4d9b1b6940a366936e381937d366cdfe1f2922d2b1d26a1b68ac64d893164984ac729f940a4c29276366831a4e88e364e78b368e08a6e2b19382436a9da4b5529331a99b5366c31a3664f8749493cd366d40a4a48be62f08e1a2df92763e18a7e4e2939e3818d9a4b5874e94d923d4a4d2764cf4d9b4c28bde2f484a63558d9a8ed4d9736593a949dcb7e4558a8e3e2a5dd40cd27640c4a7f50286da3c98f7229f9362a57928397792772a3915529fd40a3d586da4df940a3cf8f5650d8f2629f527304da031498c31648d52573518e3e3b752532f78bc24f98c8e34b4c673a88b761f489fa0a6a6a11b6c6da502482f38193f9203cc663b346db1b6880ea5d882d1b6c82e20186d948cd2323248c9e4a952334ed8c964a84fcb4938e064974e7b4ff8e065084d9738193bd203c7ca440882e1b6930a2f78be62f48bc22038d862018306503941a4fe94163868f7ea518d46381a3b5203c80ea634b2b186ac3d250c31249f486341993e920bc6da18e89fa20b8b6e2d388624199345218c6da20ba9a64c28bde2f98bd22f0928249e928e3868f52381886249ca9de324a3aa3de8d864a48d468e948634a0928e3d48b4e2e49f123de9276b0a929120bd26a1b6804200d931620b8742ae388621b6882e4138a8e1d089423c78ae6a1049432f08bd232d86da20b89421d0904e365863a0128be644185721de87ca00980363c980fa9e189e65339c662caa3528e3a27e18f92c61afa3112cadc6e91592a9250cbde2f08d2a39d8d2d231c8c64ab482f1b68bd220b8bc22de8d962f78d8618e8be60a389fa4faa3823868b5a250482f365a3821b6910618e804a2f9857208e91064c2882e0108036ae38863148817920bc6c62ca8e7a26788623cf882d39ed3565949419218c312498482f38d886220b4d971b6804200d8a6e91092f68f4494301280260808bc22f48cb64418bdeaa88f7e34a92c6a2296768b6a3aea9846db4bc894239e83020c386da49f925253d8ad63f246db2508b4e2e48f822508b4e2e48f267c492f20c386da0c0814e486925e4919256a6994f61a48b42342924e36592314c5c15649a52870c392513f2c04200d8b7a086a5369108fca66d4ee73b9a8ed48bcac6a0c4fcb1d981793c1c6922cf8aa23a48f5a381965d3b9c5c69b746db4bc86da504930a25096ca59e94022b5941e50487d22f78be627e8bee1f38bd22f0a94a266a89644e913e3828d223b994320c292860a3821a94d942e3c1a0be2d693dd1b6d2f23f2925a05390f21b64fcb0c392f1250d32e2f98bee2f089422f78bd24c292f23e2922e4c5a94a386a9de3f293ae505a9a24fe4fcb2f98bee2f089422f78bd24c292f23e2922e4c5a94a386a9de3f293be32496768ea4fcb4c292f2250922e4c5899aaa58be62fb8bc22f78bd2) (ReplayFast.packedGroup 6 0x51e507f50ea52e3308cc68d8504b50e82f605094a682a91da3e48a451dae9061da97a1406d6161bb96193faccc28d8a0aa0508cc53f6d49a0bd831258c985e9a08a6e8f44f4f52898660bd906658e4ddf2ed8bca3774f4b3e08b953b0cb5299c40eb18880ea09c4dc7b028a4e3714e9b2748b4a2e54e6b2cf8e8e3cd85fe396ce36381a4669b74e2b7f9a13a116a201384d45238483120bd9711384c30e5144cff33f8e12847846a7e44e1311d845e7f24cff809a16e116a235177ccfe52085dd17dd2d211a847684545df17d85de5514e0fa6a98967d0450b14280a22558d6d333cd9e3334daf302806a1f84d6f048817933fccfe52194825274cff33f97e617c981533fc5e252097ed328cc060f4a3b9317ccd612c8325316cbb675d4c3b72187da72f46773098675308cd520ad4c172d4a501303cc2a0fc8cb92ebc2f65354aef30a83f232d4a430478d8e35b8d85127cc36127891515be7c62908a9a2a995e908de8862bb969108ace9a3a88e4e08aa1e231e83a200b823615b4b9f1bb96852bbc6f21be99691fac7ea7aa4a3b3429c3d22bc73622ba1e1282ca3a3b049ef3de9ec523acc263088ffd236cc923fa48af18681622ca88ae071897e09c47eb1faa1c5204c4ae12fa1cd202ccfe34d47eb0f4a0fd1e9c9d29404507141a96d1dad7ae1c3960d1b4dc567148f2a71346cf3d08f4919cdd6678b8a0e783464fa3f9005152c60a143d06e40a441f31e850e0ea43f729e8a5e0a043670fd83650ddc2820804003749854a0009d6a84d800275a83ee0ddaa9e76f8b0e27d8af612484967689db63af841e76d9d262c38af676a892a23b9af10ddc00275a8b162bd864e7588376767800275a807e0fb89f62089df610e8c3e76c9daa76f8a0e399985a0f09d8aa88a92d0ddc00275aa1360009d6a0dd8b162bd864f12482c5107c08e211887e249437701f89f62808266080436f020a4e50cfcc060ee8c5232940132c5a631000c002767801206d89f628082663d341d321392ad072d8c638198b906eccda36341b72c58af60ae40930c5830a0749645000dd260629d560249dbe0009d8a3569db20f38e665f583e2152409374980660009d8a4d09db6303818a11d9d5697190169788d5a38a9db22ed8c3a4929daa0f8ab72741400327d80023068c0676a9db2a2c80131529d25000dd260ec80020249006923904a405833e76a807615290123f6906e93580121a381b32c58af60b04013978836e1768a7629e9da206d9dbe0d085ce766857e06e8bae0e0837a00484a6107863a0729d6209181b1072c9f6280807a080823e05586061de876906ec9fe27da4be7cb9db106ddda21b1836e1769d0227b8a7629e83421739d9a15fabfa378a21e06d801206e863a0e083763158c5e12986723169dba282912641f864e3a481ca77087a693f46731fa88da23a8e123838e923968e6a2bb434327f8a02a54433f40691320ec833e74986ce0d09da211b854a27f89f6a2c9db2314867276b86d220d8ca632a8dba3999db6aae9dbd1b4cb0e27d8af61b4467376889f621f880a995890e76f9db6128a5e90d0dd261b3901a44c80020ec89f60d0819a741a8b221fa59676ca656204890e3149dbe2ed8bba76d8e6619c8ca27708d9e76e84fa93746cf020854b0669d050d0dd260ec9dae15280820d0454b76b9d2640691322c389f62bd854a76c8c521b388361b4e64a20246cf3298caa36e8dae3999db676e9dbe30b849a94f454b27da8b20d0c19e74140930248bf63058e2a76f40030ec89f60009022402854a3038c1676d9dbe7498342114aa2d152c002408900a024ebf60199d25000dda616083b227d80924129006000a53a0e09db22e7abf601d805a76aa8b274140030ec89f6000809aafd834e7418c1a76ca8b276a454702784c20dd4093769809276e85820ec8b162c48b0e2bd85460de84a61309d563668f9274981a276b45471519da2769858229d85da29e836e17483b22c58b122c38af62eb86d2766854a94480120dd86fe1b386fa4d187ba3c58d9a5b953472c58a7a0b996c51b4ca761768a7a0db85d2ad24547769858229d85da29e836e17483b22c58b1227f8a021a3868615c9d9a18f841e15180121b44a632978a614d0cc2e38a533f2ed8bba362532b27daab14c7e1f68ea83c67da531700d804205c530b3d29cf63d89cfd3d2cf363d29cf14bfcb5a99252f726e89ca71a52f34bca02e8de88e68e1495b2dc8a722568b254bcd2f28e688e281352f323788ee80d52eb04881714b7e34e6ca52c34b09b366d08f626ac52d700b803a05c52c34b09ab63d49aad4b0cf6e3d69b390e4cd8a1a9839119bdb1e1f69ad519ac66e19a497f0f8897d23dce0623d52af017abb144ac07644a4b631d08b61140c076140416308881614aace4eb1752a71adac21122c48a94352a3336901d4a4cf2a96c460f1f4860d233e8b6047465f2c388cd123c48e1974cfb04b8cf949dd3ca047526b2ada58d0e5c9de0e552634d6ab193facaba)) (q (ReplayFast.packedGroup 6 0x2658d12585c2f65d2560f3428d0e52e82f65955593a07852694ba55a330a30e8cb912e1b74fe338495923f8a7b6570dbd634d851eac383928cf8d4a6615593384a33a53d8fe29ed851e6618d4a8cfa01e068818a8c78f9282755838aba166b1683ca25f9f0d555d76a342973d53de7fe737a82a7274a3b28e9c0d50dd4365e254b7a479705396ce8e6ed8e5a6ee54a784f845a881549b7faa13e11da2a146bea9a46b52b73fa92b602182711f9dffa1f99ff5525c70a990548734582fd45cc71245c515b3429ae110ccea610c505f482905e45654831bf870a6d54d57355998a351997d355cd4a3559b0151ec6fe4a554531ce884205ba80d50dd78e5e0974e484973946fd3067c35187461a5f9357ce369b591be8f2437f335809a31584b20dfaaf23574fab3818fa94dccf6e3d69cdd264c992375cc9237543230c8902d4d6caa238193713b9ce3a3b94fab1798faa4d654332688c921a74ec73818c922719e9a1f5891a3408ec5380ce3a1798ee5375cd4637591924398e0a380443310c86853b9cb3e3b9525f5b096b543fc2664974ccf2fe8ccd3d1c7623d145df1de85dd36bcb3e50c4ca32a890fd214c3c6214405b0168ca12c1c8ee36b465f2c1865d4e8c4fe3e4481b3d4881907bc9de07b425b3ce825949ac9c649a4ee73d68ee52e9cb3e2e9525f09a925d4acd3a24ac52cf3d492cd50ccf5aa3b47e730b87e517ec0ca17e50632db9f12b099061506c5fe511540b17996913b4e4223b4414b67f968a0529751485c7ce1f492154abe2a688184be81e4cef4ab994e63241cf0738ced46ec9f6aa691b94fed61e2b853eb6989a1e0dc985d4f3d9ea6dd837260e53cb25a811d46bd1ae34b53ab8c4a1560eea1c14e8c6e61b599b93d3c02a0ea47472688d461d18f4d4dfca921abac1d3b6ceda9dd537392d8a194d8cc1e22a47a72d287a54d5c446006836141dce4e1d8a9550a9c7660a9822604790750a9c7660a9816e2a382ed4d4cf1a3a7844d4d3cc62a0fa4794d2c7568fd534797787562a3a5ad3f5cd820478fd535acd6a05f53438718db687250f72bfaa65276cd4e05281f9263c9c6263a3ee2af80d2627469f20790f50e2c76208c8e4e2dd89da0d2838a0bb8b162c894b61a78b862a4517332591714b4cf2eb0a52af6538d12732529f25b89e14a5c9c678a521725d811d475c1067bc4e973a59879383ce0e475a15a11e9f99475c47211da00d383e03a85e846e8c848eb2d18ac28f988ea38351b346c9cba3539a4146ccd4aa46495b2f1a85a383412702e8a722c9895a049516f0eea1a544cdf0e85983d28cb51277bb83c686d45f717da20e4b4845a8514b032c0868904ccafa2c08131430c7ce1f489660474dfbaab8201156cbea391804e1568df941de646475505798785d2071a4b9090d05609082467ae505779d824e835504b1bd870e5a5501b110843e2ee9055400d0763ff4feb01f92b5058c7360584fdb4309b511dac5c231e87693d1ce4e08c8f461744f972c4ab813d1c38a43682ed3bbc9ca37642a3028817e05e82a28f6a1293a5d872324983127ed63e58c963aa6e96291c9d49a528a9ba52441c31c981c21eb8526231d6120bd830651fa6925f34797a07a692080473323197d51c9c5265f481c21d097de1c98732284879635297b63a586c65ec8e3e3bb920e46797da9558e765f047973cb97d9070c52607087965849d12ae589f91e5c52607087963c98c8e3d197c13d3d1923744f470c18d0715597d5151c67a975868514bc4aa105852e1514bab2c78b02a7f4a7f27289b660f476b0e783a2393ab5d070c7961da851e14981c1172c0867a58bbe93d41c35f4979e4a597b617297b22ea961234181c23de8a7d070d7b23c997de352920229381c229fe53627e41c35f582264a5929e3c981c25f68a7e95595567c497c12eacf260508baaaee97de400921648045cb17296122ea83060bd97ce51fa9aeae681d65f24bab3de912520fc9ca4fc47971da86be1f0422b08aa429172c22608c82ee1e585ca932476b1ef876aa07883e1ea87b2176851e149a692a228baa5e797de1bf87123d38f4658a8c6a5fd4f473d18e065f54f475f58aa23d14f4f58e8c6a5ff4f479f48d4a3f64babac98b6b2bf916d1dac83e1ea87be14785262ea8b6a17697d618ba5361da8f466d68e323d3962e1c197e93d3c30658c963aa0989ca820a5313d1d7ce0c190192dac61a50e8c6a3e58b6a2c8869d20fc52620f861a3d1910650e4f47149851e1ef87aa20f861a441a81e2df97d63f68f46878ab263d38e222bf8f528dc8b922e591e23e48fe93d1d7d62528f3a412494b252963d20fc7aa1ef852644c883e18ba3da2c09ec520fc7aa44ca53644c87aa1ef851e1498e76ae391b22ea8fda20f94965298cbe3528f468d5a67a8db483f0c497ea61a983a619883e3529202293a55546cd1b244cc52644c9611476d1da61b9861476d86e6198f526175133149862e1efa692449c3065f3507f08f862d412d07e41282f6) (ReplayFast.packedGroup 6 0x225850a8cb8cce8cf451b0d884fb02182b513dc19a80743fb31883fa92a444f0fb807e04080ae0288976107cafaa874417107a01e0398b7e27aa31e1059abd10ac45234d41530458112054a22d107df0e80780e62df89ea106c19e8c7441723988e28ce87f28c343ff062a09d0f7c8e623ba31e0b8c87e8c342df7c3a16644c83b630788aa874421b160a539065e22e11aa01d056d41a5ad40e70569122039416b18c9455039c0e60568c6a05680e650d8fe605a829a1d3816e10aa3ea151416b065821a055816a2b6421b0659c3e7039b6a67082e28c7821a7128d4a480920e467a556711421b4d2a67a4d1419750d91064a98183149a9b618b416b54885e2697415faba82b5054e8d2827411b255a65d039c15a50d818210aa22e1298fe624c84520a6863a1478e12039a2faab0a806046815e05a84fe13ba33e8748c5610690424268d6605486ea219415349f8d520b1411b50d80e689e8b1a10a867a8be851e146a22ea8c84a63f98932114863a827896e046841613c8d7e40e903e87490263f3809e054819615d852e0e18c528cb8cc20889dfe78088262b58a9232d859e30aac59065cfde712870e6da40e73f9829a13d84fa827896e2c6a9362be8fe637b82be06481f22329f0e03989ea1a6a31e8c383de30e9c99060e7fa50d818214981c21d8a09ea90a7267c38d060339465060d436a09852606081c2065a09e0b7871e086a90e27aa1d28c783de4fa42df4b5829a1f0861a151842e9be8233807819a7c3421b1c787aaa43a2ae874ac5a4f383be0f0808e1259f0e8cb88964bc419708c821a27a81968c742338be87c20b4861a5a196d61c29775086c71e66187aab0485320e681c252da1d20dc96d5060db5a1a893c6390a3be0ad41770cd844e2f78c21059c45214f415b060828e97f8fe6060841e056823270f9c9a6f79ce21b5a2fa05d875a14e8536114821a8c789ae72181669b1a2ae73685fe579421b107823270f9bde0569ce21b5a2fa05d875a14d845214e89ea086883657981664289cd905ddc3e05d816e98d830e57942330b7a51a08ca31e0f782de10782e214ea6c60c38cbd0f7cfe226a92f50b7c15a10782328c782e205d816e98d82dd0b8c9ba7034233107815a08c9aaa05ba63694682df0a382ea44b86c6abd830e556954257c907241e4233056841e0a3817608c821a0b882de99ea33e3529c4a0c395f1086c41e056817627aa6c614e41771dba2fa4ac86ee52099c1056c15a6c941670eb84020ff83ea0f7a32e7c3a1668748c06a36a7f60cf415b086841e056a31e32f8e4a0c39c0d056c21a0a38176107895221b815a99e85de703415b107828e05d821a25489ea21b815a99e85de0598a39177e33e0b785de44baaf68ab84020f7a32e1588d9e434a33944bc30e57a4a3b4e393926da9c42711957e38e85f22af8a3a2d0a6fe2068dfe4b69c2d21be09e1d8c18a80742df670830e53c421b107828e05d82de086a68a21b8762392c9ba8c7486f4f493d63f88d522b5886e14e4763086a68a94d87620b7828e37ba63605d841e77f89ea99e8ad69288e3239283aa560912e67a558398d85620cd844e2f7853a354886d44bd9c268899a26899a0a1798819107c41e3f9c9e28c78fe6726898a72d4fe7278a31e26e912d107c41e8c781a2807441f6c98fe60a388424419b32107a2fa520960d107ca12352a33e255a09e0b8822e107a1d212ba22ea20847e1ea9582070560f66e86f666846ef6fa9b961bb9a2918cea3e56745df17786328ab55c3728855673a5557abb97d552dc1426614adb18aa2ad1b9d4ea15594f91b7c45a807439325fa1d1060c3921b781829a497725bc94365558e925dbaaa207581f6a649759060c6de0e486e69a488ae6b985567369be27399b8e23e86f2479a2fa060873eaee814268846e71b783929a49ae61559cea7369ce634295c28ce46df0e486de9a496ad1b7c3929a486de1558ad91b7c30270343930e486e652d86de5ab55933768c9607054b71b983921b78d0550dcd3653da339341cd06155a751341c2f656a46df94ba68229a95928ce8d36a9da9421b7852630d8d051b7cd36a9d85261b7512f2789c92268a31d3f8c9ea71a89c68c74cef381aa51219dc0e1559c411b9ce12a0786e60c0a52e219830e51c946e51a9462a5a9455219c30e51646e7384a81e219a52e95686e5219cceea07a52e956a30e155886533bc2f655c477350d97651b9d4b68c343933f8960ea078b4e94ba55a2e59f468c38a6a29b8cee8ce8d366f5ab0e9e9aa7611486e6807a16688b811634183ae146831e1dc8392401a2fa8cfa48612ea8f9341e32e0418cc644c8d0533bcb4e7d18a6e29aa81e94ba55a8c38b9633b912e1b9daf6586851a1dca2fa58a97061b9968158ac6ea1c09bad586ddfe780886a1b7c6de8cb560f3f895928ce8d36149ab0e070a52ea9d810644c5593a07a52e956a30e5648cef583962a33b87da5869c8958ad5ae0bd9741586cd1633b87da0a2560f58398ca))) (q (q (ReplayFast.packedGroup 6 0x159f0e25fa1d2020807e04083ae003a33a80788d2046813a827a22e04484ae11a86aa40fa4c2624806a0b8836d040c082003805a8ce80768cba01e2fe88d20159f0e25f83ee01fa1d231481868c7892236e8c4210e90ca114a22e334a526347a09e45e80a245a810220d8ca5061c97e87483ee046a09e04ea22e334846a949413b11f84e614c411b13f89564e88cae14e87420a84057807841a046a1d28078416016800e8ce80768cba01e01580822349dfe78084fe4e88cae142a22e6248fbe40990ba153883212aa30e8be88fe24282da3c28b25046c05a80780820f690da105408301da32e016a16602091320ee8391020c00e016a33a807806611d88d2b0b901693085de04ea22e04381121398d92827852e13993a20468cae31ca5dd01de33a016800e318a01e0618076303832601683ae30a828688b8c62303883600388d201598923ef90ba2c183fd01dc1860eb800e807a33a234a16611d807688b84a204585de3eea4862ba86a901dc082874818685983b67c3800e016a01e019a33a11d83ae31888d2139a432065a09e8ff811232e813a3098fbe01da30d065c4e690c88be1a980a2046812214e81724458925061c00e016a01e318a33a061a16630a83f2303828688b81960c9df0e0fe888a248419700388d201581963ef98910a1c47e1398cf24d5419720d90ba2c1819e8c3887a8c74187003805a8078c628ce88d211d8066b0b901693085de04ea22e04484e690ca09e2558c168c78922067a8b27c3407701d8285020c05a31884f20f9a9160e8802a32d8c2a4cf86a236484a214c405b00388d2020805a1699f0e065a32e0c9a1d28078186827a8d215881d28c3890e1064327020805a1699f0e12583da807818682784ee14c41970208e72016c082859805a1d8a09ea34a7a1054c1867c3405b859800e23484f68cb8c0618ca22e016a1d20eea01e1778b5ea33405b020805a7c3a33e335819600388d20f897920f3a2ae80781521778fba92185520c9a09e12984ba0cfa90d016c00e234805a178901518ce16613da32e3018196020a33ea34a09e18ca1d20eea8f2408900aa33a01d18ce1668cb800e23484da3aca01e043806604e8fbe64aa54913de166020a33e00388d213da22e3358632158a01e05488d617746338cf800e2348d5a827855240f85e393085e113dc0828598196339901d0a1d92a9f34197020a33e00388d21148486807a22e0548cd61778fbe3ee992a9218326154856212ea09e8be8d5a8cb8c06a3383ae0f3a59a8ab408313d8082114a13618c408313d84528cfa33a19481967c3a33a00388d20daa1d2b11a32e2fe83c6020a01e1ab828610546af24284190a1ddfe7808285194c4f618ce33a859859f11da01d020df0e020a30d13de33e8ce800e23484f68cb8cce45d917a92190ba16786327c3865287486ae88b8c5e045a01d1abc3ee432847e30f8c428d0a30e01caaea839465301f83ee77f9e020da80aa88b8552827924a13ba7260409e3a0888ad61ab4633167a33e00388d2333917e930917a42e916a45da48e77f9e0220ca30e18ca1d20f18852153a8f28c784a615884c682788fe242847e8be866aa5b463300388d20daa22e80781160158139167c59e8cf45e380785df019a589167c00e2348cce45e992a859a54e80744f78ce84f646fa01e8cf800e234805616783f211fa4d913de33a8cf800e234a166807806613d859f88b811604e8fba92185521aaa09e356856113dc00e13d9f0e8078406167a09e063a0ee8c7459f10180a21388d6e99a810283ba5bd105c18682743ff91fa30d0fec8960fe4083ad08832ac280810dbc10202883fd0cfc5a28be40e722589e9020cd9e313400f003a30e0cf8c3208c859e003a30e0cf8c32807a166177800e8c3823287ea32e105887e8c7833e0db8b5602087ca0398c06807806605485e23ef992a8ee83ba874833202a909d178c9b604e45df1168d3288b433f003a30e105883608c888621f808287e833e0fba47d018c116334a0e63478062931433f8cba33a8c78dba807a1660cfa1d277f9e02063a09e0f884ee492a90e9c982221ab433f0ee833e9fdac2d0f7c452908428711f84e20488285003c00e08c83de8ce85a730d859f12588210f7c00e08c841620da01e0f7859e8c788968cb85a616fc45284d45a72c1a5e245f8c0a0398b7e14f8cce044a33e99ea09d167c59e114846a208a22e2ee8636063a09d167cb06978917e302853e3698116044a33e88ba09e142c47ea32400f807841608c850a8cea166003845a9e9a22d003e01e1058232142a33a054a16630688360398b7e14f88e28c78896224a32e9e9a22e167a33e21b9dfe78080a200383ae0f383ba8aba1d249284ee0e685a61ab400f3359dfe780831e401a48e921800e0c9a1d212984ba0f8924aa43a2fa16f86ad167e67a25fa09e87483ba19490060c7453f01aa4ae1f8450b859806a20d83de2c1847697890c645f8fc604e8116044a22e827850a14bc1a28c7450b) (ReplayFast.packedGroup 3 0x25fa1d20eea6168cb40838598cda03283b644c82de8748c62356a3fe9aa40638598056016800e23480627c380828c7810288ba01e019845a1778fbe64aa3ba0c78c068c3a32e101888a3fc4103015a8d2827818e8074083015805a00388d277f9e0224389128c3a01e01da22e11685de2d7831d01dccda12184e6ab5964e3a8933e34b4063018a31e067a01d018c0ca859805600388d2243a30e8078c1a018a22e11685de2d7a8d9018c056807a8d2054a09d015c00e234a33a01da32e2fea01e02081020eb80567c381128c7892236e8c4210e90ca87b8452018a22d044c05a)) (ReplayFast.packedGroup 1 0x5b01698623d99879016cf5a3dc9865015e1be7aa887e1a6a5e5003c05600385a608c400f0168056003a16601883ae0209f0e))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,55399466),(2,1081028049382420793880),(3,34409087036),(4,55408788),(21,506296092350793929244822536),(22,15415745217064),(29,8425381299332267),(35,28507736741),(36,23110910508),(37,125675),(55,5857215542374697988),(57,16041757743241),(58,1792816911374168958090),(70,16452050558601),(71,105667),(73,4511425703014118543),(76,29706755211),(78,32122949797),(81,7895894081202784),(82,14179607572495),(83,66962073),(85,81561),(86,10878095487518),(87,25278107813),(88,17549418646681),(89,50417709),(90,1885176344813626232856),(93,1737350754903808349318),(96,6803459233372831),(106,595841864647958121852769412),(108,108220),(109,108180),(110,16455824940206),(112,50682408),(114,14591647345196),(115,4313724856513950899),(116,3699591022661129),(118,25814970412),(121,11442970374973956),(123,1007656824319063256279690),(126,22967089926670),(130,5048292744135714824),(134,5299931857844981254),(138,2365783716719998360744),(141,12530340101691),(144,6485626675287065),(150,2292093699009584696),(151,30254930585),(152,12735691428484),(157,28639051417),(159,4186426006747558548),(162,30244114476),(169,17546997218948),(181,32128456847),(188,63820456),(200,5318266220830557223),(208,28370107059),(209,25803670080),(211,20080190573060),(215,12804953034917),(217,31321311876),(221,1996073896697064394884),(223,2273762495512464905),(226,8987504870256287),(229,586227236880787430946968708),(247,51726893),(253,28368253576),(263,104124),(264,10492441101620746),(266,62232621),(268,586208347414856227787981978),(275,8388132381739657),(288,2292234983697579068),(290,62215845),(291,31859234459),(295,31859231381),(308,30106501185),(309,7754326464336518),(318,49367685),(320,2960444330364965),(321,13150429730447),(323,160551),(326,15693318803621),(335,1804118820301838858),(337,3429363253768696978),(338,10387644708318248),(341,8812358572575),(342,2310247085608601717892),(347,30120423513),(353,3357093644141876775),(355,14818745019035174),(356,3516415065864699682381),(359,4618309491118594597),(361,62212745),(363,4602480794114019495),(364,12527377613369),(367,43323949),(370,12805891771029),(373,22455852682),(381,8316179056717869),(382,4186670233060135433),(387,27968494750),(391,55624285),(393,2143215012239865051183),(403,20150524339730),(406,16655527532178),(407,32131618447),(410,4006951489216804523),(411,14595405158981),(412,4403831274281687125),(413,4439755827360402070),(422,14045668520580),(423,2309826000843477551),(435,33881665),(436,17480550768704),(438,1144975109260191554142816),(439,4618309484537992741),(440,32935873173),(441,1884707757692571631128),(443,2346778279450777272383),(457,1958386647530987335700),(460,17484855968296),(465,4512342195871294),(466,2310108304884669001),(468,605617870604185639344648),(474,2356272008341423217832),(476,4583130353949539358),(482,17548748608671),(485,17622424167556),(487,59063956),(489,31734472397),(493,1163753587530411975191178),(505,3681423055746265100),(506,2143214871364120891942),(510,16798347274957),(514,8354806125139116),(515,6904026835096483900),(516,4294052922707957263),(518,2256065246795176504),(520,30646815369),(522,8670639898832007),(523,32126883471),(524,22279223282185),(526,2273262788112292355734),(527,13414057050945624),(528,14250881662618),(533,69217188510332644347950338935812),(534,3027738265770321285702),(536,4042416295539687455),(538,4439755275993698454),(550,4187377981426866377),(555,17626462252697),(556,2310156276534583319723),(557,14869359047304),(558,32810306185),(560,8812479994763946),(561,34403859496),(563,34142510222),(566,293094415054777271633586184),(570,16041893009608),(572,2688657583737434167),(573,11971292707461705),(583,15489719178436),(587,14937676148390),(590,13766487779977),(591,20217633197577),(592,15419376679961),(593,1967268544432590345),(594,8948396628966440),(596,34426678943),(598,15490524221603),(607,62738057),(608,13288275007135),(609,6062590094759960),(611,4476745499316761),(612,4512343270923849),(613,14039202945560),(623,4265088844609609),(630,22967492579887),(631,25549696675),(635,17553723327129),(638,2346561471693562330132),(642,6363594879814129756),(644,25954172462),(645,6062173482932255),(650,21379690544654),(651,605581067503657442375736),(653,14872049166469),(656,2365496931657792978082),(657,67224272),(661,3680997819084199967),(664,17209454072986),(671,14041347301928),(673,9024754719489166),(689,25546276491),(696,45154860),(697,62742175),(699,61197477),(700,13288259746872),(704,8811305308611754),(705,22279759104525),(714,9024748673381010),(728,17626462240398),(729,1182883853432964804127),(730,128700),(738,17622442811081),(742,34418827417),(743,2069175407332450659870),(745,1182847685273247051831),(746,16245355268763),(747,23393754143),(748,9024748674442898),(757,25550747306),(767,2292234987869616190),(771,31333126309),(786,2143357926891024847368),(790,31870261420),(793,34279360187),(801,31729223868),(803,53835437),(808,4477021452532792),(811,17486880005263),(815,15420583092760),(824,8316176096614425),(827,6867998037942250040),(830,27291900075),(831,8316591373581357),(847,34150396096),(853,27694530159),(855,605636461780104487132713),(858,1206439822641313962605711),(859,14179610992262),(869,7472856982415944),(870,8811238468959898),(875,13378667591008827),(881,605636534015344828797008),(885,2310319754713275977),(887,4620674419600751778),(889,1995749638349062213764),(894,2272685584082059732100),(896,4406372993365559),(899,8319480007544877),(901,14183095640600),(906,4617960541015532589),(916,3356812040319299116),(918,262908395386282303341135426616),(922,2292234983697578009),(925,27565316767),(926,14594733304432),(927,3507191623460580272700),(929,14664679641753),(930,2346454510789032161294),(933,13766476485160),(934,34418826957),(938,460281344407663923742450826),(944,16246438725771),(945,139699554167963512485064123650620),(948,30254913701),(950,26330988319252),(952,7507628783387807),(953,2256062972603166775),(954,6627326236325913),(955,12956660216680545),(956,4582918966376149006),(961,2256065245587210811),(972,7755157821557402),(977,17548210688159),(978,17485003858112),(979,15829952974475),(993,66699393),(997,17555465796791),(999,3483512069511215146),(1002,605618014156215721424951),(1004,1736990112672211292710),(1005,11971292036370964),(1008,59080857),(1010,7472507613669912),(1012,9020487395799223),(1013,8988677133917858),(1014,620176533234083342096879783),(1018,23129574025),(1022,14868143214727),(1024,7755433906362533),(1027,12666569828485),(1030,12805221734053),(1036,34288006815),(1041,25009673871),(1042,12803062398519),(1045,1755797851649368208022),(1047,6903986900071895574),(1048,4439473388699078294),(1050,4512204749314607),(1053,17548210687135),(1055,24878075929),(1056,2365586930111887994916),(1059,3473901120498780115497),(1065,34418825881),(1067,16659698002580),(1071,605636479971047366762558),(1072,62496963),(1078,32122162831),(1079,3826100919570059860),(1080,1182847685960446284344),(1082,53835935),(1083,8949980942916654),(1084,2365442813545666369577),(1085,34425663201),(1087,8667952042027657),(1094,32939009701),(1095,4619858155808002601),(1097,2253823276285522374697),(1098,2678969353654309),(1108,31870799048),(1110,7473122462980692),(1115,1737314440083822105125),(1116,2292093695777591839),(1121,605636479793886536424974),(1128,8177095001846408),(1130,4277625690750802074),(1131,2189946124637596899482),(1132,8951010109219439),(1134,4277238524682803354),(1140,2180036724538526692920),(1141,2364792606626490118152),(1142,30108877352),(1144,14591914732078),(1149,14664681484441),(1156,4406376756714057),(1157,62490254),(1159,11440149525961220),(1163,32805065412),(1164,13770111906409),(1165,4581225165234683981),(1167,13426107662912),(1169,57441),(1171,114800),(1172,1182775522678407211540),(1173,6886012574027259447),(1175,28495637022),(1176,3471452007208137568311),(1178,3473901120498788766233),(1180,8317819980651053),(1181,31734471363),(1184,34426680991),(1185,15419375140929),(1188,26267918594670),(1189,4476745497738287),(1190,4403688672367798284),(1191,8389301825016974),(1192,32140284588),(1193,17618139181215),(1194,9024747328854187),(1195,2198555737317069320239),(1197,12667513293465),(1200,98433),(1203,6777820217000372809),(1204,8744180424269),(1207,30120405600),(1209,9024748674707639),(1210,11980181675654),(1213,7895344994361928),(1215,7473408101683332),(1217,61164169),(1218,34125180993),(1221,26218151055),(1223,2365586928871181183017),(1226,17209721459866),(1232,2180901767238656489510),(1234,17626474051231),(1235,16455281761448),(1236,2365785300017008432783),(1238,1182883855702053648404),(1239,25945759798),(1240,31870783655),(1244,15410508644417),(1247,2272956331814239162006),(1256,32132906127),(1258,2143575933531698788393),(1260,34284603067),(1266,14320815146638),(1278,8316454204688513),(1282,6414429654905374),(1292,4511929871405615),(1300,16383069216415),(1310,4476745497736751),(1313,1155014171013486500364),(1317,13449243309403695),(1318,4258025376601632813),(1321,1737314584875759589901),(1328,23381431069204),(1331,31730014915),(1341,15420588350048),(1365,4042414440107233311),(1370,8949632767390751),(1380,3397683784183621933136),(1392,4583552556742524959),(1413,14040012199961),(1415,16243074091053),(1431,310076433066994231655051324),(1434,3825926647516031552),(1437,55674485),(1456,14589767248414),(1462,4620001234596714541),(1509,8987502718318264),(1510,31863177917),(1522,17483245309972),(1534,16311525660298),(1545,8950049647425088),(1547,7048434332742153),(1556,17549017314986),(1557,4403689086428172319),(1563,22582444584),(1577,27295046827),(1590,13414050599303224),(1593,10915477798539807),(1644,39909407),(1649,15418978271790),(1650,30115987585),(1663,14179597565455),(1698,7890111710665280),(1748,4006810749039628455),(1750,17626476151483),(1752,3826243864808688186),(1762,7893823638519862),(1764,34150121601),(1767,14590714915474),(1775,6767926818668601),(1776,20081801185801),(1787,14937676148402),(1905,15489718126728),(1941,55634544),(1952,4439367835583327367),(1957,32529540757),(1991,34157218490),(1992,605581067506067865378872),(1998,2143575159334322085929),(2000,32808217236),(2080,7469961369152030),(2092,28504549952),(2096,61165731),(2098,2273100658525699920039),(2104,31854774933),(2107,31327604873),(2116,26887647849),(2155,3753903960814033468),(2168,17626474054327),(2175,4258096022131628091),(2203,61723304),(2205,57768075),(2209,28641150105),(2223,17486886296744),(2227,1182883713795790499871),(2242,2254040221745264497212),(2259,15421648726624),(2290,6777925769438981673),(2293,4295746327954907708),(2296,1182883750150548782136),(2317,12523619512857),(2376,1182775522677467684920),(2380,2256065247200976952),(2384,59089049),(2390,14595962014396),(2401,32002907853),(2435,1182775522676794748948),(2439,3429292678999256210),(2443,33200091784),(2446,50389023),(2450,3970641080187719812),(2458,31998188233),(2471,2365785021154450566818),(2487,6777926045398510136),(2494,11978432910473),(2505,11565310743172),(2509,29578589869),(2511,29578589855),(2512,14595412535945),(2517,8601220183792173),(2522,28642218649),(2526,30249678509),(2530,30106267760),(2537,62232747),(2542,23384653361749),(2558,58818718),(2569,28639065753),(2585,7893822558204457),(2594,28502748312),(2615,4406376759863828),(2651,12805221734031),(2661,8951415983895157),(2672,8952249627277496),(2679,61182147),(2682,27017947271),(2691,31869458595),(2698,2254762350482360162346),(2701,6795940444041697372),(2702,605636534121103834003544),(2704,23395376773),(2707,4477021452532756),(2710,9059596576080062),(2712,12527377637433),(2714,64072345),(2715,96277),(2716,55933081),(2719,3391219125607231543),(2720,55932589),(2721,13766487773828),(2722,62246572),(2723,605636534014242895994942),(2724,14592988473910),(2725,15421669438041),(2726,16317309628629),(2727,32927468181),(2728,50682516),(2729,17626474054331),(2730,1155105052590593053196),(2733,16383072362119),(2734,32946903764),(2735,7892864652853305),(2736,25550747299),(2737,32927468164),(2738,605380804738976608546262148),(2740,31854774916),(2741,16311526185131),(2743,23380216818244),(2745,67469972),(2746,23129574037),(2750,16317309627028),(2751,8952248670680672),(2752,17626474052791),(2756,11840180475935),(2757,13378666520409645),(2759,8318934557495492),(2760,8949634914645544),(2761,17557080081079),(2762,1182624660796196881248904),(2763,29577009685),(2770,55405747),(2771,6849983777409644604),(2772,28505354389),(2773,17486870828711),(2774,23396695183),(2776,8987502718843064),(2777,4150924149333504662),(2781,6627532935079044),(2782,17626476174523),(2785,17273598859435),(2786,24467505721),(2787,49888910),(2790,28639063705),(2791,34284612289),(2793,49361541),(2794,33612203679),(2795,17273598334602),(2797,27432895057),(2802,34276195993),(2804,8952241020269152),(2805,8947705533481502),(2806,25949450885),(2807,31870785704),(2808,15490524213401),(2815,31329723048),(2816,8952244108312600),(2817,8246431608559242),(2818,13449174319686254),(2819,2365441265849369393197),(2820,27026076295),(2821,49901215),(2825,30255718093),(2828,24869412489),(2829,49629833),(2830,4620672903342812822),(2832,4041356227949936686),(2833,61167781),(2834,1921853942472090087977),(2835,3392558803611570697),(2836,4620286973400348729),(2837,2069716404444506119199),(2844,13760031150633)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d6a98608a82a231ea9160e8a69e00b8c4230f82b6ac7922e2caa50508ac4f217740bb067800e0188102015831e02e82a231ea91625983a239389e227a801600b80be0ad822a1868df908ac73608a42a32dd82a22da88290b7cc6e2bb40bb13c84ea13b851e2a180b9067c056003854e136853214e819e2dd8286242a43a259894e15485e227a428725fa1e278e41bf00a86a2364419f018800d061cb6a3c541777c1813b11a9e51015c3fa05d800e01585260fc83ea2b8813a0db831d04ec136804a00e8bb8d1673c405705d8286003817601880560e4819e0fe831e0b780820ad813a91f856206189ea278a67a22488122d884b63c3873606f42df360851e02ec9e210e8561015c3fa05d800e01583ae14983ee1488ae201880823b5aaa602e81360c78b5aa61832e0ada73232180862c882969068c423c4843e23091b502ee0167eb80ba794837e4119fc5015c3fa05d800e06780628789a620158b5a1778532020847e0dc82de7eba66a066844e19445df1cf851e3c6843a97c40570fe800e05d80628789a62067831e1428532020847e13d84ba0dc87428729fae640aa4223b819a015a1c1142c51e05744cf5eaa81505dc00e153817613984ce14285532d68c8e89d8d91142c00e04084ce1498062067831e14282b6154ac320998b6225b45530038102133852605d819e0c786aa91e8cc20bca56a309922e79593ed142c4c622280e687e850a22144a714984e61ea88ca1ca84a62228cc24d398a620b80e621c8969133c00e040854e05d84e62b8a882a328172018808211dc72a1ba8475129c7aa232888a0ad8c86a3d88b905dc00e1538102177855214980620678082aa9a1e26299a620dc84a61ea88ca05d888a2d6a0ee24944a7873874e86e84ce81941777eb87aa232888a0ad80e605d81a21294553177800e040854e2b881720188082141eaa61b3850615445df0038102018800e147854e137875a1774627189934125bc96e57e95e63d595f525bc23e0c4a7b521ec87aa1b9cea3cb9ce521ecf3a3da8f5273b487721da322368a3251abc6ae83b8879177eaa6177488f1aba0ee21e91d9189c62636da22612ba095178cc7a0e880be00da9160cc800e1788f8521dcdaa36da33120ae1e23f645e3393a69eb0e882a21d888e178496731e90daa4583a21cd8e4e0308f162c68cea7ef490b018819e8788632a4a87aa0f448e72218dbe85788e387283b28a84887b12a2991d7c75e36f8885212c84a4bd445f881a2a2117a13d1d7c75e7bf48df2379a223d79a39237cf6ab1048ab1ea88a906fc1be92848d731d8969232c7aa13181c122ac88a07043fb003834704083460fe9c423d89ce50fecf6e0fe41ab06a9051225c9c64bd488b2228fb2869488b22283b6b13a13d222de920ec9ed921ec87a3688887857a1ca0ed9f0521ee1ce85883b67c247eb1faa31636da3111facdbe370a3211abc6ae8c68da28c546af36c8dbe8cc42df0b784f5194debe1ab9f09131c4c6194a29e0eca1591d7e1560eda1c1129c4a6870450b142a306142875d12dc4b61fa486f045853d1bac4c21ba486782483ba81748537e383ba80348130009d5a12b9d8d12dc4b681984aa81c44b713084b686647f37a49f061179ebd1fae08a86e84ae885476f846a0fe12ba05d194c65213143d30f4a15a7a483d684f43d30f483ca0f39f010f4e29e0f49ed91d8e32688884be82446530f083ba84f44b3062819a79a40bb02e9fad105e0167eb84b27f141871948186105a1c9158c50a8c58562804475f238a011061c65206183c68c888ee803475b3c6812a82b46ab1aa87e905dc1229be80a201ea7264d281751d3e3f64d444778259f7611da05d1bae1528bc8476800455302e855211da332132a0951b4cf12adeab851b3e3f6ae18f1905cc172872419706584ea37783a51aac6aa0ee83c67a446af12c9ea91aae15a7c083b687146538c09efa0f1a1bd12ec65212ea1ce12aa229194e2168bd84b286e46330a88b76ac08f1e29a9b51178ce2231144c7871a0fe0f3a1a512ec4c612ea199177ebae3c64563238a305154e162132a05d05cdfae11da0fd02ee0161329f7502cccfa411812205c80b202e8966422817d153c4a24fe452f8c5a15611da009142e1ae23988de801417335b81722598a8a42244f713da1ce86684be81944f713d881212ca09913de22a132a071129e31a132a08d110c8ee14f441b37a9329105c8ee7eb43ff11484410d1cf760d143fb3d49c450e4cc2a91e436f9088c8506acb7a06a433f94aa4410b6c02a11141e34aa81e1040c1020b69cda3d99cf10c9e52e330431f7299c9a3d59ca9016c05a604805a6068f5660542e3a07884632142df43a817d0b6cf724dc42a329d8b123c4428791f8c8508ccf3e5e340fb94180f9067d86e61741971d7ab01063c6d21b3930a3d69cf9061de527c188ee7be41532d3a6920ad82c2a07829208041139a4a52e04140830209a31040c34670f40836878f5668b4063a4ea74ea3a9cf9) (ReplayFast.packedGroup 6 0xbd969e26496a5106d5f658194ca58095c610686a513dc4f6a98850f5449532264951913dd5f65819562532960255195c61bd86a5073cb6eb09a5862978a6629a8a6e6fba44617481ce31e851236242d76efa3cd081cad299940631ee81266ab87ba0499ab61b38626934828e05387ba2d381262db862a1b88ac201891ba1438d0a6a740631b381261ee8626053a4d218a82d61b086e21e4897a2b0a3820a38b4e3c98b6e23480627c484f67d0a9aa07588fe4ca8efa8f482061469ab21589a9a2369aa1146d58648e957655b909214646e382c8e227bb819a7fe46cf04987ba189814e1b2d50e1abc2f65a646ab33b82291a9cd0e1d1467f3519aa10e4c392717465f927844a24a8bba9934653793818a799463327d91ad189c7ba3e045e3559870251c441b106946d177c2f658045b75af82f654c45a33488229158da9e5439f120349a99154c9c632480d23e99149153e8ca9f7452b474a2b5146d432538441b5818702558434b2cf8ec50a1ce066b841ab0be96a1049c1261de8fc23e08f261a381aa0f8828e0d2ab8a0a19f120c3952a542950654486ca38e8a2d0a1c77a0a18fc21a3812606a83e20a38f820d2ab8a3c9830e545950a54188fa1b298d906ac77a3e082d61de8fc20f841271de8fc212f40631e4828e2d382ba7c48b6ea1686e20188d262408419018c28e2d382ba07f82a62b089f62db8ec2018a52a0cf81268f48efe06a450f7ba819a7fd42d71ae82d5142ccc68b444bb12e95f5141ca5659844f722f89d2b09a5863d28ef629844c735189a2a4444c30c394d512fc30e54942870a1877a3f044bb51a855656b44b326e8d1249c44af0a38ea21d59032366865eae342d71d5ab8e0b59031129dc0638188f69038c8247191f28f1822a6dc8c6a60943a30e8a0b21b1ac1669285f29bd8e5a6eb8b3a6ed447754790e2544444f545951e2209509105d2366bd43fb2d09ae10f8c3020c394450e8e5663a39206348822a6a943935c8855670742870c3952d098cb4e8f48a6e2e3422b2cf8e7d06fd71a0bd9585067c30e0c0946d065c0ce035959d046c6c612040b72cf8e062a891e901dcce612184da06f8d2d003c02e003405b143860500bc34601d805a13b802e436a90e8788f8500bc07601684ee02d802e1498f86aa283aa87887363938cda9ab8d8e2578f162bf8809040ccda16d405b01d802e046817202a83e225f85a678e9e32065852a121805a6719b92040876218c83ce16892ad065c17201d811a0f882863e1411b0d1807613c92160cc852205c80aa0658f85040e16281784be84640bb81c845a817407701d8345020c3a206880b901dc22a098802e01d85321218496476a61602081021aa88ca046407700b852634d826208a8cda34b8bb606e88be3e18ae230d808201d8b5a20240772dd8956244819e01da88229d9b5908acf8600b851e09892a213f85221cf8d8235e839208a91d90f9eafa34b4393336832e30d8a41067c39206743a3802819a7bf43931db845a062a071067dfae74c9f7601d819d0dfdfae8039e52074a005046c4b604681a24ea422b08a818a040431f1f387d24f242633e1802e0988ce61218346aa9844a04aa7329e942df00aa6d9098c26200b84960c782de0d185223e183ea1f08742a90aad10c7c2de0d185220df42df00b82621258c361464263098802e0b78f860d185260e48d3602084ba1d08082105819a194831e9cc43930b7837f13d80810c7c0a2a2742df09885220d1426309891d90b6e15a803845a88842a3854a216116a00103ec07a03e42630d182a21aa84c61ea84ba0988b6a3c642631ea9d3609885150a8c34600b8c1e8308cc215994262f28f86407abde40d8ba222a8afe2c6a0ee7514263b0c82b508ac86681941e38bba00d06fcbb62ee82da0e8419f12b9fc5064c0a6477418701faac505cc4b27dd819279440832378081040c8527eb40e733e867e1a9a8ca23540bb0699e51018cafe97c40571478522057402f00b800e0d1805601883da0b7887a21d84f2a4587363938185018c056003834600b854e13680620f9852621d81e2ad54063015800e153834601884da02e82a1018c00e21e802d015c00e0d1802e015852614880620fc87ea21d887a23780e6189a87684c93c66d6803aa7540e799e90ea3e4406300383461498ae2148802e153817221e88de141a876a328475015c00e0d1802e21e80560188532237847e03983921fa862699e8e763e440e714c847e003887612e84f630a8742a90a94d018c056003850a0d14057003802e21e8346153805614c88de070806212980e613186aa1fa82b6154807a09989ea098a40a224ac3a18b40e7018854e330a47a4d3882630981020ad81be321819e039ac3225a41bf2bea816629419f1d7a67a12c9f767eb84c28004103239a0ee22240631ab8875015c4e6223887500bc00e015802e0f6854e1368102149806207892aa1b4aaa631f8f4e10f40bb31ea5a206f83a100bc19e0158332003810201880ba)) (q (ReplayFast.packedGroup 6 0x9189ef107ecb4e029806e12b806294ba69200c895207e862a0b586e107ec5b20c3952e541950a3b9951d06ac3e25a6418f6a781aa545415b3d4855504fde1678d88ee753412758595b501bc062a07806d02dc1fa57d406f018a69201b815a04fa78101bc0629a480b601b81267358f52733412701b80b6063815a01881263818b4e94b86be2e58ae225e813634582fe6b6412702d9b4901bc0b606380622df806e5789cd62d3a52e155a9967208e225d980d200c9f6901bc0b6063815a6d28e061af806e63340b702d8f2a66c8f3a05680629a08a6e049811902dc18e05680622df868e02da6821af855629b820e0d291e6382a5661b1a3d25aa434b2d08e8ead38eca34581c9083c0629a08a6e083a74502dc18e2df85560638b3a05680621a3834a3a380b638184be3b291e647e8e0a443a56623d86c694ba68229b82468f494550d2c0629a08a6e5ae820f441a3d21ba834901bc0a6018813601b418f029815a04fa7bd01bcd16815a04e389806d056c0629a48062a07844e029815a7059c32018a52e6ff87da56180d22d382f65c6828e00c8f327cd841a713415b113950e083844e056818d083c062a07844e11d80a60188b7e1a3a52e083839271884a670e420f083844e0bd80a61a39ab60e8969911dc0a66a7444f113830e54a444f083830e54c8062a0780a6113952d083c0a6018820ea0784f670586ba291a52e71698aa25e9bfe345813611d44f7018a81e08380a61ae8a4694b98aa82c897a13d9572562957a55b813652144f70188b4e083a81e82c8e221ae98aa0a680a694b8f320bd84f66a78136345969a31a9bbe18a87e513ddc1a70d9c025c780d21f680327cc447782c82fe70c420f0c3952a083952e54c8062a0780a694b8e360f88c6a545ab8a11d40a70188b4a7b180a5106dc5e3cb9c59056cf523ce9c61029cb4a01880a62e589d28fc815a106952654b952a018a81e3888f52544951a5478c9250c8e068ea94d61488cc1106d06601886be10684f60bda7829a08a963d4969e5a9963659180d21d444f7419a77d106d0660e2c2f65ac415b2d280620298b96274a68229b86be1ada3f2056952607e838a14384190e2c1fa1af86b6441828e0b984f60d2c6c62bc41fb14696023cb9605056cb4a0188b96274a3f20bd81fa056838a0d284d714e97850d2cf520d2438b5ad85125af434b5d5978e263973507ec2f65ac815b029813f018a68229b81270a387a20b9411b5de977e3ca9781029c126543811a049834a04f819e018a3f2049811a0d2813e16485ba32480a6a71830204f85ba513815a1409461056ce921a3815a1aa40a701886a21408e22ae2862a029a2e504fc5ba018a3f2291a6820a3838a4a089d229b8a962b082e691084d61b1876604f81f916ecf6e3d8960107ec68e07e953e57195ca3ea95bd07ec68e16e94fa35381fa43e90aaae2879916ecc9250c94de53f94ee5368e3a3c144d7568959e54d955238095950d2c11a04980628fc868e08384d616e85920c08b4a51b947251789d222f91ce0d2946116ec20e018a3f226885920c09476375946d164c30251544d70468126018a3f2291a6822748a6e910813e25e8e89046c11a04995fa3d695f5046c11a04980621a384d60c09469135ca469a0838a4a08ac269895fa57d955e5758e3a17985b9083c20e5818f5a582420f3d08f36580411b04983021a3806251aa6820a38a6e2b082e657e95fe575811a57d41270c386ae17180d213580629a08ac22a58a46274897a0c385928fc81260e2820e3d49ab1083dc5a70a9c366db8c9227c820e38e8a59049c12691c8f2e71745c713580620c385928fc9bfe3d49c01135c0629a08ac2135830e17180d2388a0b27da41270499c61171c0620c3a3f26a645bb3818b3e9b785c6a0045930c39aad14ed78a3cb9779146c51a5828f3a57e451b3ca8f5257f4503018a81d12fcf2a4d642573ce8991049d58a7169c5270a898e700406301887ba0498626053950d018c2f604987ba16486266ab969a2d38ac201891ee281851a12f823e04987ba0328f262db828e93484ae00c879246e82d618a86c220d879e21f8452075a9aa37fa85a0a98256342a2c2b0d853a85183ae140425708f82d670582566d9459314684be04987ba1649aae5a6823e93482d66ac9aa66a79a4a38e8819164c4be14683fa08f81262d387ba0188f261a3969a6a780323d2a9d225e9aae34285ba62a86ba6099aba6a88ece19f859116ec6ce6ae43fb2cf83f9146c2f6018823e13581261ee9699135cb4e7c4803112fc7ba0499ab5095c20e08f8abe09585ba498433f1469601028cac247b80a203f42df05384bd02bcd0e3459741029c30249740a302980ae91340330a3803200d84d500cc28e13582de0058032028833d1bae43654b46cf1b389a26a846cf3a38d0e19fa91246491964398e0a3488edead38a522b78b3e24d9c21018c7ba01881263f08f820b5a4d21b246a75118556545456351d855656e451b51c855656d4513) (ReplayFast.packedGroup 6 0x352a6d2293ac0906ac372480870a06a858e482466f1bb866e1bd99b916ec162b048ad6a408f9616e42ff35289ba0bf47e781fa06a0eca0611f3d5c25dd479b2cc8b2e6b8478b56c95da5678c9a312478756b95d656680d63278c491dbec0209b462f5e2a9925d946230c19b2d187d8e60508a29186c3120a7461707d878618845430a79521060c6be0608156441a706a224183060861e186a7810e2d7721559c9d096da8a6ba41831878182790861a54b418318b8b4e1878616060825a3c98f52a079f462e5a52e0449e56388abfe0e280ce60b438b16c9f55096c18218b861e18585da0e2ab9e1e4854225e8abe0bd96b25af8c9638d825a7c896a634289d25a8438b060861e185838a150c2f6584438b060838a1af82f65b0a6a6471a40e5aa8b3ea9b8541060c61e18681823d49525060c61e186944618ba81a18b861e18681825429526185861a51f8b7e18686be1768c9654786a62a8a7328b38b22ac995311d3c7660c4874d1d9c6e257b462f187862e0b2c3120b2462f186829e1869521187e72e187862d1d8e74a57a475f0c1a7c1187c6bea9c861d188e9ea906461f18786221abcf269a4867f6cba7e26ca4623187862206085da19f9a5e691a8925a49a66696814e2a8a2ce69b467f187867e6ca87be9a4467f1878e221af8182176867e1ea87be147a692a21a34e8dc467f6a087525a59a920539a961c38ca1187c62213d861e17686ae69897b219f9a651abc73213d85da38e830618796c21ab96b11d6c3065a547536f99bde6f89b566f48f52a9f467f272867d1d1c7465b586fa66847471bc8b9d1ccc3065ad46af272a5211a7ebd26ca466f1c286ed189c6266e3415b2df963e61f984a056987518ace363caa71d158c56258141839de818110bdada6cf9af64849b450abc2ae00e842d084db0e6d199966cf94326b64183060851e08445432a98a19084c7aa08444d75db97765dc8ca25d64233570866e18a421308c96ae08482329cd8b5a18682f657a95ee1d1826d12bc2ca09bd5ea519855656a421307084d608ca7361ac97aa15085da12b8f86084862e09b9771084cb5a2d5875657087121a7821218adb8e3289b8112be7362d68b562bf823213585ae12b86ae18b44af1768f2618a84ae5dc96d65cf975a5da8e3a2a88c9634289ba7c844af155875212b99e9141c73214147576889d36b1547536e39b7618985550e7c39e0e68bce95e474f0bd97711d1cf263ca86a257c46eb5dc869f72785567394507555962d08cc51e08c8183441818108cc31208c861a0a7c306511423308c823e135862d08cc5061768232552a8266e89b86aa4869e6e9829e075aaa11a7c7be1ab4233141869e1ba830608c46eb1a785da0c194725e3a82638f97863239762497974a2cb89b6948469f4f1872a1a78f269768e428ef86cd1b8c30651c469f1ca8ea213585ae0c1968e51c963a5e18372a0996c238887be87d4507135907e1a78506875826f07087be1ea829a13586b2a0986ce388a426099826e07a848611f800e3aea8162bd97aa6d4856a0bc90f23af931d1a7c4d618b81c232387be1ea829a13586b2176a82638886ae3e1869e1b3a426099826e07a84860038ebaa058af65ea9b52150856a08482f2497931d1b3c6b20ad46af1ac93c62ec81ea0ad46ab0c194751a7c69e0c197891a7e99638ea53226d83065d3467f2abaa923258b822888a49162ce363a38f2a381aa369b74213084870e16292b919bc21241792b918ad8625db9b8e68884af1c1837212b46271419b89179cb569cf44d7aa08239046c11a1358f523ce978d171d31623345bb0888b76393937e05845b384497d6b1c9b35164eac2ab2455b5a5967297496bd153ce3a4b3453b5df978e974851e5a3451b17ba6dd08cebd63d58231144cc9617ba2d5143c9a6a2a42ff34282fd141da623d78f6a6e845037989ffe0f5a04113dc4f6a1a9b4113dcf5e3d59b3510bc42e15144c73aa854512fc75611344af1efa1dd129dffe399a05511dec528ab444f40c854e1e240b714680b5106cf2e131400b0f380090e8c062ad8439301897950d2c0620ad42ff3cb8dc50b5c46a487420f271869d07ecbe615641cb1258ba906fc16e047a64506ac70a357402f3c9802d063d19237341273d78b36ac5899a4fc406f3d7806d029d1fa270a76d01bcb3620fab15018c06e02980622df818e1afab9e4198e2234d81266328ae20728506a0ba3b1049c18e1af80a634d8062291897a01bab9e419a52e9a4812604d81be34581fa0bd81a907ece22497a04906fc12604d8062063806e94b8a4625eab9e419a69266c925e5d897365df8d120bf4127018818e1af806e0298d36ae78e22419a69204981be07e82f626595b2a6795ad07edae23819aed06fc0a6063806e41996a106ad52a544aaaa547418f140818d067c66e6bc418f018a69207e818e06f81fa06380629a4819d063c1fa018a6920298b7e4b0818e15581a907ecb4e018a69201b895294b803218a81fa8f392c2))) (q (q (ReplayFast.packedGroup 6 0x698814e3de954694b81c2149811254d8c96330911d022c01e2d386be3e38089032d5ba57f950241a95cd022c1820078b6e02280ca3c9a692291a68294b81c214981122978a6a29b851e21a82f202d947258094fe0e4861e55940cb032808a79040cb02286be0078b4e89d8182056942a50b9cf2580abda2b4814e95081ca379897aaf89cae0329cd206aac1208780e2723a8ba61e8c9a075885d06acd520aa415b022801e06081aa5df928a4a3947205381ca5d2abe25d8815a5cd925e1d2415b05386be2d3a276060815906ac08a0078b7e1559af20078b7e15581aa3b5808a072952d06ac08a0078b7e06a833e0539cb106ac08a00781aa0729609056ec120dc8d521fd408b060801e2db808a0568f26291a68294b81c214981122978a6a29b886a0bcc5ea09ac0ce7b9817b0bd8cc5056c08a9c0815a02286be0ad85f238e81d60bd969e15496b1056c01e022817a2d3a9d2056851e0bd97465de975241a9689056c01e022817a2d3a9d2056823e0bd88129c3415b022801e0568f7a05e8b7e105415b08f818294b815905ec18205e8f2629181c21498112274851e17a80ce05f865105ee7027c4817a3de8c8e08f826a1af82b607585f238e9f1205e8f7a0bd9782154973905ec23e060815b05e81c1022c01e0bc84320e6808a54a82f20078b7e1a9808b00782f210c86be2d3a276060abdaaf8815a10b84ae0759aee0229b1a3b69ad112be8ba087932e0aa442f2d3a9d2b04811e0aa932635442ab9dc9326906415b0bc801e060abe210c8b7e056837210b82aa0758e2207083ae17b84d50aac18200782f210c815a0dc842eaf8a8ba08782aa4be93024c492124c8442faf88b7e1dc855610b9ae10dce692060abe2af686be2d3a276a74ac1204784ae0aa8d523888332412851e07087ae0dc42ab060abe22b4abda9dcaa22906a85a14782a912be9fa9dc933a906415b9a48182af88ad21af8b4e89d8b7e14787f617181d638884ae354ac12038815a13585ee5f244d7330862a6b885568208509056ce3a0fe8b7e1dca996056855617ba60e6b844af1ebaac110cc1822df86be053ab9e3dea52e0708526044a55a33084ae135843257d44d73d4878512bc4ba144843306587890bcc01e06a82f20e6cf269a480b50bcc01e06a81ca54a9f12323953209ac51e06087764448526070810617b8269072c6be007a7322c582b632381822db8ad29a481f6b098e2208c851e14981c21eb911205f82aa6d481ca05287e50aacb6e060877644485260709b520dc42332b4ac261479f1208441ab323814e14781c254a94d6511861e54241a726ca89505ec3ae17a80ce475404f0c19761007c01e2d586be3e3804d03ec182a70404f01396ae069804e9e3408b6d096b669992ba6d1401f06986be060801e14781c23df8f861f0808a4a98a1203ea7ae38884d68b99e56aa4831206a953103edb2a8d39a8669795229bd9b31022c6c61dd8c8e12b82320aa401f06986be060851e070801e1f0872a1d0808a10c87521418761022c6be060801e1f08742013401f149851e06986be0ada5060e680fa3eb81c206087ae00782f239dab8e41382263e3817a29b8a8a2a382022bf8f22021808a35d8d92255889e46385b27ac9f3a850abb610c42f300787ae14981a61af82b603e81c21478182013874610c826b7fb819a7b7404f0698619007c7ae149851e06986be0ada5060e680faad48fae0708e220608c8e4f18ea2ab098528ef81c6013847e0bc8df237d808a3c884f6ae39156255a786007abb610c826a2259e5513dce229d484d609a839e8d344d718085ee541439f0c1925d09ad1268b4425b13d867d069c52606986be060851e0968f7e13587c1096c1c214781a61af818209a839eaf2825a10c87526ca850710c8746388a34e8ae87ae661a2e6189a7e21879771096ebca06086be09a839e070877a1cc82aa2ab879a9f8825a2728b8245091368f2850509ac1c214781a61af818239da7320ad8b2207581f609a84321ab9b2e6979b2a9889b1109ac75a08d873213d8e2209a87ae16b855e0dc9a6909ac30609a455f38885ae0dc9a62a379a590dcc5ee8aea1aa0dc91e1141c3065a444d705587750e7ea6a47d8deea16a85618541a714981a50aac3065ae42331e683065af8e8e08c96de5d1975e38f89b642f42333a38aae38d91fe26d96a1069c182147a9b6a098c8e1af81c20698f863df87c21b1826a0c182321ba426b388925e8b9969217b96b5069c1c2060851e0a68c8eaf686be2dd93c63a8872a0ceab4a0e786861b3847e07aa3bea758bbe2f38be60bca66e0aa8592b04826a27a801eaed843206881a6793401f17e801d08cc50610c84d608c875510ce8666ca42af5e397365df968e4a597850aac2ae3a982aa01386821578431204d6a24b496a5038c0e23fe45931a18682ab0843290c855e164821e7a047eb6899cee3df9cde3258d4a8b5a2be8b846ef1bb86f61bf99a11d1c7465bc874666e87066d546b306086b23f4458f) (ReplayFast.packedGroup 6 0x7e82f6534825652f41fbac481cf018aa71072c2f652e41c32d380623e341abb0381aa863846684b41ab1158472898419f7549d85060df827f083ce7f4416b0908ce21198ee9056ccda0f941139089001035c4e61389215033c22241585c1032ebb6033404fad6931635a401f060801e441804e035815a03240fb3269c8d032c0ca00791065ae80fa013801e03291062df81120bd833d03ec04e3239f12060801e14780d6032910614981c203e810605a85de0bd95a253f95fa178929505accc25829cfe1808269032c182007804e0359106032815b3c9811a9a481430bd80b5032c01e44180ca5ad801e441804e060851e03580ca05081c208f8abe180a77a5afa70e38d8c963a091c23828559050c0ca060801e01380d6147910605081c2044946e51a947651694423258e360bf4143060801e01380d614791067c48c8e03e946e51a9476513945651e9441032c2f603240d71cd83a1032c01e013851e2df910614981c2050811212e80ca330816a0418c9a0359f5a3de87ae1589f161c486e5032cb4e2dfa52e2b3a9d23de8b8e032897a3a3815a155917253a415b53e99fe57195b21c49185044c6be0138b4e89d801e060851e441a9ae088a692053820607a87ae17189de35480aa044414300786be060804e1478b4e7c48c8e9cc8b22ac980fa05089d207387ae291414338594d60508ef103ec6be013a7320a48c8e7c48526007818203e4113a05a61d03eebda088a692081aa861eba61d022cad20388d51013c08a013801e44196b5036c29a1a140cf2259c8626b9c99022c3066ca804f0138f8601386be060801e3c992e5013d24e0079106013808a0e283121d980ce3df801e1ac9106013808a0e28aaeae6879a2728b8244e8e0a0c1853a5be40cf0079106013808a0e28182070852632580ce27aabb6330a2c618086e2af6869aae6819e8dd40cf00787360608526441804e022838a14785ba1d7408b01380ce27a808a3df81c21498c9633088968e5408b01380ce27a818207085263258cc203e810602286028b19ee603692f503eccc200789ea441abda1a6ab9a0588e22aa180fa8d3a3928df884a7d540fb388abb60e7a391033c04e00786be06091060338f7e03e81c21ac86c61498c96044815a2af86028b5abde9d8a2de3a48d0a8f8974e0c19ca1056c76e32f8aaea29913a382a5661aa411344182222b5ab9a09e83fa07581121f3a34ea6e915a2ff41133258aae272a8a692c91466b8919e3428eed033c01e060851e441873614985ba0b2808b007804e441826e32f8aaea29914646795923428306516404f00786be1479106033808a01380fa1b186220ab404f033801e06091060708526330804e08f86020418269013c182007808a441804e6238765013c6be060801e1cda7322c88e4e3c88d420708c960ad8526323851e1da85ca2c58b5a2c288b21288d0237291a604288160338cc20228b1e89d9106aa5815aaf681624bf85d625e8112a25804d044e34e6159771022c0ce0079106060808a3df81c21498c96330a2d61808112623829eaaf41133308c96388a3aa0e7a75d022c0ce1afa7322c88b0a2c58c8e2d6801e060851e4418e4e1cd81c23c8852632588b2330808a08f81a9022c6be0ad81d6060801e1cda7322c88e4e3c88d420708c961498c8e147876a1728b162d68b0a22c84a23408dca465a40e530919a44d91a6435810a20580ce2778b1e89d808a62381fe91b8be607e8df607b91caa35937e25e8a96a299521022c01e441aa96022abda4bf897aa29a34e4239c7d033c01e060851e44180ce04485c60708526072876618083121fa41cb1af8b5a89d82b6060ac124cc8d51044c0ce1af82b69cc8b222c28b163238b5a00781821479106393873604481c23c885263258d421da88b217288161288a32340a61615b8dca469810a05681ab180a2b28a7a926882415b57b95de272a721033c6be0ad81d69cc8b0a2d6a276323801e060851e44180ce3df85c603e81c21b1852632581aa056823e2af86028b5a2ae93ba7628b98e923afa3e20bd862d06ac2b628c87eea168c861ed8e46922415b060801e1af82b6033851e44185c607081d69cc815aa6e808a1af82b62d6a276060ac124c38d51056cc960569cc60c19765056c1d62cf8e064948e3204486aa57c41130888ad643f8281033c6be0ad81d69cc8b222c28b163238b5a0078182147910639387360708f221498c96350876a22c85ba17288161288a323408dca46591a6903859a530808a0c48602033820a5d6408b5188306574401f1af801e2d38f8e02281120bd9691044c08a69a801e0229a620448f263d4a69255141130229a66007808a0609a620448b7e05681aa08cabdaaf8821ea6e81d6072880649b421f6b885565b441cba2e821e0724233512855654e41cb9dc92e290641ab5b985566de415b007808a69881121af8b4e89d9f12323815a147877607085263258cc2444a022066818a7c5a6fa828415b007808a04482325534113)) (q (ReplayFast.packedGroup 6 0x10c04e49d80d61de8f820128f264ec8042035804e01887ca051869209a8d0a460a3061f6940109ac04e0188be62f08e1a1f293fe0afa309051d3764de92124db404b2f0804e047889a03580622f98e1a4f882864f793da4e98c928ca86924ec9369010c04e2df8026012804200d942e4f88556070a9ed035c04e04787ca2f78bc2035939e501801e00c814634e93e250892c604d84b280a89d61f693bd051c04e2f78bc234b9275035c0d6051826a00780320af8d0e2f78bc234b804e49d8286007803201882ae04d8eb6804426b013801e2f78bc234b92760a182be00c811e3c9826a0aa84b227593b909ac04e2df8e0615581c249e4147035966a4e640d7051804e0188bc20098bde09b82f24e18d2a00780d609a42f3013811e2f78bc22d292762748d2e0078f4909bc04e087826e051804e2f98bc23868bde4e18d2a0078f7a4afa3b109bc1463c9826e4f78f524f6426f09b804d051c8d201380622f080262f78d2a0bc82fa051801e035c0d614883610bec04e04787d2275a3fa13f90c10bccbc2234804e04787ca09a8146771889a101942509acbc22f78d2a01380622f98e1a010801e00c92be111a336897846281241474e6938a4e092124e5404f01381464e7939a4e28e0609a93866728be62f08e1a2f78d2a3e290864e542870a193dd051c31a051426b2f78bc24f98d2e23480261f48b5a09aa64a25e96764cb8be62f08e1a2f48cb20138f8a672a3aa81581460bc8aae48c8b820eb913e9038d220be939650893fe4ed8dae3edab2e4dd42fb1f2a38a3008452324853e44a8116865847e89a42f32cb8b3650141470bc93e601399ca50481462f98bc23868f8a0bc8bde2f48d2e121849a09a918e4eba3a90bcd3d65048146505804e6728be62f08e1a2f7940e34a8f8a421404f01382f250481460078be62f08e1a0478bde2f482fa34b94ce27393c10bec04e0bc9412051801e00c8be62f08e1a2f793d634ea7550bcd4160078032343940d013c01e2f78bc234b93360a7804e3df93f64af82ad0b2cc9236542bf39e941d013c01e2f78bc234b93360a78032047804e5338c6625e89ce0af8d0e50793fe4dda8963a48696168913d0afcb360af941e4ff937639ea8963a48a090afc2be50081fa4de42bf2cd8aae2e0913e348ab1626f9365013c01e2f78bc234b93360a780321f28be60128bee4af82ae0af831e4308fd6013a8ca3c087be1ee853211380d6a2683da0fb83f241d88a215cabb68a0a24a161a1e50afc9ea0a7801e2f78bc234b80264cd92be0ab87ca2f487ae1ee80d60d88aee208a786a60a3d208c42af2f98bc238696768ec42ab1f294020aa93dd0a7cbe62f08bde2fb8bd2a52829e5088f5650742ab04da9990a7cbd22fb8be62f08bde1b6428b0c3924109ed412218927d09bce9a047426b04787ca1f48b5a9ec4233a5d894248640d72f7804202480d6111421f04787ca1f4891d07eca9a01b41cb6ed9baa1f69bad024c4a2587803302498aa07298ce00c83060c49646af294ad076d32a3eb41cf0a388420478ee1072c0320c494ae02498aa07298ba00c82760c19645024c09200c41cb00c81ca62a81ce0c594ad073c15659181ca62a830a00c41cb07281ce4419645073c1da44e8e0a6288ae207e81ce076914244d913a38298a238f8ae2632949659085225e4851a59941cf63281cea6d81da44e8e0a6288e3e2b894969738d4208794aa51494be35194c5087c31200c41fb4ae98c9076c0320c48ae200ca89607380320c189ca598a9b653141cf63098a26328e8e0738e3e00c8a9a2cb8ae227283062e081da592913a394828e382884249598f1073ce3e00c8a9a2cb8ae21bd89ca9f941cb0c180332b898be63281ca62a828a63180323818b3e08781d60738e36a93a9ba4948c9e5e4852262187121c2935e59841cf07e995a62f98c600c98ca08781d6530a40e471910a7b08e0607381ca62a828a07e8ae2271854e49a92ce63894d22948ad221688b5087c34a62f41cf62f828a2a78ab62ae98ba07394c9072c21e072877a62f8fc2285421f072966607098bd06fc22606fab8d072c1fa07285fe087823263f82fa0a698be00c81fa2d398ca0188ae259b8c6a0af88f2638423308781ca62f803207e8b4e63280620be8dae59b91fa0a3910e9ee82bd087c1ca17f98be632803239a878232841cb07298be083cb4e018a815072d8be1de8fc207e98be63294d252c86d61a481c907ed8be07e98aa070814e0c38985082c06297f41fb62f814e41996460bd94ad058c1623df41db2cdaa8d072d8ca120803362e8062a9c828a00cab9e076403363081ca6328ac22b88c92271803250f94d238d858e6218d3e48992223b840330348c9220d81ca6328b46a078f8207e8d3623a820a64e966e34280327d3420b63288362568ac28e089c632481ca2b88e3616398863b8964507ecac2b09811ea078f8232481ca2b898b6263820e4b2966e3b89885072cac22df8ae20c098aa155ab9e0a281ce072ac26) (ReplayFast.packedGroup 6 0x5274287180858909fc0fa73c8c9e72240fb32580f909ec6965ed426f2f1aa0d09ac47a851a10a0ef9ea108fc47208f9eea0ec9eb508fc3ca0eda1b1079c1e611c9e5e0f29ff5079de467df83be7e241af007815d068c3c27df419f0f383ba7ea418306083ce45b418383f83c284f40770eba00e7e69ff211583b206080767ec414f053852d062c01e84d415b0078d35053c14e11c847a7e541475d6855673040d711c847a7e2407300780d600c40671ad80626a19b321c086f65ab9106697405301892dd002c01e0768032018800aab4848aa0d849e05180521488b5a1ad82ba0a3828601c400b056801e199aaba06a800a1eea8d2019a056062a0cd019c48e1e8a8d20ba80620e792dd002c01e00c81aa1ee8666056aaba00281e6068819e018806608f81ae853423f019801e00c81aa1ee8666056aaba00281e6068819e018845a7ff81af06b826e399952a6ca81560e741af00981da2d6801e056aa8a01191aa0ac82920a5826a03a8565019c1da2d6801e00c81aa1ee8666056aaba00281e6068819e06b80660ac91a9079e196116a05506bc1ae116a14e091a0d106bdffe0919f79068dd4e1169d81019c26e0198e66420845a7ff4067018a729002c1aa00780321ee819e199815aaae87a207680028849fda84ba24289a806601c82b2002823e0939ed22d686b601e91aa7a5820209b8e2a06b83ce0d3857a193400b007803206a87ba0679fda84b806601c8666056aaba89a87a2890a21200081da0ac8b5a1ad91aa7a5826e38a857a002407306a801e199815aaae87ba89a9fda88481da234a0da0918072891890e068a24d01cc1e601c426b547952e3819529056c7a21ee81aa007aa8a19981da00c89f62d4827aabe815a09a8d2e4538f1a243a422339819e241827e42b4287186a87d09fc026007a42200c87ba06781da1ff877e27d87a20118a6629a8a6e2b28e2e19d826e16c85220848d561ada476906a2e2899821e9e0838e104a86109ec1da2d487a21ee81aa0078032018849e0ac827a29b8aca0b9826109eea9a18c8d2e339819d09be042860845a896426b2d4a48a28f4263186a791096c7ae1e8801e00c825a097c25e11586dd097e1661189fa1094c2528599fa211ea18d094c252167a339094c472094425b1eb87a200780327f6a12e11b8f9d094c46e813414f85d846e80c40af02b814d049c01e04941db06a801e034a82e076979a1eeac36813819a7d942331ad8981087c06254283126a141db00780325e680d2a0b87ba07681aa5b641db1ee801e034a82e5e681aa81386b61ee801e411818a83141ab0188259053d77e3449749051c49e403aad1049d01a148835d047c126047898a2679c99049c9a226e89ca724411f72d89b6725404700892ee011811e0c29265047c046055831648a404700892ee4c681c20c0926500fc0620b0402304787ba04780624c6933205180262f8804604787b2008803e2f18bea1e883964b8933200780320ce80d234b8d0e049a369051cf564c941278a3857a8b7411f047a822034801e00c8be20cd8bc60ce933234b8d0e87f411f034801e00c8be20cd832e2f1933234b87ae06a8f524c940d71eb81a900bc02e0ad802e1e780d626080d2007803234387a200b879e441828e08989620ae8b5a5e6801e00c87ba1ec9116338852ab0d8cfe7f882463e1864a836402f00991060a381562de801e00c80d23fd80fe00bab8e089a3d2080a84e29b81c22898b56044863233f9fe21ec85f6094857a69a9a5e0499a5500bc7a20078032441874243b84122de81560a380fe070802e1a580d500bc02e3e740ff927ab86076843d035c3126cb40d303496b249181c26c940d398ea70a0359b3e4919b266cd8ad21ab9b3a1559aea7c4ac260979ace6c09b162a7881e27c8b66698a9ae07580d2a9340d74919b2603596b2053a709035d2466c990660b79aad034d2466c99b361559aea7c48e366ce870e1c49a6266280d26c59e561488b3e16c9251034eb9a9c2404f11ba125012c026018820a0ad81f290640431ae803100dc5da5848c8a09f969d009c03600987ca440a9a601092864e440430c680261f2910248f8037012801e00d8026a6980424fd8279012c04200987ca4408b7e08c4043009a38229b8b562f78be6179904e3ababa900dcf260a7a81e009c0d600980363d88f5a507403700980d650b8f6e5084027047804e010a69200980362d38b8a03f8bc22f48cb201282be087826203481467d682ca50b4263010811e0138b4e2e28d964ee4147012821e0af89c60348145087c042013a6923f29259051c04a047804e010a69200980362d38b8a03f80622f78bc27d29f0e2748ebe34a9f65012c11e01380429a4802600d8b4e2e280fe2f08bd232c80d62f98e1a1f2a3aa7daa38a2138289010c0420138bc22f7821e34a4043013811e2f78042a7789d60be860e430a5160984043035877a3e0804e49d80622f98bc2386811e226804a01093b64ee93be3428d964eca3361a49365)))) (q (q (q (ReplayFast.packedGroup 6 0x849292483919e1068302a44412700c8522009842a7c48d02034800a6d09ad632489c60499fce2749b0a2768d4e439818d049c42a2d2800a03fe8160f940cf00280fe033819a7c140ff1de800a7979f9e7fd9fb6812824e6f0901241b86061848582398a0261eb8251033c46e0669ea1025c4d6454404b0708fc20f886c900cc04a00ca0ee97d8cc1012c032125800a0128e0e00c8496002809216c8ace0118b4e0b0a8160ad8b8e0a5830e01e887e02582b23ffac12941404b00c8b6e002804610a849e1358b4a7c481660418ad27b189ee1eb808a0b0a8160128b160338e56064408b04180aa24ea9ae0e940837c4842900cc03200281660208b4e0b0a8160a580fe04984820c384da89b8089020c0320028b4ea05848a09e817101dc1e622240330028082081827200c809210a849e1358b4a7c4a3be7b181667e185661eb85b288c867a01d97b5020c00a020815e10a8091013c04e7f4408300282aa7c4800a020816616c8cc20cf89d203481a63de80765ef97d651f97c626397dd01dc09201d83d211b846284941a700287c21ce84ea7a788c5020c00a069842a020803202441a7002833e0349f1206982427f389a20c0c9c66b042432d287a696188be35c8485020c00a02080d210a84b2024951611f8241057c00a057426b00282b508dc02608d96961c19a4508fc3962efa3bd079c1e608f82690bee60a6a142eb00784160ad427b09e97d90abc1565ae410b2df810a9fe428f1de84d29fe4027009801e65c82ea009801e65c8156130402700999860c482ad009c1c259c8b7e009997a66385563c9a6922eb40270a399860cf831e2d2a72e002804607096720ad82c20a582f600994d50a3c28e0c742eb0c0967103fc33a0a5802a12383e674780460128b4e03f82c50abc28e535815665c830a59c428f002801e0c196722849106055828e66490ea08994d665e8ab20348f5ea14913e348ab1665b84c62b185450a1c3220e140a32d180a109fcb3e0a1427718e86ed08cc57619b422b0fa81ad087c27e3a5421b0f0821901bc33601b41ff10f801d07ec2b20b041db12084b902cc0b200741cf2bf8b0106ac54a0de41a70e2839d051deea1199eb9029c45e029a11611ca20d029c456119a145022de9e060808a08f83c60f5a0f9022c23e7a79e8e0f09e8501bcc620ab40670258351014caae3988e669aca851010e0b20c6805100dcb7220e402f0519ae1002c036018802e5ab800a0c09aa900bc06200d800a1349aa9002c7ba00786b600d80626a187a2002952206a9b2e1a3826244182328f49a5e29b8a8e6e6802e661808a2b98f1d002c1aa01880360079b2e0348d0e1ee80422bc85da00287a28da40431ee803601881565ab86b66a186f201988ae697403700d86b60294037029804200d8156087404301b83060c48042055952901bc306010815601b831254b406f0298aae007806e03440370c18035029c0a6010810b0c681560c4950d029c2ce069402f01181ce09d81da029802e08740a707f8a35010c0365a68062a80403700d80625ab86b65a5801e5ae8506ae696aa07e80d100dc50601896aea1c80625ab868e06996ba2cd86b65a5804200daa6a9da8dfe5a7a8022aa80a500dc1a65ae80625ab86b65a58e922cd96921a396aa2a696b64978d1a08a81d647e91f2042910e44da896ab7a84a462965e14689c21f58035069c0629fe404301896ae5a88b321a382ea007969a01096ba5a58f660c59446069913e348a80237faa6a49741a701896ae007969a5ae8f66011850e5a7a2865aa81a603442eb07696a20ba969a5a480625ab868e5ad8f7250296ba0be85062e9829a91796a9141c06209842ff33c82fd13fcc0a96744bf11f82b90e7c39e248403f2c88afe00f416f05b811d114c45212f40ff11480fd13dc45294f426f114826d0aac4520aa4113114811100cc4524ad401f0078031131c45213144d7114aa8912ec45219740e711480e512bc4521b4415f114815d02cc45202c44a311494f5127c452199449b1148ed1125c4523fa44931148c59123c452406448b1149045121c452202448311497f911fc452aba444f1148821112c452b114447114a49510fc452b01443b114ab8510cc452a5b442f1148cf90d4c4520d44417114a0e10f9c452ab543cb114a8810efc45284c43bb114a8c90edc452a0b439f114a8350e6c4529f6439711489150e4c45218d438b11484390dcc49600c436f11491610d8c49200c435f11f80310d3c4520d8433f11485310cec45210f431f11485350c3c45211242ff11484450bec4521b040e30388049088cbb62efa3be088ab6605842f37c39ed21189e61090cce211982410bacd165ae42af33c82ad022eafe6cc9a5e1a79b266c49a8641e8d0e2cf880d009c02602242e7009a84d03ac02603a42df009a5290b2c026aca41ef00981ed0afc02635442b3009a4190abc0262fc42ab0ada0e20db429f00780321ef825f097a22e7f6846e84b40fb03e8e950a2e9b25678c9a) (ReplayFast.packedGroup 6 0x8c0321eb807600887baae390ea05b402301d897a1488f260088f7a034879201589ba27180da01980ee7c48b4a2e38a962b480fa0bd959e56995960a28e062cfaa3903ed72a5ce945609f973103bc7926b883fa03e974e03b974503ec2f62d3a5422e38ace56340ef3258aa2381aa39019c022034807627189ba25e806697d9c75036c01e343806695080ad019df122d297362e382f62b495a1015c52200897d601d80d226889ba27180567c480fa0834057608981e588ac260bd8ad2522402301d85221ef87ba015943a008806601e822e27180d1019ca7e03489ba60e405703e806601d80561eb87be1ee801e098816203680d234389ca6cb40db03480da238846e0c38205036e14685ba10a16089ca6974067098801e10a826e01d897a1ef87ba01e8066a9a80d9019c06600740db0ad841e07c92fd01eeba6065407701d801e1ee819e10a90ea098807a1ee8076007842a43a8c2e14880ee068819e34080561ef8f263de80d202087fa04180da05e9e9d036c94a5f58e3683a80da3769f22466913605c948a52492ce528417309182f627e40db33182f60a2407b00787ba148807603b81a20678d0201587ae1ef8f2601e821e09b849e10a835a13d81be2d68cde14580da9c982b60139fce06b81d606081722438f7a0348b86020ab2238797d63ffa992437421f00781fa01d407b01d801e01e81fb339835901ec01e1ee852201d80ee06780561eb87be0ad8bd601e803206b41f713e834d06bc42a43a943a1d3a7621a58889068c076148801e1358565067c07600787be14881ae1ee82b607d803207c841e0088d020158f26135842a0588b5a06581faa05a64a2798fee00a80d2aad8d821208d420138dd206091925ec97b69bb97dd00cc5221ef80320074083020801d060c182067846e11883160f0a0f5067c16606781a106bc5a60a9827101dc0fa01d41731d39f1208740fb14880d71ee81ad01dc0d605c84e2139805614887ae1ef87ba00780fa03480760cd8b5aae3a7320ada81650e812a07c81f606581d908bd82a0c19621031ca6629b80c5065ec1207e40770538206065807638340fb03581721ee84e2139801e053841e4a740d705c84e614887ba03580fa08b8b861489f12b098cc25f585223de80d2095801e0b68c9260d98229728a4e10642db00787ba383425760c984e61e825662040fb034801e97d8cc28f5822e2d28b8e2b482da11c8d0e03ea1710b6ccc205ea38d08bc20e5f540d71ee801e053801e01587be1ee852205c807603484e60358e0d01de0ee01d40d706080d6065c3c20f3a10a367a10d05cc7ba024408b7a284667a8405702287ba136805602440ab118a24901fea8601f8091022c7ba0cc808a02a801e10a81130ada73201e82b1022c7ba02284ee05c40ef0a982b502ec0ba090408b022819614885b1022c196322808a14887be0078ad603b91a28488112243849103bc08a03b87beb0483321ee801e10a81fb2d681f9065c08a08b808a13685221ef87ba0079362065827201382a730d80860d3422f16a8ad613687ba007819600785221ef84d60444197169804d044c3f60a0a62e22d8a82832408b13b84f213685221eb87be1ee801e0a9832603484d610aa9227c4a586022817a0c2822e0bb81120b681967b2846279641132d28ac2044804d0bbc38a5f5422fa2882ee08b83a50e2c94a0e2948e09594890e2c24e0bd96267d4417b0a290ea05e43533258c9a43a82f65cc432709884ee1ebab8d0a9c4da14887ae1ef87ba0078f7a13583260cc82a63d1a6990c9c74e6149d6d0c8c3227f4847a8944323119846280e430b882a29e1189ff10b6c01e18085ee03482daa2885427c4a586127aaba0c294765158256517430b615830a82d95310c2d5ca38195bd0b6c662553a63e54fa0b6ae39449083c01e018820e0b687be10a82050b6c20e007806205682520248206a0782da08e8e0e034833e36d8daa13983090c7c4e60cf431b3c790f63c642db1008325081c0d6526404f0b6804e11882050c5e1167f0846e881430f7e783b27ed420f0838522034801e10a80622d38316a0580920b084e60a5830a0c38d12343a26e6118c9638343172d3820e14880d2007842a018a81602482c20a5830e2ee8bda89b8e1e3838e663678301049cb4e0188b6ea058126024430b811a33211ba1850c0e18a812846e8cd42ab0939f05049c2c22c5812502bc0ae0bd899509ee8160ff8091083c20e007827a0ce812a082427b007842a06942437dc9f6e1159f75081c4567e641e710b866a04941a70188091066c19a80f9ff2398a041066c4a63979299063c15e063847a118aa29064c49a00740d70359ff611ba145063c18e7f084667fd418f063846680e8e6e813418f7f48e6e7f641677f084567e2415f11dac528a78e5e8aa412710b843a165833903fc032148842a2d2800a049869605980fe0348f5200c85220099f1209683a2040a5860578d4a0844167002a8166a3415f00c85220348f5209683a2)) (q (ReplayFast.packedGroup 6 0x27d80222119dea4c18051015c1b20fa83622bd8b1612f403b00e9df211a9d3100cdd4a11e9e2d008c00a00889f60238b169cc402700c9dea0099d3100cca7629e85ce015805a3af807a00c9d2a0199d2101eddca7648067191857e6d7405b7848032752405774b8032777405329d8a7a1739e127779dca7649e0a3af857e3999ba1010ddea77e9dda77b9d3276388ee39983c2610403b1198462750403301a88ee0b58b0500bde123af9de900add323af9d49009cc0a23b886d008caf62c5802200282c5008c32e2c48b0e27d8a0229c8af62978086080802222983660b2402328089f6021820220d832e2c58af603d826611f818693ea4f60b0802e0078bf604380227849d4a1109e2d008c9f6010401b013817e00680ba05281e239b94a5006c17e0088e6e05282421188019008c0321188315006c46e8164017057819a11b9082005a19639ba17d005ce66398a181001c0221ef801e0cf801a00a826e0018ad20384007006802a02080d23de802200187ae1ef87ba3c98016007842a2d28096135826e340833e0198bd60ada7320a58f8e01381d6009840a07b892e044a6fa2e3ac260e3897a06e8e3200e813a32494fa0bd968900ec4b600e80560148d4aa79a6d5015c69610491b288e40536fc8c926f1403b00e80521be9569014d78e1a596fd00ec6fe1c496f65bba9ba5be40270078096019804e10a8b4a3e3810296180fe009963608487120a84017006802a020801e02584d6127842a3de80220cf80061ef87ba39582b6107a7322c5803a10283aa03080be005a44e4188b864bf403b028a74100ac7ba007802a2d68f8e00e801a1ef826e01e826100ec02a00680061ee803a43a80520078096013830658d4053006801e1ee803a001809601380d26b28c926ca403b008801e1ee807600a40330599fe900bec120af402b056801b00780220cf80061eb87be1ee8f26081809210b803225e801a04980760ad89e227a929e20984320e4a8161338bba33d8b560158a1e00e88a69148f7e114802a9d4874e9e280ae0c08e066b8805200b403b048833603c80da9be402b27a929eb0492e9006c01e00180220498f7e1ee801e001809233c802209e8b562bf8032049807627a87ae0ad83be04a803a00687be289801e024807600a833e0eb80f69b18e22a0e80ce0ed80d100cc01e00887ba001809210b814e00c83ba0398f7a01d80ca969811d00cc0061ee8022007814e024812601d80b200c40071ef87ba00780ee03583ee03e805a00181467b6400700787ba00880ee03583ee1eb80aa03e805a0019ece7af847a792400705a801e0fb83da0eb81760078106314877a1199f1a16084aa190837a40a90961c582ce0b49e7205f8b5a24c88be0f7858219084aa314837a40a90961c582d279c871a3b5902e426906e40890b607788d27ca891a3008cae7d78cd6358842600187e23248609041deb67aa84667a9405b1ee87be1eb80ee03580aa03e816a0f683ee0eb801e016816e11984627ed801e1188466234809a041816212a81d280a416305880de8d1416f01687ba1ef80fa007816e8a8846a7fa416f03e801e1ee80ee01687ae03580aa05a83da0fb83f20eb816e872846a7eb416f09388d2007809a03783de007a3068ba846a12a837d016c7ba1ef87ae03b80d602a88d203e816a0f6801e016a206866a216026821a40883de42d8832886405b00780fa03b87be016a20e11e9fc1016c01e03e80ee1ee87ae035816a0eb824e05b805aa2640df213883201780dd05bc01e03e80ee03583da867847a7e9405b1de809a016416b0fc801e05a8322888416b007816a8c8846a803416b0c8801d04ed4e60bd967d041c3de007405b160805a08640ab02a80fb1ee82e902ac0d60f683ee0fc83ae03b87ae1ef87ba00780aa05a839a03e8106119847a7f0824e7924107041a2920939ef5041c106869a29e7b6a20612a89460f7a295041c24e04e9ebd03ec16203e82aa8a840fb007810603e824e7d841638ad824e7c640fb007877a041824e03e9ece12a9eb5041e20e1189ff503ec24e7d39eb6399858231481a902aeae603583da0fb87ae1ef801e0e6808602a85c224b81c622d83dea0c820102ac0ee1eb87ba00780aa08f867902ac01e02a80ee1eb87ba3fd80fa3de84a287f9a8503ec7ae03b801e00880aa1ee80faa2681c209d82326d540fb00780d602180aa03e836e008874644483ee0cb87be1ee8f267c78b4e158841e2b482c903ec7ae03b801e1eea89902acb7e03b832e1eb87ba00784fa03e8226ae3a5360b9a7ea26589e280c80aa8c540fb2df80d603e8e8609840fb00787ba0ad87ae03b8bd6a2684fa2df80d60f680221ef80fa0718ff6080839624b822103ec5c208d40ef0da80221eb87be1ee801e0cf83ee0ad80fa03b81ea123839697084cd03bc2b603b84ce12340672d3806608240fb00785c224b88b603bc086071ab7612340db7438ac60b740772d6a732019e8160a58339015ca6aa96403325e811e25c80c9) (ReplayFast.packedGroup 5 0x19a8b261cf9f1d00fc23a25297d627e82f61c9401b3008019000cf7a000401b2138c520068ca900ec062054402f1fc808a11c84567b3402b8b7847a7ff4023864a266116a051006d16642d813620c4003000801e006819208e847e0d2401b006800200780621ea831aa07823a0c78091006c15a2d280027d18a6a1ea803e3c5400300883a2018802e0068092006802a00b906600780020188c2a30f818e9e040371e582920824003000873e2f18bba2ed90660078ad227b8b9a2bf8f1236393a20cf803604c8356085879603a401b00b802a3078c36056906600780622918012274873e006825900ac04600a403300ca3b2399a3a100cce6e398a39d00ac02a8fc803a007803201882e100ec02e00781a600cc35a13d8e9e3c4402b00a815a018809200bdb5a00783ca3c7873e12b402b00a803e3c4402b007844e9a090660188b4e2e5820a07d84fa4e882b20f680c5009c29a002a731008ca6a9a0401300187c1000ca7a297805600082822c58af60ae89f62809b9d000c18a0008b160824003004800227d8b0e2bd8022211892a6b88f8a00889f6211834604f401300481b5000c1b600080131058371000c9f6280802a004802e009805627d802221189fe2808a7629e8362196834215a8002174846a0f69d3a74684462839d4900bc02627d8022211802e446867100bc9f6280802b021820206c805629e8a5eb0d8281009c00a0099dce2bd8b1677c802a00082c60da9d960108056778857e0d7832a27d80222119e0e1f1839a00c8c12378802e18ea21e4168f9a40a915e00e8cca0e49d5d010c9fe3158c527899e1a30a806d00edd9602783820eb847d00bcde215f83ca1229e267578c56132809e0e182864088cca93383fe88784de18f9e0500addf2773805677889f600888467838b0e2bd892a2c58b12103803a191868a007878e07240272c38af627d8022211892a2c58b1200983da0da8002002868a00e81b6aa7802a045802e01f804100bccd277a9dca00b864619540430f6aa9e0da800201a88ee0169d0a6bc9dfa0088e060108c6e303404377b884e71c402b27d80222118029009c02601081b500add3a74c9d2a00a86466d84043021805627d8a0229e8a5e0dd402706d8b0e2bd89f6008884624a83ee11f8056b0d83ee014aa9e27d80222118b162c4835e000868a00987de1f680420169d2a00a86466f34043aa789f600888464c18041016c1166248fba3f1a4863e8842213f86463af9dd5014ea9e))) (q (q (ReplayFast.packedGroup 4 0x7802a0da803500ac00a08a801e00a8032140847a00b9f6500cc01e010804611e844600c401b00783ae0fc83da0fa801a00a8042011847a7d9a3868e8a1f20268136037404780ba04e8109e627ee8c0a213805e0268c522154043007804211e824e79840437d98032092839a83c401b007815a30d88d207e800a0bc9fda891a212868804220c809a00690b2037a48e17c893d010e25a118a04100fc00a08a403b002825100de26211e9fd900cdf668e1a3a2813a1f200c801900bc3d68e840231de810a0a3401701880069a4a52e2d380d2a078016000801e0ada8163e383963eba78208381da0978f3a16d401700180160d2808600d40172ee80022ed802e0568b4a30b8c1e1fe80062e589d23619f462a5801e429a3f20348d020188022005a72ea22803e0cf40230079b466d0a4626b49b063cb8d46433802216c852201d402f001803aa078b4e01881b2388802e311403ba078b4e2e48062956880200e402f001a81e2e49ec6000801e0188b6e330823a00480421018072029802e09380b500fc06200180020078c2e0568c1e0348b4a1fea3f242980460ada9bea0581d63eb81da0a7804e00f835202d4047018872e00440432ee81fe04a812e00781e6) (ReplayFast.packedGroup 3 0x56802600340130068031002c012006800a005801e00a8f8600e400b005800e004872200a815a006801e3e18052002402f050811900ac0021ca800d006c016001801e16f802a11283de003829a00b8036103803e4f18f86006403f003803e013801100dc04200d804f007871e08f8269010c04e010400b002825d014c00a01d404f00281cd011c00a0a74043002a81500dc00a2f540330028091004c00a004402f002801e05684169fb400f002800600b801e0be800d00bc006002802e00780321a5800d00cc3065a581560c4950900bc3120c182ae54b402b002800d006c01a)) (ReplayFast.packedGroup 2 0x60088002001810a6aa4007012800300180020078016003800a00484360efaaa63e14013002801600380020078f861caa5da8fd86a24f18e427f782fd002c01a007803a0058025000c00a0068012000a69201181c200b40130048027))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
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
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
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
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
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
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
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
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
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
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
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
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3068:=zu 59 0 [57,43,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  intro h8 h16 h26 h70 h78 h88 h90 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34111 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 14 5 (by decide)),(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),bk1.1.1.1.1.2.1⟩,⟨(R u88 Z1033 88),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1776,(zp true [19,28,62] [] 0 0 (by decide)),Z1776,Z1776⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z190 u72 72),(zb 41 1 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),(R Z190 u72 72)⟩,⟨Z1187,(zp true [11,22,62] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1972,(zp true [21,31,37] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨Z2734,(zp false [20] [40,46] 1 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R Z509 u90 90),(m.conC 6 (by decide)),(zp false [20,24,63] [] 0 0 (by decide)),(R Z509 u90 90)⟩,⟨Z1433,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1433,Z1433⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2952,(zp false [29,63] [46] 0 1 (by decide)),Z2952,Z2952⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R (zp true [25,37] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [29,33,51] [] 0 0 (by decide)),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1588,(zp true [14,31,35] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.1.2.2.1.2,(R (R (R (zp true [25,38,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3246,(zp false [3,29,51] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 20 5 (by decide)),(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),bk65.1.1.2.2.1.2⟩,⟨Z1090,(zp true [11,14,22] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1847,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1847,Z1847⟩,⟨bk113.1.2.1.2.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z308 8),(zb 47 2 (by decide)),(zp false [17,27,51] [] 0 0 (by decide)),(R u8 Z308 8)⟩,⟨Z1254,(zp true [11,26,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2021,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z2021,Z2021⟩,⟨Z2787,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z576 16),(zp true [11,35] [32] 0 1 (by decide)),(zp false [20,30,63] [] 0 0 (by decide)),(R u16 Z576 16)⟩,⟨Z1468,(zp true [14,21,22] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk107.2.2.2.1.1,(zp false [57,63] [46] 0 1 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z904 u26 26),(zp true [26,28] [32] 0 1 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),(R Z904 u26 26)⟩,⟨Z1608,(R (zp true [14,37,55] [] 0 0 (by decide)) u120 120),Z1608,Z1608⟩,⟨bk45.2.1.2.1.2.1,(R (R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u26 26) u90 90) u124 124) u126 126),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3271,(zp false [3,39,54] [] 0 0 (by decide)),Z3271,Z3271⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 29 0 (by decide)),(zp false [6,27,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R u88 Z1123 88),(zp true [11,19,26] [] 0 0 (by decide)),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1877,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1877,Z1877⟩,⟨bk113.2.1.1.1.2.1,(zp true [35,41,62] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z351 u72 72),(zb 53 5 (by decide)),(zp false [17,51,63] [] 0 0 (by decide)),(R Z351 u72 72)⟩,⟨Z1365,(R (zp true [11,31,55] [] 0 0 (by decide)) u120 120),Z1365,Z1365⟩,⟨Z2051,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z2051,Z2051⟩,⟨Z2833,(zp false [17,63] [40] 1 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [14,55] [32] 0 1 (by decide)) u120 120),(zp false [24,39,53] [] 0 0 (by decide)),(R Z616 u80 80)⟩,⟨Z1515,(zp true [14,22,37] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp true [25,28,41] [] 0 0 (by decide)) u26 26) u90 90),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3077,(zp false [3,9,53] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z960,(zp true [31,35] [32] 0 1 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),Z960⟩,⟨(R u16 Z1628 16),(R (zp true [14,55,62] [] 0 0 (by decide)) u120 120),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2456,(zp true [26,41,47] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 33 4 (by decide)),(zp false [6,53,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1165,(zp true [11,21,47] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨bk109.1.1.2.2.1,(R (R (R (zp true [21,25,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R (R Z2679 u120 120) u124 124),(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 59 0 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨Z1407,(R (zp true [11,38,55] [] 0 0 (by decide)) u120 120),Z1407,Z1407⟩,⟨(R u8 Z2067 8),(zp true [22,31,47] [] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2857,(zp false [20,63] [40] 1 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (zp true [21,55] [32] 0 1 (by decide)) u120 120),(zp false [27,33,53] [] 0 0 (by decide)),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),(zp true [14,26,28] [] 0 0 (by decide)),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp true [25,35,38] [] 0 0 (by decide)) u26 26) u90 90),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3179,(zp false [3,20,33] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨Z998,(zp true [35,62] [32] 0 1 (by decide)),Z998,Z998⟩,⟨(R Z1674 u80 80),(R (R (zp true [19,25,37] [] 0 0 (by decide)) u26 26) u90 90),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk113.1.1.1.1.2.2,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3378,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 17 3 (by decide)),(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk1.1.1.2.1.2.2⟩,⟨Z1044,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z1044,Z1044⟩,⟨Z1781,(zp true [19,31,47] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.2.2.2.2,(R (zp true [31,37,55] [] 0 0 (by decide)) u120 120),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 41 5 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1193,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1193,Z1193⟩,⟨Z1983,(R (zp true [21,35,55] [] 0 0 (by decide)) u120 120),Z1983,Z1983⟩,⟨Z2750,(zp false [3,39] [46] 0 1 (by decide)),Z2750,Z2750⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 62 4 (by decide)),(zp false [20,27,63] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨(R Z1439 u26 26),(R (R (zp true [14,19,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2176,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z2176,Z2176⟩,⟨(R Z2971 u26 26),(zp false [33,57] [40] 1 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R (zp true [25,41] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [29,39,51] [] 0 0 (by decide)),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1592,(zp true [14,31,47] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk109.1.2.2.1.1,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u26 26) u90 90),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3258,(zp false [3,30,39] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,(zb 24 2 (by decide)),(R (zp false [5,54,63] [] 0 0 (by decide)) u70 70),Z35⟩,⟨Z1095,(zp true [11,14,31] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1856,(zp true [19,38,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u120 120) u126 126),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z326,(zb 48 0 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),Z326⟩,⟨Z1292,(zp true [11,28,35] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2029,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z2029,Z2029⟩,⟨Z2801,(R (zp false [5,63] [46] 0 1 (by decide)) u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u16 Z584 16),(zp true [11,47] [32] 0 1 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),(R u16 Z584 16)⟩,⟨Z1493,(zp true [14,21,35] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp true [25,26,37] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z908 u26 26),(zp true [26,41] [32] 0 1 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),(R Z908 u26 26)⟩,⟨Z1613,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1613,Z1613⟩,⟨bk109.2.1.2.2.1,(zp true [26,28,41] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3275,(zp false [3,51,54] [] 0 0 (by decide)),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 30 1 (by decide)),(zp false [6,29,51] [] 0 0 (by decide)),(R Z87 u70 70)⟩,⟨(R u88 Z1132 88),(zp true [11,19,41] [] 0 0 (by decide)),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1881,(zp true [21,22,37] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2645,(zp true [37,38,47] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zb 55 0 (by decide)),(zp false [17,54,63] [] 0 0 (by decide)),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1387,(zp true [11,35,38] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨Z2055,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z2055,Z2055⟩,⟨(R Z2837 u120 120),(zp false [18,33] [40] 1 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [14,62] [32] 0 1 (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1523,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1523,Z1523⟩,⟨(R u107 Z2241 107),(R (R (R (zp true [25,28,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk45.2.2.2.1.1,(zp false [3,17,29] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z971,(zp true [31,47] [32] 0 1 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),Z971⟩,⟨Z1638,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1638,Z1638⟩,⟨(R Z2484 u80 80),(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3320,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 35 3 (by decide)),(zp false [9,17,63] [] 0 0 (by decide)),(R u8 Z159 8)⟩,⟨(R Z1172 u24 24),(zp true [11,21,62] [] 0 0 (by decide)),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,(zp true [21,26,35] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z455,(zb 59 3 (by decide)),(zp false [18,29,63] [] 0 0 (by decide)),Z455⟩,⟨Z1411,(zp true [11,41,47] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨Z2077,(zp true [22,35,41] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R Z2864 u24 24),(zp false [24,54] [40] 1 0 (by decide)),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [22,25] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [27,51,57] [] 0 0 (by decide)),(R u16 Z732 16)⟩,⟨Z1575,(zp true [14,26,41] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk107.2.1.2.2.1.2,(R (R (R (zp true [25,35,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3184,(zp false [3,20,63] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨Z1005,(zp true [37,47] [16] 1 0 (by decide)),Z1005,Z1005⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (R (zp true [19,25,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.1.2.1,(zp true [28,41,47] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3392,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 18 1 (by decide)),(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),bk65.1.1.1.1.1⟩,⟨Z1067,(R (R (zp true [55,61] [32] 0 1 (by decide)) u120 120) u126 126),Z1067,Z1067⟩,⟨bk43.1.1.2.2.2.2,(zp true [19,35,38] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.1,(zp true [31,38,41] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 42 3 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨(R u88 Z1232 88),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z1992 u70 70),(zp true [21,37,38] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2759,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),Z2759,Z2759⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,21] [16] 1 0 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1456,(zp true [14,19,35] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨Z2195,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z2195,Z2195⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [51,57] [40] 1 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [25,55] [32] 0 1 (by decide)) u26 26) u90 90) u120 120),(zp false [29,51,53] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1600,(zp true [14,31,62] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk109.2.1.2.1.1,(R (R (zp true [25,41,62] [] 0 0 (by decide)) u26 26) u90 90),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3263,(zp false [3,33,39] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 26 4 (by decide)),(zp false [6,17,30] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1103,(zp true [11,14,41] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1866,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1866,Z1866⟩,⟨bk113.2.1.2.1.2.2,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z343,(zb 51 0 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),Z343⟩,⟨(R Z1301 u90 90),(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2041,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z2041,Z2041⟩,⟨Z2810,(zp false [9,20] [40] 1 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z599,(zp true [11,62] [32] 0 1 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),Z599⟩,⟨Z1503,(R (zp true [14,21,55] [] 0 0 (by decide)) u120 120),Z1503,Z1503⟩,⟨bk107.1.2.2.2.2.2,(R (R (R (zp true [25,26,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3065,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),Z3065,Z3065⟩⟩,⟨⟨Z932,(zp true [28,31] [32] 0 1 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),Z932⟩,⟨Z1617,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1617,Z1617⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [26,28,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3279,(zp false [3,53,57] [] 0 0 (by decide)),Z3279,Z3279⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 31 1 (by decide)),(zp false [6,30,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R Z1146 u70 70),(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1886,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1886,Z1886⟩,⟨Z2650,(zp true [37,47,62] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(m.conC 9 (by decide)),(zp false [18,20,63] [] 0 0 (by decide)),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1391,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1391,Z1391⟩,⟨(R u8 Z2059 8),(zp true [22,26,47] [] 0 0 (by decide)),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2842,(zp false [20,29] [40] 1 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [19,35] [32] 0 1 (by decide)),(zp false [27,29,53] [] 0 0 (by decide)),bk109.1.1.1.1.2⟩,⟨(R Z1541 u26 26),(R (R (zp true [14,25,37] [] 0 0 (by decide)) u26 26) u90 90),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk109.2.2.2.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z985,(zp true [31,62] [32] 0 1 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),Z985⟩,⟨(R u88 Z1653 88),(zp true [19,22,26] [] 0 0 (by decide)),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨bk49.1.1.1.2.1,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3328,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z175,(zb 37 4 (by decide)),(zp false [9,27,53] [] 0 0 (by decide)),Z175⟩,⟨(R u88 Z1177 88),(zp true [11,22,31] [] 0 0 (by decide)),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1956,(zp true [21,26,62] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk113.2.2.1.1.2.1,(R (zp true [47,55,62] [] 0 0 (by decide)) u120 120),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(m.conC 1 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),(R (R Z484 u14 14) u26 26)⟩,⟨Z1419,(zp true [11,41,62] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨(R (R Z2099 u72 72) u120 120),(zp true [22,35,62] [] 0 0 (by decide)),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨bk49.2.2.2.1.1,(zp false [27,53] [40] 1 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [25,26] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [27,54,63] [] 0 0 (by decide)),(R Z772 u80 80)⟩,⟨Z1580,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1580,Z1580⟩,⟨bk45.2.1.1.1.1,(R (R (zp true [25,37,41] [] 0 0 (by decide)) u26 26) u90 90),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3234,(zp false [3,27,39] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨(R u88 Z1021 88),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1754,(zp true [19,26,28] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.2.2.2.1,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3432,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 20 0 (by decide)),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk65.1.1.1.2.2.2⟩,⟨Z1077,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z1077,Z1077⟩,⟨Z1833,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1833,Z1833⟩,⟨bk113.1.2.2.2.1,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R Z244 u70 70),(zb 44 2 (by decide)),(zp false [17,24,29] [] 0 0 (by decide)),(R Z244 u70 70)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R (zp true [11,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1996,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1996,Z1996⟩,⟨(R Z2783 u120 120),(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,26] [32] 0 1 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨(R Z1464 u124 124),(R (zp true [14,19,55] [] 0 0 (by decide)) u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2202,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u120 120) u126 126),Z2202,Z2202⟩,⟨Z2999,(zp false [53,57] [46] 0 1 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (R (zp true [25,61] [16] 1 0 (by decide)) u26 26) u90 90) u126 126),(zp false [29,53,54] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1604,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1604,Z1604⟩,⟨bk45.2.2.1.1.1,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u26 26) u90 90),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3267,(zp false [3,33,57] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 27 4 (by decide)),(zp false [6,20,29] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1113,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1113,Z1113⟩,⟨Z1873,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u120 120) u126 126),Z1873,Z1873⟩,⟨bk113.2.1.1.2.2.1,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z347 u72 72),(zb 51 5 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),(R Z347 u72 72)⟩,⟨Z1306,(zp true [11,31,37] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2047,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z2047,Z2047⟩,⟨Z2829,(zp false [17,53] [40] 1 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨(R Z612 u80 80),(zp true [14,35] [32] 0 1 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),(R Z612 u80 80)⟩,⟨Z1509,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1509,Z1509⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3073,(zp false [3,6,53] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z941,(zp true [28,47] [32] 0 1 (by decide)),(zp false [30,57,63] [] 0 0 (by decide)),Z941⟩,⟨Z1622,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1622,Z1622⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp true [26,31,62] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3283,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),Z3283,Z3283⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 33 0 (by decide)),(zp false [6,51,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1161,(zp true [11,21,28] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1890,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1890,Z1890⟩,⟨(R (R Z2675 u120 120) u124 124),(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 57 2 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1399,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1399,Z1399⟩,⟨Z2063,(zp true [22,28,38] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2848,(zp false [20,51] [40] 1 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨(R u78 Z703 78),(zp true [21,31] [32] 0 1 (by decide)),(zp false [27,30,51] [] 0 0 (by decide)),(R u78 Z703 78)⟩,⟨Z1547,(R (R (R (zp true [14,25,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),Z1547,Z1547⟩,⟨bk43.2.1.2.2.1.2,(R (R (R (zp true [25,31,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3169,(zp false [3,18,51] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨Z991,(R (zp true [35,55] [16] 1 0 (by decide)) u120 120),(zp false [53,57,63] [] 0 0 (by decide)),Z991⟩,⟨(R u88 Z1662 88),(R (R (zp true [19,25,26] [] 0 0 (by decide)) u26 26) u90 90),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u49 Z2505 49),(zp true [28,31,38] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3352,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z183,(zb 38 3 (by decide)),(zp false [9,53,63] [] 0 0 (by decide)),Z183⟩,⟨(R u88 Z1181 88),(zp true [11,22,47] [] 0 0 (by decide)),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1964,(zp true [21,28,38] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.2.2.1,(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u120 120) u124 124) u126 126),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z496 78),(zb 61 2 (by decide)),(zp false [18,53,63] [] 0 0 (by decide)),(R u78 Z496 78)⟩,⟨Z1423,(zp true [11,47,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk113.2.2.2.2.1.2,(zp false [29,53] [40] 1 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z776,(R (R (zp true [25,31] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [29,30,53] [] 0 0 (by decide)),Z776⟩,⟨Z1584,(zp true [14,28,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.1.2.2.2.2.2,(R (R (R (zp true [25,37,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3238,(zp false [3,27,63] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨(R u88 Z1028 88),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1769,(zp true [19,26,62] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨(R u113 Z2521 113),(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3439,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 17 0 (by decide)),(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),bk1.1.1.1.2.1⟩,⟨(R u88 Z1034 88),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1778,(zp true [19,31,35] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.1.2.1,(zp true [31,35,62] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z192 u72 72),(zb 41 2 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),(R Z192 u72 72)⟩,⟨Z1188,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1188,Z1188⟩,⟨Z1975,(zp true [21,35,37] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2736,(zp false [3,20] [40] 1 0 (by decide)),Z2736,Z2736⟩⟩,⟨⟨Z512,(zb 62 1 (by decide)),(zp false [20,27,29] [] 0 0 (by decide)),Z512⟩,⟨(R Z1434 u26 26),(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2155,(zp true [22,38,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2958,(zp false [30,53] [40] 1 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R (zp true [25,38] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [29,33,53] [] 0 0 (by decide)),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1589,(zp true [14,31,37] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk109.2.1.1.2.1,(R (R (R (zp true [25,38,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3250,(zp false [3,29,53] [] 0 0 (by decide)),Z3250,Z3250⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 22 3 (by decide)),(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk65.1.1.2.2.2.2⟩,⟨Z1091,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u26 26) u90 90),Z1091,Z1091⟩,⟨Z1849,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1849,Z1849⟩,⟨Z2574,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z309 8),(zb 47 3 (by decide)),(zp false [17,27,53] [] 0 0 (by decide)),(R u8 Z309 8)⟩,⟨(R Z1275 u26 26),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2022,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z2022,Z2022⟩,⟨Z2795,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u16 Z577 16),(zp true [11,37] [32] 0 1 (by decide)),(zp false [20,33,63] [] 0 0 (by decide)),(R u16 Z577 16)⟩,⟨Z1471,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1471,Z1471⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z905 u26 26),(zp true [26,31] [32] 0 1 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),(R Z905 u26 26)⟩,⟨Z1610,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1610,Z1610⟩,⟨bk109.2.2.1.1.1,(R (R (R (zp true [25,59,62] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3272,(zp false [3,39,57] [] 0 0 (by decide)),Z3272,Z3272⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 29 2 (by decide)),(zp false [6,27,54] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨(R u88 Z1125 88),(zp true [11,19,31] [] 0 0 (by decide)),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1878,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1878,Z1878⟩,⟨Z2626,(R (zp true [35,47,55] [] 0 0 (by decide)) u120 120),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z354 8),(zb 54 0 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),(R u8 Z354 8)⟩,⟨Z1371,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1371,Z1371⟩,⟨Z2052,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z2052,Z2052⟩,⟨(R Z2834 u120 120),(zp false [17,63] [46] 0 1 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z617 u80 80),(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(zp false [24,51,53] [] 0 0 (by decide)),(R Z617 u80 80)⟩,⟨Z1516,(zp true [14,22,47] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3078,(zp false [3,17,18] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨Z962,(zp true [31,37] [32] 0 1 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),Z962⟩,⟨(R u16 Z1631 16),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2478,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z2478,Z2478⟩,⟨(R (R Z3313 u124 124) u126 126),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z139,(zb 33 5 (by decide)),(zp false [6,53,63] [] 0 0 (by decide)),Z139⟩,⟨Z1166,(R (zp true [11,21,55] [] 0 0 (by decide)) u120 120),Z1166,Z1166⟩,⟨bk109.1.1.2.1.2,(R (R (R (zp true [21,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R (R Z2680 u120 120) u124 124),(zp true [41,47,62] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 59 1 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1408,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1408,Z1408⟩,⟨(R u8 Z2068 8),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2861,(zp false [20,63] [46] 0 1 (by decide)),Z2861,Z2861⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(zp false [27,39,51] [] 0 0 (by decide)),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1572,(zp true [14,26,31] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp true [25,35,41] [] 0 0 (by decide)) u26 26) u90 90),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3180,(zp false [3,20,39] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨Z999,(zp true [37,38] [32] 0 1 (by decide)),Z999,Z999⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [19,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.1.2.1,(zp true [28,35,62] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3380,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 17 4 (by decide)),(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),bk65.1.1.1.1.2.1⟩,⟨Z1063,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z1063,Z1063⟩,⟨Z1782,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1782,Z1782⟩,⟨bk49.1.2.2.2.2.1,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 42 0 (by decide)),(zp false [17,20,27] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1200,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1200,Z1200⟩,⟨Z1986,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1986,Z1986⟩,⟨Z2754,(zp false [3,51] [40] 1 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 62 5 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1444,(zp true [14,19,26] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨Z2177,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),Z2177,Z2177⟩,⟨(R Z2972 u26 26),(zp false [33,63] [40] 1 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [25,47] [16] 0 0 (by decide)) u26 26) u90 90),(zp false [29,39,53] [] 0 0 (by decide)),(R u16 Z796 16)⟩,⟨Z1593,(R (zp true [14,31,55] [] 0 0 (by decide)) u120 120),Z1593,Z1593⟩,⟨bk109.1.2.1.2.2.1,(R (R (R (zp true [25,41,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3260,(zp false [3,30,51] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 24 3 (by decide)),(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),bk1.1.2.1.2.1.2⟩,⟨Z1100,(zp true [11,14,35] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1858,(zp true [19,41,47] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk49.2.1.1.1.2.1,(R (zp true [31,55,62] [] 0 0 (by decide)) u120 120),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z340,(zb 48 1 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),Z340⟩,⟨Z1293,(zp true [11,28,41] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2032,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u120 120) u126 126),Z2032,Z2032⟩,⟨Z2807,(zp false [6,20] [40] 1 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z589,(R (zp true [11,55] [32] 0 1 (by decide)) u120 120),(zp false [20,51,57] [] 0 0 (by decide)),Z589⟩,⟨Z1494,(zp true [14,21,37] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp true [25,26,38] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3047 u124 124),(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z925,(zp true [26,47] [32] 0 1 (by decide)),(zp false [30,39,63] [] 0 0 (by decide)),Z925⟩,⟨Z1614,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1614,Z1614⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp true [26,28,47] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3276,(zp false [3,51,57] [] 0 0 (by decide)),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z88,(zb 30 3 (by decide)),(zp false [6,29,53] [] 0 0 (by decide)),Z88⟩,⟨(R u88 Z1134 88),(zp true [11,19,47] [] 0 0 (by decide)),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1882,(zp true [21,22,47] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2646,(R (zp true [37,38,55] [] 0 0 (by decide)) u120 120),Z2646,Z2646⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zb 55 1 (by decide)),(zp false [17,57,63] [] 0 0 (by decide)),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1388,(zp true [11,35,41] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨(R u8 Z2056 8),(R (R (zp true [22,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2838 u120 120),(zp false [18,53] [40] 1 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [19,25] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [27,29,33] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1528,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1528,Z1528⟩,⟨Z2242,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u26 26) u90 90),Z2242,Z2242⟩,⟨bk45.2.2.2.2.1.2,(zp false [3,17,30] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z982,(R (zp true [31,55] [32] 0 1 (by decide)) u120 120),(zp false [39,51,63] [] 0 0 (by decide)),Z982⟩,⟨(R u16 Z1644 16),(zp true [19,21,37] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R Z2485 u80 80),(zp true [26,47,62] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3322,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 35 4 (by decide)),(zp false [9,20,27] [] 0 0 (by decide)),(R u8 Z160 8)⟩,⟨(R Z1173 u24 24),(R (R (zp true [11,22,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1949,(zp true [21,26,37] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨bk49.2.2.1.2.1,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z459,(zb 59 4 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),Z459⟩,⟨Z1412,(R (zp true [11,41,55] [] 0 0 (by decide)) u120 120),Z1412,Z1412⟩,⟨Z2080,(R (zp true [22,35,55] [] 0 0 (by decide)) u120 120),Z2080,Z2080⟩,⟨(R Z2865 u24 24),(zp false [24,57] [40] 1 0 (by decide)),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z750,(zp true [22,31] [32] 0 1 (by decide)),(zp false [27,51,63] [] 0 0 (by decide)),Z750⟩,⟨Z1576,(zp true [14,26,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk107.2.1.1.2.2.1,(R (R (R (zp true [25,35,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3211,(zp false [3,24,39] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z1009,(zp true [37,47] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨Z1731,(R (R (R (zp true [19,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1731,Z1731⟩,⟨bk113.1.1.2.1.1,(R (zp true [28,41,55] [] 0 0 (by decide)) u120 120),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3412,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 18 2 (by decide)),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk65.1.1.1.1.2.2⟩,⟨Z1068,(R (zp true [55,62] [32] 0 1 (by decide)) u120 120),Z1068,Z1068⟩,⟨bk107.1.1.2.1.2.2,(zp true [19,35,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.2,(R (zp true [31,38,55] [] 0 0 (by decide)) u120 120),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 42 4 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨(R u88 Z1238 88),(R (R (R (zp true [11,25,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R Z1993 u70 70),(zp true [21,37,41] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2779,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z2779,Z2779⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,21] [32] 0 1 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨(R (R Z1461 u90 90) u124 124),(zp true [14,19,38] [] 0 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2196,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z2196,Z2196⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [53,54] [40] 1 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [25,59] [16] 1 0 (by decide)) u26 26) u90 90) u124 124),(zp false [29,51,54] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1601,(zp true [14,35,37] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R u109 Z2328 109),(R (R (R (zp true [25,47,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3264,(zp false [3,33,51] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 27 0 (by decide)),(zp false [6,18,29] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1104,(zp true [11,14,47] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1867,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1867,Z1867⟩,⟨bk113.2.1.2.2.1,(zp true [35,37,38] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z344,(zb 51 1 (by decide)),(zp false [17,29,63] [] 0 0 (by decide)),Z344⟩,⟨(R Z1302 u90 90),(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2043,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z2043,Z2043⟩,⟨Z2813,(zp false [9,53] [40] 1 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨Z605,(R (R (zp true [14,25] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [20,54,63] [] 0 0 (by decide)),Z605⟩,⟨Z1504,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1504,Z1504⟩,⟨bk107.1.2.2.2.1.2,(R (R (R (zp true [25,26,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3067,(zp false [3,6,27] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R Z933 u90 90),(zp true [28,35] [32] 0 1 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),(R Z933 u90 90)⟩,⟨Z1618,(zp true [14,41,62] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [26,31,37] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3280,(zp false [3,53,63] [] 0 0 (by decide)),Z3280,Z3280⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 31 2 (by decide)),(zp false [6,30,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1148,(zp true [11,19,62] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1887,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1887,Z1887⟩,⟨Z2651,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z2651,Z2651⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zb 55 4 (by decide)),(zp false [18,27,29] [] 0 0 (by decide)),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1394,(zp true [11,35,62] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2060,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z2060,Z2060⟩,⟨Z2843,(zp false [20,30] [40] 1 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [19,55] [32] 0 1 (by decide)) u120 120),(zp false [27,29,54] [] 0 0 (by decide)),bk109.1.1.1.1.1⟩,⟨(R Z1543 u14 14),(R (R (zp true [14,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨bk43.2.1.2.1.1,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [3,18,20] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z986,(zp true [35,37] [32] 0 1 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),Z986⟩,⟨Z1655,(zp true [19,22,47] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨bk49.1.1.1.2.2.1,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3335,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z176,(zb 38 0 (by decide)),(zp false [9,29,63] [] 0 0 (by decide)),Z176⟩,⟨(R u88 Z1178 88),(zp true [11,22,35] [] 0 0 (by decide)),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1959,(zp true [21,28,31] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.2.1.1.1,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zb 61 0 (by decide)),(zp false [18,39,53] [] 0 0 (by decide)),(R (R Z485 u14 14) u26 26)⟩,⟨Z1420,(R (zp true [11,47,55] [] 0 0 (by decide)) u120 120),Z1420,Z1420⟩,⟨(R (R Z2100 u72 72) u120 120),(zp true [22,37,41] [] 0 0 (by decide)),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨bk113.2.2.2.1.2.2,(zp false [27,57] [40] 1 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [25,28] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [27,57,63] [] 0 0 (by decide)),(R Z773 u80 80)⟩,⟨Z1581,(zp true [14,26,62] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u26 26) u90 90),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3235,(zp false [3,27,51] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨(R u88 Z1022 88),(zp true [37,62] [32] 0 1 (by decide)),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1755,(zp true [19,26,31] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.1.2.2,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3434,(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 20 1 (by decide)),(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),bk65.1.1.2.1.1⟩,⟨Z1082,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z1082,Z1082⟩,⟨Z1837,(zp true [19,35,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.1.2.2.1.2.2,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u8 Z263 8),(m.conC 4 (by decide)),(zp false [17,24,53] [] 0 0 (by decide)),(R u8 Z263 8)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(zp true [11,26,35] [] 0 0 (by decide)),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z2017,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z2017,Z2017⟩,⟨(R (R Z2784 u120 120) u126 126),(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,28] [32] 0 1 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨(R (R Z1465 u90 90) u124 124),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2203,(R (zp true [22,55,62] [] 0 0 (by decide)) u120 120),Z2203,Z2203⟩,⟨bk43.2.2.2.2.1.2,(zp false [53,63] [40] 1 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (zp true [25,61] [32] 0 1 (by decide)) u26 26) u90 90) u126 126),(zp false [29,53,57] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1605,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1605,Z1605⟩,⟨bk45.2.2.1.1.2.2,(R (R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u26 26) u90 90) u120 120) u124 124),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3268,(zp false [3,33,63] [] 0 0 (by decide)),Z3268,Z3268⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 28 0 (by decide)),(zp false [6,24,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1114,(zp true [11,14,62] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1874,(R (zp true [19,55,62] [] 0 0 (by decide)) u120 120),Z1874,Z1874⟩,⟨bk113.2.1.1.2.1,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z348 u72 72),(zb 53 0 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),(R Z348 u72 72)⟩,⟨Z1360,(zp true [11,31,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2048,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z2048,Z2048⟩,⟨Z2830,(zp false [17,53] [46] 0 1 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R Z613 u80 80),(zp true [14,37] [32] 0 1 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),(R Z613 u80 80)⟩,⟨Z1510,(zp true [14,22,26] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3074,(zp false [3,9,20] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨Z957,(R (zp true [28,55] [32] 0 1 (by decide)) u120 120),(zp false [33,39,51] [] 0 0 (by decide)),Z957⟩,⟨Z1624,(zp true [14,47,62] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp true [26,37,47] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3284,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),Z3284,Z3284⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 33 1 (by decide)),(zp false [6,51,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1162,(zp true [11,21,31] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [21,25,38] [] 0 0 (by decide)) u26 26) u90 90),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z2676 u120 120) u124 124),(R (zp true [38,47,55] [] 0 0 (by decide)) u120 120),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zb 57 3 (by decide)),(zp false [18,27,57] [] 0 0 (by decide)),bk1.2.2.2.1.2.1⟩,⟨Z1400,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1400,Z1400⟩,⟨(R u8 Z2064 8),(zp true [22,28,41] [] 0 0 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2851,(zp false [20,53] [40] 1 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(zp true [21,37] [16] 0 0 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u78 Z1548 78),(R (R (R (zp true [14,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk43.2.1.1.2.2.2,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3171,(zp false [3,18,53] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z992,(R (zp true [35,55] [32] 0 1 (by decide)) u120 120),(zp false [54,57,63] [] 0 0 (by decide)),Z992⟩,⟨Z1664,(R (R (zp true [19,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1664,Z1664⟩,⟨bk113.1.1.1.2.1,(zp true [28,31,41] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3359,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z187,(zb 38 4 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),Z187⟩,⟨(R u88 Z1182 88),(R (zp true [11,22,55] [] 0 0 (by decide)) u120 120),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1967,(R (zp true [21,28,55] [] 0 0 (by decide)) u120 120),Z1967,Z1967⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u120 120) u124 124),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 Z498 78),(zb 61 3 (by decide)),(zp false [18,57,63] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨Z1430,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z1430,Z1430⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [22,37,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.2.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R (zp true [25,35] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [29,30,54] [] 0 0 (by decide)),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1585,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1585,Z1585⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp true [25,37,62] [] 0 0 (by decide)) u26 26) u90 90),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3239,(zp false [3,29,30] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨Z1030,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z1030,Z1030⟩,⟨Z1772,(zp true [19,28,41] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨Z2522,(zp true [31,35,37] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3460,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 17 1 (by decide)),(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),bk1.1.1.1.2.2.1⟩,⟨Z1039,(zp true [41,62] [32] 0 1 (by decide)),Z1039,Z1039⟩,⟨Z1779,(zp true [19,31,37] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.2.1.2.2,(zp true [31,37,41] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z193 u72 72),(zb 41 3 (by decide)),(zp false [17,18,53] [] 0 0 (by decide)),(R Z193 u72 72)⟩,⟨Z1190,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1190,Z1190⟩,⟨Z1980,(zp true [21,35,38] [] 0 0 (by decide)),Z1980,Z1980⟩,⟨Z2748,(zp false [3,29] [40] 1 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 62 2 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨(R Z1435 u26 26),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2169,(zp true [22,41,47] [] 0 0 (by decide)),Z2169,Z2169⟩,⟨(R Z2968 u26 26),(zp false [33,51] [40] 1 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [25,38] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [29,33,57] [] 0 0 (by decide)),(R u16 Z787 16)⟩,⟨Z1590,(zp true [14,31,38] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk109.2.1.1.1.2,(R (R (R (zp true [25,38,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3252,(zp false [3,29,54] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 24 0 (by decide)),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),bk65.1.2.1.1.1⟩,⟨Z1093,(zp true [11,14,26] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1850,(zp true [19,37,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2575,(zp true [31,47,62] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z310 8),(zb 47 4 (by decide)),(zp false [17,27,57] [] 0 0 (by decide)),(R u8 Z310 8)⟩,⟨(R Z1276 u26 26),(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2026,(zp true [21,38,62] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2796,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),Z2796,Z2796⟩⟩,⟨⟨Z579,(zp true [11,38] [32] 0 1 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),Z579⟩,⟨Z1477,(zp true [14,21,28] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z906,(zp true [26,35] [32] 0 1 (by decide)),(zp false [30,33,57] [] 0 0 (by decide)),Z906⟩,⟨Z1611,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1611,Z1611⟩,⟨bk109.2.1.2.2.2.2,(R (R (R (zp true [25,61,62] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3273,(zp false [3,39,63] [] 0 0 (by decide)),Z3273,Z3273⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 29 3 (by decide)),(zp false [6,29,30] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1128,(zp true [11,19,35] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1879,(zp true [21,22,28] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2628,(R (R (zp true [35,55,61] [] 0 0 (by decide)) u120 120) u126 126),Z2628,Z2628⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(m.conC 3 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1383,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z1383,Z1383⟩,⟨(R u8 Z2053 8),(R (R (R (zp true [22,25,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2835 u120 120),(zp false [18,20] [40] 1 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(zp false [24,51,57] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨Z1517,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1517,Z1517⟩,⟨bk107.1.2.1.2.2.1,(R (R (R (zp true [25,28,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3105,(zp false [3,17,20] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z967,(zp true [31,41] [32] 0 1 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),Z967⟩,⟨Z1632,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1632,Z1632⟩,⟨Z2482,(R (zp true [26,47,55] [] 0 0 (by decide)) u120 120),Z2482,Z2482⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z141,(zb 35 1 (by decide)),(zp false [6,54,57] [] 0 0 (by decide)),Z141⟩,⟨Z1167,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1167,Z1167⟩,⟨bk109.1.1.2.2.2.1,(R (R (R (zp true [21,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2681,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u120 120) u126 126),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 59 2 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1409,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1409,Z1409⟩,⟨(R u8 Z2069 8),(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2862 u24 24),(zp false [24,33] [40] 1 0 (by decide)),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(zp true [21,62] [16] 1 0 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1573,(zp true [14,26,35] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk107.2.1.2.1.1,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3181,(zp false [3,20,51] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨Z1003,(zp true [37,41] [16] 1 0 (by decide)),Z1003,Z1003⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [19,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.1.2.2,(zp true [28,37,41] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3382,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 17 5 (by decide)),(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),bk65.1.1.1.2.1⟩,⟨Z1064,(zp true [47,62] [32] 0 1 (by decide)),Z1064,Z1064⟩,⟨Z1784,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1784,Z1784⟩,⟨bk49.1.2.1.1.2.2,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 42 1 (by decide)),(zp false [17,20,29] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R u88 Z1228 88),(R (R (zp true [11,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1990,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1990,Z1990⟩,⟨Z2756,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),Z2756,Z2756⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,14] [32] 0 1 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1445,(zp true [14,19,28] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨Z2178,(zp true [22,41,62] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [51,53] [40] 1 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R (zp true [25,47] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [29,39,54] [] 0 0 (by decide)),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1594,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1594,Z1594⟩,⟨bk109.1.2.1.2.1,(R (R (R (zp true [25,41,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3261,(zp false [3,30,53] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 24 5 (by decide)),(zp false [6,17,20] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1101,(zp true [11,14,37] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1862,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1862,Z1862⟩,⟨bk49.2.1.1.2.2.1,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨Z341,(zb 48 4 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),Z341⟩,⟨Z1296,(zp true [11,28,47] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2035,(R (zp true [21,55,62] [] 0 0 (by decide)) u120 120),Z2035,Z2035⟩,⟨Z2808,(zp false [6,29] [40] 1 0 (by decide)),Z2808,Z2808⟩⟩,⟨⟨Z593,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(zp false [20,51,63] [] 0 0 (by decide)),Z593⟩,⟨Z1497,(zp true [14,21,38] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨(R u43 Z2225 43),(R (R (zp true [25,26,41] [] 0 0 (by decide)) u26 26) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3056,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),Z3056,Z3056⟩⟩,⟨⟨(R Z930 u90 90),(R (zp true [26,55] [16] 1 0 (by decide)) u120 120),(zp false [30,51,53] [] 0 0 (by decide)),(R Z930 u90 90)⟩,⟨Z1615,(zp true [14,41,47] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp true [26,28,55] [] 0 0 (by decide)) u120 120),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3277,(zp false [3,51,63] [] 0 0 (by decide)),Z3277,Z3277⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 5 (by decide)),(zp false [6,29,54] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R u88 Z1136 88),(R (zp true [11,19,55] [] 0 0 (by decide)) u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1884,(R (zp true [21,22,55] [] 0 0 (by decide)) u120 120),Z1884,Z1884⟩,⟨Z2647,(R (zp true [37,47,55] [] 0 0 (by decide)) u120 120),Z2647,Z2647⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(zb 55 2 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1389,(R (zp true [11,35,55] [] 0 0 (by decide)) u120 120),Z1389,Z1389⟩,⟨Z2057,(zp true [22,26,28] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2839,(zp false [20,24] [40] 1 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [19,25] [32] 0 0 (by decide)) u26 26) u90 90),(zp false [27,29,39] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1534,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1534,Z1534⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z983,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(zp false [39,53,63] [] 0 0 (by decide)),Z983⟩,⟨(R Z1647 u24 24),(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R Z2486 u80 80),(R (R (zp true [26,55,61] [] 0 0 (by decide)) u120 120) u126 126),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3324,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z161,(zb 37 1 (by decide)),(zp false [9,20,63] [] 0 0 (by decide)),Z161⟩,⟨(R u88 Z1175 88),(zp true [11,22,26] [] 0 0 (by decide)),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1950,(R (zp true [21,26,55] [] 0 0 (by decide)) u120 120),Z1950,Z1950⟩,⟨bk113.2.2.1.2.1,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u120 120) u124 124),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 59 5 (by decide)),(zp false [18,30,57] [] 0 0 (by decide)),(R (R Z480 u14 14) u26 26)⟩,⟨Z1413,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1413,Z1413⟩,⟨Z2086,(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),Z2086,Z2086⟩,⟨(R Z2866 u24 24),(zp false [27,29] [40] 1 0 (by decide)),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z764,(zp true [22,37] [32] 0 1 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),Z764⟩,⟨Z1577,(R (zp true [14,26,55] [] 0 0 (by decide)) u120 120),Z1577,Z1577⟩,⟨bk45.1.2.2.2.2.2,(R (R (zp true [25,35,62] [] 0 0 (by decide)) u26 26) u90 90),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3220,(zp false [3,27,29] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨(R u88 Z1016 88),(R (zp true [37,55] [32] 0 1 (by decide)) u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1742,(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1742,Z1742⟩,⟨bk113.1.2.1.1.1,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3417,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 18 3 (by decide)),(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),bk65.1.1.2.1.2.1⟩,⟨Z1070,(R (R (zp true [59,61] [16] 1 0 (by decide)) u124 124) u126 126),Z1070,Z1070⟩,⟨bk107.1.1.2.2.1.1,(zp true [19,35,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.1.2.2.1,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 44 0 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R (R (zp true [11,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R Z1994 u70 70),(zp true [21,37,47] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [11,25] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [20,29,54] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨(R (R Z1462 u90 90) u124 124),(zp true [14,19,41] [] 0 0 (by decide)),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2198,(zp true [22,47,62] [] 0 0 (by decide)),Z2198,Z2198⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [53,57] [40] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [25,59] [32] 0 0 (by decide)) u26 26) u90 90) u124 124),(zp false [29,51,57] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1602,(zp true [14,35,41] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨Z2329,(R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z2329,Z2329⟩,⟨Z3265,(zp false [3,33,53] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 27 1 (by decide)),(zp false [6,18,30] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1105,(R (zp true [11,14,55] [] 0 0 (by decide)) u120 120),Z1105,Z1105⟩,⟨Z1869,(zp true [19,47,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.1.2.1.2.1,(zp true [35,37,47] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z345,(zb 51 2 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),Z345⟩,⟨(R Z1304 u90 90),(zp true [11,28,62] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2044,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z2044,Z2044⟩,⟨Z2827,(zp false [17,20] [40] 1 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z606,(R (R (zp true [14,25] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [20,57,63] [] 0 0 (by decide)),Z606⟩,⟨Z1506,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1506,Z1506⟩,⟨bk107.2.1.1.1.1,(R (R (R (zp true [25,26,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3068,(zp false [3,6,29] [] 0 0 (by decide)),Z3068,Z3068⟩⟩,⟨⟨(R Z934 u90 90),(zp true [28,37] [32] 0 1 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),(R Z934 u90 90)⟩,⟨Z1619,(R (zp true [14,47,55] [] 0 0 (by decide)) u120 120),Z1619,Z1619⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [26,31,47] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3281,(zp false [3,57,63] [] 0 0 (by decide)),Z3281,Z3281⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 31 5 (by decide)),(zp false [6,30,63] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1159,(zp true [11,21,22] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1888,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1888,Z1888⟩,⟨Z2652,(R (R (zp true [37,55,61] [] 0 0 (by decide)) u120 120) u126 126),Z2652,Z2652⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(zb 57 0 (by decide)),(zp false [18,27,30] [] 0 0 (by decide)),(R (R u8 Z376 8) u24 24)⟩,⟨Z1397,(zp true [11,37,47] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2061,(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),Z2061,Z2061⟩,⟨Z2845,(zp false [20,33] [40] 1 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),(zp false [27,29,57] [] 0 0 (by decide)),bk109.1.1.1.2.2.2⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R (zp true [14,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z988,(zp true [35,41] [32] 0 1 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),Z988⟩,⟨(R u88 Z1656 88),(R (zp true [19,22,55] [] 0 0 (by decide)) u120 120),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨bk49.1.1.2.1.2.1,(zp true [28,31,35] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3337,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z181,(zb 38 1 (by decide)),(zp false [9,30,63] [] 0 0 (by decide)),Z181⟩,⟨(R u88 Z1179 88),(zp true [11,22,37] [] 0 0 (by decide)),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1961,(zp true [21,28,35] [] 0 0 (by decide)),Z1961,Z1961⟩,⟨bk113.2.2.2.1.1,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z486 78),(zb 61 1 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),(R u78 Z486 78)⟩,⟨Z1421,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1421,Z1421⟩,⟨(R (R Z2101 u72 72) u120 120),(zp true [22,37,47] [] 0 0 (by decide)),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨bk113.2.2.2.2.1.1,(zp false [29,33] [40] 1 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [25,28] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [29,30,33] [] 0 0 (by decide)),(R Z774 u80 80)⟩,⟨Z1582,(zp true [14,28,37] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk45.1.2.1.2.1,(R (R (R (zp true [25,37,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3236,(zp false [3,27,53] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨(R u88 Z1026 88),(zp true [38,41] [32] 0 1 (by decide)),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1756,(zp true [19,26,47] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.1.1.2.1,(zp true [28,47,62] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3436,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 20 2 (by decide)),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk65.1.1.2.2.2.1⟩,⟨Z1083,(zp true [11,14,19] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1840,(zp true [19,37,47] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.1.1.1,(zp true [31,41,62] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 47 0 (by decide)),(zp false [17,24,63] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(zp true [11,26,37] [] 0 0 (by decide)),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z2018,(zp true [21,37,62] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R Z2785 u126 126),(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z559,(zp true [11,31] [16] 1 0 (by decide)),(zp false [20,30,54] [] 0 0 (by decide)),Z559⟩,⟨Z1466,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1466,Z1466⟩,⟨Z2204,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2204,Z2204⟩,⟨bk43.2.2.2.1.2.1,(zp false [53,63] [46] 0 1 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [25,62] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [29,53,63] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1606,(zp true [14,35,62] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk45.2.1.2.2.1,(R (R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u26 26) u90 90) u120 120) u126 126),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3269,(zp false [3,39,51] [] 0 0 (by decide)),Z3269,Z3269⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 28 1 (by decide)),(zp false [6,27,29] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1115,(zp true [11,19,22] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1875,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1875,Z1875⟩,⟨bk113.2.1.1.1.2.2,(R (zp true [35,38,55] [] 0 0 (by decide)) u120 120),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z349 u72 72),(zb 53 2 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),(R Z349 u72 72)⟩,⟨Z1361,(zp true [11,31,41] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2049,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z2049,Z2049⟩,⟨Z2831,(zp false [17,54] [40] 1 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R Z614 u80 80),(zp true [14,41] [32] 0 1 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),(R Z614 u80 80)⟩,⟨Z1513,(zp true [14,22,28] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk107.1.2.2.1.1,(R (R (zp true [25,28,37] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3075,(zp false [3,9,29] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z958,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(zp false [33,39,63] [] 0 0 (by decide)),Z958⟩,⟨Z1625,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z1625,Z1625⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp true [26,37,62] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3300,(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),Z3300,Z3300⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 33 2 (by decide)),(zp false [6,51,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1163,(zp true [11,21,37] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨bk45.1.2.1.1.2.1,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u26 26) u90 90),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R Z2677 u120 120),(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zb 57 4 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk1.2.2.2.2.1.1⟩,⟨Z1401,(zp true [11,37,62] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨(R u8 Z2065 8),(zp true [22,28,47] [] 0 0 (by decide)),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2852,(zp false [20,54] [40] 1 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [21,37] [16] 1 0 (by decide)),(zp false [27,30,57] [] 0 0 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u78 Z1553 78),(R (R (R (zp true [14,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3173,(zp false [3,20,27] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨Z993,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z993,Z993⟩,⟨(R u88 Z1666 88),(R (R (zp true [19,25,31] [] 0 0 (by decide)) u26 26) u90 90),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨bk113.1.1.1.2.2.1,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3372,(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(zb 38 5 (by decide)),(zp false [17,18,27] [] 0 0 (by decide)),(R Z188 u72 72)⟩,⟨(R u88 Z1183 88),(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1969,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1969,Z1969⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u120 120) u126 126),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z500,(zb 61 4 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),Z500⟩,⟨Z1431,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u120 120) u126 126),Z1431,Z1431⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [22,38,41] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2942,(zp false [29,57] [40] 1 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [25,35] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [29,30,63] [] 0 0 (by decide)),(R u16 Z783 16)⟩,⟨Z1586,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1586,Z1586⟩,⟨bk109.1.2.2.2.1,(R (R (zp true [25,38,41] [] 0 0 (by decide)) u26 26) u90 90),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3241,(zp false [3,29,33] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨Z1031,(zp true [41,47] [32] 0 1 (by decide)),Z1031,Z1031⟩,⟨Z1774,(zp true [19,28,47] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk49.1.2.1.2.2.2,(zp true [31,35,41] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3464,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 2 (by decide)),(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk1.1.1.2.1.2.1⟩,⟨Z1042,(R (zp true [47,55] [32] 0 1 (by decide)) u120 120),Z1042,Z1042⟩,⟨Z1780,(zp true [19,31,38] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.2.1.2.1,(zp true [31,37,47] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z194,(zb 41 4 (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),Z194⟩,⟨Z1192,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1192,Z1192⟩,⟨Z1981,(zp true [21,35,41] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2749,(zp false [3,39] [40] 1 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 62 3 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨(R Z1437 u26 26),(zp true [14,19,22] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2175,(R (zp true [22,41,55] [] 0 0 (by decide)) u120 120),Z2175,Z2175⟩,⟨(R Z2970 u26 26),(zp false [33,53] [40] 1 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R (zp true [25,41] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [29,33,63] [] 0 0 (by decide)),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1591,(zp true [14,31,41] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp true [25,38,62] [] 0 0 (by decide)) u26 26) u90 90),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3255,(zp false [3,29,63] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 24 1 (by decide)),(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),(R u65 Z34 65)⟩,⟨Z1094,(zp true [11,14,28] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1853,(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),Z1853,Z1853⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u120 120) u124 124),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z320,(m.conC 10 (by decide)),(zp false [17,27,63] [] 0 0 (by decide)),Z320⟩,⟨(R Z1278 u26 26),(zp true [11,26,62] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2028,(R (zp true [21,41,55] [] 0 0 (by decide)) u120 120),Z2028,Z2028⟩,⟨Z2797,(R (zp false [5,63] [40] 1 0 (by decide)) u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u16 Z582 16),(zp true [11,41] [32] 0 1 (by decide)),(zp false [20,39,63] [] 0 0 (by decide)),(R u16 Z582 16)⟩,⟨Z1490,(zp true [14,21,31] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp true [25,26,35] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z907 u26 26),(zp true [26,37] [32] 0 1 (by decide)),(zp false [30,33,63] [] 0 0 (by decide)),(R Z907 u26 26)⟩,⟨Z1612,(zp true [14,37,62] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp true [26,28,37] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3274,(zp false [3,51,53] [] 0 0 (by decide)),Z3274,Z3274⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 30 0 (by decide)),(zp false [6,29,39] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1130,(zp true [11,19,38] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1880,(zp true [21,22,31] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2634,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2634,Z2634⟩⟩,⟨⟨(R u8 Z357 8),(zb 54 5 (by decide)),(zp false [17,53,63] [] 0 0 (by decide)),(R u8 Z357 8)⟩,⟨Z1385,(zp true [11,35,37] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2054,(R (R (R (zp true [22,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z2054,Z2054⟩,⟨(R Z2836 u120 120),(zp false [18,29] [40] 1 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(zp false [24,53,63] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1519,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1519,Z1519⟩,⟨bk107.2.1.1.2.1.2,(R (R (R (zp true [25,28,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [3,17,27] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z970,(zp true [31,47] [16] 1 0 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z970⟩,⟨(R u16 Z1637 16),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R Z2483 u80 80),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3318,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 35 2 (by decide)),(zp false [6,57,63] [] 0 0 (by decide)),(R u8 Z158 8)⟩,⟨Z1168,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z1168,Z1168⟩,⟨Z1939,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1939,Z1939⟩,⟨bk49.2.2.1.1.2.2,(R (zp true [41,55,62] [] 0 0 (by decide)) u120 120),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(m.conC 8 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1410,(zp true [11,38,62] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2076,(zp true [22,35,38] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R Z2863 u24 24),(zp false [24,53] [40] 1 0 (by decide)),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z724,(R (R (zp true [22,25] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [27,51,54] [] 0 0 (by decide)),Z724⟩,⟨Z1574,(zp true [14,26,37] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk107.2.1.2.2.2.1,(R (R (R (zp true [25,35,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3182,(zp false [3,20,53] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨Z1004,(zp true [37,41] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [19,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.2.1,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3388,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 18 0 (by decide)),(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),bk65.1.1.1.2.2.1⟩,⟨Z1065,(R (R (zp true [55,59] [32] 0 1 (by decide)) u120 120) u124 124),Z1065,Z1065⟩,⟨bk43.1.1.2.1.2.2,(zp true [19,35,37] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.1,(zp true [31,37,62] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 42 2 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨(R u88 Z1229 88),(R (R (zp true [11,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1991 u70 70),(zp true [21,35,62] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2757,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z2757,Z2757⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,19] [32] 0 1 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1447,(zp true [14,19,31] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨Z2179,(R (zp true [22,47,55] [] 0 0 (by decide)) u120 120),Z2179,Z2179⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [51,54] [40] 1 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [25,47] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [29,39,63] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1599,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1599,Z1599⟩,⟨bk109.1.2.1.1.2,(R (R (R (zp true [25,41,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3262,(zp false [3,30,57] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 26 2 (by decide)),(zp false [6,17,29] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1102,(zp true [11,14,38] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1863,(R (zp true [19,47,55] [] 0 0 (by decide)) u120 120),Z1863,Z1863⟩,⟨bk49.2.1.1.1.1,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z342,(zb 48 5 (by decide)),(zp false [17,29,53] [] 0 0 (by decide)),Z342⟩,⟨Z1299,(R (zp true [11,28,55] [] 0 0 (by decide)) u120 120),Z1299,Z1299⟩,⟨Z2038,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2038,Z2038⟩,⟨Z2809,(zp false [6,53] [40] 1 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨Z594,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(zp false [20,53,57] [] 0 0 (by decide)),Z594⟩,⟨Z1500,(zp true [14,21,41] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3063,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z3063,Z3063⟩⟩,⟨⟨(R Z931 u90 90),(R (zp true [26,55] [32] 0 1 (by decide)) u120 120),(zp false [30,51,57] [] 0 0 (by decide)),(R Z931 u90 90)⟩,⟨Z1616,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1616,Z1616⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3278,(zp false [3,53,54] [] 0 0 (by decide)),Z3278,Z3278⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 31 0 (by decide)),(zp false [6,29,63] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1139,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1139,Z1139⟩,⟨Z1885,(zp true [21,22,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2648,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z366 8),(zb 55 3 (by decide)),(zp false [18,20,53] [] 0 0 (by decide)),(R u8 Z366 8)⟩,⟨Z1390,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1390,Z1390⟩,⟨(R u8 Z2058 8),(zp true [22,26,41] [] 0 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2841,(zp false [20,27] [40] 1 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [19,25] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [27,29,51] [] 0 0 (by decide)),bk109.1.1.1.2.1⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R (zp true [14,25,35] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z984,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(zp false [51,53,57] [] 0 0 (by decide)),Z984⟩,⟨Z1652,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1652,Z1652⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [26,55,62] [] 0 0 (by decide)) u120 120),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3326,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z165,(zb 37 3 (by decide)),(zp false [9,27,29] [] 0 0 (by decide)),Z165⟩,⟨(R u88 Z1176 88),(zp true [11,22,28] [] 0 0 (by decide)),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1955,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1955,Z1955⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u120 120) u126 126),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z483 u26 26),(m.conC 0 (by decide)),(zp false [18,30,63] [] 0 0 (by decide)),(R Z483 u26 26)⟩,⟨Z1418,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1418,Z1418⟩,⟨(R (R Z2098 u72 72) u120 120),(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨Z2893,(zp false [27,33] [40] 1 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z767,(R (zp true [22,55] [32] 0 1 (by decide)) u120 120),(zp false [27,53,63] [] 0 0 (by decide)),Z767⟩,⟨Z1578,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1578,Z1578⟩,⟨bk45.1.2.2.2.1,(R (R (zp true [25,37,38] [] 0 0 (by decide)) u26 26) u90 90),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3232,(zp false [3,27,30] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨(R u88 Z1020 88),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1746,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1746,Z1746⟩,⟨bk113.1.1.2.2.2.2,(R (zp true [28,47,55] [] 0 0 (by decide)) u120 120),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3418,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 18 5 (by decide)),(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),bk65.1.1.2.1.2.2⟩,⟨Z1076,(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),Z1076,Z1076⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [19,35,55] [] 0 0 (by decide)) u120 120),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.2.2.1,(zp true [31,41,47] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 44 1 (by decide)),(zp false [17,20,63] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R Z1995 u70 70),(R (zp true [21,37,55] [] 0 0 (by decide)) u120 120),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [11,25] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [20,29,63] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨(R (R Z1463 u90 90) u124 124),(zp true [14,19,47] [] 0 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2201,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z2201,Z2201⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [53,57] [40] 1 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [25,59] [32] 0 1 (by decide)) u26 26) u90 90) u124 124),(zp false [29,51,63] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1603,(R (zp true [14,35,55] [] 0 0 (by decide)) u120 120),Z1603,Z1603⟩,⟨bk45.2.2.1.1.2.1,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3266,(zp false [3,33,54] [] 0 0 (by decide)),Z3266,Z3266⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 27 3 (by decide)),(zp false [6,18,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1112,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1112,Z1112⟩,⟨Z1870,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u120 120) u124 124),Z1870,Z1870⟩,⟨bk113.2.1.2.1.1,(R (zp true [35,37,55] [] 0 0 (by decide)) u120 120),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z346,(zb 51 3 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),Z346⟩,⟨(R Z1305 u90 90),(zp true [11,31,35] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2046,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z2046,Z2046⟩,⟨Z2828,(zp false [17,29] [46] 0 1 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z607,(zp true [14,26] [32] 0 1 (by decide)),(zp false [24,27,51] [] 0 0 (by decide)),Z607⟩,⟨Z1507,(zp true [14,21,62] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [25,26,62] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3070,(zp false [3,6,39] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨Z936,(zp true [28,41] [32] 0 1 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),Z936⟩,⟨Z1620,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1620,Z1620⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3282,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),Z3282,Z3282⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 11 (by decide)),(zp false [6,39,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1160,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1160,Z1160⟩,⟨Z1889,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1889,Z1889⟩,⟨Z2670,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2670,Z2670⟩⟩,⟨⟨Z406,(zb 57 1 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),Z406⟩,⟨Z1398,(R (zp true [11,37,55] [] 0 0 (by decide)) u120 120),Z1398,Z1398⟩,⟨(R u8 Z2062 8),(zp true [22,26,62] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2846,(zp false [20,39] [40] 1 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [21,25] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [27,29,63] [] 0 0 (by decide)),bk109.1.1.1.2.2.1⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R (zp true [14,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk43.2.1.2.2.2.2,(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u26 26) u90 90) u120 120),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z3153 u126 126),(zp false [3,18,39] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z989,(zp true [35,47] [32] 0 1 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),Z989⟩,⟨(R u88 Z1660 88),(zp true [19,22,62] [] 0 0 (by decide)),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨bk49.1.1.2.1.2.2,(zp true [28,31,37] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3339,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z182,(zb 38 2 (by decide)),(zp false [9,53,57] [] 0 0 (by decide)),Z182⟩,⟨(R u88 Z1180 88),(zp true [11,22,41] [] 0 0 (by decide)),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1962,(zp true [21,28,37] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.1.2.2.2,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z492 78),(m.conC 7 (by decide)),(zp false [18,53,57] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨Z1422,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1422,Z1422⟩,⟨Z2102,(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),Z2102,Z2102⟩,⟨bk113.2.2.2.1.2.1,(zp false [29,51] [40] 1 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [25,31] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [29,30,51] [] 0 0 (by decide)),(R Z775 u80 80)⟩,⟨Z1583,(zp true [14,28,41] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u45 Z2312 45),(R (R (R (zp true [25,37,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,(zp false [3,27,57] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R u88 Z1027 88),(R (zp true [38,55] [32] 0 1 (by decide)) u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1768,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1768,Z1768⟩,⟨bk113.1.1.1.1.1,(R (zp true [28,55,62] [] 0 0 (by decide)) u120 120),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3437,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 20 4 (by decide)),(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),bk65.1.1.2.2.1.1⟩,⟨Z1089,(zp true [11,14,21] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1841,(R (zp true [19,37,55] [] 0 0 (by decide)) u120 120),Z1841,Z1841⟩,⟨bk113.1.2.2.2.2.2,(R (zp true [31,47,55] [] 0 0 (by decide)) u120 120),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z300,(zb 47 1 (by decide)),(zp false [17,27,29] [] 0 0 (by decide)),Z300⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(zp true [11,26,38] [] 0 0 (by decide)),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z2020,(R (zp true [21,38,55] [] 0 0 (by decide)) u120 120),Z2020,Z2020⟩,⟨(R (R Z2786 u120 120) u126 126),(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z565,(zp true [11,31] [32] 0 1 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),Z565⟩,⟨Z1467,(zp true [14,19,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨Z2206,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z2206,Z2206⟩,⟨bk43.2.2.2.2.2.1,(zp false [54,57] [40] 1 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z883,(R (R (zp true [25,62] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [29,54,63] [] 0 0 (by decide)),Z883⟩,⟨Z1607,(zp true [14,37,47] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk45.2.1.2.2.2.1,(R (R (R (zp true [25,55,62] [] 0 0 (by decide)) u26 26) u90 90) u120 120),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3270,(zp false [3,39,53] [] 0 0 (by decide)),Z3270,Z3270⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 28 4 (by decide)),(zp false [6,27,30] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R u88 Z1122 88),(R (R (zp true [11,19,25] [] 0 0 (by decide)) u26 26) u90 90),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1876,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1876,Z1876⟩,⟨bk113.2.1.1.2.2.2,(zp true [35,41,47] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z350 u72 72),(zb 53 4 (by decide)),(zp false [17,51,57] [] 0 0 (by decide)),(R Z350 u72 72)⟩,⟨Z1362,(zp true [11,31,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2050,(R (R (zp true [22,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z2050,Z2050⟩,⟨Z2832,(zp false [17,57] [40] 1 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨Z615,(zp true [14,47] [32] 0 1 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),Z615⟩,⟨Z1514,(zp true [14,22,35] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp true [25,28,38] [] 0 0 (by decide)) u26 26) u90 90),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3076,(zp false [3,9,39] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z959,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(zp false [33,51,57] [] 0 0 (by decide)),Z959⟩,⟨Z1626,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u120 120) u126 126),Z1626,Z1626⟩,⟨Z2435,(zp true [26,38,41] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 33 3 (by decide)),(zp false [6,53,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1164,(zp true [11,21,38] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u26 26) u90 90),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2678 u124 124),(R (zp true [41,47,55] [] 0 0 (by decide)) u120 120),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(m.conC 2 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1403,(zp true [11,38,41] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨Z2066,(zp true [22,28,62] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2854,(zp false [20,57] [40] 1 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [21,37] [32] 0 1 (by decide)),(zp false [27,30,63] [] 0 0 (by decide)),(R (R u78 Z720 78) u80 80)⟩,⟨(R u78 Z1559 78),(R (R (zp true [14,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk43.2.2.1.1.1,(R (R (zp true [25,35,37] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3176,(zp false [3,20,29] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z997,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z997,Z997⟩,⟨(R u88 Z1669 88),(R (R (zp true [19,25,35] [] 0 0 (by decide)) u26 26) u90 90),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨bk113.1.1.1.2.2.2,(zp true [28,31,62] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3375,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(zb 41 0 (by decide)),(zp false [17,18,29] [] 0 0 (by decide)),(R Z189 u72 72)⟩,⟨(R u88 Z1184 88),(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1970,(zp true [21,28,62] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨Z2731,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z503 78),(zb 62 0 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),(R u78 Z503 78)⟩,⟨Z1432,(R (zp true [11,55,62] [] 0 0 (by decide)) u120 120),Z1432,Z1432⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2946,(zp false [29,63] [40] 1 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [25,37] [16] 1 0 (by decide)) u26 26) u90 90),(zp false [29,33,39] [] 0 0 (by decide)),(R u16 Z784 16)⟩,⟨Z1587,(zp true [14,28,62] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk109.2.1.1.1.1,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u26 26) u90 90),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3244,(zp false [3,29,39] [] 0 0 (by decide)),Z3244,Z3244⟩⟩,⟨⟨(R u88 Z1032 88),(R (zp true [41,55] [32] 0 1 (by decide)) u120 120),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1775,(R (zp true [19,28,61] [] 0 0 (by decide)) u126 126),Z1775,Z1775⟩,⟨bk49.1.2.2.1.1,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3465,(R (zp false [5,27,63] [] 0 0 (by decide)) u70 70),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
