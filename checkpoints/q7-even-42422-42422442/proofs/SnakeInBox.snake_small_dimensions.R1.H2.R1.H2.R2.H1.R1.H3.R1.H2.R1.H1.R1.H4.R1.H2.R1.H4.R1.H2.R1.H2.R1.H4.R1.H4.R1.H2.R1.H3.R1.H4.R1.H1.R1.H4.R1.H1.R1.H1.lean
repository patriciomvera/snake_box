import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s39153 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2007157) (lf 846766893926121508) (lf 57349)) (node (lf 128104447402149) (lf 3408255) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823216607263) (lf 131953610063926) (lf 69823216607263) (lf 69823216607263)) (node (lf 761883) (lf 1144024264971190324) (lf 761883) (lf 761883))) (node (node (lf 110512261111943) (lf 115457101795695841518534718) (lf 9002812845468741419056) (lf 110512261111943)) (node (lf 34637770743823) (lf 1008913529116033048) (lf 34637770743823) (lf 34637770743823)) (node (lf 1630403) (lf 927836091439497240) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1008918475039309900) (lf 1892547) (lf 1892547))) (node (node (lf 1237015) (lf 3227943) (lf 9002866895261339729980) (lf 1237015)) (node (lf 133603213631667) (lf 100066497888310) (lf 133603213631667) (lf 133603213631667)) (node (lf 59928551710789) (lf 7379562407478526738462) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241449) (lf 738665109437841416) (lf 15638241449) (lf 15638241449))) (node (node (lf 319523) (lf 3490127) (lf 319523) (lf 319523)) (node (lf 11511025036863824265240) (lf 112160789856286) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1080978823360118984) (lf 11543740468) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140203773255855) (lf 7010609502809062080526) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 1204363) (lf 7986798647) (lf 7674728330355460833316) (lf 1204363)) (node (lf 10994520702000933650442) (lf 11677491246) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 105015911243935) (lf 123158187999296) (lf 105015911243935) (lf 105015911243935)) (node (lf 2056395) (lf 9371810780636921724982) (lf 2056395) (lf 2056395))) (node (node (lf 1269899) (lf 70927023743073) (lf 8781505959779352690736) (lf 1269899)) (node (lf 131404458762415) (lf 89620801880094) (lf 131404458762415) (lf 131404458762415)) (node (lf 8412670172895966150788) (lf 8265006119719660945432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 1004417075240370184) (lf 7315693605) (lf 7315693605))) (node (node (lf 3825410069) (lf 3195187) (lf 8781713131959281877052) (lf 3825410069)) (node (lf 33538930286629) (lf 107215269625920) (lf 33538930286629) (lf 33538930286629)) (node (lf 130306960629957) (lf 9371954882630858309662) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 7010528434717234380808) (lf 16040943819) (lf 16040943819))) (node (node (lf 774711505958748292) (lf 3375457) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 138001394393267) (lf 116559507521576) (lf 138001394393267) (lf 138001394393267)) (node (lf 134705007206549) (lf 1080980470345105492) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084202545) (lf 6936723450620822208532) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 13221568645) (lf 17248887001) (lf 936839987327336486) (lf 13221568645)) (node (lf 11879686315) (lf 13423370312) (lf 11879686315) (lf 11879686315)) (node (lf 4362592317) (lf 139651667968076) (lf 4362592317) (lf 4362592317)) (node (lf 1810637) (lf 8855392020763685584954) (lf 1810637) (lf 1810637))) (node (node (lf 9961593105863866925062) (lf 3187075) (lf 7674692309255023198258) (lf 9961593105863866925062)) (node (lf 35737416622121) (lf 109964250415176) (lf 35737416622121) (lf 35737416622121)) (node (lf 57729796874249) (lf 837764099294576670) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 116011093688376) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671579283) (lf 3391803) (lf 8781713142954398154832) (lf 10671579283)) (node (lf 31339772698647) (lf 1080987068958376032) (lf 31339772698647) (lf 31339772698647)) (node (lf 131405666967695) (lf 1144006672784982056) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994218402152620) (lf 7674692286165279014920) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 127005875314855) (lf 3342697) (lf 127005875314855) (lf 127005875314855)) (node (lf 68723839311931) (lf 1409148) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827033) (lf 9371783754641110941742) (lf 1827033) (lf 1827033)) (node (lf 132507192107241) (lf 7231970434992514236436) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 11208302727) (lf 1144052310303654074) (lf 8707664936990316838954) (lf 11208302727)) (node (lf 15906349229) (lf 1335420) (lf 15906349229) (lf 15906349229)) (node (lf 8657575985) (lf 774706007527112728) (lf 8657575985) (lf 8657575985)) (node (lf 1153045214564942032) (lf 954868682440998976) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3422724115) (lf 3195157) (lf 936852081955274808) (lf 3422724115)) (node (lf 132503030833321) (lf 1144021519413788718) (lf 132503030833321) (lf 132503030833321)) (node (lf 7969930299079227113608) (lf 918821190502875166) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129454227529) (lf 1044957721847988286) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 86441664369572064459407374) (lf 3178821) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1107989974220161174) (lf 109961363914776) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53331750395977) (lf 1080956277868068904) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332567638062) (lf 6936642382528994508814) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 57727649128487) (lf 3178869) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823350956091) (lf 12885426228) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973385241) (lf 1008901982364893230) (lf 5973385241) (lf 5973385241)) (node (lf 141303419314385) (lf 8560036937906308562980) (lf 141303419314385) (lf 141303419314385))))) (node (node (node (node (lf 90119) (lf 68727329300533) (lf 1071946878650089508) (lf 90119)) (node (lf 97318121808009) (lf 3539327) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691405487) (lf 109963645616186) (lf 106115691405487) (lf 106115691405487)) (node (lf 1007643) (lf 1080987063388209204) (lf 1007643) (lf 1007643))) (node (node (lf 756688309476966532) (lf 141304358887615) (lf 1044931877552980016) (lf 756688309476966532)) (node (lf 61027123585063) (lf 1144021517937393688) (lf 61027123585063) (lf 61027123585063)) (node (lf 97926681079912863791333380) (lf 6862972505321892069400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 8855446078252865290324) (lf 1925283) (lf 1925283))) (node (node (lf 10268893331) (lf 3162411) (lf 8707746011679214305340) (lf 10268893331)) (node (lf 1089973376418857106) (lf 1080966176089964602) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12249052440094493458500) (lf 8855301933377975222302) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15638012073) (lf 8781388844198808289288) (lf 15638012073) (lf 15638012073))) (node (node (lf 1368227) (lf 3424597) (lf 1368227) (lf 1368227)) (node (lf 34638710399027) (lf 131951999451166) (lf 34638710399027) (lf 34638710399027)) (node (lf 696403) (lf 927841590339813430) (lf 696403) (lf 696403)) (node (lf 9372026984762365821102) (lf 8707709957593427836942) (lf 9372026984762365821102) (lf 9372026984762365821102)))) (node (node (node (lf 1597587) (lf 2023607) (lf 9445669804630327558180) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 1597492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140200551833775) (lf 112163608428616) (lf 140200551833775) (lf 140200551833775)) (node (lf 1810525) (lf 8855446061760190873654) (lf 1810525) (lf 1810525))) (node (node (lf 11476787339) (lf 70926889525313) (lf 8707908134668730171440) (lf 11476787339)) (node (lf 131403384971431) (lf 92363473453096) (lf 131403384971431) (lf 131403384971431)) (node (lf 13893181639) (lf 8855355973274968883224) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 1004406082002976804) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122707067016) (lf 3424565) (lf 9445831947411052724284) (lf 84122707067016)) (node (lf 64325255864357) (lf 1008916280780783688) (lf 64325255864357) (lf 64325255864357)) (node (lf 1695823) (lf 783718697629237288) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 7674638242969750470664) (lf 1941613) (lf 1941613))) (node (node (lf 1026915284114751620) (lf 3514795) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 105015911211163) (lf 139649252048936) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003002018649834406036) (lf 819750793317351470) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 6936777493816350752788) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 11074183301) (lf 135256306680024) (lf 7010609516003201613862) (lf 11074183301)) (node (lf 130303739125925) (lf 13825065027) (lf 130303739125925) (lf 130303739125925)) (node (lf 70922862583865) (lf 13825441870) (lf 70922862583865) (lf 70922862583865)) (node (lf 778271) (lf 7600959383852160712768) (lf 778271) (lf 778271))) (node (node (lf 113810124955787) (lf 3318163) (lf 9445579740334361378866) (lf 113810124955787)) (node (lf 1369129474381430824) (lf 131952939393136) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 128106595147973) (lf 954857689606422558) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 1004407183125233724) (lf 7986798631) (lf 7986798631))) (node (node (lf 12550627467) (lf 3178813) (lf 12550627467) (lf 12550627467)) (node (lf 34638307581975) (lf 131952335093872) (lf 34638307581975) (lf 34638307581975)) (node (lf 8781650092566125297862) (lf 9371765736944066543656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994217999302828) (lf 9002857859474782650376) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 6715398561535624495238) (lf 3309933) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11658900736126696767540) (lf 102266258800686) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1728711) (lf 8855301942174068244526) (lf 1728711) (lf 1728711)) (node (lf 141303419363561) (lf 8781496937186935144468) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 13355835527) (lf 68727329366077) (lf 7231970447087142141994) (lf 13355835527)) (node (lf 34637904994347) (lf 17046683715) (lf 34637904994347) (lf 34637904994347)) (node (lf 141300197744817) (lf 774711505085333528) (lf 141300197744817) (lf 141300197744817)) (node (lf 942181) (lf 9371954901322555981888) (lf 942181) (lf 942181))) (node (node (lf 12013756563) (lf 3359007) (lf 1098981670956531768) (lf 12013756563)) (node (lf 8855301943827497320616) (lf 107214866432052) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8560262142083443753096) (lf 6863008537417445982238) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 1071979320820219984) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 999903581552459926) (lf 3293509) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35737953558581) (lf 123155503644696) (lf 35737953558581) (lf 35737953558581)) (node (lf 114912858317001) (lf 819750801236213806) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090799) (lf 7674593210272011567118) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31339370061861) (lf 3449251) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356146207) (lf 14227767348) (lf 35738356146207) (lf 35738356146207)) (node (lf 15101272277) (lf 1144009971320455214) (lf 15101272277) (lf 15101272277)) (node (lf 9445818464107210014896) (lf 792723698129174564) (lf 9445818464107210014896) (lf 9445818464107210014896))))) (node (node (node (node (lf 1138821) (lf 13724936101521842143284) (lf 7231970443788607258660) (lf 1138821)) (node (lf 792726454291169416) (lf 10939990040) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 106115691372703) (lf 123157785346106) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056413) (lf 139646433460276) (lf 2056413) (lf 2056413))) (node (node (lf 900812294652502150) (lf 9445881521099733975230) (lf 7010609521500759752752) (lf 900812294652502150)) (node (lf 97318524510375) (lf 107212987334686) (lf 97318524510375) (lf 97318524510375)) (node (lf 125908377215173) (lf 1008889885857579032) (lf 125908377215173) (lf 125908377215173)) (node (lf 8929278100447367282850) (lf 1080987064193646688) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671546515) (lf 3309867) (lf 8707800054874742849596) (lf 10671546515)) (node (lf 31339638579221) (lf 918839888039215168) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724082885) (lf 8265042151815214858270) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 747672308692598792) (lf 7315742763) (lf 7315742763))) (node (node (lf 55528894308389) (lf 3359063) (lf 55528894308389) (lf 55528894308389)) (node (lf 94902964506261946789871642) (lf 95668786282536) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728659) (lf 1144014372453990454) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 8781505941087655018510) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 2483101701) (lf 17114783927) (lf 6936741474914936373286) (lf 2483101701)) (node (lf 102816082649227) (lf 12483584058) (lf 102816082649227) (lf 102816082649227)) (node (lf 9371810785588751548590) (lf 131954818023496) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 6241820749) (lf 7379562422871689527354) (lf 6241820749) (lf 6241820749))) (node (node (lf 1679499) (lf 17249067233) (lf 855781789896474674) (lf 1679499)) (node (lf 105015105872015) (lf 1144021519011135528) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893165191) (lf 1008889887736987672) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 1004406082137194534) (lf 16443613413) (lf 16443613413))) (node (node (lf 118757524684936) (lf 3408183) (lf 8560226103384309628990) (lf 118757524684936)) (node (lf 64325524299797) (lf 1008918479804039244) (lf 64325524299797) (lf 64325524299797)) (node (lf 100948774286038799349235726) (lf 8264925063722461151272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429734148749317144652) (lf 846751500763332616) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 88859811120685952419553314) (lf 3228003) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7010609527555859234970) (lf 12483657786) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 729111) (lf 95665833541678) (lf 729111) (lf 729111)) (node (lf 70926084153425) (lf 9445534687845413175316) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 1006706695) (lf 8523849851) (lf 8707709970787567370278) (lf 1006706695)) (node (lf 11879686309) (lf 14227767363) (lf 11879686309) (lf 11879686309)) (node (lf 35738222010417) (lf 14228095060) (lf 35738222010417) (lf 35738222010417)) (node (lf 1826975) (lf 9371846814931498893376) (lf 1826975) (lf 1826975))) (node (node (lf 113811198828687) (lf 3211529) (lf 9002866889763781591090) (lf 113811198828687)) (node (lf 1369155863667154984) (lf 837765199141748782) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 128107132035269) (lf 6862972508620426952734) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 1044951124644003900) (lf 15638257863) (lf 15638257863))) (node (node (lf 1548437) (lf 3211583) (lf 1548437) (lf 1548437)) (node (lf 93696104730989123407757334) (lf 86871619387416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8781650092016033906830) (lf 8855301938875533361192) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574767) (lf 8560145008904202862600) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8486322024707295297670) (lf 3244399) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559227) (lf 113261375242286) (lf 12953559227) (lf 12953559227)) (node (lf 2023647) (lf 9371846805035894243374) (lf 2023647) (lf 2023647)) (node (lf 141303419363505) (lf 9002866873271107174420) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 40134926082057) (lf 114852675792889672121417788) (lf 8781496949281563050026) (lf 40134926082057)) (node (lf 26941189316623) (lf 107213927677976) (lf 26941189316623) (lf 26941189316623)) (node (lf 140750441922748) (lf 8264898033328603856920) (lf 140750441922748) (lf 140750441922748)) (node (lf 106994141370981130044981282) (lf 7600977402648716738632) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10182836929063844724740) (lf 3178789) (lf 1153035862406725688) (lf 10182836929063844724740)) (node (lf 1080969475564863656) (lf 10939760692) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 7181295691) (lf 9371765731446508404766) (lf 7181295691) (lf 7181295691)) (node (lf 16175145191) (lf 7010402333927667777544) (lf 16175145191) (lf 16175145191))) (node (node (lf 4362330137) (lf 3490121) (lf 4362330137) (lf 4362330137)) (node (lf 35737953558553) (lf 92369580261406) (lf 35737953558553) (lf 35737953558553)) (node (lf 132505178595529) (lf 100067101294644) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735759) (lf 7010528438015769264142) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 57728185999397) (lf 3391869) (lf 57728185999397) (lf 57728185999397)) (node (lf 34638576148511) (lf 17046683700) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272265) (lf 864793387331960884) (lf 15101272265) (lf 15101272265)) (node (lf 9445818463007429755056) (lf 9445525689442251440164) (lf 9445818463007429755056) (lf 9445818463007429755056))))) (node (node (node (node (lf 1138823) (lf 2023543) (lf 8781496945983028166692) (lf 1138823)) (node (lf 1044931881915957384) (lf 10603749406) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 140200686117023) (lf 109964048269376) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826971) (lf 7379562420672666271798) (lf 1826971) (lf 1826971))) (node (node (lf 5033287691) (lf 2105473) (lf 8707709976285125509168) (lf 5033287691)) (node (lf 105015240155303) (lf 864780749256523806) (lf 105015240155303) (lf 105015240155303)) (node (lf 8412670172896167502018) (lf 7084387477402337886232) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 950362884595482632) (lf 7047258181) (lf 7047258181))) (node (node (lf 12282159239) (lf 3211569) (lf 8707908141265799938108) (lf 12282159239)) (node (lf 64325524299827) (lf 1008913531800387648) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510062301381) (lf 8265069173412979130398) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846266603) (lf 8560036922513145774088) (lf 16846266603) (lf 16846266603))) (node (node (lf 88255274414891845003001860) (lf 3359067) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105016045559987) (lf 105564391079976) (lf 105016045559987) (lf 105016045559987)) (node (lf 102762974726248130400632900) (lf 1080966176693944378) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926084202601) (lf 7010501419716539875348) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 4630814725) (lf 17249001705) (lf 8560081975002093977638) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 12886237248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9371806279240076607646) (lf 116561923440716) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101305037) (lf 8855301948771138011194) (lf 15101305037) (lf 15101305037))) (node (node (lf 112161729888388) (lf 17248952513) (lf 1098976173398360114) (lf 112161729888388)) (node (lf 8781442908838841073806) (lf 100067102187574) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 57729796874309) (lf 9371702681051725103134) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 950362887279837232) (lf 16443547813) (lf 16443547813))) (node (node (lf 1302683) (lf 3211577) (lf 8707800059272789360708) (lf 1302683)) (node (lf 1499191) (lf 1008922877850550356) (lf 1499191) (lf 1499191)) (node (lf 114912858300615) (lf 819747494782468136) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057823949) (lf 1062924286098341896) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 100617059377319) (lf 3211625) (lf 100617059377319) (lf 100617059377319)) (node (lf 9224218816401005428890) (lf 13825835086) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 581655) (lf 8264961095818015064110) (lf 581655) (lf 581655)) (node (lf 111225898279995991999184976) (lf 1062930883168108564) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 2617368583) (lf 17114816747) (lf 8560226090190170095654) (lf 2617368583)) (node (lf 15906250925) (lf 15033983072) (lf 15906250925) (lf 15906250925)) (node (lf 8657575997) (lf 139653010145376) (lf 8657575997) (lf 8657575997)) (node (lf 141302345441489) (lf 9371864829330008408128) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 927837191354310794) (lf 3162383) (lf 9445669812326908952626) (lf 927837191354310794)) (node (lf 106114751783081) (lf 954870335063883822) (lf 106114751783081) (lf 106114751783081)) (node (lf 128107668971721) (lf 8264925058224903012382) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 1153024867290472508) (lf 16577781927) (lf 16577781927))) (node (node (lf 120958896783508) (lf 3473729) (lf 120958896783508) (lf 120958896783508)) (node (lf 135801968418983) (lf 10200973336) (lf 135801968418983) (lf 135801968418983)) (node (lf 62127843434573) (lf 8855355982071061905448) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438094895) (lf 8781587002582412951560) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 22542605918217) (lf 3375473) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564735) (lf 11677958190) (lf 1564735) (lf 1564735)) (node (lf 2023575) (lf 8265096203806836424750) (lf 2023575) (lf 2023575)) (node (lf 132507057856689) (lf 6494001601647080685604) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 9740205152083657170950) (lf 115457138711704186634747998) (lf 801737494453698608) (lf 9740205152083657170950)) (node (lf 61026184060943) (lf 878301993096364056) (lf 61026184060943) (lf 61026184060943)) (node (lf 565315) (lf 837764098891923480) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1008916276016054344) (lf 1876163) (lf 1876163))) (node (node (lf 10268876933) (lf 3309861) (lf 7674701321951836094524) (lf 10268876933)) (node (lf 63225878454323) (lf 837769597188259894) (lf 63225878454323) (lf 63225878454323)) (node (lf 15772278987) (lf 8264979101420431556638) (lf 15772278987) (lf 15772278987)) (node (lf 15638257833) (lf 8707529810309797806088) (lf 15638257833) (lf 15638257833))) (node (node (lf 158336117096472) (lf 3490125) (lf 158336117096472) (lf 158336117096472)) (node (lf 31339638497305) (lf 100066161770526) (lf 31339638497305) (lf 31339638497305)) (node (lf 132506252353741) (lf 112161729380404) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485231) (lf 6936777490517815869454) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 57727649128457) (lf 3506557) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216705567) (lf 112162400469046) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564270233) (lf 954868679756480564) (lf 14564270233) (lf 14564270233)) (node (lf 16443662515) (lf 7674647265562168016932) (lf 16443662515) (lf 16443662515)))))) (node (node (node (node (node (lf 90117) (lf 68727329415253) (lf 936838887815708708) (lf 90117)) (node (lf 97318121824393) (lf 3441023) (lf 97318121824393) (lf 97318121824393)) (node (lf 96111964126363120197550110) (lf 12214829110) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 680011) (lf 1144026463994478644) (lf 680011) (lf 680011))) (node (node (lf 92919001325701) (lf 141304358985975) (lf 846773490995888176) (lf 92919001325701)) (node (lf 61027123585067) (lf 1080971123154092056) (lf 61027123585067) (lf 61027123585067)) (node (lf 1663171) (lf 1008900884732313624) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 9371954907919625748556) (lf 1892515) (lf 1892515))) (node (node (lf 2080579607) (lf 3260711) (lf 9445588753031174275132) (lf 2080579607)) (node (lf 837769598262853778) (lf 107214598537270) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 59928820162629) (lf 7527136360068471586846) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145161) (lf 6936714436824497684488) (lf 16175145161) (lf 16175145161))) (node (node (lf 352291) (lf 3539279) (lf 352291) (lf 352291)) (node (lf 11511056563710617518104) (lf 113260301500446) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1080987069898670284) (lf 139649520484404) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9372026984762366017742) (lf 7231970431693979353102) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 1335435) (lf 2023667) (lf 8560226089090658467876) (lf 1335435)) (node (lf 10994736881380318601250) (lf 13087653934) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 140200551866543) (lf 131954281152576) (lf 140200551866543) (lf 140200551866543)) (node (lf 1663131) (lf 8265042165009354391606) (lf 1663131) (lf 1663131))) (node (node (lf 1400971) (lf 70927023743041) (lf 9445588746434104508464) (lf 1400971)) (node (lf 131403519221903) (lf 107212987924510) (lf 131403519221903) (lf 131403519221903)) (node (lf 1630279) (lf 8855301930079440338968) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1004417075643023374) (lf 7852564549) (lf 7852564549))) (node (node (lf 31337759285257) (lf 3227955) (lf 9003074060844199149628) (lf 31337759285257)) (node (lf 33538930286613) (lf 1144019869408149568) (lf 33538930286613) (lf 33538930286613)) (node (lf 15906480325) (lf 9372026940224896368670) (lf 15906480325) (lf 15906480325)) (node (lf 16040943787) (lf 7674611221371986198536) (lf 16040943787) (lf 16040943787))) (node (node (lf 1026915284316102818) (lf 3408225) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 105015911276715) (lf 123156577386536) (lf 105015911276715) (lf 105015911276715)) (node (lf 134704470204565) (lf 1080987067414872160) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856716849) (lf 6936768486617095995412) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1220741) (lf 1153056760913527000) (lf 1044926379994841126) (lf 1220741)) (node (lf 130304007577771) (lf 13691543628) (lf 130304007577771) (lf 130304007577771)) (node (lf 70922862583869) (lf 116562057658446) (lf 70922862583869) (lf 70922862583869)) (node (lf 794719) (lf 8855446063959214129210) (lf 794719) (lf 794719))) (node (node (lf 9961593105864873598982) (lf 3219847) (lf 8707709977384637136946) (lf 9961593105864873598982)) (node (lf 62125695688745) (lf 112163273670732) (lf 62125695688745) (lf 62125695688745)) (node (lf 99135754527527676485877768) (lf 864785697058848798) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986815079) (lf 122608163455032) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671579275) (lf 3440955) (lf 9445795929609149972560) (lf 10671579275)) (node (lf 65424767508519) (lf 123156242071648) (lf 65424767508519) (lf 65424767508519)) (node (lf 113813078204559) (lf 6863008542915004121128) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855504637150434525356) (lf 8560136001704948105224) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100617059360903) (lf 3178861) (lf 100617059360903) (lf 100617059360903)) (node (lf 68723570860085) (lf 17047060606) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777863) (lf 7527136368864564609070) (lf 1777863) (lf 1777863)) (node (lf 141303419363565) (lf 7674692292762348781588) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 13355786375) (lf 70926889558125) (lf 846770192461004842) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 1015875) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 96718788228421268288241712) (lf 7379409281792660979736) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1153045214564909264) (lf 9371900858127027437632) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 10134659219) (lf 3277077) (lf 1044938474622779448) (lf 10134659219)) (node (lf 132504104607917) (lf 100066497314868) (lf 132504104607917) (lf 132504104607917)) (node (lf 8560226109437932765320) (lf 927828389891833886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 1071979319612260414) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 105014032031887) (lf 3195205) (lf 105014032031887) (lf 105014032031887)) (node (lf 1107986125593821334) (lf 112160387203096) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 62127843418185) (lf 9372026945722454507560) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361578709332299202606) (lf 6936714440123032567822) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 31338833174537) (lf 3195253) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356211759) (lf 13422362676) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510288969) (lf 9371954891426951331886) (lf 6510288969) (lf 6510288969)) (node (lf 132506789224625) (lf 8781397866791225835556) (lf 132506789224625) (lf 132506789224625))))) (node (node (node (node (lf 155655) (lf 68727329169461) (lf 1098968476816965668) (lf 155655)) (node (lf 128104984289445) (lf 1335363) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691405471) (lf 112162668904506) (lf 106115691405471) (lf 106115691405471)) (node (lf 104576584825608356753915930) (lf 1144037459110920244) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 900803497552822404) (lf 140204578824383) (lf 1062946276330897456) (lf 900803497552822404)) (node (lf 61026049777679) (lf 878294296917508126) (lf 61026049777679) (lf 61026049777679)) (node (lf 97926681115941660810297348) (lf 7084333434206809341976) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1008922873085821012) (lf 1990851) (lf 1990851))) (node (node (lf 10671562903) (lf 3195179) (lf 8781532987974186729532) (lf 10671562903)) (node (lf 8929061901273685835922) (lf 102265521143866) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12249124497688531386436) (lf 864777998195752990) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8855486620552901755048) (lf 9445471630853560107016) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1400995) (lf 3473749) (lf 1400995) (lf 1400995)) (node (lf 34638710399019) (lf 10604216350) (lf 34638710399019) (lf 34638710399019)) (node (lf 1745107) (lf 954863188104085558) (lf 1745107) (lf 1745107)) (node (lf 9372026984762097385646) (lf 8781496933888400261134) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 7158066364012550996100) (lf 17114783987) (lf 8781695104366632828964) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 12215148598) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551833759) (lf 113263120072776) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321749) (lf 1008906380411404342) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624270987) (lf 70926889394241) (lf 8781695110963702595632) (lf 13624270987)) (node (lf 105015105904783) (lf 878307491728326696) (lf 105015105904783) (lf 105015105904783)) (node (lf 15503794375) (lf 8265096191712208519192) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 950363985986175012) (lf 16443580645) (lf 16443580645))) (node (node (lf 972861642219094152) (lf 3506485) (lf 7674728344649111994430) (lf 972861642219094152)) (node (lf 64325255864341) (lf 1080973874818842696) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523106831) (lf 6715398561528040243240) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727060930667) (lf 8560081958509419560968) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1368103) (lf 3539297) (lf 1368103) (lf 1368103)) (node (lf 138001528610987) (lf 11678351406) (lf 138001528610987) (lf 138001528610987)) (node (lf 9003002017000365523092) (lf 837765192095268910) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926084186193) (lf 7010564470111323176980) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 13221666949) (lf 140753999036632) (lf 7231970444888118886438) (lf 13221666949)) (node (lf 130304812884139) (lf 13826023502) (lf 130304812884139) (lf 130304812884139)) (node (lf 4362592305) (lf 139651802185806) (lf 4362592305) (lf 4362592305)) (node (lf 1843423) (lf 7822320312737077985344) (lf 1843423) (lf 1843423))) (node (node (lf 113811198697611) (lf 3350935) (lf 7674701316454277955634) (lf 113811198697611)) (node (lf 11216124835161333678120) (lf 131954482970736) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 128107132035271) (lf 1080958479173025822) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 950367286131720252) (lf 6912794663) (lf 6912794663))) (node (node (lf 1269909) (lf 3195197) (lf 1269909) (lf 1269909)) (node (lf 93694038668630720082395158) (lf 131954482577520) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191291231262545068174) (lf 7084387486198430908456) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 9445579717244617195528) (lf 1957999) (lf 1957999))) (node (node (lf 8486322024707362447522) (lf 3342701) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1423205656265465914) (lf 105564793733166) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2023635) (lf 864786794288775214) (lf 2023635) (lf 2023635)) (node (lf 132507192074449) (lf 9002857866071852417044) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 11208417415) (lf 114852675792889672658419804) (lf 7674692304856976687146) (lf 11208417415)) (node (lf 26941189349391) (lf 17047249022) (lf 26941189349391) (lf 26941189349391)) (node (lf 141300197728433) (lf 756688303771942936) (lf 141300197728433) (lf 141300197728433)) (node (lf 876647) (lf 1080969472007602240) (lf 876647) (lf 876647))) (node (node (lf 7748434236364146507923) (lf 3473695) (lf 1153024867290284088) (lf 7748434236364146507923)) (node (lf 1080961229026328744) (lf 105564055535668) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1663051) (lf 7084369466302363254814) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 6272532570977943535624) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 999903581552459918) (lf 3342661) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 31339772813353) (lf 131951596797976) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709085573325) (lf 837765199745728558) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735783) (lf 8707610878401625505806) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 26940786647049) (lf 3187075) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823350956079) (lf 15033172020) (lf 69823350956079) (lf 69823350956079)) (node (lf 14564368585) (lf 864791188308672564) (lf 14564368585) (lf 14564368585)) (node (lf 8892402629997261095088) (lf 6936768495413189017636) (lf 8892402629997261095088) (lf 8892402629997261095088))))) (node (node (node (node (lf 1204357) (lf 16443662549) (lf 7674692301558441803812) (lf 1204357)) (node (lf 1044931881915957412) (lf 10201096216) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 140200686117047) (lf 131953878499386) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810587) (lf 7084387493895012302902) (lf 1810587) (lf 1810587))) (node (node (lf 900812294652502148) (lf 9445881521099197104318) (lf 7231970450385677025328) (lf 900812294652502148)) (node (lf 105015240155307) (lf 819744752982736926) (lf 105015240155307) (lf 105015240155307)) (node (lf 117111478853765) (lf 1080947480969248792) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 9372026976508780085344) (lf 1876069) (lf 1876069))) (node (node (lf 12282159251) (lf 3326251) (lf 8781587031169715273788) (lf 12282159251)) (node (lf 64325255864371) (lf 918841539252813888) (lf 64325255864371) (lf 64325255864371)) (node (lf 130305886871749) (lf 900806795214782494) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 6936723444023752441864) (lf 7449960491) (lf 7449960491))) (node (node (lf 10773132748219717271556) (lf 3424599) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 94905178124558541550665770) (lf 11274715176) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1744981) (lf 864793394579767354) (lf 1744981) (lf 1744981)) (node (lf 70926084202605) (lf 6567779561946705330196) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 4630585349) (lf 16577781943) (lf 6567833615037838524454) (lf 4630585349)) (node (lf 129205167055019) (lf 12482797626) (lf 129205167055019) (lf 129205167055019)) (node (lf 9371810785588751548574) (lf 13422788680) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8389369941) (lf 7527136375461634375738) (lf 8389369941) (lf 8389369941))) (node (node (lf 1417349) (lf 17249067201) (lf 936846584397103154) (lf 1417349)) (node (lf 131404458746023) (lf 95669055676462) (lf 131404458746023) (lf 131404458746023)) (node (lf 8486430125394151096454) (lf 1080947481775046680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 950363986120392742) (lf 15906676933) (lf 15906676933))) (node (node (lf 118757524668552) (lf 3424567) (lf 9002947961154144174142) (lf 118757524668552)) (node (lf 64324987297813) (lf 1080976073842098252) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929465358) (lf 8855220874082240544808) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944845590604) (lf 855758700152291336) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 88859811084653856798556166) (lf 3309923) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9224227824150620029098) (lf 12886310976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 974931) (lf 1144009971319865390) (lf 974931) (lf 974931)) (node (lf 70926084153393) (lf 846758097833099284) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 1543577607) (lf 8389615675) (lf 8781496947082539794470) (lf 1543577607)) (node (lf 130304007577765) (lf 14228676692) (lf 130304007577765) (lf 130304007577765)) (node (lf 4362575929) (lf 139652204838996) (lf 4362575929) (lf 4362575929)) (node (lf 1843297) (lf 8265060184905422045248) (lf 1843297) (lf 1843297))) (node (node (lf 783713206178758790) (lf 3227913) (lf 9445588747533616136242) (lf 783713206178758790)) (node (lf 97318524526761) (lf 878304193596047406) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912455598217) (lf 7084333437505344225310) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 1062965523153518652) (lf 15638257831) (lf 15638257831))) (node (node (lf 1810581) (lf 3350935) (lf 1810581) (lf 1810581)) (node (lf 105015642841255) (lf 92369177608216) (lf 105015642841255) (lf 105015642841255)) (node (lf 1712209) (lf 864783495753891880) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 7674728314962298044424) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1384489) (lf 3285391) (lf 1384489) (lf 1384489)) (node (lf 12685107373) (lf 116559910174766) (lf 12685107373) (lf 12685107373)) (node (lf 1826967) (lf 8265060175009817395246) (lf 1826967) (lf 1826967)) (node (lf 132507191877809) (lf 9002947938064399990804) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 9740061028098481635332) (lf 114852675792886373586534460) (lf 9445579735936314867754) (lf 9740061028098481635332)) (node (lf 61026184060967) (lf 878297595049787416) (lf 61026184060967) (lf 61026184060967)) (node (lf 1153027620231151792) (lf 783720903363379224) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892581) (lf 8855355999663247949896) (lf 1892581) (lf 1892581))) (node (node (lf 83418980840614172431630340) (lf 3195173) (lf 1099008059235991608) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 13087244340) (lf 1466419) (lf 1466419)) (node (lf 13893214411) (lf 7084387480700872769566) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 7674485120582419595272) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6509813785) (lf 3375437) (lf 6509813785) (lf 6509813785)) (node (lf 31339772715033) (lf 11544018974) (lf 31339772715033) (lf 31339772715033)) (node (lf 132506252353743) (lf 102266124582964) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735727) (lf 792711603501269006) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 57727112224777) (lf 3416479) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216705591) (lf 102266795671606) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843417) (lf 954865381221548084) (lf 1843417) (lf 1843417)) (node (lf 1990771) (lf 801730897383931940) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1204359) (lf 8523800691) (lf 9002857874867945439268) (lf 1204359)) (node (lf 1044931881915941000) (lf 13087522846) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 105015911309487) (lf 112163071557696) (lf 105015911309487) (lf 105015911309487)) (node (lf 1728715) (lf 7527136373262611120182) (lf 1728715) (lf 1728715))) (node (node (lf 2885902347) (lf 70927023841393) (lf 8781496952580097933360) (lf 2885902347)) (node (lf 97318524477583) (lf 954870333990141982) (lf 97318524477583) (lf 97318524477583)) (node (lf 7822338331541218279556) (lf 8264979098121896673304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 1004406080123928584) (lf 7047258149) (lf 7047258149))) (node (node (lf 6715326495144419672198) (lf 3244337) (lf 8781695117560772362300) (lf 6715326495144419672198)) (node (lf 29140480991253) (lf 1080969474624847936) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432133) (lf 8855392005370522796062) (lf 14027432133) (lf 14027432133)) (node (lf 15906726091) (lf 8781397851398063046664) (lf 15906726091) (lf 15906726091))) (node (node (lf 10773348927598900822020) (lf 3391835) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 138001528627387) (lf 109962437656616) (lf 138001528627387) (lf 138001528627387)) (node (lf 102762089264516544363790356) (lf 1144016571477246010) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 7674584206371291693076) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1122437) (lf 17248985321) (lf 801731996895559718) (lf 1122437)) (node (lf 8633913990596238000266) (lf 12885450816) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1581121) (lf 123158993305676) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 864793391358541882) (lf 1843421) (lf 1843421))) (node (node (lf 1171471) (lf 17248821441) (lf 1153019369732112434) (lf 1171471)) (node (lf 8781505959783715618958) (lf 102266125443130) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535120437257) (lf 783720903766032414) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 1004406082808283184) (lf 15369543845) (lf 15369543845))) (node (node (lf 1269907) (lf 3277113) (lf 9445669822222513602628) (lf 1269907)) (node (lf 34638441930803) (lf 116561319788628) (lf 34638441930803) (lf 34638441930803)) (node (lf 131405666967755) (lf 927833887449972776) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823917) (lf 1152996279987929096) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96218610196615) (lf 3228009) (lf 96218610196615) (lf 96218610196615)) (node (lf 9224227823600260169882) (lf 14228488276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 974871) (lf 7084387489496965791790) (lf 974871) (lf 974871)) (node (lf 111225898279995991998988336) (lf 1098959680723943444) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 4765048839) (lf 17114816699) (lf 8781695105466144456742) (lf 4765048839)) (node (lf 12684992677) (lf 16107462768) (lf 12684992677) (lf 12684992677)) (node (lf 4362543153) (lf 16107143280) (lf 4362543153) (lf 4362543153)) (node (lf 9445746397716005191888) (lf 8265069192104676802624) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 927837191354310790) (lf 3244303) (lf 9445831941913494585394) (lf 927837191354310790)) (node (lf 132503030849705) (lf 1008901984982138926) (lf 132503030849705) (lf 132503030849705)) (node (lf 128107132035209) (lf 9371729702649489375262) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 1153037515701092412) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302559) (lf 3506497) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 100065759117336) (lf 105015642742935) (lf 105015642742935)) (node (lf 53331750412361) (lf 8855446054063609479208) (lf 53331750412361) (lf 53331750412361)) (node (lf 110621361578709332567834702) (lf 9002947931467330224136) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 57727112241189) (lf 3408241) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356244535) (lf 139649654702126) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076798002143725928598) (lf 8855392014166615818286) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419347153) (lf 747687701855387684) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 9740205152083657170948) (lf 115457138711704186634616894) (lf 6936777509209513541680) (lf 9740205152083657170948)) (node (lf 34637770743847) (lf 900827138058944536) (lf 34637770743847) (lf 34637770743847)) (node (lf 581699) (lf 864785696656195608) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1144024264971616328) (lf 1876131) (lf 1876131))) (node (node (lf 14295441557) (lf 3326245) (lf 8560145037491505184828) (lf 14295441557)) (node (lf 92487031319406406334308386) (lf 864791194952532022) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13893197963) (lf 8855274911780210950174) (lf 13893197963) (lf 13893197963)) (node (lf 16175145189) (lf 9445399573259522048008) (lf 16175145189) (lf 16175145189))) (node (node (lf 158336117375006) (lf 3359055) (lf 158336117375006) (lf 158336117375006)) (node (lf 35737953443865) (lf 102265185058846) (lf 35737953443865) (lf 35737953443865)) (node (lf 132506252353737) (lf 113261241024564) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452495) (lf 7010564466812788293646) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 57728185999369) (lf 3539325) (lf 57728185999369) (lf 57728185999369)) (node (lf 34638307647519) (lf 113261912113206) (lf 34638307647519) (lf 34638307647519)) (node (lf 1777817) (lf 1080969471201902644) (lf 1777817) (lf 1777817)) (node (lf 16577880243) (lf 8781451909986754379812) (lf 16577880243) (lf 16577880243)))))) (node (node (node (node (node (lf 155653) (lf 68727329415221) (lf 1044925280483213348) (lf 155653)) (node (lf 128104984289447) (lf 3473791) (lf 128104984289447) (lf 128104984289447)) (node (lf 96114251527134608856891438) (lf 139650191573046) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1007691) (lf 116556554731572) (lf 1007691) (lf 1007691))) (node (node (lf 110511187370117) (lf 141304358985919) (lf 855780690384846896) (lf 110511187370117)) (node (lf 61026049810447) (lf 89620399226904) (lf 61026049810447) (lf 61026049810447)) (node (lf 1613893) (lf 1080958478770372632) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 1080976069077368908) (lf 1990891) (lf 1990891))) (node (node (lf 3691192343) (lf 3309863) (lf 7674728343549600366652) (lf 3691192343)) (node (lf 1089973376620322978) (lf 1144014371850010678) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 59929625468997) (lf 7822284265248361283614) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175145129) (lf 7674584199774221926408) (lf 16175145129) (lf 16175145129))) (node (node (lf 417827) (lf 3375445) (lf 417827) (lf 417827)) (node (lf 11511056563710483300376) (lf 116558836432926) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1080987069898670280) (lf 837769597792239670) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9372026984762366017710) (lf 7674692289463813898254) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 1597579) (lf 2089207) (lf 8707800041680603316260) (lf 1597579)) (node (lf 10994736874783047434250) (lf 1335348) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 140200551866527) (lf 12885917760) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056347) (lf 8265060179407863906358) (lf 2056347) (lf 2056347))) (node (node (lf 1663115) (lf 70927023611969) (lf 8560226095687728234544) (lf 1663115)) (node (lf 105015105904807) (lf 1144003926154002462) (lf 105015105904807) (lf 105015105904807)) (node (lf 5302198343) (lf 864774699660869656) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 1071979316391034894) (lf 7852564517) (lf 7852564517))) (node (node (lf 3825410057) (lf 3277107) (lf 9445795918614033694780) (lf 3825410057)) (node (lf 64325524332597) (lf 1144021520621748288) (lf 64325524332597) (lf 64325524332597)) (node (lf 15906611405) (lf 94569274703912) (lf 15906611405) (lf 15906611405)) (node (lf 16846250155) (lf 6936768480020026228744) (lf 16846250155) (lf 16846250155))) (node (node (lf 8412490009117514285188) (lf 3473761) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105015911276699) (lf 131952670539816) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003002018649834406084) (lf 123156846051424) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926084186217) (lf 7674638249566820237332) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 1351813) (lf 140753999134952) (lf 1062940778772758566) (lf 1351813)) (node (lf 103915460059301) (lf 13690830915) (lf 103915460059301) (lf 103915460059301)) (node (lf 35738356228145) (lf 123159127523406) (lf 35738356228145) (lf 35738356228145)) (node (lf 778319) (lf 9371954898024021098554) (lf 778319) (lf 778319))) (node (node (lf 81605370723245044522893318) (lf 3252619) (lf 8781496953679609561138) (lf 81605370723245044522893318)) (node (lf 62126769446959) (lf 123156846370912) (lf 62126769446959) (lf 62126769446959)) (node (lf 99135754527527676485861384) (lf 900814494077878302) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 116011227922488) (lf 7047274535) (lf 7047274535))) (node (node (lf 12550660251) (lf 3506491) (lf 9445831958406169002064) (lf 12550660251)) (node (lf 34638307680295) (lf 123158389555296) (lf 34638307680295) (lf 34638307680295)) (node (lf 131405532717199) (lf 7084369471799921393704) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080994218401956012) (lf 8707709954294892953608) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 127005875364007) (lf 3195245) (lf 127005875364007) (lf 127005875364007)) (node (lf 68723839311925) (lf 11677368366) (lf 68723839311925) (lf 68723839311925)) (node (lf 2023641) (lf 7822284274044454305838) (lf 2023641) (lf 2023641)) (node (lf 132507192107217) (lf 8560136008302017871892) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 10134610055) (lf 70926889558077) (lf 1153014971685601322) (lf 10134610055)) (node (lf 1433647) (lf 1597564) (lf 1433647) (lf 1433647)) (node (lf 106115691421873) (lf 8264852997332330070040) (lf 106115691421873) (lf 106115691421873)) (node (lf 843877) (lf 8855446067257749012544) (lf 843877) (lf 843877))) (node (node (lf 12013707411) (lf 3293461) (lf 1062952873400696888) (lf 12013707411)) (node (lf 132504104607913) (lf 107214597963828) (lf 132504104607913) (lf 132504104607913)) (node (lf 8560262138234951729288) (lf 86869740519454) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040712) (lf 1153044112905076798) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 105014031999119) (lf 3227973) (lf 105014031999119) (lf 105014031999119)) (node (lf 1107989974220062870) (lf 113259898847256) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 62128917192781) (lf 1144006672785571880) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 6936723447322287325198) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 57728185999399) (lf 3277173) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356211743) (lf 13690830900) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288921) (lf 1080959576402952238) (lf 6510288921) (lf 6510288921)) (node (lf 141303419117745) (lf 6936741473815424745508) (lf 141303419117745) (lf 141303419117745))))) (node (node (node (node (lf 155659) (lf 13724936101522781798452) (lf 1153011673150717988) (lf 155659)) (node (lf 128104447385737) (lf 10939760707) (lf 128104447385737) (lf 128104447385737)) (node (lf 140200686117051) (lf 113262180548666) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810643) (lf 131949717749812) (lf 1810643) (lf 1810643))) (node (node (lf 900812293645844612) (lf 140204310388927) (lf 1098975073886732336) (lf 900812293645844612)) (node (lf 61027123585039) (lf 94568940027934) (lf 61027123585039) (lf 61027123585039)) (node (lf 97926681115943859833552900) (lf 8264925054926368129048) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 9371954912317672259668) (lf 1990819) (lf 1990819))) (node (node (lf 10268893319) (lf 3244331) (lf 9445615774628938547260) (lf 10268893319)) (node (lf 33538930286643) (lf 1144016570873266234) (lf 33538930286643) (lf 33538930286643)) (node (lf 12249124504285802504266) (lf 9371810767442782191646) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1925227) (lf 6272640657369000624136) (lf 1925227) (lf 1925227))) (node (node (lf 1466531) (lf 3490133) (lf 1466531) (lf 1466531)) (node (lf 33539064487979) (lf 139648580960286) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728707) (lf 1008906383632629814) (lf 1728707) (lf 1728707)) (node (lf 9372022478413690945710) (lf 9002857862773317533710) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 1089541) (lf 16577880247) (lf 9003074047650059616292) (lf 1089541)) (node (lf 102815948431499) (lf 12214362166) (lf 102815948431499) (lf 102815948431499)) (node (lf 140200551768223) (lf 116561655005256) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510321741) (lf 9371954895824997842998) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624500363) (lf 70926084087873) (lf 8781713125362212110384) (lf 13624500363)) (node (lf 131404458746027) (lf 1008898686447255592) (lf 131404458746027) (lf 131404458746027)) (node (lf 13490512007) (lf 8855392002071987912728) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 1004407181514620964) (lf 15638241477) (lf 15638241477))) (node (node (lf 118757524684948) (lf 3522869) (lf 8560172060188781084734) (lf 118757524684948)) (node (lf 33538661720085) (lf 109964250021960) (lf 33538661720085) (lf 33538661720085)) (node (lf 61028331806735) (lf 6862972514117985091624) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930637) (lf 9445525674049088651272) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 30239724216359) (lf 3162467) (lf 30239724216359) (lf 30239724216359)) (node (lf 102816351084699) (lf 1409076) (lf 102816351084699) (lf 102816351084699)) (node (lf 729159) (lf 864786790262145070) (lf 729159) (lf 729159)) (node (lf 70926084186161) (lf 7674647256766074994708) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 13221798021) (lf 140753864818904) (lf 7674692302657953431590) (lf 13221798021)) (node (lf 15906218155) (lf 14227767331) (lf 15906218155) (lf 15906218155)) (node (lf 70922862583857) (lf 123159530176596) (lf 70922862583857) (lf 70922862583857)) (node (lf 1827023) (lf 8265042170506912530496) (lf 1827023) (lf 1827023))) (node (node (lf 96217938911367) (lf 3514795) (lf 8707718984583891894322) (lf 96217938911367)) (node (lf 1369155862660497448) (lf 13087637628) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 114912455614601) (lf 783713200071098398) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 950373883201585212) (lf 16040927463) (lf 16040927463))) (node (node (lf 12684845205) (lf 3244349) (lf 12684845205) (lf 12684845205)) (node (lf 93696104730989123407855654) (lf 1144046259834699888) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8781650092566125297806) (lf 9371783751342576058408) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574827) (lf 7231979435594699227144) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 8486285992611741450374) (lf 3162479) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1423205656265465908) (lf 109962840309806) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1728663) (lf 9371810776238875213870) (lf 1728663) (lf 1728663)) (node (lf 132507192074417) (lf 9445579723841686962196) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 13356032135) (lf 114852675792889672658419772) (lf 8560136020396645777450) (lf 13356032135)) (node (lf 61026184060971) (lf 878288798956634136) (lf 61026184060971) (lf 61026184060971)) (node (lf 106115624304816) (lf 6715371531134182948888) (lf 106115624304816) (lf 106115624304816)) (node (lf 942183) (lf 9372026958916594040896) (lf 942183) (lf 942183))) (node (node (lf 1220629) (lf 3490079) (lf 1062953972912341048) (lf 1220629)) (node (lf 1080969475564880044) (lf 107215269134388) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5302231115) (lf 8264961087021922041886) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960348811304) (lf 6493893499862860808200) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 999903581552427150) (lf 3375433) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 31339772813337) (lf 10201563160) (lf 31339772813337) (lf 31339772813337)) (node (lf 132505178595533) (lf 864786797510000686) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 9445480641351349747726) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 57727649128485) (lf 3219847) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823350956063) (lf 16107044916) (lf 69823350956063) (lf 69823350956063)) (node (lf 1777877) (lf 1008906378532012084) (lf 1777877) (lf 1777877)) (node (lf 9445818464107209818288) (lf 8560081973902582349860) (lf 9445818464107209818288) (lf 9445818464107209818288))))) (node (node (node (node (lf 1335429) (lf 16443547861) (lf 8560136017098110894116) (lf 1335429)) (node (lf 8560081976655523119240) (lf 13087473688) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691307167) (lf 12483264570) (lf 106115691307167) (lf 106115691307167)) (node (lf 1827019) (lf 8264979114614571089974) (lf 1827019) (lf 1827019))) (node (node (lf 1138699) (lf 9445881518900173848766) (lf 7674692308155511570480) (lf 1138699)) (node (lf 97318524510351) (lf 878301993499017246) (lf 97318524510351) (lf 97318524510351)) (node (lf 125908377247941) (lf 7084369463003828371480) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 1144037459111149664) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671546503) (lf 3359023) (lf 9002947960054632546364) (lf 10671546503)) (node (lf 33538661834789) (lf 954870336271843392) (lf 33538661834789) (lf 33538661834789)) (node (lf 13758980293) (lf 9371846796239801221150) (lf 13758980293) (lf 13758980293)) (node (lf 7181262891) (lf 7010510420318724866056) (lf 7181262891) (lf 7181262891))) (node (node (lf 10773348927599102173218) (lf 3473751) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 94905178124558541550665754) (lf 100066832859176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48933972254741) (lf 900822191598796858) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946257) (lf 738671706507608084) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 2483200005) (lf 17249001717) (lf 792724797640802342) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 13087752250) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9371810785588751483038) (lf 139651399532616) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8389369933) (lf 7822284280641524072506) (lf 8389369933) (lf 8389369933))) (node (node (lf 1679493) (lf 141304358904001) (lf 1062947375842525234) (lf 1679493)) (node (lf 131403384938639) (lf 107214062059566) (lf 131403384938639) (lf 131403384938639)) (node (lf 1646665) (lf 6420223629252828135454) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1004407181648838694) (lf 15906676901) (lf 15906676901))) (node (node (lf 3959676955) (lf 3522871) (lf 9445777905315035807806) (lf 3959676955)) (node (lf 93091568025198314593337380) (lf 1144026468625399884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929432590) (lf 783718702461075496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873101) (lf 936823494652919816) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 88859811120682653817520134) (lf 3342691) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9224227824150620029082) (lf 13423181896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778263) (lf 6863008546213539004462) (lf 778263) (lf 778263)) (node (lf 62129454063665) (lf 855765297222058004) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 2617319431) (lf 8523833403) (lf 9002857875967457067046) (lf 2617319431)) (node (lf 12685025453) (lf 15033720928) (lf 12685025453) (lf 12685025453)) (node (lf 70922862567481) (lf 131956428636256) (lf 70922862567481) (lf 70922862567481)) (node (lf 8657838161) (lf 8855355995265201438784) (lf 8657838161) (lf 8657838161))) (node (node (lf 927828394254614662) (lf 3293449) (lf 8707800049377184710706) (lf 927828394254614662)) (node (lf 106114751783085) (lf 864786796906020910) (lf 106114751783085) (lf 106114751783085)) (node (lf 128107668906181) (lf 7379481342685233922078) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 1062972120223285308) (lf 16040911047) (lf 16040911047))) (node (node (lf 14832607381) (lf 3375425) (lf 14832607381) (lf 14832607381)) (node (lf 105015642841239) (lf 11543969816) (lf 105015642841239) (lf 105015642841239)) (node (lf 44535523156041) (lf 9371810772940340330536) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438324303) (lf 8560226073697495678984) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 26940786663461) (lf 3309935) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953559213) (lf 123156980039726) (lf 12953559213) (lf 12953559213)) (node (lf 2023623) (lf 7822347324439237607470) (lf 2023623) (lf 2023623)) (node (lf 141303419347177) (lf 9445669795834234535956) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 9740205152082650513412) (lf 2089087) (lf 8707718980185845383210) (lf 9740205152082650513412)) (node (lf 34637904994319) (lf 89620398637080) (lf 34637904994319) (lf 34637904994319)) (node (lf 140750441922736) (lf 94568200962072) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925349) (lf 8855365006862502707272) (lf 1925349) (lf 1925349))) (node (node (lf 10268876947) (lf 3227941) (lf 1153055653616320568) (lf 10268876947)) (node (lf 32439284441139) (lf 139648916504628) (lf 32439284441139) (lf 32439284441139)) (node (lf 15772262603) (lf 7379535385880762466334) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404841) (lf 6936642379230459625480) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 6510092319) (lf 3391821) (lf 6510092319) (lf 6510092319)) (node (lf 35737953542185) (lf 95668115193886) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709085556937) (lf 105564659515444) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507191861423) (lf 6936768483318561112078) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 31339370061833) (lf 3441021) (lf 31339370061833) (lf 31339370061833)) (node (lf 34638576082975) (lf 105565330604086) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101272217) (lf 900825483422728244) (lf 15101272217) (lf 15101272217)) (node (lf 7852679219) (lf 6936777502612443775012) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1335431) (lf 8523800679) (lf 9445579732637779984420) (lf 1335431)) (node (lf 1400875) (lf 1409187) (lf 1400875) (lf 1400875)) (node (lf 105015911309471) (lf 113262583201856) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056403) (lf 8265006136212335362102) (lf 2056403) (lf 2056403))) (node (node (lf 5033517067) (lf 70927023841377) (lf 9002857881465015205936) (lf 5033517067)) (node (lf 131403519221927) (lf 1008913529518686238) (lf 131403519221927) (lf 131403519221927)) (node (lf 8412634141899923931268) (lf 7527136356769936703512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 1004407179635572744) (lf 7852630117) (lf 7852630117))) (node (node (lf 1253401) (lf 3326257) (lf 9003056046445689634876) (lf 1253401)) (node (lf 64324987412517) (lf 1080971125838446656) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832771277) (lf 8855446048566051340318) (lf 14832771277) (lf 14832771277)) (node (lf 15906726059) (lf 6494019600652427411464) (lf 15906726059) (lf 15906726059))) (node (node (lf 95119098552453) (lf 3440987) (lf 95119098552453) (lf 95119098552453)) (node (lf 103916399648939) (lf 112161460944936) (lf 103916399648939) (lf 103916399648939)) (node (lf 102762974726248130400632852) (lf 1008918478260535372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 9002749779680795328532) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 10000343173) (lf 17248985305) (lf 846767993437749286) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 13087801408) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 35738356260921) (lf 131955086458956) (lf 35738356260921) (lf 35738356260921)) (node (lf 14832804045) (lf 9371810782835944980538) (lf 14832804045) (lf 14832804045))) (node (node (lf 43433863667727) (lf 141303419248833) (lf 7010609522600271380530) (lf 43433863667727)) (node (lf 8781505959233624260750) (lf 107215270019136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933166948361) (lf 94568603615262) (lf 48933166948361) (lf 48933166948361)) (node (lf 9003074085041038983332) (lf 950363986925699122) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1269899) (lf 3309881) (lf 8707908152260916215888) (lf 1269899)) (node (lf 31339772796967) (lf 1144030866671910996) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858300559) (lf 1008898681950601256) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057627309) (lf 7010609499510527197192) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 127005338443943) (lf 3260777) (lf 127005338443943) (lf 127005338443943)) (node (lf 1548349) (lf 15033794656) (lf 1548349) (lf 1548349)) (node (lf 103367511432038938879508502) (lf 8264979110216524578862) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 111225898279995991730552880) (lf 1153002877057695764) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 9597689991) (lf 16846315707) (lf 792726996664057898) (lf 9597689991)) (node (lf 130304812884133) (lf 16107044931) (lf 130304812884133) (lf 130304812884133)) (node (lf 70922862534705) (lf 139654083887216) (lf 70922862534705) (lf 70922862534705)) (node (lf 1013431976714764496) (lf 8265096213702441074752) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7600842271574514024582) (lf 3293455) (lf 855787287454646328) (lf 7600842271574514024582)) (node (lf 132504104607919) (lf 95668451377198) (lf 132504104607919) (lf 132504104607919)) (node (lf 128107668906121) (lf 864777994169122846) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 1153024867290570812) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080595983) (lf 3522881) (lf 2080595983) (lf 2080595983)) (node (lf 855784546461073558) (lf 102264782405656) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 62127843434569) (lf 1008898683830009896) (lf 62127843434569) (lf 62127843434569)) (node (lf 110621361578709332567834670) (lf 9445669789237164769288) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 31339370061863) (lf 3457393) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356244527) (lf 12214255668) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510288981) (lf 9371900848231422787630) (lf 6510288981) (lf 6510288981)) (node (lf 141303419347121) (lf 6936723459416915230756) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 92919001325703) (lf 115457138711704186097745982) (lf 7674647272159237783600) (lf 92919001325703)) (node (lf 25841409253391) (lf 918841536568459288) (lf 25841409253391) (lf 25841409253391)) (node (lf 614467) (lf 900814493675225112) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 8855365009061525962828) (lf 1925351) (lf 1925351))) (node (node (lf 14295408773) (lf 3162407) (lf 8707718990081450033212) (lf 14295408773)) (node (lf 92487031301390908245950482) (lf 878307492667850806) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8634004080183119200394) (lf 837756400431480862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 6125057697579801018376) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1335331) (lf 3408207) (lf 1335331) (lf 1335331)) (node (lf 94298575369917379513745432) (lf 105563719991326) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8855446076609906966728) (lf 116559775957044) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203773452463) (lf 846754799298215950) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 97318121824421) (lf 3359103) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823216672815) (lf 116560447045686) (lf 69823216672815) (lf 69823216672815)) (node (lf 761931) (lf 105561438289972) (lf 761931) (lf 761931)) (node (lf 16846315699) (lf 9002812838871671652388) (lf 16846315699) (lf 16846315699)))))) (node (node (node (node (node (lf 548869) (lf 68727329300565) (lf 1062939679261130788) (lf 548869)) (node (lf 128104447402121) (lf 3506559) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691405495) (lf 105565599039546) (lf 106115691405495) (lf 106115691405495)) (node (lf 614427) (lf 1144030862041055284) (lf 614427) (lf 614427))) (node (node (lf 110512261243017) (lf 141304358953199) (lf 936845484885475376) (lf 110512261243017)) (node (lf 34637770711055) (lf 107212585271320) (lf 34637770711055) (lf 34637770711055)) (node (lf 46734412161093) (lf 783709901536215064) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 1144026463994871884) (lf 1925315) (lf 1925315))) (node (node (lf 3691241495) (lf 3326247) (lf 8560172059089269456956) (lf 3691241495)) (node (lf 1089971177395601554) (lf 864793393975787578) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 100344827939109294114947140) (lf 8265006123018195828766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789159081) (lf 8560027915313891016712) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1351843) (lf 3391829) (lf 1351843) (lf 1351843)) (node (lf 1531963) (lf 123155906297886) (lf 1531963) (lf 1531963)) (node (lf 1080987069898653896) (lf 900819992575541302) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8855513644349823500462) (lf 8560136005003482988558) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 1335443) (lf 2023655) (lf 9002947946860493013028) (lf 1335443)) (node (lf 10994736881380117200906) (lf 548916) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 105015642808479) (lf 139650862661696) (lf 105015642808479) (lf 105015642808479)) (node (lf 9224371956932425629850) (lf 8265096208204882935862) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 10403045515) (lf 70926889525345) (lf 8781587024572645507120) (lf 10403045515)) (node (lf 96218744414351) (lf 1144021518340046878) (lf 96218744414351) (lf 96218744414351)) (node (lf 6912860231) (lf 9371810764144247308312) (lf 6912860231) (lf 6912860231)) (node (lf 6778560549) (lf 950362886474530852) (lf 6778560549) (lf 6778560549))) (node (node (lf 84628054252196339615170568) (lf 3375413) (lf 9445804925813288452156) (lf 84628054252196339615170568)) (node (lf 31339638464533) (lf 918844288233209928) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132676) (lf 837764099965665320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 7010555456314998652936) (lf 15772246187) (lf 15772246187))) (node (node (lf 1026913085091496068) (lf 3490145) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 138001528610995) (lf 11275305000) (lf 138001528610995) (lf 138001528610995)) (node (lf 8117540287063797563540) (lf 131952939073648) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 801722101290909716) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1613957) (lf 140753999134936) (lf 1153012772662345766) (lf 1613957)) (node (lf 11611234469) (lf 13691805772) (lf 11611234469) (lf 11611234469)) (node (lf 4362592313) (lf 131955220676686) (lf 4362592313) (lf 4362592313)) (node (lf 1040479) (lf 9372026955618059157562) (lf 1040479) (lf 1040479))) (node (node (lf 96217938911371) (lf 3285391) (lf 9002857882564526833714) (lf 96217938911371)) (node (lf 62126769446953) (lf 123158389948512) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912455614661) (lf 927836091842150430) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 122608297689144) (lf 7449927719) (lf 7449927719))) (node (node (lf 12550627475) (lf 3522875) (lf 12550627475) (lf 12550627475)) (node (lf 30239992635415) (lf 1144037463741677664) (lf 30239992635415) (lf 30239992635415)) (node (lf 131405532684431) (lf 8264961092519480180776) (lf 131405532684431) (lf 131405532684431)) (node (lf 1067481769849749676) (lf 8781496930589865377800) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 127005875298439) (lf 3244397) (lf 127005875298439) (lf 127005875298439)) (node (lf 1423172670715281460) (lf 100067235512366) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1777815) (lf 8265006131814288850990) (lf 1777815) (lf 1777815)) (node (lf 132507192107185) (lf 8707709960891962720276) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 11208351879) (lf 70926889492541) (lf 7010609518202224869418) (lf 11208351879)) (node (lf 26941189349415) (lf 17046986878) (lf 26941189349415) (lf 26941189349415)) (node (lf 141300197744829) (lf 8855148807692109463576) (lf 141300197744829) (lf 141300197744829)) (node (lf 876645) (lf 1008911877969543232) (lf 876645) (lf 876645))) (node (node (lf 12013723795) (lf 3424537) (lf 1071960072789655608) (lf 12013723795)) (node (lf 864788446912544936) (lf 102265520603188) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8560262142083443769480) (lf 1144001175226843166) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960349040680) (lf 1071972722945146948) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 999886538786652302) (lf 3260741) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9076653868811560468630) (lf 116558433779736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 62128917192777) (lf 95669054767150) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090831) (lf 7010510423617259749390) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 57727112241161) (lf 3252619) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823350956087) (lf 13825065012) (lf 69823350956087) (lf 69823350956087)) (node (lf 5973286937) (lf 9372026949020989390894) (lf 5973286937) (lf 5973286937)) (node (lf 9445818464107210014928) (lf 6567833613938326896676) (lf 9445818464107210014928) (lf 9445818464107210014928))))) (node (node (node (node (lf 1106053) (lf 13724904574675183108148) (lf 7010609514903689986084) (lf 1106053)) (node (lf 128104984289417) (lf 10200834072) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115691372719) (lf 116560715481146) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810635) (lf 1144046255204073524) (lf 1810635) (lf 1810635))) (node (node (lf 7379454317793297612932) (lf 9445881521099734106334) (lf 1153018270220484656) (lf 7379454317793297612932)) (node (lf 91276186993368266130636814) (lf 107213927727134) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 117111747322053) (lf 8855220865286147522584) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 1144030862041382996) (lf 1597603) (lf 1597603))) (node (node (lf 12282175639) (lf 3260715) (lf 8560226102284798001212) (lf 12282175639)) (node (lf 31339638579237) (lf 900827140743299136) (lf 31339638579237) (lf 31339638579237)) (node (lf 12249124504285802504260) (lf 7822320294045380313118) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7449976939) (lf 6494001586253917896712) (lf 7449976939) (lf 7449976939))) (node (node (lf 1351717) (lf 3539285) (lf 1351717) (lf 1351717)) (node (lf 34638576115755) (lf 11544100904) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990867) (lf 1080963977670688822) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 9445579720543152078862) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1409359877) (lf 17114783975) (lf 9445831934216913190948) (lf 1409359877)) (node (lf 129205167038635) (lf 13087719478) (lf 129205167038635) (lf 129205167038635)) (node (lf 7084410014100092207262) (lf 123158724870216) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8389402717) (lf 1144014369366966326) (lf 8389402717) (lf 8389402717))) (node (node (lf 1417355) (lf 17249067249) (lf 846774590507515954) (lf 1417355)) (node (lf 131403384971407) (lf 1008913530189774888) (lf 131403384971407) (lf 131403384971407)) (node (lf 15503843527) (lf 8855446045267516456984) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 950362886608748582) (lf 15638241445) (lf 15638241445))) (node (node (lf 972861642219094152) (lf 3359031) (lf 8781532989073698357310) (lf 972861642219094152)) (node (lf 64325524299813) (lf 1144024269602144328) (lf 64325524299813) (lf 64325524299813)) (node (lf 100949364644900102929465414) (lf 7084333443002902364200) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788193594314408036) (lf 7674647250169005228040) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 88858040197222780681601030) (lf 3195235) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 138001260109995) (lf 12215222326) (lf 138001260109995) (lf 138001260109995)) (node (lf 974937) (lf 1008901980485484590) (lf 974937) (lf 974937)) (node (lf 62129722499121) (lf 9002812830075578630164) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1105927) (lf 2056315) (lf 8560136018197622521894) (lf 1105927)) (node (lf 103915728511141) (lf 14228414548) (lf 103915728511141) (lf 103915728511141)) (node (lf 8657575999) (lf 131955623329876) (lf 8657575999) (lf 8657575999)) (node (lf 2089183) (lf 900825486912454720) (lf 2089183) (lf 2089183))) (node (node (lf 113810124955783) (lf 3178761) (lf 8781505960878864318514) (lf 113810124955783)) (node (lf 11216124835161333678120) (lf 107214061076526) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 128106595147913) (lf 6715398556030482104350) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 1004417078730031164) (lf 16577798375) (lf 16577798375))) (node (node (lf 1548443) (lf 3277117) (lf 1548443) (lf 1548443)) (node (lf 93696104730989123407855638) (lf 139651063988348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8781650092566125265038) (lf 8265006128515753967656) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 7674701293364533772296) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 8486322021408760414342) (lf 3211631) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115557187757) (lf 112161863598126) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827015) (lf 8265042160611307880494) (lf 1827015) (lf 1827015)) (node (lf 141303419363537) (lf 8781505944386189901844) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1122313) (lf 114852675792889672658288700) (lf 8707709972986590625834) (lf 1122313)) (node (lf 34637904994343) (lf 94568939978776) (lf 34637904994343) (lf 34637904994343)) (node (lf 1153027620231151792) (lf 7084306412609045069848) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 942187) (lf 1144019866925105216) (lf 942187) (lf 942187))) (node (node (lf 46732801155093) (lf 3293473) (lf 1098992666072973368) (lf 46732801155093)) (node (lf 1080969475564880040) (lf 123158389325876) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 5167996939) (lf 819742001921966110) (lf 5167996939) (lf 5167996939)) (node (lf 13282160193960214593576) (lf 6936615357632695353352) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 8191210140077751713934) (lf 3424585) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35737953558569) (lf 139648178307096) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709085573321) (lf 1080959579624177710) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058031) (lf 6936741461720796839950) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 31338833158153) (lf 3375485) (lf 31338833158153) (lf 31338833158153)) (node (lf 34638576148527) (lf 1015860) (lf 34638576148527) (lf 34638576148527)) (node (lf 14564368537) (lf 100063880069172) (lf 14564368537) (lf 14564368537)) (node (lf 9445818464106941382832) (lf 9002803831672416895012) (lf 9445818464106941382832) (lf 9445818464106941382832))))) (node (node (node (node (lf 1597573) (lf 134706416615636) (lf 8707709969688055742500) (lf 1597573)) (node (lf 1044928033423917192) (lf 10940039198) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 140200686117039) (lf 139650460008506) (lf 140200686117039) (lf 140200686117039)) (node (lf 2056415) (lf 9371783759039157452854) (lf 2056415) (lf 2056415))) (node (node (lf 2885804043) (lf 9408965512754617893054) (lf 8560136023695180660784) (lf 2885804043)) (node (lf 131403519221931) (lf 837759151492251678) (lf 131403519221931) (lf 131403519221931)) (node (lf 117111747289221) (lf 8264961083723387158552) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 1144046255204171888) (lf 7852597349) (lf 7852597349))) (node (node (lf 12282224791) (lf 3178801) (lf 9445669817824467091516) (lf 12282224791)) (node (lf 33538661834773) (lf 1008911880586788928) (lf 33538661834773) (lf 33538661834773)) (node (lf 15906480331) (lf 8265060166213724373022) (lf 15906480331) (lf 15906480331)) (node (lf 16040960235) (lf 7674593206973476683784) (lf 16040960235) (lf 16040960235))) (node (node (lf 10773348921001831055364) (lf 3490135) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 94905178124558541550600218) (lf 102265856147496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 64327135043605) (lf 927843789363068986) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 6936714443421567451156) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 4630683653) (lf 16577896681) (lf 6936768496512700645414) (lf 4630683653)) (node (lf 8633913991695816810658) (lf 12885426211) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9371810785588483047582) (lf 113263388508236) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305045) (lf 8265006138411358617658) (lf 15101305045) (lf 15101305045))) (node (node (lf 1679533) (lf 17248952545) (lf 1071954575231483954) (lf 1679533)) (node (lf 131404458745999) (lf 11544059956) (lf 131404458745999) (lf 131404458745999)) (node (lf 40136939708425) (lf 6862945487022662680606) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 1004417077522071594) (lf 16443547845) (lf 16443547845))) (node (node (lf 3959644171) (lf 3178809) (lf 9445795919713545322558) (lf 3959644171)) (node (lf 93091568025198314593337364) (lf 1008919579315667022) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644899552838074382) (lf 9371729708147047514152) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873069) (lf 1044909887320424456) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 88859811120685952352403462) (lf 3178857) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9224227824150619963546) (lf 13691617356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 974919) (lf 7084369475098456277038) (lf 974919) (lf 974919)) (node (lf 70926083956785) (lf 936830091722686484) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 4764803079) (lf 17114816755) (lf 9445579733737291612198) (lf 4764803079)) (node (lf 130304812916909) (lf 15033172035) (lf 130304812916909) (lf 130304812916909)) (node (lf 4362575921) (lf 15033401440) (lf 4362575921) (lf 4362575921)) (node (lf 106390194929471084095537232) (lf 918839885421969472) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 927837190347636870) (lf 3326217) (lf 8781587025672157134898) (lf 927837190347636870)) (node (lf 132503030849709) (lf 954858789453594670) (lf 132503030849709) (lf 132503030849709)) (node (lf 128106595131529) (lf 7822203200455068467230) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 1071972722408276028) (lf 16040911015) (lf 16040911015))) (node (node (lf 1810621) (lf 3408193) (lf 1810621) (lf 1810621)) (node (lf 100617327796375) (lf 95667712540696) (lf 100617327796375) (lf 100617327796375)) (node (lf 53331750412365) (lf 8265060171711282511912) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291535) (lf 8707800026287440527368) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 31338833174565) (lf 3342703) (lf 31338833174565) (lf 31338833174565)) (node (lf 105565801365676) (lf 131953073193006) (lf 105565801365676) (lf 105565801365676)) (node (lf 1630359) (lf 8265069182209072152622) (lf 1630359) (lf 1630359)) (node (lf 132507057856721) (lf 9445831925420820168724) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 79791760605869319544422404) (lf 70927023726655) (lf 8781505956480817807402) (lf 79791760605869319544422404)) (node (lf 61027123601455) (lf 107212584681496) (lf 61027123601455) (lf 61027123601455)) (node (lf 140750441906352) (lf 819749700382408728) (lf 140750441906352) (lf 140750441906352)) (node (lf 1990885) (lf 8855446071655795523656) (lf 1990885) (lf 1990885))) (node (node (lf 14295408787) (lf 3260709) (lf 7231979464182001549372) (lf 14295408787)) (node (lf 63225610018867) (lf 139651063988276) (lf 63225610018867) (lf 63225610018867)) (node (lf 13758980235) (lf 7527109338470707314718) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 7674512142180183867400) (lf 15638257865) (lf 15638257865))) (node (node (lf 6510092313) (lf 3457357) (lf 6510092313) (lf 6510092313)) (node (lf 35737953542169) (lf 10603626526) (lf 35737953542169) (lf 35737953542169)) (node (lf 132505178579145) (lf 109962706092084) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773485263) (lf 7010555459613533536270) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 57728186064937) (lf 3473789) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823216705583) (lf 109963377180726) (lf 69823216705583) (lf 69823216705583)) (node (lf 1777865) (lf 918839882200645684) (lf 1777865) (lf 1777865)) (node (lf 16846332147) (lf 7010564478907416199204) (lf 16846332147) (lf 16846332147))))) (node (node (node (node (lf 1597575) (lf 8523800631) (lf 9002866882067200196644) (lf 1597575)) (node (lf 58827831861259) (lf 1597612) (lf 58827831861259) (lf 58827831861259)) (node (lf 140200551866551) (lf 116561118134336) (lf 140200551866551) (lf 140200551866551)) (node (lf 1728667) (lf 864791192335286326) (lf 1728667) (lf 1728667))) (node (node (lf 1171595) (lf 70927023841345) (lf 9445579739234849751088) (lf 1171595)) (node (lf 105015240155279) (lf 1080971123556745246) (lf 105015240155279) (lf 105015240155279)) (node (lf 8412670170696942895236) (lf 7822284261949826400280) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 950373879711924232) (lf 7315693637) (lf 7315693637))) (node (node (lf 1677893641) (lf 3162419) (lf 9445777904215524180028) (lf 1677893641)) (node (lf 64324987412501) (lf 105564056027200) (lf 64324987412501) (lf 64324987412501)) (node (lf 15906513101) (lf 1008893186271871006) (lf 15906513101) (lf 15906513101)) (node (lf 16846282987) (lf 6936741458422261956616) (lf 16846282987) (lf 16846282987))) (node (node (lf 125905692598437) (lf 3318163) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399648923) (lf 113260972589096) (lf 103916399648923) (lf 103916399648923)) (node (lf 134704738771141) (lf 1080977171810222158) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926084202577) (lf 9445471637450629873684) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 11074084997) (lf 16443580633) (lf 855775192826708006) (lf 11074084997)) (node (lf 97318390292645) (lf 13422362691) (lf 97318390292645) (lf 97318390292645)) (node (lf 35738356260913) (lf 13691224140) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810645) (lf 900822188377571386) (lf 1810645) (lf 1810645))) (node (node (lf 9961448981879698046982) (lf 1157564758318907584) (lf 7231970451485188653106) (lf 9961448981879698046982)) (node (lf 1450033) (lf 109962706837576) (lf 1450033) (lf 1450033)) (node (lf 57729259970569) (lf 819749700785061918) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 1004407182454145074) (lf 1892455) (lf 1892455))) (node (node (lf 1532059) (lf 3359035) (lf 8781695128555888640080) (lf 1532059)) (node (lf 34638441930791) (lf 1080987066810892384) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858267791) (lf 92367298658344) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080994218402152652) (lf 7231970428395444469768) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 100616656707719) (lf 3309929) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738222026805) (lf 16107536496) (lf 35738222026805) (lf 35738222026805)) (node (lf 1777875) (lf 8855274920576303972398) (lf 1777875) (lf 1777875)) (node (lf 111225898279994892218925104) (lf 7010609506107596963860) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 10134560903) (lf 16846250171) (lf 6936768498711723900970) (lf 10134560903)) (node (lf 15906218149) (lf 16107724912) (lf 15906218149) (lf 15906218149)) (node (lf 8657575993) (lf 17046683772) (lf 8657575993) (lf 8657575993)) (node (lf 1153045214564942040) (lf 8855392024062220468288) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1204243) (lf 3326223) (lf 882808885621522488) (lf 1204243)) (node (lf 106114751766697) (lf 107214061666350) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560262142083443769540) (lf 900806791724957726) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 1153044112770859068) (lf 1908841) (lf 1908841))) (node (node (lf 4228112399) (lf 3547567) (lf 4228112399) (lf 4228112399)) (node (lf 1107989974220161190) (lf 105563317338136) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 62128917192783) (lf 9371954888128416448552) (lf 62128917192783) (lf 62128917192783)) (node (lf 110620845065368920025317422) (lf 8781695088973470040072) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 26940786663433) (lf 3482023) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356244511) (lf 12482723892) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973385289) (lf 8855446057362144362542) (lf 5973385289) (lf 5973385289)) (node (lf 132507057660081) (lf 7674593222366639472676) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 110511187370119) (lf 115457138711701987074490430) (lf 8560090987698906873904) (lf 110511187370119)) (node (lf 61026049810471) (lf 954870333587488792) (lf 61026049810471) (lf 61026049810471)) (node (lf 1614019) (lf 918828892184739864) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 8855446073854818779212) (lf 1990887) (lf 1990887))) (node (node (lf 954846693886673028) (lf 3211559) (lf 8781505966376422457404) (lf 954846693886673028)) (node (lf 102816619585683) (lf 1008913531129298998) (lf 102816619585683) (lf 102816619585683)) (node (lf 1679437) (lf 9371783745845017919518) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 6493992579054663139336) (lf 15638241481) (lf 15638241481))) (node (node (lf 303139) (lf 3457359) (lf 303139) (lf 303139)) (node (lf 11511056563710617616424) (lf 109961766567966) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1008921229322191048) (lf 131952938975284) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 131407143362735) (lf 855761998687174670) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 92919941079177) (lf 3383707) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823216672799) (lf 123157516910646) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007709) (lf 1144019866924613684) (lf 1007709) (lf 1007709)) (node (lf 9224480056519836713138) (lf 9445534696641506197540) (lf 9224480056519836713138) (lf 9224480056519836713138)))))))
set_option maxRecDepth 524288 in
private def p39153 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x111479a51eda3da3cd28f9c78f0f661e144448f5ca3db47cc4728ef7030e47b48a487f91eb60c948fb51ed84be47b28fcc73f23eb1c6438d8626a3db47b4791800b23e2477448488c1122e47cc8fa91f787a63d028facf5703a6002c794832508a23d6c16587a90f5a3d5441d8f5ca3e33c8c8f88f28a3e7239477b80e5030e47147ad8f35064a473a8f8d19d04d20d4c7a7415582aa189a8f6c8e51dee03940c382451e8247b48f5d1c523d547b61228f41033e0e8c1d783ad045a08bc8f687f923d547be47e89eb122d47b67a081c723d73d6c2d0c3251e69071e0c3914901ca012474f8ea1038e120c31385a1102d071e348802b038e1a44015883302320d928f4c3231e69479e46289bb0dcd46d60c391b4a3a73d5c02291d2a3cb242446091e3922e0b328f0c1870d721fe40d48013060d477e46091d5936e1b9a472c8e523aa3cd28eec22323b71c448ebc25f1ead475619191cf84b63d028e6c4b50dd9239679a832b11c926f638b8f568017061c1288f35239e3bdc005832b137946a647f91a193da242a005c00b03fa278a8bfc1fd030e0a446be81a50ce619d48e64d7d801e00440e6867d04712796148823693c709444f0c187008a06824decf5b0d72038249ec27b127a3c8a4b3c187002206a249ec26505120a1c8d448e59eb6232635c80f2918f061c0d442e9a2a603c2005c00b1eb61ae412880f3830e038602281a880173c5c1288187001603847aa820b23ad038612880e11e5e0ce479a833f1e9e0ba47a081810d8a0794079886910ca3d5c7ae86b508d21f743a0870d0e2e1c747ac8f2304fe2044779809711d223fc461890b0449204614f82ec8703114c63d42e9830e4682079c2511e6a1a5c8e78ef703ca1b1417486eb096a0e0440889e5118e259c4008e9f119203cc470c47f009a1aec24e48c9a39e3bdc27f88c91ea611e401b848c9193473c74f847f009a1aec24f863d0bda16a21c0c5930b2e3d4c23f804d0d76127a174c2510d2e473c77b81871372230c4f188110b2e2322005cf17239e3bdc00581d304163d5434b86c505d2164c2cb8f5308fe013435d849f096a1bac4de88c712760e02174c251030e0ba4464cf53009a45fa174c48505d10e061c08f3485d3094440091cf1d3e03ce8ea8d7c8017473c77b82511e6a46fc7a984790d4600dc2cb91db1eaa1b140f289e11022002c47e88c112c226dc24686e709fe1e3c39687451ead002e79a81e50d8a060477b81b109d2099400582e90f1e1b9c4dc88c311c2454c07942e99dee3cd4174843b06fe454c49e80f3119223924f0c1e50d8a06044f089e31182230c47e8939137206c41bf86e704ca10ec3c782e8a3b709448ecc18723af1abc0d151d58c7e16aa48fc9e1101f27ac48440e18302473c77b82511e6a03843fa833d05fa247c46089e123aa46fc7a986a30b2e203a8eacf35067a06043fa91cf1dee038417e891f118224dc0e98381a2a60e028e7c251030e01248e78f5723a71ad40d451d191fe27b449051cf8092094479a818703521ae47ad91d1064a473a8e8cf5b02a23d044348d80a39f05447a051cd839a006411c51cb8bd6472631f85a8a38f279c4b251c58ff20c228e1c293046947060c381a0a37f061c02686bb034946f64e391bb93ce23d28dcc6a1006a066a8dbc727015a08ea8dacf3506460c441958f411e5e3d6c1ce91b38d721fe41848013035146c60728308a35f0c9c79a49b1918a26c433851ad8d6a1faa8d5c27104e646a67798f590152469e3918238a34b1cc48d1c90913d6270a8d0c3991e4f0c0c18280130cee06a2790c6c10dcd3c3631b85e90cb91d2613087458e8a19d43a448e98306016413e81b281b727fc47440d981b2006406d4c2b98563c342b18555188d30ae7868c310ab230aa78ecf411eba115479a4f15831a04ec09f83089e1b30dc61e855d18513bc602a86c5036509be7788f0d1e3a09bc7904ef19de23c541348f0e9de309ec1338f269ddb02b43134eeb9dda3bac790826b1de13bae13a82691dd53bb67938eed05023c728cfc0a90e3a08f28cecf171e52099c791519b8fca0bba8ccc64b0b1617a42ed519783c2075478351958c9617cc45b865ea2e704e40b344d58c9a45ca264c4d50992176a8c9c7230f0d46460c683a306121a1411b518f8e4a08e28c6d17d0f05462e1dc918990be21743485187a2c605bc8c2c143005513a636281b489c713a42e184e2a30711fc2d186b7094146060c3917f8d7606a28bec7210e3e189a8bdc4f90c4e1c7c2a85179827604f401551778bf204c24c3c9a30ddf27cc4c346ed8dde19943764e2993e6268a4c0ce290e5a38aa466c4fb0aa116d630486070b7616e42da887b0e9e281c29788cd130145d632684a909e615a42a551738952153a8b8c4a90c9615bc2a5516f90b6224a8b6c4f30a4d45ae42d87fd06111e2e391823c8f131e2c33e8788a2d317ec09843b391da26a45034133846a08e409f87250e4e189a094c1330b8e04a21d8c3b30c4a0ec28b3c7110e5d459636087130ebd458e088814102dd45863bb877901ad457e15a81d0a2bb05140b4515b86d20f6c17a834ea2b30bd41df8336a2af1e6c3ca9118a2ab04e40b451539dee048479a51519eb23d5c3cb8f28814302840528626a29f1a2433a914d809206a28a5c18305060e2c111514981ca0c1a8a3c17f032d) (ReplayFast.packedGroup 6 0x3c8c134825d1e8206146b38d75037235c419d8f2f07a2232a0d4c25d1e823cd40058f29035226f48e7845b043e0d6c21f8201030a002c6bf8d7508ce1fc435a852122d2454c63a41a9843e10fc1008f55030a002c79481871ace0acc7ac80450f3a06a48d68d7ea3c3246c4ddc9e71375473e10f80e11e46002c7948187239d26f610f80e11e46002c794826d1eb21b5c132843f04023d543d489bd23e5474e0a487c3828e00aa12ec00b1e52087c79a8451077a03847918185030e35d412e8f2f071a35cc1d884070812473c6b3425d80163ca421f821f1e6a11441008f5501c23c8c0c181d3030a09747a782690716359c11181b9121247844608f5b122e25244db869705960f243ce87a91eb23d5c35a87170f85097610f80e11e4606140058f29030e09741a991cf84da09ac7ac8ef30dae019c8af48c38e22474a10fc0e10016467478b8f23030610fc0e98f3504321abc8e7821f1e5e0cf40d888ff1186242c07991db81c23c8c0c183af23b9087e21f81d31e6a3c5c10f8f4f067e06140058f29088a03847918183233a473c0d8922311f909768ed8d74843f087c79a818504ba35d400580e1233a087c0c291daa443060c47e8909036648560048224a3b7359c2078409119509760058f29087611447a0839907ad087e8e78f3501c2002c8ce8f171e46060c21f81d31e52087c7ac871304ba06cc00482251212230448b845b01c210fc005919d03a63ca4165825f22a1097621f81d300163ca447e88c1122e096c12f8f4122a21144165421f887e473c0058f3501c2467478b8f230306074c10f8339244a06c210fc00b01c24674791818304ba47748ed821f2455476e070800b233a3c8c0c1825d23b6089212ec43f001608648e78f3501c2467478b8f2303a63ca4484890b1182230c48b88ff11d23bcc12e92151e81097615b843f03a6002c794818704ba0e647ab830508b61a1416587c90f5a3d728e7c00b1e6a03848ce8f171e5219ac3638f592442489c19c833d067e3cbc7a7922b1212230448b922908a2473a915c0e11e46060c0c2818723ba08941c38097060a3bcc3fc825b04be0adc7ad8f411eae21a46d85229887e0384005919d03a60b247945227887e3c5c0058f3501c24674791818303a6489c00481af244b489447e52278cd63cd4070800b233a3c8c0c1822512124896460891701c2002c8ce843f03a63ca422d82c8a44301149105223918224dc1bf5221801610fc0c382190d5e06a290fcf59056e3bca90ec90d118a23a290ac4510591363e3898f589adf35bc0dc8d8ea35709dc16540e1848e061c8d586af01c147a638e8740a35746ac1238f35087e06140058f291eaa086415282a91e9e3d64222879d1aea35fc45c87eea357091c21f81850016061c8d58f170402028c11c871d0e46454490a47c98d9a1f248f4520f84ca483402c8f4f241e06ca90dc8fd13d6245c16452198ff23d6a90bc6b50e8146ae0c2800b1e52061c8d58d66a42b1fac6bf521382ca034a908c18104ca06c40d9834500b23d3c1558ef2a41f1b1c1568f58a41b09940c0833f036206bc36380591eb20abc779520b8d821f563ce86e68f8721943a08f5d0f1e1f0c3ea8f591e423d52904c7250c4d481e4f389c6a29b11fc250c52309411a8e23c86a30b2e1232290c1872299144e29085130c4d10fe022843ea40b0e2c1e34d3f8e1e1b0469f41a7830e069a69fc72f0ce2270c4f589ac834f1abc0d3443f83423d048f68f5b030a002c7948187034e1abc35a8f551eae21a490287f10fd634fc0f08f17117237f4160843f1b620acc7a75205a3da3d6c0d08f411eae21a40058f290f52061470652038d6a48060c381a6a3ff24244608949078d47f623f84a0a3d701b42ed51e991121e128efc6cd0e1546d639782cb236727844e241a1830e011412d81a09e4f019c0e649e193da24624e5cf591de602a43c548e58392072c00c867d04790f2e3698f54848b1ae40d1c187034506160c283cb070e061c1228f3511ca3cbc4f08f5b0656272a4f0c1872365272e77b804901ca06a433b83089197061c793469d81ca4712122c69d1e5e09148e7469d848e3c8c0c283cb075f0e348e743ad9196272a122c24501ca47a477b4245830a0f2c1c3818723d5071e4f588fc830b061c0c181851e463cbc34e8f3513c2067c1228f4106460c9477b8f5b01ca47143fc822d045e0e8c1d783ad038d278679a81851e5e060c7918187236a3bdc02480e5035219dc35c83091eb60e741928f408d3b060c791824713c10f2e1e581870d3a1ad412f81a28d3b0f2c0c391df079647b47ad89e1048e3c8c7ab869d00163ca40c386770d5e3d543d4825b1e820c6419888691e5e3bdc8b39149138647c4460890923b947ee0c3804d0d76069a8f6c1870d72477e02281a687970f2c7978f35061a473c4725191a3be23f28a7cf41136b054477b48c5918a24024a5c9130ce2232c4da48e5830e0c441898ef71eb6012435c81a88b43120403485470daa12ca1e5c00b1e52061c4728ef7009203948f6914f035219dc35786b50d7245241848f551eae3d6c3d485a1079609948f88239232202a47a782751de50f2e0e982cb122e246446088c31212252c8fb8f23073a3d0443483caa3ef1c4411145a191ca3bdc0c3804923da06a433b86b91eb60394184800b1e5216847a083991e9e)) (q (ReplayFast.packedGroup 6 0x1e1c92c81d10a520b7c02780c502b610ba432c00b1e0a05fc432494f80163c140bf8f4f0716088448689e711ea065435082591ead06fe79a800b1e0a09547a083210f923c5c07482411e4606340bf81d303e23d5436992591e9e10f41c58221121a24244f389eb11ea25240df83c9007209647a98f5708fe1ab443492190d211f261208f231e6a002c78281d7129e1f24779809704fa01646bf832706520c8477b8f5b1e821fe48d64d7f80b209f40bf8d7f036619943358195248248b26bfc17f11fa23fc4f589ed11e2242c0ca86672459253e0058f0503ae05fc7a7833f04aa3d04190924713d623c4432c1951afe064c3508f5b005a3d5a3e4cf3500163c140eb81ab01d209047918865129e3d643e482551e6a002c782817f1e823c7419082591eae1a840ca88f313da24e492d47c9853e1f224a7cf3500163c140eb817f0e2609fc3639221036227ac47f88f113da242c1128003037e0c8412a8f4090cb0a7c93181ab01d2002c432894f1eb21f263e4821724ad253e79a800b1e0a075c1208f2302fe1c4c13f922113d623c44a78c8b08a60da47a0819504ae1a847ab494f9e6a0db41b88dac90cb3d7493183391e6a002c78281d7031a117c934836d22a649b41c383991e822194070c0e11eb521966bf886511ee0f244e9894ea4db0394935c18d060549a679a845f16bd498e16f846524c5499e5d28ba324cb229c5d352639e6a002c7828f410642075c5c952618d9a1e1292dc37f1e6947fe0bf869b032a46c61bf88f313da24e2074cf3500163c1412c82551eae3d048ff8f1703ae03a419c800b1e0a05fc3508f350642065447a89e7129a46c41c391daa3631a148d8522d812e09f411251b180163c140bf86a11e6a0c840ca88f313da24e40c6845306fa46c48a940e984823c8c38691ff1e2e3cd40058f0503ae05fc12c8f570d4209547a08321032a23c44f592211eb223f4484922d1e9e23d44f3894d0d0a0634750925b05be0b4c8ed8387061610bc218802101d2039c8b08166a3b73cd4229800b1e0a0c841e351618d0a063421291db22c1497e21b877701b1488613f9220a4b7002c782817f1e6a3d04350832103ae065447b89d311c61c34342818d24b60e1c185925d81be039417452218d8e4882174c00b1e0a3bdc01a8f3506420ba292dc00b1e0a05fc79a8f410d420c840eb819511e227ac47e8909245a3d3c47a89e7129a088c91a827f1eb2495c7ae8f1d10ce0f2292bc7d108d20bba916c33f245947fe79a800b1e0a09547a0832104b23d5c350870d0cfa0904791817f24ae066c0ca800303a649647a7843d071647fc1135259831a0a641a981caa4af09547a0870d00163c140bf88f113d6242492b8227070e495292bc8f313da24e479a800b1e0a09547a083210cfa063404b8ef300ce0a6c0e681d103a60ce41a98f4f087a0dfa92ac70d00163c140bf8227044a0e2c1328f4f06a647720dfcf3500163c140bf819b03261a6c0eb8f55037e3c5a929c6370b5149462fb87091091493e41d8f54a49b05fc0eb82890361492e0058f0505220a4c78b8f4f03ae4832924c2411e4548ee054923aa48f23f4484922ca297002c782817f229608847ac809705463bca922c66b036d490e05180b88807057c2015241901e23c291fc18d0ff20c1a91ec18d0ffa0c1a4b4c99f12d148ee14a8238a44b1cfc33986b10f0a3d6c4449224a4731aa439f5237838e23c291ac00b1e0a05fc13282a11b1e088a919c5170a4a189a918c1db1e2d48be02c81b6a45b09ec1c58223044219ac00481b6a4571b3c3485229848208ea4dec791137934fe3c88d3ea44f12b4015522590ca3d72911c78702b614a406251f390ea10c28eec18d0cfa1a140e891db80360c2a8ebcf591e9e452e389914aa39f23cc4f082ca909b0634132884d236b006401081d10cfe0c2a426c265031a46d40e8801b00ce0c2c779868504d621328dac2650cfa1b5c11e8f5904da3c8a8d6c0e5031a002c782817f22920c2419c8387073a06bc7918df191fe468411044a180163c1401a89b4805b1ac40058f05005a00e401a8f531dee11fc2d184a09aff05fc352832f032926f6387872e9197242447e8223044219ac00481b2918723d44f388c1929a0f1a426c23d1e452116126823a8a43075c79a44c98bd6176a21fcf2903d23cd21d7c6ab0e15087e3e0870a837f1b4c0c4800b1e0a05fc74f8ea10336064c34986a10d4a1a9c0e98f571eb63d4c3fc847f0d221cdc385883709920d5c03581ce835301b40e7419d8db6176a0c2c04b230503863fc91488017002c794843f03a603847918183043e080479a8f55035206140ce8f4108a206fc7a7838b23ba2424460891705961ea48eb41bf80163ca421f821f1e6a06747a08451030a06a41008f5501c23c8c0c181d3030e097c7ab87110f521a548da82cb10d2245c7ad88c11212476c8ee8f2f070e0d4c3fc8304833b096c0d4418583520384791800b239e47c479783af0a420384791800b1e5209a47a7843f043e473c0df826b1de609940c2819d1be210443e1c09f01a50676290843f043e473c0df81c1001603848f88f231e5209ac77982691e9e06a40ce819f030a061c2038aed04b6027c3e1918a8a43002c794845b1e6906a60708f23030e230c0d4425d908a171442641a9887e087c79a800b1e5206a47a7844501c2) (q (ReplayFast.packedGroup 6 0x271c47889eb12120384006817f09fe1ccc39888670f1e3d7423488111de6025c112826505d90a361be80e1001a3cd40058f0502fe0e1c1d183991e463d04190886511e223d44f589e71212271c91a828d1eae1a843888227012a025c779830309fe1ccc39888670f1e3d7423482ec851b03841d18f2300163c141cc8f41070e3cd4190837d10ca23c44f58909246a0e941d3800d02fe3a7c7509233051a088404a809706063bca1bec0e11e6a002c78281d703e23c5c1be8f54851b3a8474f80e1074e0e9491983a31e460e64006818d04ca0a3400c809f07033bcc142827d1eb23c5c36b835303a10a361328f4106060a3477943039e6a02e4007804301a6102c8a9812907010a361428f590f8e1d12070c28d1e6a002c782830301c20c841e88f4086af0994148914b1e45038614680e1060610ec1c38f4f001a3cd40c6800b1e0a3a841e8813f1e820f1c4a689e711ea100c0eb81f11e2e3d541ab83cb1de605bc0af8cbc81c30c0c146871b03a610ec1c380e1080623d41e889e711823d02070cf35031a002c0708f048e370c0c006871b1e6a06340058f0501c2349238dcf35031a002c7828e9f1d42075c0f88f171eaa1b4c0e581cf05ba006c036806b060e19dc3fd870b0a2717dc2ed443d8d4e1a847a98f570096144c8c1440380163c140bf8865032612847a040e1864e0ca40708ef68607002c7828f4f001a3cd42238d75064e0c848a7428d9e9e003479a818d00163a8422a830303a6100c10b871b1e8210f443288f113d623f41468d93157a0e2c791924b13ca08d46b691dd0032004405483f506ae461c661428d88aa074c0c6886511ea279c4a68f35087a002c2018217001a0a347ab869d240a3c8a146c45503a6219447a89e7129a0a34791838b23b50a3617282d90016100c10b8f55001a06344f282350e4647740548f5906723bcc3c8828d1add1c6e22a83031e9e100c7aa800d1e6a074c0058f05235a35cc7ae844923fe35d41f782d91acd1a7638e89e48807074c22a800d1e6a06340058f05040a3c5c19f893d126e100c7a0869d1eba112492d469d801a46b2201c18d001a24f479a833f08aa002c782817f10ca23c44f588fd248e06c479186c7241a3d64391823686070c0c7a7800d1e6a06340058f0502fe1a740eb81f112923c5c7aa8f2307963bcc14080970e363d0421e838b18f208841b9890b13da2544201471b9e6a002c78281f11eaa003474f8ea11b5a3d5c3ec86a90e821d14342871b0e32190478a86268eab1a143a0469d860611547a7800d0d3a3c8c3aa8f4118d605448a947558716349a34ec00d1e6a06343aa924b0d391d560c6800d236e0c0c22a800b1e0a23fc4f689af18d6454c07282e906123d6c34287f30ffa1fec35282371552002c782817f1d420a4414a82971e2e3d642a686c71a76225c33887551a8125260068f35031a002c78281d703e23c5c7aa86d31291486636b8ef323af019c0e84303831a04a407283032373043c8b451ad88d60f5a49bc17f126e24ec4f589d311fa23dc0d881af0cca00040cc4dad80163c1422a800d1e6a06340bf81d303ae3c5c36983cb1de625247918711012e0a04112890d13ce23d48dc89b492930a4411a801903991a76051823488ab3cd400584551e09003612a800c88ab0c9c1948ef705d23d6a1bec18d06a61b4c102829903950036006924885d3063434e40e98e264882006cf411e6a002c7828321001a3c5c0eb886511e627b449c80e9023a114c1c2400d9e6a002c7828f41064206340bf800d05d207c47aa86d3079649647798f4f012e0a0421e838b044224244f58949079209647ab886710d23d7441d8f5a85d33cd40058f05064203a408e886511e223cc4f589ed121224e4174837d05320a748eb437d831a002c782817f08aa072c00d80670cfe1b5c1858ef31eb20e1c04b8713050a08a2006cf3500163c147a0832102fe074c169886511e227ac484837d0dae00344a7cf591de61f263898285012e08921bec0e9023a3d040e98f3500163c14190886511e627b449c82e911e227ac46c890905c20b4c16f818d02fe3a840e8801b009e019c0368ef3012e0df47a787c9050a3d649358387044e1c3438887850f0e3d5c444854b1eba13cc6d647c9812e002c782817f044208941c3870d0e2610bc9118f5886fb025c1ec8281129d0ba679a800b1e0a0c8419c835306fa10f47a741bf801a0742074c18d0f923c5c0748067053606fc1208f231e6a002c78282551e820c8443288f513ce253400681d106a63d3c21e9204801b019c22a81bf1e6a002c782832110ca23dc4e988e311e227ac484867f0d02070436b8f590e2649740c6800b1e0a05fc1858387044e0254006802b00860ba222ac1bf1e6a002c782832110ca23c44f58909031a07340e486d706a6475a1e5c29b0da6081479341bf9e6a06340058f0503a607c41e581cc81d31f2478b80e904823c8c0c68ea11de606fc1328281050a3d3c7ac83530dae49640e881d305be0b84102801b00da1e143c38f550a96222427984551e820e6418144559e6a3d7422a8dad1eae219c3d28e6a9b5b3cd40058f050642219447a89e7129a115491283cc837f090479180970f923c5c0748f35031a002c782817f04aa3d0419081bf129e0a641a9886511e227ac48488d9044a08843888713070e3d5c7ac87c70dae) (ReplayFast.packedGroup 6 0x3bcc1c78097045224344f38923037f06fc17d402d805a3d5c12b82231eb1095e0748f4f04ca0034797800b1e0a05fc14b829d05463c8c78b8ef304ae0d1402c890d118a06da111c02d1eae03a47a78265001a3cbc0058f05044627b4479890b04ae3c8c1488f171e6a0034797800b1e0a0c3c0eb840284af05fc1c791f6849703a47a78265001a3cbc19d924b08923c8c1c78404844700b47ab80e91e9e09944e782231eba21dc3c9875c8447493c4dc802d1eae1e440058f05073a1b9a016c0e91e9e09940068f2f00163c140bf802d0d620a347aa82231e82095c1ab8f23071e0e6478b829b1de6025c114890d13ce23d4125839d83e23cd2125c00d1e5e002c782817f04950e660748f4f001a3cbc1468f55005a088c7a0826500163c140bf834503b606c447e89eb11e2092e125819886af03a47a78265001a3cbc0058f0502fe0a5414882970e3a3bcc78b8f590e8201641a281db0f1e1f742748f5d120221dc4f389d10eb90a3601682751e82088e0068f2f00163c1418a80e91e9e0e24132817f033623c44f588fd1212088c1ab8f231e2e0a541a2922f1de509d612b87d90d621d0438c87451d3e3a840a79232844f06dc004822881d303a40058f05044e0a642908f16844f03a4005843f1e0903a60068f2f00163c140bf80e91e2e0a9415982b11e463d6477987c9121a279c47a822681d303a413a8f4081d30034797800b1e0a0c540744275801a3cbc0058f0501d2092e18d89b481d3092c791800b1e0a100c6bf88f11de627ac15b80e91eb1092e0068f2f055a3d64363921111fa27ac478800d1e5e002c7828227880606fe1878f3481c3092c1eb400d80163c140bf8f35001a3ca40f480e108aa0a3447889eb11fa06fc78b822704ea3d3c1cc8f230556483c779439984ea3d3c11381bf1e2e038422a828d11e227ac79a800b1e0a003479481e901d235fc90f4275844e09940df8f1701c2115414688f113d6242447e8f3500163c140068f2903d205fc19f920d036206bc791866b2429089e79a800b1e0a003479481e9037e0844113919d01c21154694422784ea3bcc0df8f1701c2115414688f113d6273447e8f3500163c140068f2903d206340bf82270152467c7a7823d0f1645443868f5904e61b1c1ce81b10eba10ec19c91f284eb06fc78b80e108aa0a3447889eb11fa3cd40058f05001a3ca40f4818d02fe09c46bf80591e4606cc3638f5901461e2a0dfc0e108aa0a3447989ed137223c44f58909001a3ca40c6800b1e0a05fc75082751e9e0d4c42683a723ba0e041cc823d1de63c8c04b87c9044a3d64333866b0e221b5c7ab81d1039606fc036821b0f0e1aa42a584f30e7d0e9e13a8f4f01c2115414688f113d624240058f0502fe0a9415982b1129e3c8a1ccc06706fa086c0e442759e6a002c782800d1e5207a4070827506722134222845507320a321d2c71d0146211213acf35001a3ca422280e108aa002c78281e923620a32113cf35001a3ca422282270146038422a8f3500163c140068f2903d206343c5823d0e3a09d21cec0e108aa3cd40058f05001a3ca40f4818d0152467c3c58275a2a2473c146426993c223ca113c0e1001a3ca40c6827704ea272a070cf3500163c140068f29070e03847a7844504d23c8c1ce8f410642230c11343a1867e1b1c926437d8da6475a134cf35001a3ca40708f4f088a002c78281e904d20df47a08227073323cc4f6891905910df60708f4f001a3ca4134800b1e0a3cd4222838703d205fc74f8ea107420e7c1be828d11e223cc4f589ed121224648fb82cb1eae1e3c919874886fb0034794800b1e0a3cd40f4817f1d3e3a8419383291dee3d6c250837d032e23c44f5890923ee088c7ab870d24660984358874686fb002c7828e9f1d4210f2146cf3500163c140068f2903d2100a113cf3500163c140068f2903d20c8443240e1870e3cd40058f05001a3ca40f4817f07460e641d383a51e463d04190886511e227ac48480e11eb209b4389822281c33cd40058f05001a3ca40f48f4106423c8c43288f113d605fc07082650566232c78b40e19e6a002c7828f41064200347948f2308a207a443288f513ce25341e488f313da26e447889eb12123a7c75080e10e1a199c33587111eae06fc9199224837f3cd40058f05001a3ca40f4878f0f821b9c7aa40e1801a002c7828f23031a05fc1138223012e46748f89218801b03840c6800d051a0c0c79181bf1e8211941eb43038146470a0dfc37d051a115443288f113d6242407081bf0542363c1e341bf86063d5c1be828d08aa219447989ed127223c44f580e1031a0f3438d8f590e26488478b835300ce06fa38dc09f051a11541be80e1001a002c38b87c705d60bb421d925b06721c6c06984190f0a1b5c36682168e37063400d830b0cee1d021e6c3031eae0df4146845510ca23c44f5890901c200340c6800b1e0a05fc7508ef3012e35fc78b835324aa1f247ac86d70f8e07443c3801b00da0c2c2a586770a2e1d0a1c0c18d23690c0e1be828d08aa219447889eb121203840c6800b1e0a05fc38883c70606006404a809f070208921e3c00b1e0a05fc132829f044a025c7794303801a0c0c1be828d08aa219447a89e7129a3cd405c804322a604a42298c7f18f631a41e6872d05ca3212181c71100163c14350837d051a115443288f513ce)))) (q (q (ReplayFast.packedGroup 6 0x21bc38188011091131609681290bb201bc42486df098947ce1958333200147c626785daa3a3192c8e8457b8c9617dc45b857a92cb481c4b251e993f225e64d48978a3b726344fc51d7835a415a2bdc57b0cc5474631c85750cb90e9e1d3846292df27a44b751cf80e22ed24fec9ff0c8e27f443d51cb90aa191c1f9881f10f54726414884a8353194421581a88b3716242cd51c38c96197a8dbc84b0da2176a8dac825108d46c635486908447193c11151ad8b1203b42ce4aa989522aa24c6c9a913193c6e32585f50cbd3c267af8f0903b63c6a4bdc9ff12f5469e1638bbe91fb062c47e519d87fa452a137c07104dd460e47689d8a2bb210c4e584028b4b162c2d249dd93be27728a9c8270de2210a19dc4250c9e0cea8a8c6510675453e328915ca29706b41a850d38e36255a7aec651022e05140b74f5b85ba11ba7acc4f30c4d0d7e26685da86bb0d742ec835e9eaf0f0c4374f5381f6043c2f7812c9e53184430983b4894319442504223883e088a791c54101b13c5e09a8ef29e2b162c8e54f0d8bf204b2779c34f12630e54498894193e62502750c85111813a7e01d80b8925f27fc49748c38c7e230a714c7791b5937c604f802a932327fc4c885bc9b5b20ac41786909b27162c8e4495d92be25726c7ca0512ff277c4bf4d7f8ca210948ae4d759052043c8b483cd0bb6136c07c8063011908ce8c482329247191c20089229adf101c1e8846c9adb04e44854d418bc6159c32b4d3b8b1e189a119c41b076a0edc18082329a531b4c3854d27814200aa692c0c700551d2632585f30e91330e414884698ff1944205915c98f7162c9294c6b865e3ffa634c34f126727a449948e793d2239a55ec82710461a421d3c3a713f92aa63b8854893e3193c20c88910c4a05a24f2c64f083245524f0c85910ae1a424e5c58f10ae1ffa4dac2852135269e327885b084a225a2d4c58b0b51169624785a493131aa43a049518b1616924a7c9a9134d2536327842d0ee622524a4c115012712b42ed40918122003c04944038df6100a10fc6cd0d52087a49ec7790efa1a4249cc853078221ba49bc2f5217924d63b2876b0d2124962fd812c92471d4443e492186da0d3a487c131013e01743ee490b8ca2104408b8168879b17ec1e649098c760562481c95f12690e661e28398920317dc381884a8cdb192c2f9866c91fb1c7411c48f5934223b64ff89fc9197191c40f83e710f5230e07d81589183191c40f83ff10f508ce119869090cb1804437484d8e061fba422c3ef21a5204640f83e708a91f7607c80f500551d2631d865e8e8712a4273471b93e627c234bc98910de27a44fa466f85ea0cda336c63b1176197a334c2f5072914862fd843c89d327a44c444a1883a045c8ae44558c8e214444f839910f611464f889f3140110fe42d88250c9e22cc2068890887b042c09644059c5227c2201c8250c9e1bc434888590eca223a1e6c10f02590f262c5881522fa1a421e3c9a911d90e9e4ff8954873b043c41883608733227c1abc85110dd0cee085915c85fb192c78642fb8bda211a146c14302d1065e01c819684eb17ac31f85a684af13ec8b8424b81460aa48d3422980ea23f44f588ce844f1c8c3c2422390b606a64188890833b1a5c373419183121b6c0d440e9904e0672070c6890cfa01840e64005800a3ca40748f4f08963cd40028f2904ca0034797800b1e0a0c3c0f482c904d2100a016c6650cce1d72002c0e91e9e09940068f2f00163c140bf802d1eb60c7435287f501c20e3c791829505220a5c7798f171eb201641a286c7036e23f447f89eb13da23c449082fd000a14840cc40e1801a3cbc0168f5b0fea002c782831d01d23d3c132817f01c23c8c0c88f170536088c7798097045224344f3892304ae0bea0c8c0e11e460034797802d1eb61fd40058f05063a03a47a7826502fe0d1417d892513a6240c48781911de60a8c7ac87130d8e089a0c8c09700b2491411440e1801a3cbc0168f5b0fea002c782831d01d23d3c132817f052a0a4414b8ef31e2e3d641a280590d8e0bec8e881b6805b002c78280e1005a1a4c350869b1eae3d543ec8191037f090c8f4419181c200b40748f4f04ca0034797800b1e0a3c8c1c781bf1de60a6c78b824b068a24344f38190849703a47a7800d1e5e0e3c0058f0501c200b434d8f550d423d5c132914b04ea3d020c8c6690cca05fc48089230362064417d41bf81d23d3c0068f2f1e460e3c0df8f5900163c14070802d0d363d54132817f012e08a4486890b1076279c4f68f351eba24044a88877049506fe070802d0cca03a47a78265001a3cbc0058f0502fe0a5c14e82a31e463c5c779838f068a016404b81b7235208a2070c0e91e9e09940068f2f00163c140bf866b04463c5c1a280e11eb20a5c1518f231de60e3c02c80971be206da070c00d1e5e03a47a7870d0e261c3c7918f5704861ac40df838707123d043a082dd01c106fe132800b1e0a05fc1118f170cd6003479780e91e9e0d143898f23052a3bcc02c81b711fe27b4490866f037d088e148829d1b1e3c8a016c0e91e9e0034797802d0446095e19d8f34844703a47a78265001a3cbc0058f0502fe088c7ac8297053a0a8c7918f171de60e3c02c8097045224344f389010a4206ba111c66d01d23d3c132800d1e5e002c782817f0d8e3c5c148829b1e46) (q (ReplayFast.packedGroup 6 0x4c5a98ec77b0eee1a4298dc6b30939050e0a180c902cd4c663a7885111da4b5443e80bb07b205b298bc63b23854c562cc927d0a1d25e64bc8a06a627214c4cc5311820e3a8440f899314054c3e35b8498928f0e544a389faa61b22c48da530b821a0232984c85b112d4c1e2548548a60b043c0985193855e464a972c07d021a4b92981c04709354c062fd920725f94bfe2529248a5fb17ec97dc705109549de31585dd0ac2121c93b52f98e0a097297bc0c7019a00aa4afc06712bd4bd6320917902b145b62b6916ca5e722bc978c82510954bbe412888ea5db0c043ff52eb903e49ca974c7010d214b9e2439138a5cb17ec09752e38d7647f2970c10b22e54b7e2ec8130a5bb25fc4d252db821604c296cc6050a1949060869240a5af12a42c152d591da25ec428874f10f216dc29a52d380c2084a968c5d50aa14b3e21581688a2b162c31385a7008e145494b52cd808e1272965d1db10d54b264ba850ea58f191c082881f132e281c43c52c58a5e363c43c52c3819e45ca960c09f01714afe2ec8168a57b15c494552bb822e45ca95cc05d22e54ade31980ef1016167295ac04101154ace2f5881509222542958c0bb02dd4abe384870109394ab602e808aa5571094954c85b11214a9e5018105132523ae4bf88ea8127019404952a58a3e02e28d6c80123594a8e3a8887ca543214443c529f89ca4a762ea884aa497109c925529b8c0a21e294cc231076d4a5e05080b89afb17a46be52958d224a4e27c87670a914a4642f91c4a51f1c3c34a86e90e624a364d789b88a8b45f42a284fca51712a42a55289816200aa943c04109354a16358874089eb13d431352838be622dc33141138232044a32dc5f3116e196a940c9870b3149fe243859b0a0e49f64bb898aa4f714d493ccd8f10f949de2cd86ef1346195a93ac111005549ce428887aa4e3059c0a28430a4df1adc24e4f2f9e5e0c3c005526989e61522931c4a50a69497e3a98534a4bb17cc92dc63b0cb949668a3826905a1495e2768530a4ab1a6c8a35253822203aa927d17d0f0d4936356849ca49706e41b2524989da14ba916c04b093948a641481d0a3ef1d441fe887ea3e706e41ae519d90a2248a8cbc8291091461e25484dea30300f402085a6a2f704648b0c0630bb5457e24a8950a2b31ac435988431de3175426f4d7d8c6e196a089c11300552aa6283852f12f625ca262c5fb09890f2640983c893ff10ac8b049f3856e497a4f6c651230d04ce0c5813293d7207c8ce4403915e100a4f4c64d22f5279e022918093bf0da48ac4331866247ca4ebc5711551065e3538196929319444a4469d83121a72472c18b11c926f634a89bc8607090418149d3831648a24e6c181245927160ef91969383079c77849b3830647da4d4c18b1af906be0c081ae92bf06248af41b3830206ca0dbc181036d06c60c081b0844b060c112422183060882244c4790911122e23c848a891b11e4246419582fe06520cdc17f033514c632285308b3b16242ce45998b12166232bc6430cad21ee323887a82c319240b0487d8c8e21f243cc64710f1220632388808a6f191429b45358c8a14d2297c6450a5d14ce3228532833305fc0cc419382fe064a4a3c95f128d24b64af892c932f26a44cb4971935225c2469c9e711a5266e4f6899a92c727b44b148f393da23ca4d7c9ed138925de4ef8976932727a44c9492993d224a24cac9f3132925d64f98974933327fc4cc493f93fe24fa48ac9ff1229254e4a989d6933f254c4e0496b92a625aa477c99f11dd23764cf88dc91ab267c46a493b93a624ea471c9d311c519c64f58670935b27ac4e648d993d62362338c9ad0ce126764d98670933726bc338460b933a182a4ccc9990c1526564cd860a8b7b26542de4993932616f24cbc9970b7906d60c081b49a83190c6a045a58bd618f42d2524782724916085816890ff191c43f523b8bf64722146c651051909d62c582748d4700dc351437d83120df23e4c1830f9147160c5923a9e4f0624793424b8316092a8b9c65122e5467e0c5919ea31f06348e2516f8316463a8b5c64f22dd233632688cc9e0b06348b5478b83161e2a24cc47f0931127e23f849e8fff163c3ff40eb8b2203aa0d2c1870349073e0c481ce83a306240e84235831608d2330c64b0cc11976325865c8cb7192c32d41cd831207320e5c189039507260c481c88b57162c2d545a78b16169a27ec48309f9126e23f849a893b11fc24e454b8c9a152a331c64b0cc512ce24084b2847b062c11e4237831608da11dc18b047508e60c582388a9b19342a645498c9a15222a7c64d0a9d15463268550912f193c44b488f8c9e223a449c64f1125002e0058f049e5f00347974309831a0c22185c18d06150c1e0c68306860b06341825149831a45220b6c65102d9059e328816682d319440b448918c9e224244ac64f112947462f891d09ebb10747ae49cb9056272a1d2c18b07490f2e0c483caa2ff08fc8bf51638ca2458a920c02b0fba0424095465f8c9617c432f523591321d22917c64b0be6197a912c5f70e062122911c139022e109c0b7c65102dd45563289154a44312ac2ed521f8aca1cb48a152198e06210a90ac145084205ae328816aa41f193c907521180760222907c11708564552906c1170bb5481e2ec812ca40b193425485daa3ff226443a8851117e) (ReplayFast.packedGroup 6 0x754758547d807a0232a37c6d328dd51ee03081cca8f301840e4547780c251d636981cc9c97178c72554718ca251c4a39c3ed07ce0f8467454718c9e1944a388e1707be33c2a38c64f0ca20f6c1f28cfea8df073400f8690a8db0ffc1f98cf2a8d7193c3288dbb19a60fe46e65439854e50e2a34c0552899519e1f88e3ca8cb1b5c0e6546392320b3274ac8ad114622a474a54618c9e19441f583e907ba33faa2fc055036951063268651013e5102a2ec7130449516e34d879d0d824f340ca54598f3a515e36086e8a8ab0164145944ca8a701840154cb59a5a34dc1fc8cb4a8a31b34326864f0e2e1f043c1544f824a01caa26c6c70365512e04b936ca89302a43c5544780ea234c48d544583661ba4a21c99f120d510602e80d4a87f2dc4a1ecba302e62d4aa1dc6d71e4d50e632686510152019c06e54378bf6212a1a6c323064e406a1a5c34d0b760d2aa1ac5f70bf6023aa19c031228d50c603680670a95471638e824323894db6389826d059a4db4112542d80b250b2a17c2af047150b63628fa784e20b348f781b292d71994335873091af01d44b588d6862f0c5c7d3832d1fe50c5e18b83151f2950ae3ac887ca85312942ad8530a84f1d4c2af8532a84b17d40964ff981a23d727d6c5d9111e224436b82b306b6074273ecfad1f6e400c18d90b29ceb059423a4e739cea39cc2ad8e7c9f5b50947d683271ff1509618783111f3539c62b2855f0ace39c273ac5570ac239d2a11c7170e7d487e453921ea8431db42578548a83f135c3568041093d24ae2ef892aa83b1aa43588842a837178c2ad8656a833178ca0bc62f0cad34fe34a8d3ea66b215499a54158abe1d3c2d688790b5e16dc32b92dd0a5d16b65028a0712fe253c29785ad0cad504e2f1856713f95046051823ca81f010435684d70939500612481a29e6f03ec2d34f079e6e40147f081e31e0d3cde79b81d703de3c6279bcf3703b2410a787c9dd13493bfe77f81ed03c207e477e4eff9dfe07cc0ed8f0e9dff500477f540d8e464d4aa05c7710afe1fc2a04c54b0f0d2cde072830a9667076c0f08fea965706b45c74b2796522ccc5958565164d2cce2b3856116652ca65a08b290aba2cda55dcab715720bd455d540798222d740b98b7aa80b0c747eb4237852e08daa01c655208108de3918236a803079c7ec53ff841247027d7d3ff1f5e3ff41958f929f5f0ca41938faea7ff42e47d383331fe5068e35a81a292bf1b5c4af53fd8c6e17a48e153fb96d615945b15291828a0ed41d8929102d54fe64498895105e27829fbc62d0cad4fd631685650cad4fce31685610cad4fc606780c900554fbe2bf93ed8fe215043f453eb809201342d34d818c7e25426bccd810e5a35e29f4c63f262937c69dd9155027203f408a8df102d54f9e302852ea7cb05b431185d70aa125e6276874f0a1a25e443c53d7860a1ff43fd88909a4b4eec9eb9155027205ac07e81151a49184e3088613076d4f8e2eb81150a964f8627d802aa7bf17ac27353dd8086011c2d353db8d5208528c2d3bb02da05ac08a9184a7b336b444a53d78c7e45549dd81390b8e04540b585a7013e011c0155383808a4e0a9eac85310dd4f4e04f80d6a7a32784714c8911c52224a9e7c3d108e54f3637493cb933e23ea9e4c1390c8205629e3c55f13f94f1642a89fca787188429353c1828a05aa9dfc5c70bae13929ded147246e06ca9ddc141022205a29dcc81f069d4ede18c834ea76b4c8424452538282494a9d9c11118fd4ec609c8158a75f1ba403a93ad91aa26fa9d5c5410b054ea62768532a74f08ac1d853a58c42224a0a3c147060d4e8e63f9275822a49d24f8c5c50b8e27c295fc6130c22106495f93a1883222429cfc03b25594e763b987e88af318e42bc539b90a61cb4438539981a205aa09dc13b09fa189a9cbc13b24d523ae05e88eb02c14e5609d8158a62b04fc1e88158925718c42439314866f16744958336a72724ac33753918d72231a9c7c011004203fa9c6c87f11ea195a9c5c4d90996176a367c6d10d9e176a9c4c62b0b394e1e318850d24fa16729bac2f517fd060e0c1819698d74dd49c38c6b21914e1e18c831d20394dd6817937522514e162b289fd93fa195a9c1c6b504be231a9c0c6510c9e10e29bfc4870b35476e8ed8356a6fb1fe48a4537b876a45bc1d85379812e09ac11046618ae619829bbc24d11f94dd618a90daa6e710249b8c22b076d08be1178690a6df010c07f490392062822495c98d125515e62bc86608cdf0f0c3374c69903e31a4501536da3422462249c087021e45da13ac49301fa09d29b5c3ad0e614da63b98894a69320a49a449fd93fa26828e7d1cf171d4d9e2fb870309bd4d961808816a6c700440455361881e11ba9afc5f3198549fe2ef927ea6bb1c6c437535b8ea221fa9acc0a900554d5e3848586a6ab1c8c1548238a42f1c7490b48eb91d614d29a9c0a304714d463ba856d0a994d3e0309210a69b120c313534b8ee645aa9a4c8b912014d1e16e9345881211ba9a1c7710a914d064058f56a67f105c3c08894a67b1b344f0533b8bb205ba99cc84b10b2215c99bc6cd0d561a4299ac3f725454cce4f0888ea6631ac4997c7170d214cb645991b49eaf214c7ab532b90621dec992532990b60ed2993c70910954c9620989e111214c8e0f5908ea64325ac47d531f8bea))) (q (ReplayFast.packedGroup 6 0x1422aabc56116c14b4e969821aaaab0f54236555382264812aa8c82d0d1a19fc45a93248e6f1cdc34852d3a5a6022aa05d40b0fd1553e2b08bf6aa9b2de40b98b5aaa2b15c4a8a40e3827245540b5809f01c54b5e27292d709c5552e42889fcaa93080caa3c06101194a062b084872502195aaa2c54d0aa212a42c34eed8c9e216c77683b6aa870b542375541848e03ca2d5c8e10b5554fe2b08c30aa1f17bca874ee387f24f12752cea51dc5523607d9535230204aa70bc3e507be385aa39d473291a33faa9ec46321a621b2a9dc75327514dc6007801101a54dbe1638b52a5b30b1c5c749db93b2276c476897510f617fe2ff92d8a19b03dc07e802aa0eb4dbc0ac50618846216c1c5c13f07a64dc21c4c38920ea43341c690fc87130e2c837838920c10e2e1c7838b218554e6240858d0bb504ee0108591027554de60f92b717c154d679b85ef24de543a920c5c7248154ce08480eaaa6316fc2e6812ca40f1714903552f831a06241b1552d8b96163ca95c30906c554a687e90f70a0643e2847d08f08a6116c84f508fa11e115c87544418882114c223845b21211106220908508ae4372220c44b0882420aa46c3df2919549e27384e10d5a47f2a88c63f0bde5442a92c05d2a4700ec046552182ea2e2aa8fcb852a3b05d4626551b97d605d45bb55198aca15646225517940225041ca407b8b1218c44ca407980f2000403d55158eea4c1a551c74f10fe363c9d44a95826a4c4a466c0cb11992a4e5498a9500552a865508aa30055544e086807f0255544679b950f0d6e4f7424e4231846208ac05c550f81f6364aa86c421229d20ae418882b060d15be2f8856f0cb9542e08b842722a954263a785590f754dfe318937e81c70454071802aa91b0f6c1f08cf0a8df2d440ba8b68a8db0624a37545b83da516aa16c1e1285950564509414a73718d49cd52d591364b522a2c60f0a8945663549158a8d70f9ca364dc188023702739d48d28d539c67388e72a3ef207c8fb55078222059a1a6c32b06994dce1e79372a33b226c8ce54f78c9e53daa67c62b299d127e35b849e8c132144304534f84064d3aa46c26529193eb60358faca7ff00fc9ff535f91764d7a986c5f326194b3e08b92cea56f178495b49d78c9e275a0cbc17f032d1a76121869c8607062c18155058ff61a1433f87870ffa225aa81c10b18fd532e2f494caa84b043ca1253e78e9e4f9c43e53e18a9e153425893e0aa0335042b389a513ba1efaa7fc82f1056278449a88928993162c26454fd8ab6129429754fb8c4e15160558544955313b455454f9828a059aa7bc58d090217ec41285daa9eb2154a0a50f387824e6a816c8b908ed2b368168acd064a0cbc8034acda1ca448c194901695872b0c566502da1e640b41909122a9e70bd47d7469790161a5c2ce4d818bda3602561cac30e5a2b2a7f1cf370d1619e440b49798ab225e279bc63f1e6d3c262f4863712a13bfe77f8f0903ce07cc7f154f1904a22cca1b54ef90c2189a89fc6870cf21cfc05b8740a27b17ec99650a5a27a42943cb913ea0b73ebc7dd830f1f3940ae3c285509ebf08240d24f2b94b205cc50a4f198ea61d3c5704eff9ebe416c0ec902a938b3bfc79589c51fc207ac78c54ed88fe12042fc84e4a77f4efc8bb54eb85aa4d82a74c2e50e0a08621d4c3a90c4d4dde9bb8472a9cf504413154e585ca11daa71c2e308ed536641894d89e6f17bc79b54d7890612049a14f2b9dfe3cac7f681d920714d9e23f848126cd476610591d8967b535c59e54e18bda537e31f85a6a9bb17b42d354d7914e535aa6dc5fb0b1a120441494d9821e176aa6bca650d21431608585daa01320a444a4ffb9ff64314804831521cd4316187830d203142de1b581ad20753fee7fd90b706424312a6ac8c705be480259eca590d212cd6589848716292cbe59a8b2f090e2cf24e9c0a313a5534e45792eea9a3508c39f8719111d533e2ee8656a59718cc965859ca99b15c48c354cb8c6e169a99cc1b908360d9224fc5a3093d182644f88ca8727108c9544391872618241c852e98df24ba2439c5f311622094986889526722242436c86d0bfe21caa64cbb9017a2eaaa17c0a90e4650baa63c89908ed53160b98b549b0b0ffc1fc8d84a6ef028c9bb840907493a6e74d8ebaa987003c00c80b8a29b011c359914c8edf1dbc3b48690a98310d40dc8362a97f05cc5b754bd982e0fc46024ea582be3a9256ecadd15be1a42a5dc0a326ed52e60c6818b07711ffe3ff86909f4f01647d349c183022702a5bc061011152d69e586e6a967028c11a54b182ee3182a57c6d3039552b638288bea9571abc106803f034952461039490a95326b44db54a791aa23e2a52c52d11b2030274bce97114a3a42a51c52d188d3a6e74d81eb1d51528636b81cea93f103c236549d8da6073aa4dc06100ba0ae2a4cc0af005552561ef8c16a8e3193c3289471292a51b4a4bd4671a195256a38864f0ca233ac710949387f2384aa48c6d300c2073aa47c711044952363288cdb291a10041fb8cf2a91b193c3288d0d07ea38f2a45d1a30f91522636b81caa8c3019c0e44cdba8c2336aa43cde7113a226c6ef54858e1e1cc26e0c3ed07fe36da66dc64f0ca2336c6e083ed19a1336e327865107be0f8466d54838a5a4592a40c8ab113e378a6e6cdc7113a3732a3fcea91d76) (q (ReplayFast.packedGroup 6 0x461e2b49186ace3207c45289fc9faf3f5c87a8327205d4d6e2c5935aacdf4814aad935b8b1e205a98ac3eb26b537c609c840b27660f4498a8df120e959b64188896acd714d429985b7253559a61118831047a1c94447566790fe363c29b566590b6223ab31c4bf0911088604b8220acc30e8c3c55565849255927ddd26b060a006c33f81d09f673ecc7dd832f1f2951de2fd810f23720f34414923b19860ba4107947706c5597e2f988b12385597641288af25f9596e319880b0d2f1a5c2d784548e4f1c9c11c5659826211b403082030399595e2f988b1262d587e6e588a71b9154ee08788292a5d544e37f86f713c13a3ea8988a511563a3aa89ce61113a398a73dce7b113a22ac728515f902a17b48af54738ab254ea70bce1728e543ce45490f28a8b188c2a251598bee45629c4c5dd2711541e2ee961ea5db20b4976537f8bbe4dfa739c5f92a25336e66d8e72a3bb0504a834fb98e4e3ee21c0c353054a0e8c1c091dd04794b2631892c89aeb17ec6ba45158c7e145298cc89b2631504e4509412a7c704449f153118c8e4c42992c831264953d645094f4a1e718d48795595904a22ccaca52d1a5a22252b2ac7f9102d4a762e1929caca70814177565188364ce41b281c3011939ee72788a51cf53cd61bb836d1c3d3cbe7978f34ac9f108c984564d8ee6534ab25c6b9102d54063719500ac9318bc2ee8696ac8f005c34856458dee212ab21c6b1102d5906435832510e158fe4288870ac7b16442c78306ac770fa41f68db2a7cf21fc2db93e6ac7322bc8da5637915e088ab1ac6f10d2158ceb198e6f114e39b2b19c8a1113a39aab18c89d1949383eb188e11114e383ab18c8a1113a3832b17c37313d547fe8ba82a32685267648085f723fd201e38184e29007200c403899cac5b1004a1555c7803e009424080d30a951bf62ab95c6838b106c0e282328de71bf43794e1387ea384a379c6f30d214d362c6934cac57187c8bd5625ac4a3062b14c55b183956363ed958cac4f043ca6056258ace308ab11c62f06ad5886279854cac3f18ac2cc4f598c9a3d6224bc4970b4d4d462799350ac3b147c28b8548ac37235c24441c5838a0aeab0cc96313714d0e2798569260d34ee34891891a75416641884131129408e279856d26853d567aa902303b24162693c5cd021a349ab0bc4af0bb50ece1d98160aad318b4ab4561581f604a24e5c9cb12694b7e2e292de8f731b7c3dc5299a3a64a6401554ff8802371aa5cd4ff1121519e09f94b89c0f524ca338e20893f012c24f4db587ca36d2701ce0324ee381ab09c953120d58462d3926f0b51012602491c09c2f0fb470b560f83be51a278ad0cd1e2958360c6818b0761582e0249560ac131844448560780ce073a8a5c10707f6452ab02c6b30d622542b01c891111e1dcc21756018c661a5aaffc41308e9497e252925eab7318ccadc535da6ba2802afec05d005557ee0188198abf331446198487187d57de5ec82c518b55306a608360ab8b19e40154db587d236d296cd5c51345469e8d392d9174957d605084fcabe7019c06955bb8a0e56ec43552ff8aaa4bfaaf8c1b9106210a41b255ef96ae0b145b555ed827e230aaf5c48f1e6d57a61628462abcf0b145f655e58ad6197224ac4951e11578e05b83d6abc3254c47d55df96c215745b252578aae495aaeec2ef20c20bc2a49c3ff2925576e1e08bdeabb30f4c0ac498b890e389a284c985131623b44bb850910f5575e1239242abab20c420f9308aba71acc24c55d18c6a24e2a46c63f0bde5232ae7c4eb1329573639384fcab97420c1209062ab931cb45e0534b88464d2a63dc5e918f5571e2db9248a44f120491355c58e3621b2ae1c5e927ba560aae0c83108524da2adfc0af022556f6418888eab7712144008f08ab7303bc34b55b790a2214c71e407b89da01eaadac3ed07ca38b2ad9c3ed07d2378aad8c3e907ca36e209ec78b1f7204f431355afab5e38dc1f68e44ab5f0f7c1fc8e68865b43a4196900a862f0c5c80090af06363ecaad6c9471ead56ae07481ceaaff19ccabf54ef8d161a1c24194eeab53120c27d87dcab4f08441be821aab4b04f430f810f2a5e54e48bd87dca0571a042408687090640aaad1c47108ee0b7421c55a1801e02e2acfc5510f9e152aacec09f2b2d14263028508ab37043c1b2559984a24ffaacbc05d01a5565620b9368ab270d941ae882d0611564607d8f370252021c0209534a5c70134971558f81da4c52ac6c7c5111d182e4c9860aab1719d433b8860ab130394184558789621602ac2c1c9039601ac07455838bd231ec93794caa49b134c8c0849ca0cb0e348324fb9815a08f2287c4ad0991142e28585fd0a1d04860908fb889a31344926558185be11daabfc67d0e7d527e16a949ea9c722f4a71557d8b8a171c1b0557b8fee2182abcc4ad01021392a5ed4bd07f20ffc5f94ef980ba0222090c121024a3be2abbc1211f8d55d60e18364aae7090492155718d6e011c8fe556f90a62144722556d84b21d122e0c5c10c4d55ae33b86850e7d3ee67dc811f1e712a5664883c3193519263248a94aad313b42ab87590b5a21faab3c55727ed559635a88c6aac708b41db55618d724802aafd55f07f210046de555f9c8a0fd46f145ab9e2a16aaaaec63f0c4d556e32684a9099122d620988b508e555664d1860512ea) (ReplayFast.packedGroup 6 0x313c62185730cb50d7e607813f0c763144b2b8c53113e252c5c283ed14a6293c1af8bfd1d42041c40f8a03141224cc4ae8171232a2d9c6278be9078a0da42318351069e0afc16381ab05e62eec5d0822b07a60ee448480af10ba217c3ee92e900fa08621afcc0f12962e141af9681021e5c121afcc0f083620a42f9863b12962e14b2b8c5307da192c5d081710cba2d9c08783cd23722fa41b280f906ea070c0468ec506bd294613384629297252c6078a5109422ff2528c5f314a231447ab83c517d13d5eb2b8c5307ce314444f92eb141225745018933103e252c6078f5716ce04141b8834f08c60bcc1628bd31776108411583d307613d5eb2b8c5307ce314444f92eb141225744a58c0f021654345f48bd306d257a24a5c94b18a1294662788b7262d293603681cc9297595c629889f0b72045c1f085f30e9222dc627894b1402281438d897f21e630e431d91730cba542c8e880bb0aa615ac5e98c2d18861d44931494b90aa21f499a874f17a6488c6214809840e02323abc40310ae534a2dccbfd07b616e4629881f25d6280c499875716ce0414b86475797fa0f6c2dc8c5325d628144bf8a010e36250409b83c110a64c7c92d88b70aa6313c8798c3923a215ac6168c430e9e12942978607072a0bd45f445b9acae04de626817716ce2fa45fe8c4d05ea18bc45583db0782214c5268a512d0a3d5c1328c53103e4bac408951f1402280c40288090216250438d893322e60e541c8887122b602ec0688607026e1c442dc8c43044a599c3ab894aad0b0e1c21d8f570862491ca8f532594a6293ca7888b3227a1aacb428bfd264a19fc40b5685ad2a2e1421f8c0f227a3144b428c4f2e2a5c6e3368c4cad0b0ce4a78913d0d5610fc60785fb14a6293c412864f2cba100caca86f117d24d6c5d096e90ff25a145e957158c5e0fc409a8801114e2fa4ad6c85305ea0f0cad64f57ae323134a8f8139248e0cec96783d9085a303c5fe8bd317d231441b482f5077e20944558f57189e59745d082c1035a5c542314f578c5e22ac1b482f5077e0b14231895512ae256c497871b129e0d2c7ab8d41035a2004616925117415c66458931eae2f06b4b8ac955125e0d2a92dc5f524b55c465fe8bd307c622943298c5125d628244ae8a010e365c3c627862f10ea10ec5298a4f2a3e04e4923810b0bf610c45f483c507320da42318801057e0b045d08bbb0e0a0f4c21e8131109203e407a805d1046209c01583072d3608b40cf918aae1f3144b878bfd07ce31345fe88a525d628244ae8a010e36547c0bb8b6702165c44a868bd3058a2fa4b89c3c506d2118ab88cc0f21e62eec05b8c38ae1f10ec43a878f117e314462688a51052547c0bb950b09422d9c5e98c0f2cf64cd41e0880114021c6cb11441d883a491ab86d15b17d15c2e08b9154876b10841da5709821a01fc8bb5707a63e5c160b88b66ae0705dc5b3533ba676225aa10c56d22da4a4ca1087390d215c0631b91812b055bfe354825cadfb045c0b456fb8596246c4629454adf308e4204823aa43b48744e656f780c2136c048947d124a043ca4856f5904a2252b79c889056e1e221adc6d30e1617dc41c96e9081e0d6c8f581ccade30a9c3698f26ac6758cc7328e691136399ab77c50309761222b76c5f50cc55bae4558da2add306440e7806b0bb55b9e2968bd0a4e349c421b56e58d8e07547d356e38032004404656e180320044044419b8d42066c478880f0e222732b6fc79729095b7632a8c209f831e54a424037806e00d401c8fc0806f3e5c01b9010adb73be402e924701a95b663528333006a0662a53c033294e01d2b6bc0970f92030446e8910adab1a6c0cc56d3920e244cb68c1b300120892b67c62502dd5b3644f963ead971dc46d69332ad9317e4913802b00fe1382330c8bd0cc14e6620a93989b1f363ca1556c78dde03b49c453e791da25ec3a7966b02be4f9ab62c05d27a5488e0689222a61704b49858128a49b543c79b86b701f618fc2f78129249a0bf29f4c0fb27d12a8e2ac8aa2ad87140cb60cc1b170205d461d56bf96aa05c45b956bdad7a0c9c18d90baad7b3ef41878fb0ad77546c5f056b9976605dc5de52d7ad564b5c2c3537598224dd45f556b7a8de2d7ab5acf4b097e4432b59c4ab09c95ac6012801701715abe011801501715ab635b92ccad5717dc2f98586ad5313e42a856a797ae0b1c5e556a58036008406b56a3a4d649b4073812aace71024b3956a187865922a53d4a7032d5a7e8fd92010d5e1392b4ec0a904795a6e10d821300c20742b4cc9f92d2f253ca67569582162792571cae515c64bdc6d455c5830e57149005693807e069ab48c0a904695a3e3fc8304ad1b04d408383f102c15a2e34a86c509821e9c37456898d322704b23c48929f7258c47f50c7a9f64cea0a0c09f011200acacb81412a6542e6392823a9ffb591c7fe90c7064242e2b23d64720360c3c8745647861a0c5480554d5830e591ca6a56878ca204e49a6568586d606b417a903aad0751dc21c568190524ce2b35c97b11da59aa960c1392582059a37ec8ed12f61d6437e8878acff17cc331567d8a92153425880d2acf717ec42354dda9ba205ab3cc05904e206cab3bcfe9200a07847ed4f959f2a0c7c8055675827205aa1a8c81f06a11dbe16b876f0fd159ce16a83cf08d9562e3fb958b102d))))) (q (q (q (ReplayFast.packedGroup 6 0x209445892aaae375c6c4aa522f917648bab90c6cf0e155c7e20b85fb24c55c7645283eb2ad15c6e476942aae2b1c8427e57118bee212ab87c6ad10855c362fb920486bf18b42ab835ea48349040984cb987ee1d6442a888089cf17dc2734cb78a821e221faccb707ea0fdc65c4cb7996e10046a65707974a2ea444d8ba6ae0b176c2678130ac132094b04965e86bb06340c4835cada3228444d8d5cacc71a64b31491f828a216c21283b6901b1b1c389827f2da11fd61c687f50632088448f880cae07071c40788e90cd62732b76c5cf0b86175c2e486cf041e133c3854fdfa0da413c13e8f86831f063c7ef81e71ea9063e0c781f31ea946468c881b2ad0b1d5c3f35683a24e41cc13f9056912f10b406888970c4218942a885d702dd5a0617d94ad10915966610889d184d57ee41485fb2476211c3559654abeb021c8bb52c3821a4b0aaf2c5830b4a1612aecc5df2a2d008e00e802301ad56b62c78308aac70fc4ad65555821e0d94098812d00c251f2a8ec10b02cd545e0769600a9b304d4ad6545f826a469e40595ac9b6b469c5d94ce9885a491a668c13f2bb102ae05580d6999f36d46688ce907ba333a668c3db07c63342a12c64f29b1504e08691609b6b0f7c6da538babea189a9afc6a52bf536de0c4818b0571334e6dd8cd307e236da693c1091a4d4cb68be853b09f94c963f282ec9b3f1d443ac8d9ea54722dc98f51578cda2eca289c70b1052144a89cd13922ae443c3c89110a273444c88d87a722414096875901d03ae415a7f9c7cd0ead3ece1e18dae83c707bc0f18fdc866341340eb9012865b3ecc198832c865f0cbc7f9502186323ff2629cc5306260ca47fa4c53a0020c748574c518056474cab14c4d882620c41ce8f0511211d9e3b39306985b50dc355913c983f151c06c4bfd8bf64c9a5ddc7cb0ead2e16018945f246e451a5b3cb67204a1a7c8104b678d4e1a8489c4a5384e61d7a527c10b29f126764bd88ed249221e62db887886b720a41b040e38086038a180c6392bc904de5f48c43189a04dc60f835b087e314c4ce83008b7320a4203810f06c217ec661923b0d564d92180c5b916ce17ec5298a4f060204b4094810900be00ec01580af17750c0609b8c1f0b722d9c1ad83d10bf62e142038829021e35bc1b0836506022f4cb2c82d517752f4e33986d31743205c4244b85826e307c2dc8b6706b60f44a818b85087e314c5fe881f07fe31449758a03126630b4238840917a6452c5d095811775452e1b5914a985b2ff409b8c1f06b610fc62985b916ce3144a818b8507fe310c626862f10a2207c5298a4f1172313ca098c2d17765c2405787dc8c27102c23845b9988631342dc835b027e047409b8c1f14a6293c0b98b85081637c40b493b30c26028c08a802b01662eea8a8c20528e93d6e228939a91d712944754f1b882a3d6a761c41508d916b620293f686b704dc60f85ad22a2313c761932518a63c6c62688a125462f4c2dc835aa54704dc60f840f17760b5409b9555183d3c6e2fd810f1052192c9af88bb284a3c6cb76943723720ba4306938b0d561b3c1b182070e153b0e2d68137183e2d9c6b6866d1d862e12931c8b3112a4cb4448884b0efa1aac4f05151826e307c2d688b9121e16b409b8c1f22a235b45c25151826e307c45c85ad105245445b3810f2cf650dc97e86f10df6205c3fc8363181f073403091b8921f103c16e84748b5b16b4607890f1709303e2d68bfd17d204dc60f971b181e0fc409a8c0f026e307c9928c5310aa498c4ce8c38a4c7303c1e18c508b5b16b45c28b6722a3310c761c1731899310e09b866d183d16b65fe8b67020a2fa41b68c0f05ea04dc60f85ad18a60fcc40f834f1266280c8e5899d2e352946b529074933b227462845ad827204dc60f89e5022222cc95f85ad20e90d6e5f48c0f121e2e141fa8c510786214c09a8265026e307c99285fb0cda314c626862f18722ff4087835b140215d4627899d14a2440a1adc8290786214c4a0871b072a0d5c179831d062620041b08363200243ac7608ec31092080435788b906b530e617a95172395243e5298a4f021645cc2fd890f12492946b418476933b04dc45c8c1e8b7304dc60f85ad87aa2eea2bac85125450e465008a0314122504499895d072229441a5435f8eb213b42d6942a826f31441af8c39181e04dc626857518a618bc4558175170a045c8b9817716ce0f042dc8bd307d65c3c62788510876294c5278829079a46e407c80f500ba00ac0648c4328562804503871b129e2674a0d8c2c987316e42ba8c5306be313421d951f02ee12845b391512e22042c93845b986be547c1af8c4d18a222ac0bb8b670216542ca8685b9181d252e0d48625259d15d62ba8b8518a20d7c6268139259e04dc607833b2e05196e2db85368aeb54741afc35f1132252cb838b848a7306e415c435f98a20d7cb2b8c5286bf0d7c1e0894b170a0f7c1c3864b087621d42dc85f3105218ec0b8865d232a2d9c2a98c4f23720f345f495a501ea12cc5d082c706ea118c4aa895727ce1c6c62190f30ad630e2259c10f2c4e124c03e83090cfe163c3fe85db0c4e14e4259435f8c763144b2b8c5310a2227c4a58b8507da17cc1af8bd30cb628144bf89dd1eae313c16287510cba154c3dd872d187215d42b58c2d188602f49314f578c76465232dc9232856) (ReplayFast.packedGroup 6 0x32ec5468a8f197e2eec1b981ad28053626b3e8c849b0f202c6bdc0ef256e0db49c94d778bda212a6b5d04303da40d255dcabb177935a62ef859c998f078c7894cc5867206b41b582f52e8e40ea55dcac511562ecc453843f143e33145648ab32cba2e3c0138189031a22646268ab7157642dc55c4cc5904a2264b3d880111562ecc61696950bf653c421f8ac7082636941ec965d2e9a24042018bbb171e5d1c122874b0ee2204c3fc8535197e33046638cbd198a156c85945359ad635c46b48d891b0e362c05e84a50ab614d473e96c712f935ce37793889ad735dc6b58d971ae636540d6836b0ab641026bbc655026a041c8598d671af623ac6bb50b385ea0dac8594da5914e2efa563c8252dea4cf44484ac5ae962b1445388ab1766105c41295950bf62b245659262958b5d2c44c8ac5158e36943b9974d904a1d5ca1b4da5958e2b146d28bb32e3f2094b8f574b977a229c4558bb32b2a2ecc20b8899190a2b24565882524c627c4b3e5749a06e3dd413e905eae8f193ca4495852e8b187497757438b22162c30f9074ae830acca44573f821645cca92812aae7b2ef45e1889d17815cde1e89346ae6310546924ef385ea04d41e18ef2926324c41a5416b82da05ac2ec862527415cbe2b89306add731dc0838c60a58304e496096c98086056249bc3db126d3c5e40f810707ca0efc42a8da785ea3c5a6d2d6c91b4a22b46d356c991525baab3ecda302e6332ab35c6a90f821d029d6c051097e01d49d686eca9ef09f402c88e9017e237448254ad8e2e1f1c94240a782c6029cb3e80d89b9337246ef88ab1bc934be69a8d2f115634c2268c51b09a1519635692cca88b1e9c26081fb0dd901de14e9464805f048c0178076a8871b14374944311d14ce64d6875ea64317bc4a8529fa40e50da93dc03b013e5494151915d268602e2928c9bf0dd5464635780f2a2bb0a7cb6d4f5f83b61b1402c94449c23134c6f7808a9a5308146944e0da63e161a702c6c52321380e01f8f5e9c03010498d4df9ac321bb26f9c10f267137bea9a849a9b630a6caf94d838bee4a7a5f4c5f710524c9a245c6a709162bde990819695d7129432d4ae98076022a572d41328f92b8e93a85da875f20a42fd923b075e211a4d5c83106c91d4eb97828f17d5196e3ac927a851f1d4c5f1865b19d22f144d5865b19d25cc4085917300460a3a4d5c65b122b042ca7b428f8a4203ec5f485210cb6483c19d8ae915c6360c076810b22e602ec92383d90bba18ac5f08bdf17ba26ac2a9855f0aae2fb45f28ae5090a166c4c2898f122a24bc4ae8aeb051e2e4a575d65d0cb526ae32d920f0a422f7419d8bdf15d22f8457180ed021645cc05d924707b2533c4d186ef2712200441289ab24a22e4a4d5c9ab12ba26844978915051f0b040d6836f08c60a3c1c6834a8cb7196c5f84ae98cb6042c4f28bf095c7196c3a99731021645cc9238af713ca1054700970927a521fe04993d28cb728943a98be30cb622745f7465b90fe2b8c573862b0bba360c92383d917c235b4a818bdd17be207c42a956913fa154c32d4ae38a4203d407c810b22e628a497b8bc490ff360c3a988a515c6154c2ab8be315ce17743158a250cb728a4573852101ea03e4076810b22e602ec92383d925ee2f145f2875915ca12142cd898512f623b443e887f0c0a196a571c8a51b06148407a80f9021645cc05d924715ce533c4d0966b0eb22b8c5e24ae78a4203ec09b4ae3914a533c4d088ed08760f64a85842115c62b9c8e58ae895cf18ac2ee887515d64bdc42a8ae69b075cc45f34ae581ea03e405896c88ea75cc45f384b5248e1d4c572841915ef2fbc4558be095e320948ae4ae595ca2bc46fe88a51c212bc644e88ab1bfd2b9692385fb1c1e226429080f9021645cc6b6841502620174a3e94e525fa1c1417283d5104e09749c8969a8ea7148407d973701da042c8b980bb248e0f64a0d89a112f623b4a1486050ea6279420a8ae51c2250ac6d84ae59ada37e470180b71b051d4e08591730176148407d9737283626844bd94290c0a12942ad853513461c6c37788ed0bc6491c1ec86510ea62bc457b8af325d6536c5724af18bc6148407d97372836268c377871b021645cc05d89a112f612942ad8535285218143a984b501ea03e4076924707b22bac6f78af1100216746f98e049bdf042c8b9924707b2148407c80f50bc6156c07d97370176506c4d0897b285218144d186ef0e36129429a875315d623b42508e0d1bfa3844b388dee9c1b128492383d917e237e6975942b1b512bae132950b25ee2b8c57a967115d52bc629080f92e5e042c8b99247086217ec41491b9108e212402e94ad01191d4e29080fb2e6e03b4b98810b22e60cec67494f715e237cc4008023021653dc67487529be716744378df9078237ca3a9cbc50e961d4c5f685fb104a5cf2578c74b1b622bc470287530bf620949c48e0d10025cf6457875710855cde3159736ae775b140955739abc64f22b9bc62f1c095cd607d85ef08795cc65148a252e615cce06492c30fba1482b98c10b22e64b0c06487dd12495cbe512810b22e617d4098805d087a027c51487dc8283017401d8140ae5b20a41b154fda8361d644d0897b11da4a6e94d94fcae5722c4954c82525515ca60a28626ae4f4f2c37653a5904a4aaa968d3a525a15c9615f846cae47)) (q (ReplayFast.packedGroup 6 0x29dc076893913be24b44fd4531a9ea21941c38a4b0d0e1a2c58188530c5e21845968a8907c204e4b43863f0c8229fc53e85dd0aae13b41af95672ce227f453989a114f216dc213897b0a612cb659685fb0ca2042ca9c88190c5e0f0453583e108aa202c1474b2d88fe3cdc09b4b03a9ea19444328b4f150e536c58191cb140e253c5258b3b0abe2cb462d4b3b88fe533c79b8b3aa9eb22ac43294e3122a2a1aa71c8a514d521960bb8865246a2962596ca4b0ab6154c9b38b2c90cb2194958c17114352196432868b070e1a1c43096870c7605dc52c45318a62045c9584f3590aa1d3c43e486582e221940bb9657153900162c280049bcf11fc24186410a4d2536412894c90cb595c4328de710a605dc9af8aee929b22bc4a64de7acae53d2432cf350e9221946f34f3590ca22c46f3c177167121962f694e32a1222c41c380290d1620942f68de70616193c23f843b0906163407681391b0218fc3138801109e22144328af31e6a2c0ca86c2f507b642c2a84c64f104a17b46f394e301da17b423f84830b1a4c5c09c8d810c7e189c400884f10ca53d60bb8b4490cb21940bb8afe90cb0f040bb837107b62bbc33782f5124e24a449f89f510ca0e52a71c47f29bd531642d934d8c9618ec09f934ca37b20a48de535f8bc20f14adc52c98bda20a4a9c505ba5922802805cfaf20b60c4418d900aa37b192c2f99538a10f0834b49507da48e45cc20a80d69f6711fc79b4fa59052379e32881172a71377607683cc9bb7187430b85da9bab1c3c350872f237a50ca3b1cde307ba39123b0c7610cd61d8a6dfc3df1c8d1cde39d87369b670a6c7934daba3ea26226d4c32926bd323e35c9654990f08fc7014c738a3637ba303d087212a0c34191907d2b123e922bcc40b0822105420c83d918e63ecc2bc8dab1b661d4c6d494c5190d15e66398fb30c5e15e42058411082a10641ec8607180236fc6f3889d20864bac6478a012e6a1c6c9a08dda8c0f104420a8607178d2b5e31796992681181e205841517920f6420c841518e63ecc45394e316ae042c8b997350c5e214c1e185fb124a03b407c80f525b6592402e8ddd15b22b5c0158c390192181ca7a8dd4a9c7102c20a8bc9082a10641ec904317b53ece1ec8c73083210543368de30af2377c44d84111b72207c9398a010e36102c6de8bab016e374c7d9939aa573207caa54c73882a2f6245ec25323b11986ab088428af331cc45e8579082a18ec98b86610b8e45cc95c9403813e56849e952b987aa538a639d403082a2f642058411082a10641ec8bc717b62f2463994c516ad359e405938898e7227445c8c7329ca104420a810b0bf604c42908477007a51e41718d67257234ac8e090249acf0f0c6b34c7398e6102c20a8bc898e710545ec841108321054639950582a2148295cc5fb021604c444e91cb14021c6cb11880104ba4be438192b928f931ce63983d9178e2f6ca62c89d20862f12639c3d518e5500e20a8bd4a7273c0c0ef8fdca6f74dec11c8685060d4cf6a828306a663411c7dd90baa5ff0fcc821c81f2086472a94cc3fd2ad14a56502897f25fd485690a80d11771498e8bd91810111492e0eb9088a16f519c94c50b390524bea821c9031243041417a89208b7322e42dc50418c82563a81dc5ed1b253bce15182ec9dd7156439688512d9a1d3c4ce89ee9cfb042ca864e758e5a13b43a7899d12e614326d2c65f176935ee06892148cbf35ec336865e9b2b0a8c15096748cbf17c431d865d0aa615bc32f91d11766023c5e08bb72b922ee431a88b1178621443a7899d13b227bca8484572d99362691b94329af715ec5df4d69822e20a49254cc988564022662c487176d33069f59390811f48d40474cbb8baa208c94a4c85976e15845da4c8189b6161a63ec1071de51026204847498f318cc6b44acb821e0d8c20382e8921f043c098890f28f52b260868130958b209c378884a9583103ca3d4abf904e208c3f893310fdd023e047973c9577103c23a4ab5820a58ba559c2dd082a11d2547c92f22b52a3633f883314e30c241b04a6fa98a2dca475d1bd032d023e0478bc08a6b1aac563426f8066598a11ac41908e1023e44c8825177a229c4558bb3011e08d4137853527421064b7a87cd0d9a2b2456589e10d5627c48da4535951a2a3c7f98cca84df2ecc4128899109627c45b94235977a2aeca62408f977a22ac5d9843f104a2aec44c808f04ba212c40085ed13e211d420994c518c2330465f8cc91af632f2047cbbd11562ecc453882515762b1444c88eb107e14d45388a6f046a2ad400e8189002a062c5648ab3151a24043828419157e023c1378b8e956b1aac41f843f11322b1c20c8cbb1996330465f870508062e3c65e87f9198908d621f88250c9e226400f8025002e2b2c55a8a8f2a7208d44808705083239d4560808f171e01c47754a7197662264aff4a6f977a2b1455d88eb02e614d208dc01f0052046ca9c45358d5620044558bb3087e229c412889914e229bc6428403158e1d5c5dd89010e0a204c3fc955107b210643a594890ee22e3c122853518c123ae5de88ab176610fc4538abb158a22648da85f713e211d41ec84131b1236545388a6f18e631e463096eb18fa1d5c09a874b0ee232042ad88ea9b2b2b145de88ab1766226455d84750826229c8da89f11b121c14a578b8f02e6) (q (ReplayFast.packedGroup 6 0x29f6211972a94e72994535897908fe3cdc5148a4b90ca04da4bcc1711429037606e897915c2292c0b88a7294972b7c23f8f3715b22b3c432c63310c925e60aa8ad3298a2bca06ec01f0d02074401285a701ba0f9421d8a4b0d1600a405e8979061610bc7bd8f67067a3dfa4bcca4b017a0f9421d8af3298a007c34081d1004a169c06e8af314961a1c3c6843715263e447b38f1904e609fc0d6934d169a3ddc7b88ab105c245ba432c3c514f9169e2d38a5910ca17cc7d28155149628d45178a652e4629ac4bc8f5714bd25e64bc8a47016e287a4bcc72d0c6a22a440f885112f121964328af38b4e2962553c5570c5a16bc2db865725ba4922541c9a1299d169e54185a69513209445796648dfb17dc27245a795e6055451a8a471512297c2d3843f14d622e452585570ca611fc50d8f2b14ca0f4479b889d10a24d1c09b94cf14461bf44d045a7947a2bcc2d34a899496291c0aa8a3514ca2a84535843f147a055451a8a890b4d2a8631684ed10a25052541ca6515e62a0c2d38a3c950718bc5798a1b154e194c525843f14d622744288a83145e101c55089a111da58b45118f2b021e536c30c8481105217ec6ed9373143d2a86535801f004a2bcc06a8a1b14961a1c340941b02e6290450a8aa129b61e0c52f874f1d492a0e44e862f08fe3a84503894f02e6506c50a8a4115423cdc54194cf026d2bce5538a651513009400f8a890c5e292c012801f150e285451e85e5087e102c53593c107a2227405d80d715962a0c52f865725aa2682565c8b91e352a7e40f8a9e87272094457839288130b7445c8408954f055451a4aa18aee4d9a54fc74f25352a76a718b21113a2c9254dc825115e4aaa549c75907fa3e42544ca4f1cfa035a543c17714292a0e2af8a5e94ff17e4a12492d914624b253bc42b0352045cb674a71915e5702536c5f7264d0016aca800492430ad406b46079ada30021c6c5dd2501055653b838d14d622cc5368155142a009400f892114361064b7a84752cea365406b453185ea42d2233d00b1f5e0c4c18e8f94871b14c451e8467071a28bc6b68a1a871b0e342338a1b1446181c45c8ab28c0f181c53883f3103e179442a8a6d14961a1c345868f0d0219e452f8b3d14fe410c3178af294ff2cf49e34a7194da2962490c17314b1181e0aa8a14871b119c1c68a1a88cf29b40aa8f2a871b35b40aa8a1507ee292c517881f1972280c499892114510af620b954282ab29dc1c380290d1629c419c830b0bf611fc00b86870cf23cdc15e83d5118e205c89e8861071a2a1c233815529e628a2233c38700521a2c19c830b0ba2211c2338a2905ea3afa1c6c10b15050af615e8a7714e20ce42fd8387002e007c1c6913d0c0e22e438287032b46023496d460794e20af41c6838700521a2c19c830b0c0e421c51482f5065d181e343868114ee29b453882bd071a44f43c1838700521a2c19c830b0bf619e496d8a2905ea0cbca6a8607087211b2197cffd14fe0cbc62946079452007c01280d5002e1a2c33c88c72402080454082b90b0a09246f38b2714be181c86b879721a929fe7fe832518a50e3623f8fe2857b11fc79b868b0bf619e415e85d917410af63438a7729e21a045388a7f0f0611fc79b838700521a2c19c830b0bf6292c33c892515060af421c8861102e21242e88155071a2a1e1f883f3154d0e363438387004a08f452f8f1920ee433c1c690fe857b007c0128a7715060354492868729e21a045388a7f0f0611fc79b83390bf60e1c3458679150e218440b88490ba2055423682d505b208ec0e782bc82ab120c2c6814d02a92a1e23f8f370d1619e440b825d14ee11a400f8025150603542fd81310d0e53c43408a7114fe1e0c5368a4b150e2a042c2913f1bce2c9c52f90a514d61d3c85387a922812a1e234833908fe005c3438481004a1a0400f81cf011a0ae426f96f9016e160a541c025003e41f253fc47f1e6e1a2c33c88b914f7205c12e4a778a6228f2538c531147a17ec536838714961a1c2c68481004a1a0400f8a7714e228bca1294db10523e942078a7b01aa08f43c68a810b0a29fc594855b0abe30c2540c0870e1253b253fcee91d463adc78c828517ad29c61c38a7094f722e497e4a77870e29dc538ca71145d29e645996f494e31a2c014810f105229c253bca2f0d1600a4340801f021e20a420781cd2a55243e45c85fb10520f344878acb198529b629888658cda28f2298ca6510ca28542988a6d0c96536c5174a6d8a6229e4536813507be4c7c44c847f1e6e310c53b8a288a6314c452c4a798a62219453d865114f20e1c48a858d027229fc598864129dd29fe53c865129b6245457f8aef077e11fc79b8b39168e18c45a28a7d9016204253cc38714f129ee1c38a8114f317cc328858d0c7604e498b88b129dd29b62988a9d10ca29b49518029002e007c012864b29b62a4c1ed838715420f047d98a9b003e009400b8029154218cc54f8a930c9610ec525847f0d0e1634340863b2e322a9c3c1843329de1d3c408912f21fe165c0a68fce94ef18cc8d345318a62169a496c3e11e69169e0ba8a1a8a63219452594f50a62245454389150ca2169c53c81171f4a4b242fb8a7f14f6156c56b8a768b4f18bc48a85a714fe24b44d1871b268229da496d41b299e29ec2a9855f26ce2a0a2d3c47f0bda360431f88010b4e) (ReplayFast.packedGroup 6 0x421c6c8d00d06223ffa2d6c5650b5a4e6a3b3d60b0ecd09161228f129aeb17b46ba4d8b890203747e587710aa135d66268815108511d6209847520b135c61b6866e908b0bd44224405880a21aa6b4ca7d1985313635686ab12a126aea9d8b0088eb26ac626839d08ea039459d8128998b004c0464c79abce2f12373c6e729521d7255cc0e91bcd29f6355884a92df1ae44f04245848a413a4afc5e1066d0cb64249087065921ce4af90568ecf47ec35c94dc8cc709f414290528c731ad49ed44b3927e2552247cf2503ce425a122c1f31fb9070e2c895ac82d305a40e1810f2a7646f45e1842910e5070e2fd843b0386209453e88b11b4a1d9cb2f8663096a10b43088639111e580c3c0858083872f0c0b4c16910022f042fd887503862e3c7ab925b1b4a154c50e8a1f048a2ebc6b892e5025a04a40848083251249348528bb7125604da122c3391ad212cc1e641c39eae074c2fd81c301f63cdc926812d02520104247805f0119070e122843b03a60bc46da8da103a605a498f81c31b4a20ec6c586e306de4222122c43b03a60bc40b4896f175e070e6d284b5263e20ec1e691b9048a51f40e1933a92df2f04319843b03a60bc46da887502d22004047833906de0f9c975881114020ef43778da5096a31e407685fb2e7e242409f896e82d32f040b497192a1e2ae45e14ab7874e4baa4b7c433210905a60b48bc10c9617ec262971924b603e46d284b5156e043c41491b9109259446ba96f71ee105a66c88169098b0f345d741699b2205a45b983e525ca31ec9868bc1011e28745e18a1f026e4bac92d8a03124a3694094855312de04242ef8083098a4a246624d9182d24c345e084b31ae32f0c07d8ab9826e21945d644b39b4a2f042598ab781da023c6c8885101f6362c8af8d70896710ec0878829037237cc1b180e5237220a432585fb1ef618ec259925a82d34c349a68bc1021635a48b4807d0216249473e813902ce05a415b80c701a2037455b926d1b2e2ae43ee4d97878a10ec1eb836926e6365c8738d990e9e366a9b9c36907824d9e17a90ae956f042c09c8167156e034406e80c70fb94d3645b92f8836309cc0d8528789a64a1a9a0c279059946c60c5858f0b1a1c748d852ed83c24bb23c5c1cd00321e2a99bc58f0b1a4cda99dc21315fe2e3a3e7c5410f9e5bca997c6d705660742995c1ff28f506c636381b0a653244c4a9875ca64f09b4a2e531b92d227244df896b0dd14c56b0c86e8a4374a8c13981df24354c3e2e685bf02611f6e3ed873ea5db1b14b3c52dd8d36076c36286e8a5ab0b440bb8078a5931f2c9d552a384e6583a94dc6cd253540e625f9038a537163c2c686a9265d4a363e387170f0d4a0e171808ea503136ca91527f80a201d2925c96b0dcd492602c8287035d48be01d858d0b22027cafe45c18b7e1702915c6c728aa584c3af521791c2582c4a851eb8d8200c40f984c1279a451a8d5c5e12595469e2a480a70a8545be33986750f09457e2ef83c52c013ff62c5955c9f97007c01280d29f3b30a42b28c2e98a7175444685488a8719342e485430c4d0d368789117064a4512196c32d1f3a0d347cb83291f950cbe1978c531ff9408600d802101a50cbe810832e9f3b0cb41a68321064a3e728a0c6c7170944fe0cb8b2d22110eae4148825086d0ea61d583a89677080c59d512f905a48aa7ddc35305623eea856cbd5058a3152855c4b9169942a685490ab0f4a42b2854c7930f3242a286bc1452651126624c930f2e1d43562b99282a19f15e492350b5947a297c1628a22a14f1f64ab650a597822efc3968bb69243027c2a08067124141f634a86c1137a4a3437450778fa64eaa821c2852dad334e6678cd2a07300ccb444b4d80722d32815c40b279d05ae20c816a9e2f0da478b448b8072122a4d5c10f1355402e2f497008c270f443094fed8d3e5bba616c82518593f8e45c94e49fc3228c98a438d8c5a0e327b8c5911ee13a8e3538ea29fb7092490b4da983de36a27ecc7172cd51d9e458960889f313e43b34fcf855a598278cc4831e313ece81580dc8a8b186c2a24faf84a247627cac25f034502b605695cc8e4f02b43934f7f8c7a457a6dbd4d701b907166db81c49ef71864ad2413d8e4604f27bbd32b20b13bb6aef8b6a829305247764f718b9a54b27b3c63124fd3c66ae380dc9dd32274b114ebf8c664d0275bc6372b853a961f694929d4700e42464de7a702074403591ea95831b4c1038ac12921365641386d3286d35de339867f104e1be46b5cd77102d32e642e92ec988711348d54ba18d3600d49e68192969f190431f91fc969b1a9c9da81969677018403b4b39808e453429193df26352cc615a943a965b1a848a34b2984d6025ca474b27a00a079c7ed4b0386360c7c81744978c7a125a57fcb0315fe59dc0ee81e51fd92c0e5818d6b03d207c481c4b039fb63f640fb8fe095ff07540ed924a95e7155c6234ae18d0a19d440b4adfa7f62da256cc18b00220094054918495a7555c5b44acf8d4250ca558cba9174622745d34a93855e5122539c1172b2528d648c82ca8aeb22a41f58574912f1e0444b4883885a1e0406892d1112e220c99d49798bf64b6a2d3c58d29dd05564d385d91afd037606e85a714350376579863b01ba28f49178af281bb2bcc06e864b29b625e206eca2f02aa28d406e8af314e6)))) (q (q (ReplayFast.packedGroup 6 0x176aa96c3eb11460b148fb8369074d54ae5268362aa1b0f9c1f08bf2aa13187ca094a4d8bb603a45264e978d5a1c2a213c4272df93a5674a8e96a9eb20a408795fb06c13a5e74b88ab113e3a4a930d103088a43aa90bc55d242d08e611c80110349225e216816d27760374930416d885a225c06885d902d926d67ba89b520bd0eee2128145077534e619e8d38a9e732441b48c96a9db53b464b4d8b8906362aa77ca8714b153b61b78c70a9cb1eac84a493d8f02037449e54e393c24bbaa6bc80127a934f61b783691a790d16857903d068a437219fd08321220cfc81b4a8f858e2e8a30fc61f02cd16c617a89df066e249c2d885af151d5356ac2903e89670da425945358c9e48eca9d94db085214d496254c58bee210aa5cc5650f7552a631092eea927050c067802aa90b15649d4547783aa404aa2ec72d1d4551264a7923ca877114499a4947928e4e6aa12c4ab0f19276e4ed87baa67f209499f5415904a4faea0e94d0a533207c94c53dfaa8a160a9edc25d27a3208c40b43b3826a21541fc83b2a76f53c47f98476926b24d4a5c44b387b60efc17a84b308c54b1e45c835a896712cc1ca52c5905259ea1add23b0e0a17ec562835aa4bf10ac49a81a895770b7445c8abaa42f02f492f490f914247da1adc90f06b540a62a880dc9fab0fe409a8855242d0d361a6911721e20c8419190292c163f527f4c85b1fd1485e1e18c389fd30514328842525563fa48b54f1183b63c427f7c0ad07513a8e428881f020e0ffc4608a0114061c6c499886b10e259049db4603a58a180c963499d8e9e214431a872d09da26744b989ef2b7537c61fc8f348b574fac90b95610b5517266f883d1081658322a1c5f51fdd02ae03485c90c4e150c0554af795ee3a8a9e7c015003a17ec2fb808aa75f1944183926b2c7a1ff4b945063808a069a6a2cf4b203a07cc88f4c6fa0c609f47be4c6d98de0ddc1b48c6c98df35141b68c6ea75b329cb188ca0a6473a3c72e50f59aaa22746a74ff182a2364a679ccf321763ffc19490da99e733cc806831d21e93cee02a86c5275d3cb683882791edd3c2e01993ac91bf237c8068ff103ea3c2a46fc8df1e7607a479648df83de4c8a46dc8db11be46ec4a981990ccb1994333875ea4cb1204241854901b91916932955f19b20fdc690407b8c8a01ea9c8c27120612b06560836286b717ec661810f079a0ba41ad5265aabe33e2930d2f7230947ce08791f30372564c1b280e5240d49262b184870a1548f645093f4a35300fca55939104b93f5e38b87c124c13646b5e8d911f3d3ef641483649b2f021c384821a981f3f5c607832906563e7a607cfbd066640325cbc3f508d92e561fa8b8e91eb1b4c607446b904a5c42232c0e928f50fd616a82e305be0fd42358465080e1034336943f27d202dc5d28b91172a5c1c5d48137173a2e8c8fb85dd0aca23d49fb44658cda0b7c5cb846b05c62e941fa846905aa11945c9943f174646a421c8b9505ea420489e94f124ca432485d8d9706423ec4b058ffea3530b54880c46928ed42f64538ad69a9b4ff498f80fe88d711ac1fa84190822102c17182df1a9a5c1c5cb8ba9172a4bfc5a94d4d88d60fd420c8411081611942349735021645cc09c8651210224944bc80f901ea01740a980af0b4e09440158d37865e2a3633d868d102d11ae16f8b9287eb11ac1fa8a8d11320b5417182df016e2e945b88b91174e22eca1f8ba327d2250409b94cf134223b48ce8d3688d72a3423583f5277605142508d49848234aa6a1cba5173a1cb45d34d2b876248f41db4a7384f608848d4924892832e942b28b9c87eb0b7c5c98251151a0b5416f894111660fd45398d2a92832a3423582d505c60b7c69b8b911a862502696d0dd201e34b4194832722020ba47df4941974a2dc45cb8ba7026a467442a83c3140243748078941061e0e526a1d3bb14e649ac6968b9707862e9a69bc8b3175134b686e900f061e42f2546c3d508e129ce9dd811702da29cc5468f26996b209444843f587ea32d2695cd431a5634b41f98d369a87350c1fb83ef1a91350e6a183fd1a994ae62b292b8a79b229c6b250c78ce619f49ec49518c42222c2a8463d8c7a17b44a848818be619721d9c5490a961d2c05d83b311014206182968f0ff659ea817c3e72ce13fbe085812a9c270da4a864cf3861e0c4c8174cd3999e334c70983ef07f633ca709ce1319d53fa62e590c69fcf3fa47f39081061e3fba7f3c32906263f9a7f4d08d1fd20c7483c52198bee20944579218a78f0dd41608462a76b172c8be8abca7034ba412e522d9e1248b463d534d8e5a22a4436533bad6e4cec0bb8171170d4cee610817316f9435e21290d6a51f0abc02e854119a937463c894849a2b1e449474cd58152035a1f4c3e907d60fb466a43e99ba20fa468a52898d3607cc8a34e898e2609fc1124e779cee121c7444e839d06227c74052138c9e19343c451e58d125674917816322f946f67bd8dc71bbe22a46f047ff83163f3c3ff515f8fba04a2844c63d1eb142162f685da80cb019490944e18bee13827bdd61f115622b46f24df381ba1e1c9e887829bcf08045984db584d6479459445ad914e16b26d0c263011d12567848495092216026cdc85710b224f49ec4d998d8a487249ac85710b224d49ec493186d60bd41f781ad1261365e07681292d7a) (q (ReplayFast.packedGroup 6 0x220e59b8b688ec7181c11b81390c06045c0b38bd52756449c3a88c588c0710c488187630c8a180c6e34607846e181c441911715be252c6108cd397fe2ae61b890ea910720942c38edb2d56481409c888317aa2ae4b3a93ab2de92ae60b28ab8995f308460883dd17a92ae62c384a902723e3c0b389511f5a415c138827d213e25e618190728c0f04e44418edb1dbe491c08592e1258610ac0a185fb104a2ae490285db0b422f54970968303165a7434387dd087908de11b83af98aa160c88b9519187508de1d78d6d046a08dc88b8b3715bd08de11a83af046e181c7218e9319a632ba11bc23502724e646b68c59046e440c3018978846f15e43a891270a823e3c0b38115265e415c13e827120e6427c11b823f1be20fd259bcc1118b22ffc97f8bea92f336f41f98db88c8b391471683ef1bc50ebe6b6852112f249b43a990eb08ee43241878313203a44a4104960a86b70ebc1ad8644955b2df45e580bd183919167ab8645155a2b9676d8edf10f24cea556ce8d19f2341a43cc5fb105248ec1e691b921661c0c57246458c8a5704b2686110c4a215c0ac8b3726ea4322322cedb1dbe21e499d88252cba17ec962810f079a0ba4a95435b86b60ebc7038d170cda1914881843926923f8c9638aac9a2f345c703c2dd08ed345e3368645220610e49a492c708ee345c632435b8cda0ebc1ad8b869b3b30bc0388ba286b756546c5835b104a3f8c4808aada87a02447a58b6900e230ba1add59506b659742fd93b72e8e061c8128aac9a33105c2394d1785ca024487581251e9534469bf813699f310cc703910299a74bfc7044981881e11c2439c26704d609b4439487999a610bc88143af875e598c43c931f132a56bca789125057a11d423b83f517aa0b7ca5790571aae06b44c04879875e598c98f899508ee11c416a910108710ebeb318d9d075e4c7c68f8da32b5e44921d7cd9d2cc63b6c76f931f1a42341c68f8cf91a3a345cb30899510f221447758da307c227bc68c9125220623b4abf843310fa21ec087874b103217ec91d92050bb648e41d78d110e3a0b4c0dc8563057214fc88b4d9da36e598c98f8d9caccf202c8944d9d9b3a56be2fd9414a36f598c98f95af220610cc0878edb1dbe17ec41483cd258a48ec8db82e92c0a589c1d749958e8a265489253eb904a5aac9f5549587da525270ac6352c7d36fe70a8b5e99f733ecb338dbf1cd933ee6848d2307c233eab33c3ed07f238e2b31c74926763674ab68476acc3347c9cd8d169b3b3674892563b84c6539c904cfb9241137c6875901d204a07bc59d8f4a9b4734743968d169b3b315c61d872d18a926565e08da30e5a367243cc4350c8a440a3aac6770ea91566276874f0ab221e203dc85500f628046f848798c8e26544be8a0110f214ba990c03b25a548b609b8cc190a253b22f7c5ef13ce3304990514b87fa4baa861d017061e430a626c81f23ee240c8a54ac1821e20a498294f52bf62b0491d46378c6e17cc9168c4d109152163a794849c2b2e640388c1893d7280c49989ea8c070fdc1fe8e148abb15742f3c5e7103e180a4cec5591339180e3a784a50c054f963ac9666882b10549cc80d127c956ee17188b908dd51ce2d795bb13dd40b6171902c9b1f363ca3955b389824252673cb75058a2e22666d63b19ce0fac66655a3ab66568c6904873a24e21cc7c756519e4a425425d9092ac6706ccb09875cac6352240e59461105e059c312888eac5f06b41a5562d97aa0b045d149db8ea2276a83ec79120f931ce0238c729dd718d47754c7d87e231f2adcc8af2b71294e3638a52970b07645c24c3990aa30e2996c61b26591726a8185c8a7c349949f04dd18d2a37426b4c8291ad1520e3cd9482ac471834ba1561f9d2a58cab0cc1e72d150eee42d83baa67f22cc99f528980624a227f6c0331fd930b64598c2c89a3011c26844f98ae213e22a2c6150a89585e3b587650ee20374348560f85463c8a6d3c3f11b4d58260578744ac0b17e4b824bd38cfe2f4a1c8c3ef072150862799420953f228454f4eeb913e3baa65dc827197557fe457974c98fb214c63e55b9a4ca5a12578c8af15e1349e10396f68ba7174c693553984e25bea61cc3f318714cb6307932c8ec754e43b154f7812e53da7afc69b1ebd520e1429482814f188c053418f80de063aa76c5e12b7134563608d149d1f14b4145922a9067193441996169c53120424190289b37366c7144ded86ee37b26a3cd4729d93a362198e172205051e1d88147076d3a2e7468e8f113e3a2a931c58b24c557f6b5291629ebb05143288f5cabcf22b44558c5aabbf1dc4a694f5d90523d7227ac827157a462427a55cd905217b4b4052958eb24a54a154aa78eb22a9cb8e55c98b1658148fc4e8d9d1e3a32742d4111b413a0674088ad11563a12740ce7f11523a026abcdd31c4a06b46ab454b8a9603726a3c37106f6351aa5cc72d2971571e8fa8740ab87171c0b355bb91da49caad6c45d21b9569641388230e6d568e1f583ed19b134f669e8d4706ea37b2ad0c3eb07ce36e2ac9c3eb07ce2f1aac7c5611869542608586510286524ca84802aaad338b46af81ad1bc5533638194ccaabf443c80981db2099557638195578bee5332a9cc3eb07c236f2717d5391c5d554662f954391563162a9cc89f114a38aa717ce2f115638b27aecf5d0156) (ReplayFast.packedGroup 6 0x14c02880571f1e264483b86c3224e1e44374438ba94e014402a838a8eff1e3c3f187d3223e449c25f94568d5b40747a5877f221a19ac2a98f4b00622b3c47c88fb11aa267c43c86ad223e51148754879808e3d2c96691fd096a17ac03a804f00a201547c7905707960a6c3a193d28eff40747a584bb0a062d34335c1ef21d5199e9b691270ec60b3448d89171376203c11286670cd61ba23b1c26b04ce3e3c82b81ff16611b2e35a82531c0518c63e293aa8c0f41dc59d8f8f20ae076cb8188f1032d180e25c84888b8f00fc02e93ed041a023224cc4990aca54fa24ccc3d0ace30a21d5d117224a1fc428183aa881b1acc96643af898212ec88f83aba8ca44321c5cf8f0796415a1abc4b5041e080c269911f20ae445c3d392dc845b350c21d82c12d4d082e04f8f8e82f3415c387922a817b1d2405e40c58412082c3b140bd817a05e425080c5017a05e41ab84211e36491c1c5822d0842491c43c838b9e36308416d909f084249821abc0bd02f2184c61080c5017a05e409f8a9b071658b41d7924725c2230c1ec94611a7a1d4c231905712aa255cab48d5711da1c6c1d58e2b1c4e18d44058356875718241d543afac5a3b6c76f86071a8e17dcac290572ad25684231895511da0eba1d5c3ab1bc10ebe5ea8bff075706b43048d5c871704fc55c810b11864be498095f521d606143a9910d06d20e2a062c0bd02f212840bc80bd0c26265409f83af081a03141d5810b118617ec21e95f501f2180a1d5cab90755103609f842101a208ac8b18d2a8757184c61040c585de088484f40bd82f202f4062435ba9e60dc46f6405b8d96016c0d94233a5da415a116ce1d1942353c1b990ea817b04fc76f80bd045a4cec1ad841b2c1a17ec91d94db158a1bec119438b9c4a262c711435b817a08b499d934b027e2ffc62c8c211186315c5f588652a3d02f676d8edf045a4cec24c80bd086e043c1d585fb25fa2404a9595112bf502f65c380bd1f1e0d6c06c422d88ee08b416b8bbc817b2f5405e8c4506b71dc4544422d845a2b94116933b093210dcb2e822d093210dc5ea82e715121dc4ba080d920ae3e3c13e840c845b0b94116840708e108b65ea8edb1dbe2e8c5ff81ad21d6415c1b995850bf62da20dbc541232503160bc80c5036e423c610422198aa2a3c61041b7818a4d1411640c5932a08b483082d526760d6c88180c5053606dc2e3810f1f7906de68f8da304b24492062c99506b60e2c310822b22060b54169907320c209941d78529070e3e3caa2809704420a743bf890d1222415c46288dd00b203142e3833914e606dc362911f0c625444a7a4631821e3b6c76f84a90a261abc81245c7ab6a39a41ff8e1c86b726541159073075e14a414f82a105323e3c893905700b2410a116c35b045a427c8568c208933440c24c85c70446568ca7f8e688b8f56c46e092a91cd1126666c8d072b460f8c1118cec845b0d6c177933b075e265409f88c317aa171c7c793712042180c25485f90926021c24c95271a56440c9d5822d224e36c414490568c07161c6f79117221a252c73b8e7e8933171c7c7835b267604fc46182ef086e216c1d585fb25de50dc5fe849913e6583c91c910d222e5b0c89245c786b60bbc99d89950b8e440c1d5943721d6083c8dc8c2117fe0da4b5d435b932a315423b82df07ea0d6c23845c782be3364140840d848241ca1adc40d080e2f5462c8bff0ea206b4893974120ad08de4a58c5482f308dc3c7835b027205e498b967f0c764c7c2bd85c70bd215cc0ac915522e6010c9568f4b14a2099415b829f0562449c84f90572546077c181c1c723c505e61ad86032a160c0c441835b0606180c09c815b023a491c97088c305620adc1559057224e41cc0c086c70e26223452b8c3b17fe316409b81790c6223bc62b8803102122361ad860304ca433c61048799a8e43aa303cb69012236747a54603860608dc1ad8603211e21e2301c35b046e0c0c3018d6d10f2181c5b496b905c22e8c1bd90ea90f3180c6b68c2090e700ec77c46079db63b7c43c46038c06181c84f84730af221cc839888d233e2a4c3f4912706fa33e2446cf8f111a45ca303c60305c60b94303946120ae2f545958d8c8c0f3b6c76f8f8f22e659d42e385792b0a415c13e8978860708dc1ad83031ada57042158caf22050c0e1ad8237129a0d6c11b8b3718420c0c84f844b220625245ea887320e62a4c30349499f1e45cc5ea888d822a09e41389127265e415a181c3031c0e2cdc6108e2d111a2f54669894905c2320a4a4cc9728c2475c638488d86062cdc6108e2d1db6491c08585f917aa2234afa94612d06181e30394d2911b22344a493d286072cdc6108e2d0ee2032406789d706062f545b48d1705c25ae2181c139248e042c4619303221a373c1819683031258c40e882030d02457a6e7cdd31b9e121c6ec49d793ae2f52716d2e11571381e2bf9117187631142aa8c2e9b731dc44a8888e95732ffc55c8b689a2f2ffc5d181c923ad33e6139905693af1dc406789d70c423ee44479683105e074259bc13902d64afc20c815908e6010c04f82e301711d8eb5a911e846f1d2411b46078e4a5a7211bc3af06b6315430392230ec6445c4a58607046e3084856909f17d20bba4a5c94b1875181e30382370c06034497088829297158c7ce47638c0e1d8c06892e12446))) (q (ReplayFast.packedGroup 6 0x82c88f87b509821a6c79d905703120d5c271847f008e45343598b390c7e12ac25484ad22f247d43488747015e489c78a87f702750d5e88f909f1e96445c80e81eb0982086c5cd420ba13e407410586a906ae508c88b83570d523b6c76f91270f461dfc983860f0c4647e21abc4b503d600c43c787c10e0e449c5c7824d20e609b49b682cd0012511a105d09f222e407424c9465075e1f0488691270d4e07aca1994a7176a23c4004824d101e4c9c83940819e96427c80e86530102447c10584b525121a6c0f5803111f223ec46a899f24fe51647c78631224d082e80e869b1e96427c0f585870f8a449c206910d2d6a06d6a2c8179937223cc0cb4081a03a427c268910d0d4e194c3eb8587096a154c0f580310e5250cc2458b4d11e223e431594cf038e203c46a89a324fe25d47c7850d0c6213bc8939327254641cc82b82a72975014e05e805301025664892901d036a082c329901d02f2445c0e986a1281e443401c850306ae12d4244896913923f046f8912686af503c8868503007655cc8398711093254943c787cd1f1e1cc4a45912682f305e4105d11f03e243aa0dad125007655cc83986a10ca60eac88b8607223e1e9c1c584b504162e3c4a082e305ae1f9c59d90570d8a510c96e8f8f136e26e402e8ef92b3a4f4c0e388f3135e04e43b88b2d032a459c4618ba900022e6409b88650369082e1d59117007655cc83984b511064434350871104060d5c04390eb20ae26dc4dc86c5038e23cc1058b2d032a2b7c000836d03690e2e88f9117224a00ecab990730e22321424c82e10fce549459d838b1f1d181ea07910d110612d435643ab807655cc83986a10e2205e488f83ab096a134c8868607032e449c2e3c8fb133e015a1d5c179223e00ecab990730b0e1f4c89386c1041654940468f8f00c2487482b420b807655cc839820305c2415c05c921d041505e63f18c808103014c05e909f010205e4843911f046707dc8754179a24a427c3298179222e1ebc01d95d720e61c4411984b50756447c3f886950a0225040ff90568757445c892940f041a44342818b9c8467194c0bc911709321fc41d5820d173905e684f803b224a575c8398179096a136c361911f1f1e1ea404b866682f300ecaeb9073213e44942c3857f0a52171c7c781791652447c3f4890d0eda1dd4462932b046505e63c7820d29564a043e5824700c2449cb4181788103427c80e8081045307a48754081a24a427c80e8053017a08a425a8809222e1ebc441910d281e1fc45df9125203a427c11484b5222e220c886940f0fe2194c4a0808715be020488f87af04c6206c7c7942d0efe415c26a86d70552074439182270446539a40dd09f222e220c886940f223e1ebc61e8a5d0c5a155c40d9127055e2a4cace902b02ee308a40dc6a102fe1c3ca2d86c120fa51644db899f135a19c448e875b0ebe2014168881b04ee1152441c5031699202625a84d309b6443488f81970f525c9a114d1250452445c35687f109311ab6a07910d0a062e7438284988453194c2c3857f224a00ec84f901d0a5208a43c786ad221a37bc96980908d5b449484f901d0d42136601c86ac84531e3ca0787cb221a449c0cb870f11e226b4529905700c22022029c053008a08a412884d910f3074c8e044d9a24a3ebc88f8251008a55cc05c9073013e1c4426c8f8e8bd7279c88644d9971e07f41c5cd9920ad08a602980451e9602f484f822903a607e40d3911e8453427c7a591250ca608a488f87a909b2445c3f8838b09c64b8c2f587430eff2bcc61e44d9a24a447c34a909f0f52136425a86c31f1e50b46da905720e6028c1239355224e51648f093408d87449488f8695213e1ea4022809f0172091c83987110a02415c49091270fd25164360826d0b0626dc29493388a03099c36286e9133e5b4a26cd09f224a1b0c265d3ef0b0d08a684f8f4b224a1abc11491170f5e0e2c2658f8f1b6a550483944cb813e445c02280b9048e41cc26587091281132e88b909f0fda1c1c6f38b9d20ae155c1338b9f0eea2e421c5c8e1075e44342818c288453427c0228f4b0ca613448868033071612d41148f8f24fe233c4078b290a0108a63298f4b0716136426584b509a2443401980452592449c114905704025a7a114c05504524a8a1c5c38b0d873e3c02285870f1e36d4280d5d720e50e2e35780450b0e15fc964878f0a52449c387838b20ae0804900438ba546584c52940539e96449405e901d00a6427c0f58acf11f6267c1c584b50a02447c3d486ec8a0300c40f58acf11f2235425a86a10a02445c3d7807902ee4962280c03103d62b3c47c88d5096a49fc7c788f1101e194c76c8edd0aa613448868b4d091618b428094cf13424b2489387971baa1b0c839932704da026c98989b28d8700c40f58acf11f2235425a927f1f1e23c40e392a320ae1c24b78438b9e9602f402980bd203a427c0f59125159e23e446a88f312320e2c84f81eb0d4200c405e86530b0e1e3c356d08f24b10e2e84f9125222e1ebc1d792d480a7449480e86a11e9600c432986ad222e0e2c567805311f223ec26888d5133e447c36184b500ae449c83b927f1f1d1b0e88b86530b0e1e3c3e98f21224d0e2e80e866b1e95015e3c8945680a7443488b86531e961a840cb88fb133e1dfc2c384b50916533c4d085dd1db23b741c5911f294e) (q (ReplayFast.packedGroup 6 0x20402d8183013a41cc84f822920ae099c0ea84ff1db63b7c291803b221a065c5a688f111e612d4b8189191f1e168495682bb056e498416442bb8bf63f5cace8825218908a63e086cd0d521c5c0c48207043e51ec5989175017d027602d80531db63b7c28b8525074a09341d4809c838b149428b83a507521c740c594bb014600ec29186a9038a0aec02e91d3246634ec42e86d11312508437a96da838b1aa40c594bb00c2524404d81c4830708cc88b909f224e1e8c02d808100a6060c125911f045241cc38985231f2a44340e981ff09721a6428090568453060c02d8081007e55920c1c233222e016c84f805309fe40740c1911f03da089629190ab2219060e80e8233222e427c89387a3044a3e3c0c196e520ad060e1199117213e40741128f8f00b61aa489387a301021b4ca48820728f60d0411481828683020403081890466499402d81c580760e948e981c4844b427c893805b0102014c27f834120ae07542918343221a41cc5a684b504490d0e12694bb055602721a0c23324ca016c04080531db63b7c10394910da60624354803b013e549408984cf09ba144c2ed8735105a1bca119c0bd00b5026e10396f080b7449402d83410fe2427c88f87a90135016e1a0805b0102014c892911f09fe08cc28e8695213e1ea427f834320ae0784362834720e60d26123940d055a02721a1c03f030e3b6c76f806103fe528459886d7011a0224087947b0aee15a42668a7f056603748c6910313da474c67d94eb013908ce892911f213e449c119905703c21b0434a87a901863742119c03f224a427c03081ff011a12d41198d148683016c125d087010101e602e808c80b7407484f8079223e07b402d9125222e1ebc350805309fe092c82b86c504160d048938f8f068641cc1a3c71104ce4dacb694343816e50ba125d01d213e01e402d87f1224a445c3d7808100c20d0c1258263177d092e36b872304960aa4a7381d104461e121a1d09f223e07b488b87af0d42014c27f91271f821b04061d1e7138d01e6892909f00b6445c3d78053203a1a8427f80c320ae0754105912706823e3c03c90730e22099c39889c3138e203c8dd948f00062cb203cc079285d0d063d782711f4e0b348d9896a841707543508fc104e6270c4e381c7237651340008b2c8187449484f805b222e1ebc80e86a10102014c27f86d3040e51ec0618b3105523e3c8398711234a2ca2061d125213e016c88b87af0fda026e02980b7177d016e892909f203a1a84040805309fe146c886803900b6447c3d481ed165a23ec1d6899f2495016e80e8039224a427c3508ed91dba1b7c693905703aa2cb45a68af711e223ec2ef81c7101e0eb4b6f9127018641cc133948f00b6002404d90ea8187154c0378ed91dba028c9478f8f04e20164b3c805b035e1b24261896d13220d241a391031f9e4322052cdf904dd02060529383010102fe1598df2817b147c02940a5a24a427c05291170f5e01e45df87f123220202052d12501023d2c84f805309fe146c886869f00f2464488f87a903f25ad498d826e813b427c930846f1765026e388869f11e223e447d81c7101e25a41d681af291e26cc246873306860d0404d809d0c66214c30540998402418a040cf4b00a6020484f901d03d613fc28f8523222e443425d8b4c8103014c27f909f224a40743508f4b006207ac59688fb075a5b7c89388f31232020488b87af0e620b34388826520e602dca06408180a613fc84f9125203a1a847a5803103d62cb447d83ad2dbe449c479891911f225a447888d9101e071c76c8edd0aa6146c8868489097a12dc03c80811f1e014459490730496503482b8265055a59e40d782c922061b241a483e50b7a02fc061897f013214ba040d01d213e3d2c0f58b8f1242084203cc0b700a702f402980a504b201e401d80b90416447c04f957320e602041c587c72ad90e2e88b8f8f224e1e6c296828522ca273c8d087c884171f64b044081814a01e401d8080814b4e0c0524183a13e512c83940a580f2082c88b803b030602e404f80a5190a2edc2ab856517724af45df418380f2082c88b901d213e00ec12680af20e60e2c88f87b503da1a6c0c184b50756443423f914d0d662d3c25684ab20ad12b60f68267091512ae0c4806122f243340ac448b8d361b1496e89b71372071c47981b3075f00048a343ab89b2427a0c1c1ed0f6a380488684b92e4e060a1c5c24d20e6503c88683ab224e1f041148499096a503c8868b4d12821594103838b04ce415a1d5c7a304da08a41c5c18306af23cca314225830623c40e3880f101a1f2482b8f8f040e5492105d01d213e00ec329820b248641cc1ab91270f8a1d12105c6530416447c0f685530e5209348398357224e1f149d585871f1e12d4269826b012e44340c1848b169a23c431594cf101e268c11289750e2a14321abc20b223e1a6c0f68357096a134ca2c910d137223cc0c1435784da082c88f879d03da15fc7008529221a4594af0818284171f5c6404079a70601e2040c2590fbe582405c4079a03a0d5c88f869b1a8a082c88b8f4b0102096476d8edf00f2138c02386b3169e4a5c38c874680f3130432984991f3a1f1c89386c10dd226fc46a807917360b940bb8c1886af429c040420b81021f7cab6413b9e1e4fd2040d3831e96427c80e81eb00623b6c76f8081222e) (ReplayFast.packedGroup 6 0x3fac80b90191fba1e5c153806706fa4004069845d00a6308a134c0e1009200c4134903720a2414c3cb86a108c24962134c0491b42028c153806706fa034cb34805304d10a5e3d687a1224109a602482098e92587a070c78f00921c140708209049740dc7ee905120a63d945678269268108263c784d1009236840c58209054a092c019426f832e4422125c24b01861a9c0cb88fb075a020411286ab08de420c84d909110ee11245558d9b1aa9092e7c18f751f163e04119c19704d2310a104c2091fd640647b18279172108263c78209009108a65d48b99113e2e9a112d0992136427438788630e5d082636981cd009e134406180bd832e23e446a8031017903866d096f1206e3f7482880c5959e23cc48c846105a102f605e807280673fac808901920023d8c019934100a2246c469944e817b02f40928f7c818700c488490df21261a8402d40bd810204948414081832e23cc48c86a700624d0403bd25908ba439a02dc45d24b1014e208846e8093016c0248081017a1b2c12986b51e96476488f805303a6079c0d29057001e01da029c05b010202f402986cb1e9613fc2918faf1f2a443488f81fd018a1a64137905712d21b1492840bd8092016c6f880810092016c02980bd1e9608248398b3b20ae407412c80c31f1e3f6488f86c501c253ec47440c384b21c5c3e382a32b3a3bcc238841922de1d0205ed01d0102014c0619057017a445c02a803109fe148c88686a70976586a104c0810092016c14b94ba81874074018804901021c5c02d87c700a60a7436b928d0f0a13cc05e9431039a07441028223223e43ac070896911f25b546d48327061e44a47e682e9219102f605e80818092016c02991250102447c061901d008a094443c80c3203a094410493ff1e950826061901d04a213fc1049057044a08a488b4225812a41cc27f851b221a40e413e82251f1d08a6b0c89b912c609bc2f5422585461f4c2a0960f196e0bb49e9811513c90826037829d0dae07f40e691bf009e4434b5a826f0066235a061c09520e61c4427f82091e962cec82b81db1676415c362809520e61c4434a921d1f1e0a8c02e93d30a82445c3d380c30e61082634a84ff251223e447d8969075a09bc398910d0f4e146c88b40818092016c0409057224a3ebc6f88faf203a025483986a10d9a1f341048f8f2e0623c456781971e96443410784d71d2d08267d7901d0f9a0a8c87581831e96083c1044183806250cc47c88d5030508265ca82ee83070154a274095852e1c8c04e40818092016c3e68053053a081405b82ea8093016c0299127009202043658f4b012a447c0c1905703ce1b047a584ff0a3e148c88b910d2d6a1e6c34c931504dd060e02d8049010204ce0fe8f94812b016c02488bd010301248938053203a020488f809520ae147c29180e1222e44344b4879b097226fc96e40e18d3613fc28f8523222e443401c8602812b449c040911f0d82407434d804900b6014c27f809520e6147c2919117221a1e6c01c84b9091225844b489ad137e520c3748f8f0266351204ac1830091020680e80810092449c02d805309fe1f64354809520ae0384b41851f0a46445c88682091e965bb4107926905d6409493d8f8f0a5a2e7a104c6a70072076402a84bb2c8e513204ac6a90fb2449c27f8edb1dbe0f2c10286d31a523e3c25a809520e60a1404b851f0a46445c886852d00721a9c244896111b206cc7a596ed29224d3c08785128367014406040958fb202520c1c05b052252ea070c05b00921f6404080958e3a2622040c04904b2016a024d127224a1c3c02d805309fe020488f86c10f2237444e189c7101e26b48e380e103063d2c104803f0366415c02490732d061f24744875f1f1e0254294805d22ba4f4a024c209190e08fc35c86bb2252443435180491f9906ce01f82091db63b7c8bf806120e61f247c78db305363be40469479021e17e4074418381c2449c02984ff1ba2271c8e389bb1386071c02d8edb1dbe09bc886818320ae079cb0c89c128aa445c132968305123e3c2888519047e440c1d496908307016c0fe8251237d0386893805309fe37444e391bb1386203c0e3805b203a4a247a580e120e61f247c7813320ae076c40641338536080c02e93d326865492070c05309fe37444e391bb203a4a247a589bb1386071c3c8818b01c2415c0ed92dd165a51540cb84b5006a3e3c88680a31f9a017423f87dd2569038680e92891e96016c101829101c202761209352810302047d7805a81034494893805b00a602047a5820f203a1a8438784ff013a41cc09990570d8e060c7c790252439060e350805d2a4a4a0425a84d7222e44347e0803912ca1222099c3cb1a4e3e3c88b87c923463f0204ec20f1db63b7c12080a3171e190409982912049020680e86a1224e016c0409073013a415cb41805503b21b1c6c481b2813b0f2c7c787c9121a46ec3358ace81031a8402d805309fe3b6c76f82410102415c0ec943311e223ec0e383ad21d651a4a2a8fc1074209947c7911722061c9cb48851d0751020602d8241040a19ac5c7405b8466445c112911f013a060c02d808100a6427c3da84ff0a463e5488681d303fe1a6425c905706921b1483986e90ec626dc4dc81c712c606cc0008488844b092c04ed01d213e027488f81ed0466445c02d805309fe089204ed01d00a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2c82992ed0d8a23fc47983ae85970184708910b032e23ec4cf91cd068d02f62688d272216414c0cb827106ad00de0248033005a3d1c6d0803b011e3b5c80c9121052e00dc82980bd069212d426d84d32236442c0bc92dc817b00cc0168f4700b701743f48705250100de167805a805b01240478049052e00cc01690171e0600dc7b18279017a405434a838b200102f66938fdd2a7211748004037805a405c38780331e063a9c7548049052e368405e805b1fba1b1c13982d10556403c43b8c43006e1d7205ec033005a3c0c80b870f009202cc14b8da10fd20b3c26d8fdd255a1b1c139931f200215fc22e852905961d7c01bc953123900b60248297006600b401b87e9017a0eac2448f891f4e4142244c44907561a8402983ae889309cc13c8f64875f065c1d7844909a64c0c9fe858688933e0c7d3904a875f3c4c7a1942d1ddd0eae36086c7209d02f66d08037017a3e2488c82790d3643941c5c6c108ba1f548f082ca817b02cc051818b0d4202f413282a5018a065c1a0838b00c238421c5c3031e790d0687b8303889a11cc61140c591e6014c48c86c1188643ea05ec6a1017a065c596803517ae09e47778f831ec20184269847f219a4c0a05ec8fb133e02f413c920b1f0d02f6479891900a60b2c360845d21c500de2688037017a03147c491090467515491b8196818b09cc36384d10d42014c0cb8fa71f0502f68258f65032e09e44798919018900de2688d271e7e3bbc0cb827911e62464165845d1e6100b60248297006636840c5830b006e3b547a280bd0466414413982d1055643f443b8c431236245c8dd88c5135a513401683ae85a3017405980a30316565c06b8a230a7a00ac9dd83410af218ec6e4423380ba3b546d080a3054e048c69380d7223214f434d83410c76054c2c38fc7096a134c01a9459279644fa05ec049052e36843f482cf09a241448848273032e4394479845d146900de0248da1031600cc18580b3052e1c3c35082d100b600dc13282ab036a12141c586c700a62cb400080bd289906d63508232806f368414b818b0616016c35080b3060618ec0a98587096a00dc0da82731a6656046e441b5a09e06d41c540378d42134426d80371e2644fc19fc6c704e6014a181cda1052e062c185805b0166028c19f8303071609cc69982152b2e510402e80d70a7a0d021c5d04b1e26134c1bfcdef25590c0e350870f1b42062c18580a3032e23c447d88f3038e26b41d6891904961cbc282886306063ac4789959702720826104963a867f1a8438780b309a20cfc0cb88f111f623cc0e389ad075a2464125872f0a0a218c1818f1309b60d2602e83479c1a022a02dc0a328720a9c091806701ae14f41a086110c76016cac0961f2cd2223c1a1c6d903a10d0609c818b2c76056481583a9216a038a185d22f1d3108267f4902b04110b463508049052e00cc6d087e909a20b3c168830b04ca0aac119c2330d8e014c0cb8b2d21ee000462191ef2899014e38788f111f623cc4d683ad1232014a119d04b04664122168c4d10d421c3c3148153006e0b4489f430b89a202cc6d080a303160cfc0cb830b11f60eb4125433f9e7e412cacb84db00ba09cc9568a230fba4ec2185c6a10e1e065c28282d191e223ec47981c7135a0eb448c872f10c60b44181c6c704e606c416588110eb90b4678984db0e0a5492167c7e90e0a5bc2019c04900660aee05b808e84d31204814424b8d425b7a019c0490066023a116c4c10d364a249e5945882470a9caf94033809200cc0918feb2132426c84b90a90d423754567886311f642744cf8057096a12fcb5690928247012401987e9052e118461195811749016e11681c91ada3542019c0490066016c091808e830312d425d94652211048e02a8da1043a048c84a8feb2132426c3ca8acf1baa23e4431896911aa42747f6909328ca061425a8fa3005e572a091c055052e01dc8909113203200c456788f912d223547f68075221612d4a324077a54609cc181405b809200cc3f68da100b63fac84c8077206d0206281909280ef00c484d90950f2a028c5678dd511ee23e4431893b12d2235484e8fed0d56424c023946523fa061425a8d7d1f4601dc93f8f7480ef0a9c1be83392cd2420c74a832706fd016e024829700ee092c040912100b64062040c049052e00cc3f68da10246020402d946522223e2426a94a282473d8c800827908ba2f5c61182a508dd016e14b803101021a84567946511f212d446a927f00b501de02482970246448480c86a1006201da091c04900661fb46d0829724ca062c0618fdd20a2413401886a11baa218c92c8c3d20aa227c28186ab18ba20dc82592cd2a26223a061c0a3054e019c1be80d32cd235b4b3f961e8067012401980c321361b1c84c87930e1e134484984791fd61a8401881ab0302368489f8dd52282420c47888f710c60ce419e833f0ce2238c84e907b0fe64df41d18fa306160c9c09180e181be03c2061c03309a2030c02440c588c20b3a061c0c50f5a030c062d121202e4a8c0189237227d030e062901120321a7c38786c7254609cc05ec8ff120e071c4d78953122e014e397875d113e0b2a019c05309a202f47f5901720321e5c01940bd89a2012404090931eea426484d80510f2602f2040c2970062030c353808100b7016c7be405381c201246d080a304d2) (ReplayFast.packedGroup 6 0x113631081870d5e544c4f088e10da2424c22685870a9111362be90951ce2140c73f44499aa2356c4558d60859f215c42c818725d20b3a1d7cb1d169622ac5a043ad82260d8a125c3ad000108ce1258232875b1fa41c5c70520c50dfe36396328693011405b91c0868f317462d889d18a900b601680f3800203cc1a341c190b621644f093d9038206f42174347816e030a1a0cc2318ba227c62d40f38d5e02dc079433f820e369a185c4172de90c0ea438de4818b35840628d5a85a34bbc167c82510ae212c12e85ed2c950b2e2149008854b170c2e286dd2665048e0548122852f39ec726424b9d0622ac4528e868467395c72c889d1ca5082e2f6863f0b55082622695ac805b0824016800100921fa414b820b008a575c23b8233263e587c41294368467022477c949b00a65a9c699420b88ee07fc02295d70fd20a5c105819f04ba0894b0f85f327fa4f44425422584ba4bbc41288571ad5082e05c809f00a60ae45eb4209805a421c000417f811a02442fd94128187232412e402d805a0004024817f018607d47a181e11e2507d60fc81df209d030e0248001005a030c0bfc29702fe1fa410c8ba482ff11dc0bf41a7901e20320bfc04503ea05fc0d341f5852e117479890e700ee40f20bfc2970e0a308a016c02d02fe00020eec66d18a9030e02280c2836b3d144318f48833b37346e5417f808a030c06ac0d51e8607d487140d583f207dc79840c383a6069a016c00100920a5c01680c30fd22e92062c89d1ac5030e0169062817b04fc8c5402d840200b2029cf2d04da09ac7c5402d88ee1fa414b8461184500060168feb0002014c81b81d72105014e01680bd1fd60004029909703e2420a05ec02d1e4a00b47f5800103de420a02dd09108e6057c2278b7c80af1f7497a402d800200b402b805b1fba0774800405b805a015c0008053202a07dc8004057800207a40ea903d000207a40f690e300a70184024800103a6368469394910da61fb4a3d82a5201200ec044931f08da587a019c0331e0607e480a403383da07ac7a1402d800200b478181f5200100b600081eb03d23cc2003d39303d607547894001800201240198f25011e001c3f69095016e426484d87930e1e3fac0168f751d1e40dc0299097281e081c84985031ab1014e84c909b0f261a84360817f2126014c4dc819d00ae427425a96ac80a7426484d87930d4223cc4d78b2d044a00d40c28fa2805b1e4c350820b2126503c1659097096a41f402b8863137242744798185165a00d47d14007809200cc0008f250076426484d87930e1e3fac01680071eea014c3f4909700b6018481b828b2456122c29484b50b01016e3508e11068e424c25a85c7032d014e2688d27212608cc81b402d8d4213fc28d873111d6424a003c03300023c9402e803b2132426c7f586a11c22424c0cb88fb133e001c1a484b509b6015c84b4007800200cc02d8f248003012415d802d0fda012414b800101aa4002000c049005a1fb414b80070002448488986a1187a140c885940f21ce117492c825d006a06147e44001809200cc016800701860a5c062800120a23e243638fa68003112438786a1036a02f4a0783ab00a62cb400082cd1236245c46289ad289a1d7c2968f64817b1c3c05e820920963a3c7c141b58d4211248268f850d8e01640298197220a503c12540c5818600ec04787ed24ca0a5c6d080a30316018401580c522223e2413c852d17ae311c11582a525a2458c87e846f19f5031635081b5281e031413c82771f0e3e041c08f79059e2cb40ca8035063a3d840c28f8c859f1b0447d899f0fa9031616786a117ae0a940628b2d0002000c168838b059a245ca528f7c85a30c0c87d42cf8d42443c7c28279071643820dac1b5059e0b4413c8f8702fe3e0a168c6a117ae0a94062819706810b3e350910f220a3e14360819704f2014a0dac2071749030e3f682971b42062c18580c303690b2e01d837e8417140c61e41b5a1ce035623b820a818700ec6d092650fda0a5c06181b5281e0b2c06a911920a2122c25a837e859709cc826967f0caa315206ac6a10e1e503c1d5805d0146062c0298b2d000200d41258bd705560b2c06a85290ebe27444d688c5122e51346219048859703440718c2b1f423f1425a848a8497443c702904c836b06d48849051032e09cc1ab41b5817a08248258273036a0aac5eb42098d42065c281833f2099030e3f69265052e368404d967f059609dc104824b0d4e065c06188fb222244644cf84b928b108266d080a3024659fc0c5803b01360a9c02e802b22f251040478477059e0b4436083ad0702494c0a98208875b00ec92380e321ba022c7df84b5064e2e82168d0e308ba195473242cfa1f20e04929818504b90b2e15384771b91092e23b90df0417117461140c38d42065c47d83ad133e092c281920b221d001e0168049052e00cc7a08f451e8e001c77782790a5a0b3448d891723762364596800100060302003c03300920a5c0168f411e8a3d1c0038f130fda3684061821b174905fe25c888281871fb406140078d421c3c0bf86c704e6082c0298503165a065479f8001000e00d4a268ef511fe06144d7899b1e922014397402d80920aec01640bd8496270c4e381c72376065c596904b000200de139944c805b012414b8033005a40647a3803b006e3e2c05e87e92236)) (q (ReplayFast.packedGroup 6 0xb9a017c703005d082e111905320620a147b2402f8fc65194017801d031a062400a818b2d5e0b8c16b82e1011a290c09e820b0a06404488590df1e7e42fc35086c7067a2e12017c7e324ca3fcc0174093a22641ac142827f1f0a0f2c826402fa8ca1f8c932802f0e0a02b4049883f106e4a0c11342238446198c13f8f8a844f49941738233016602bc1138229841604f42819011221641a486f827f03ae34ba105d11320d6438482683310415089e30b861d295e044c52640ad85ae023a049c7e324ca00bc37886fb23121c14a328093250602b2111d07105163dba056c233091a02b4048952525c24b1421a8ccf2a5102b605685032022442c8348f3f03b2082e13f8d2e815b444c8358f412026445413f81d910c634d2049c7e324ca00bc37887050f1e4a0ca328233091a04f46d994af28f64b14040850315a6404488590691f063cfc86f83770a5a0a1404b8031036607bc46d4081a2263c748358f8520264454870828510c607bc69a405ba986188430893d3013e034c2a485d7258100be39289d310ba1becb1a40058e92000623b8081009200140009097059e4262000c081005e0124000800500b64264b0f878120c61c242c290950f56199a040c02f00920004002805b010215f43ba87f100b6024c2bf8569018501367928f0b1ee900be23b802f00920004002805b2c3e2094026820b2132011433085f7069202b2105c04d00920004002906300b506de3bb931d167a0eba026c0490002001402d802f009a4262056c0ad0b0e5392026c04d074502b647085872126089c84a404d808a0aec114402f81020014024800100b615f47f1808100920004002804d00b60114017844f0692502a017c05b009a1dc406e802e809b016c3f89099015a0aec02281b7009a15c428c41b7846647ec1059093052e47b4745909d090e218c079ce7b1cf102b6245805b005f16f40178093816e013e46492f8805f074c26c9099212e1a543f8878f1d723aec07985f70ae200bc0568f2327a6151428994030272024c308819f276900be3c781d3212e12d437689bf11aa2fa436b81ff03a23c9484192f91b06013c0c2802f1f4503ce0e99099212e1a543f8878f099623847ba9093015a07fc7858f24815b3dd481b97490c0d0206002800100920e2c02dcda1015a0ab402d85c700b6368405682a9206e0abc7ba8059055a099484c8feb0d42028c39185bd25521df43c0823b1be602dc2c190950f5630ac04086ff212d016e6d080ad055240dc1578f7500b20ab413290991fd61a842de878f0102425c239805a81032ccc702405b8eea03743b982af055a028c39187cb0e06425404080b500b602dc11d405b9eea028c09f816f00b502061199465010102b67f58da121320bec05680f3087e088c0db83a3a12e0b3e3d28666836f503405b80b30d9a08a4a449037059e1eac84a8587036e134425a84db1eea424c792805903b2529a167c4491b9206b460042298e124abc2c39093212a1eac113cc230a063a02079c0ad1b4242642f582270d9a1b5c84b90370f4a2ccc06240ad88ee3684a0680b705f63fac75c8ebb01e61dc441293a525520b3c05683a307523dd483d8153155a3e8c18d951a81e73684a0680b7016642647f582330cd603cc84b908303e208a2079c48917d203ca335c6fb0f961c0c84a849d0101182e0ec8f248c0f016470243a39b420e8c17d45bd830e062c6d042fb9b421c8c742422190260bea0fcc1f903aa078480a41f99fba07b4827400580920aec3039657000904f68268503209500160248001027a181c2de88250cd636840c382210f021df43bc80dd0b0647b430586712e3e105c6f986af108617dc0488c2b000a443c0fc8ba48ce3182c333466b8092000409e860704420ab43c085830c1611bc33342218b7a11dc1108f7b0cce22b41618b988b7b595c23b85bd0ccd099e83582672099199e62a95e7184516f63d687b70b7a4d5c8884631984e226c6124607809204f4303460b8f5a1edc88846078e92180e23b961e8bd7368411386cd0dae084a2e3c4732c3d16f63d687b3223104f602482bb027916ae6bb825c8a0b2f6c5ec889d17a9113eab09218809b17dc282804d089d13ce5b78b6d113a2da2227c5f72d6600fc2824297852e121c991413d8002012427987730eca04f4336843f1d0a113c1c5940a889f209490c8a6d23d904f600084f3009216acb3f87f10e0a418c38186fb0e0a1d943b98da12822062c051940d027a4e9442d80b302a6113c41f930b267516ae41289010f963d5ca0544f388ee13ca2bed1ed04b915de7698ecd0a063b2a2b4c77501ba1da40c3819f157a240228cc78d0cea4802289cf2327a604e4abc8ffd25c514463288ae289e73d5c2794505aac2454a279c4ab009113be93a917289172a745a38b45113e122a26cc2472819133ea388ec8897b1ff4182416fa4ea05ba256c50f23f912ae230848dacb23092245ca9d16311226016923b01e5113e3b880dd0ed61d946d687ff126904f63b880dd0ed61dcc327961713c224d42c78fef02790b3e06c92ab1525092e1258f6f04ce3d92135c2b708e5092e135939081e7084c36b969a805b4c8410d400181e60124000802d04961d241679098889b00fca5b42cf88ee426c3c9961f25de184442b83af059e11343b3961f104a427442188630bf63a4465981771cd5) (q (ReplayFast.packedGroup 6 0x41ac8828f850072066c199831d1f86562486042cf90ea099497796f50c420a7c2a68c2b209a444c888906b1f0a1e4c363871326521f22157c06719a90aa6b7a82868523023c02441e383c60764800428980d24f4a002c04905760012052c4bf01490a0678f82911e8d09ee328933a83670a240d990e303ae4052111c897267502064a6933a809f019c9e9402f84f6088a002c02f000a09440278080848b31bc81e4081805e278c002402f809200149418049000a020401741b59f0e076c7b140ad8caa2e8a040c08105c2023a040c7cd015a1dcc0408b31291229dc0da923b287d06d60408b3b0f9a07ba040c7d3015a36dc3b887730f9a1e3c0da96c5044e193c04a8825048a404c0fe8080848b0b9c057803b050209142fd9413011a12d415481b31fbd0aa65ea8655221e41347af8f8485033abc0ed8ed0848b022499d801d09dd06d63e680e9044d02b63e68287015a2cec0f740ad812a1f34056825d050e03a401d82812b3a3be4122813903690a1e15790f51156227c6af4281833a3f7c0d98ab084f70a047b2827b1edd0a06143828120610a2e13e8ff506223e5a13ec30f064e3ea2122d5252aae5b12111cf81209209f483341fd9fca3f7413e8f62836706cc14441ef83de405478181fb200107be0fe81ef03e23d0a0fed0e303e63cc20f3d11b20da0a147c341b5918655c20d9c1e503b640020d2c1cb039219cc00781a4805f00bc0028251008a06cc17291c0836700bc022800504a202e404f96b12ae601240d989e303fa0b6c105819c836700147d78251030e06cc17381fd104a4bbc12e929d0dba25ba0d9c00504a2011416d91c081d303a4122402f80920014056802e828f0b2c14c90c7039d03a61bf81db03ce3c0a038c60f0c465b2405c402f8092023c0d98049000a00bc3f3878f05c60b8407491212232405c83786c101e63d141458f8900e20a1482881db1a5d03ce34d81f3296a4a22074c0b3000a0b8417181b3009200bc3f3878f01d201c41058d2f033a21d497796f5104a03cc480857f011a018c4a840f384163bfc1bf870f07561a543ae89d1139e26ec4d791a10dca088c25a81b524de0bec25f8f1f0f923bba038c0af01660b84171807128f248ec9a740719c5201c4b7a8a89055215fc16785f7239210ba038c0f305062ac403885f7074648ec97081910396072421b84e50cfe209c8a9806b2ae2376c2648147099d0e8e0c48e2909de4cea038c57f0c9a01c491d85fb1bde0644ac2861b012501c62798071071739ec61742cf8bee06243289275239206440e581c909ca19cc41384ac855f35746b288a51aa50a0e78f8f47050a3bba079ce29033a193cba282a90afe17dc157958481d302bc05982e105c600bc3f3878f051603a443a864f2e8a5bd4412828300ca03cc16785710bee21fa167c57f0a5214fc1a4849b044e3bfc1bf82fb0e1e0eac34a875b13a226ec37284bf1e3e0a4613f8f12844f2e8c5d388ab173103ce5118d2f1dfe0dfc38783ab0d2a1d744e889cf137626bc37282230e6212d42bf82910a7e0bec1a48dcf090e22ac6e240e9805e1f9c170828b015e02cc171878f091603a4113806501e612d42b885f727a60364034865109ca2ac477f83ab059e10c41bf86950dca26e44d78223036a0614ab8863f19a10dfe80a8f4303b2413a0dac863036a406c0f9911c859f17dc91d88292c46176a079c19d00ca122c2bf864d0a7e0a4455882fb06fe10dc06782fb091608cc16780f300b653848668289035a2c021bfc23310520d24167805b01e50d262c5908485f7441c79f81e720950b3e167848d113e3162167c8ab091906760ce948117b1089e11d8d2f033a089c77f88771bc622ac6f4423b859e08ec829827b20e10b3e83390ff04fe4122074c1891e4e51846d880670ce619fc08b86510056164407485ed14f50abe0c497450c9e33244188113149a17e499d42a9852e0624ba2864f055256f4418811312a2170c52642a98322072c4178db8852f5d143279009112a1714ac24291a59a15fc24d8c730cf618fc99d9493027203dc0ac428baa4a15c4b624289a09e3f740f8903c850751846648db084770a241419030844f43ec82481e71e79088e387872f137a1a8480a41b3809208ec00240938aa21bf42bf405b852e121c745402f8fc61e3c01791212222405c049906f0e2606cc17282e305ba530ca3a905104fe0a2c17194c305ba4444890805b0f8635b409c8b370af20edc87e865510ee19120d9d06f0e261f8c888878f04460b5c16d94c303664144113828b9f1208a4747422784ca49ec14f8f4521fa076402a887706fd06ce16d82650fc644443c783cb05323e2487e80970a5a21dc381876113aa23740d995231e89088e11187e322220b84113905104fe34bc114c1d721c9089e1e586d328f63e247a280510a5a410a049c02f202e1f8c88891210f1e028c1209573298600ec0238f45221212ec04982e505ba26a404e94b30e4e4144386828b03b23a3c7c440939e8a405c113829105b641440ec8703173500be941802e810319545ea402f815a088c11d802f05c202cc05792ef0fc608cc378870328ca15dc1149265031236cca57947b039a20a4089801b00da4f840408503221641a47c182852dcd020676780930bb6067441f80808517335406985490bae31fa11dc241011d089e12082238e0a) (ReplayFast.packedGroup 6 0xb745c840ad815a0bb2113c09508ee089c000825903661aa485389890a3e19f4344868729c60cc432a823b98b2315444d8c5680af02c402b4227844e11dc04a422780021f640d94095844e066c04a822704fe027c000947f000e07e4354803b04764a0493295251df2137407f961f245e00ac08486cf29c509fe12582b9237908ee02e949b049646f2113c095044e08ec697827f17320edcb16423b800202540fc87d724ca1aa4113823b04fe0b042468a390ead09fe81b905f04fe426a11dc19d0de208ec3ab4227844e025400081f90fae0a4484a9477209907e60fc90371666425a148c095000e0ae4a9285531099001e1488007206d0256000809505e309641734095875e0bc414f8094875f0bc414f82a905ae00043ec927b01d10bc610582f1237a34bc00087df0fb20ebcaaf842f0a5a06d60da8f64885f00043ec87df2abe067432a8dd729521532178c42f05e1113e4548c5685e3000412c82f0889330844538c24885f082c00087d9085e3d947b78f8b1ec63e1c36387130d36076c2248875050d11263c786e6885f0e8c11343b791562e9a1d1c0010fb21f7c074803b2abe0ebc29682d70caa29541d18c44875f414c88d81db20310e8e9f09351004202e2029c05313690e3e36986d91b2a29b401640d581aa425c84181fb1e4900ce0198feb1e4a07cc84b43839fd63c9484994a7212612fc84b437f8402136c01f954685270a4c962434389ce0e2a19ed23b1b2a0742188cbd511422f6a17dc05f22c1092e1259748859f00fcab042bb97462e6c558855b0ee22e7a149c837107e47c40bf41df891e07840ef8f428523001c3058fea83fb0fd417540c583fa031207fc0ff05f5066e0cd844884d30b9c14982a8848b17dc2738743284908ee346868915ba2b544558ada83fb5b449e68d5e8337066c45488ad1ab9066e6a788a71aa504f605e82ee81870a7414c96f480e310fc47290590dae1e2a036c84b0bee0242017ce0f1c11000602482bb0001001638080050d16120c49e8268800b1be43808ac70542538a000c005000209447d780c2800b0014000802f027a01b42c3807103361b5c0fe800500e200bc0cd86d700da160c2c39489039a01acb5588291ad259bc66141fd85be530c5f481d0833701c4000806d000a161c09e802f03360b7ca618be9068629b20cdc071000201b400285830c9a161c09e802f03120bac05780b303fa4f7c714861b2d565614414955280e3000403680050b06161c254813d005e0b5414e829b27be2334038406d80920004002802f027a0cf411d82cf03360f2c102806d074508ee0008049000a00bc09e833d04762cec1488b3100da0e8c122406d8dae2cc4a4481cd082620c403688910c421c7ca04423b8002012409e823b05230b7c047423b80020124002802f027a0cf417580b304764d3c0309479286a3d4c560423b80020014175823b03de0fd2122c1ef018908ee02494af20b20d1a0fed4611ada36c209ec02f000a0124000813d2d5602f4b298310827b00bc09e8001000a0bbc102837f009104f60248005005e000405ec29d05320256b7a961e811300ecaa3402f800a000404a8291071e00bc044858709b602f2044c00100920fd419887ab202e08a4828402f871e02540008291000a0fd4017858709b606ca017c38f012a000414882df048202cc0578383000a08ec09e8bd7011200ba09ed21305be090405980af017a1b34a078bd7027a3be4acb8065124a10640a991e50f0904f612281fd03ae414409e8c3c84770e3c04a800105220b7c12080b3015e0e0c0028049047601241988bd704165b14a928ef900ba019432a9307124a2cfcad44331866243821d5cd31114e34d21d1c6cd0f121e148b787212516477a1c7c09500020a440f183f4847729e411d8302870b25045d143838092000404a833d85aa023a044c05d0112491cacb40bd83660fd204ac0050092000404a82ef017a161c38496ab06234bc4b0f40bd8092001405e837e85db4134835827f222502f6024838f017a03fe07f88a9115a2d0a07fcb17114e2c7a05ec001000a025417786f90e020c44024961f041e0bb405780b3048203fc3bb838f104a1c2459e858f0d162b1c05e967b067a404c7a090e1222a0ca40928b58867b1eac24c8acd17d503fe412864f0e12519438086f903a6012406e878718561a24809904d20d63d048708b67158e50cc47888f7024a117cb81893b1f0a0e0c1c285a101b20194b52833d064e27fc1a4916901fe3ea21c7c0050cce012205ec83f0ff20eb405e842f027249d4288854702cd0c4600280492c3e49941678310812b025400280010b0e160c25480492c3e1e04b7a92ef053e25420f1c1e3198e40f20f1c1e31e06075c79840958002012404a82d3011d02560248005012a0dfe333819b833644443d2910e83371eac3d89118812b00040248005012a066cb0f95dd06fe0a843c080dd0dfe2b1c0c682fb07465464888906b21f24304396838f16150e8e7408b1086ff0014024961f24ca0b3c37f86f70623538c17dcb49167e22ac58d42cf859e444c3c99110859f1e7c3d59120812b025412080a30526587c449916b2171066e00280490336587c167878118564444887955f0f4a1122167c00500920b3c000419b800a012400094652c3e577416782a323be1e0433b86ab18564454809904d2222)))) (q (q (ReplayFast.packedGroup 6 0x147c04980010fde147c00281891c521e3c0e981b309563aec75c9097009a424c3598047169e01943a340939c525934a7186210d66001c04941b383a600140c480010e76097c39b95a50166071425591fd0365092611c8477000a06e43b982b3091a12ac717909107ce554211cc477036d016e11c800500b60184119c03b0571016e047800104721f643eb800503121f04714875704921234381838b0da61cf439b95a504661034b28845d21be088402d4249800208e43ec8476847308e40028249027a0014133800104920b543a28239000a1b4c354870b04d2148c2708981032109a6000824905aa147c3a2426793025242125c77f18a9092600080050da61aa40c4824b049238a4133424b800208e400286d30d5206249b0949d003e092ca7180a68497527400f86d30d521c2c2fb81890e2e4a6ca288abd2dd108e63828239049638a400280010d521b4c0c48267a9c6587a125c239000a0004124c6a900471c5c0114239800a081423b40c583de031205ec0bd0009087e0c486d30d52544c3854095812a394a109d0191ec60a147f241f98e3a092435a82388047008cb0f40a589fe148c05281de815b02b43cc911283bf442c7c1828520d1025604a85610aae39220d9cf751e4a01441c140e9a976014a05fc22729c5008e36b81890f0202fa003c5c30baa5072002c001000a001c07487730ee2084c011873b0e72500a011c007000a03a43b8877304265b1400087c50f824f4c0348b3909c6077c06c80230f8e07d40fc94bb1b6e1dac38b89e11b5a4e8469782bb0365084e002800101d21f043e381f503f2001c3b994bb04962e4400080e9000a1f1c0fa821283bf1f043e381de81d303a40dbc6670892579c22740ff81fe1dec0db41b384ce4252074c00108ee03a410f82eb000e001438b8269016e094c39f95af2472456404881b284d3000423b80e905d6001c05b93ea843f000423b82df000a1c5c3a087550cf252b433d938081d3001c00080050e2e105c3c0877d043e09a415182d51fb21d0413582d9000253c48ac816b012203a4a1f426b800e000413482d5000a52b47ec87810b0a2094a6242699a32001a10fc717030e1ad46f941a381ce49aa003c00708ee0c0a053c0a7068d001e0d18303000e0004002821f22de1c5c16f8740843f001c16081a283bf4e0c10a41a3800209fc35a82690002001400381a3043e0c0c13581df018909fe181821f0346001c0028001050209ae1358fd6843f001c062800106161ad410f81a304fd0c2e10f81a3000e0a060fc80c4843f001c00080050e2e1aa4366821f0f0645d439f41b381d20fd20d1c0010502001c0d181b301890c0e003961e8503001c00080050e2e1aa47eb86cd043e1e0c8ff873e84ff07e40ef8269807e4802109c7c10425001e00080050f8e11dc003424d812248442fb806309bd001e0009383000d07162f688131085001e00080050f8e1f041098006813b1204241854a800f001400087c10f8e07e41434005800e000400288252cca0e92003c001000a001c04e8fda800f07140038213000e07140fc809d018907160028001048602740dfc71d044e1d0204ec007037e1fbc0028001013a092435a871d0a3e1d1a0dfc001000a027412486b5037e0b6c4b388fc837f00040029401013b001c00081c5013a147c3f741b580324d8a04ec001000a1c7404e80050002071439e8739000e1c740c58269036a0b740df88fc836b00040e2873d000e0a1c0da82e6838b0014000824d000a09fc00381c5050208520e2c00704fe07e414381c50001027616d809c84ff0004002871d0486089c3a34269800a000412180070e3a03a413482dd013906fe01296e1157a50da0dac005000247141d181b4800f001400381bf0c0600043829400837f3ebc003c001000a001c9bb827f00021aa40df800484ff000400381c584fe0012003d61f000e00040028303049a00043ec947f0e3a1aa43a386f123621f643eb926503890a060518e9e800f0a04108830b0502001c062430b8502001c002800126ee0c0e38282868503000435480050e3a1f64121874084ff0e949a394ba847709fc14040a7814e228411d42ed84be027c95242b98e0a1c0c04641f5a70600020efc1df03ea40da0d1c25303450a0684d8799212d09fe3d087b3223507d60ef81f51e25082e2a48c53095e4cca002c0012706001204ace4d0aaa396a002c00508ee0a04977885700021c641058005012a09fc07f82b90a3e4994974821285732094a0a95af29a217dc9cf863885232f2c5ea88ab17b10a06140800508ed0a06b0f820b800a02543828212800b001415c800104b24bbc11387190e81029e62f88a7047501968bc91f4800b025415c80050002082cab682910a3e0004b0f956d0a4a145c04f822705be1d0438c8709041e11c403280a7234e45a406c86510af236ac17682811d820494776420b85720014105829f86220c0a002c005053e5bd418540ad8f621e7c88d40059c52025416c82b900020c2c07f800501590c2e15c809505830b64b0f42b980021f7c93287d9012a02b400087df012a0b6c172819d05da1954b6e8c59054b227c62b4291842e4a74b0e96c4815b209410b822710964f3c1524095812a02b423b42278d625bfa0fec3ab1a6502b604a8227015a07f404a8227015a0c2c06240ad812a089c00087df015a) (q (ReplayFast.packedGroup 6 0x346a052c071116e226405280bd97da304c1f0863b1102154c09c85f310a2192c5b5935f25fe04dc600858b1052045ca8585db02ce2f5c251853f0176196c62340ad8a7e0a22052c8b700d9024e41d821880db024c0368c66812705c45b5407180e2024c0a88542812701c4049971918bd024e04491b92e3217d421d84332d46024c67e8ce51c2633ba049cc1517de3c5c601407180e202261e98bc080e300cc5b68071116222dc44c8c5f009330540248a0912ba02241bb8bee80934cd48e5804881130f841de84632bee542c60192ff17dd01c645b8c5a80db05c45c4406b87f2301a032c71b1d7d016e323881f254e1822029c13717e2305c42994ec809b054475b40499806542c5ec4033971605c45b6402d8aca306a011c8d5289d00160248001800a008c0168001053601aa000c005005a008c0268001053600cc178404d805a013417080050002008c1e58227253a1f7c3e3829b009e58749498746809b00ccb0f88250c9e0014011802d0796000442582270b7e534402692ef0c22189405b95c6809b0004002802d00460f2c12e8259295900ce0118001005a001414d806700661f1c3ef82e505c636cca3086730cfa1b6c3a3926901b2035c08b8411051900ce0198005004600b414d83cb009a2cc4a309059018901360028023005a000416f875505360f2c033825d044e4a1433e81d1105235aa019c005005a04cc000402d80660014011802d10e60624917803b288201340878293247501364398d952c0d00ce0028023005a019c0c48477009a3c9ca3094750ce61a040298033050e066c92f87c280a70014011802d1662019c026947505a20014011802d00ce0134a3a8064809b023c000802308ee0014158802d1f2a013459882cb0552587c019870307161f5c39e840d2ca20824246404d800200b47ca800500460ac423b80670312581ca4e86730d0200cc6cd8286805b0134002802300ce00b4382805b03fe014a02dc02d0e0a07d410d402d809a0014011806700b6081c0ff833d08ee587c235802c80b70134002802300ce0004113847700b6569cb0f93d30f8633240d4885701fd016e0028023009a11dc033820104ba587c2d5882503a2212c2f68c8f2afa10ac3e1404d804600140c48001056a0ac40de804d040e07fc237803b013e5bd4b0f80930fde208c28f848b0e6e02e2026c00500460ac415a96f5009a016c10d87052c3d016e0118005056a0004100805b0fde0114176405b800a008c15a82b12dea587c026c00500460ac42394023809a0014011805b00d7080c035405b800a0134011805b00d751ec36c806128ea0cf4036405b800a008c026823903fe081c0308053871e48a4049404d800a0004029806b00b6008c026807115121a7497788570fb21e3c714818901120b9c14882530e6e0a0c10981e70d7e03ca044c001052e1f6417194f120b210640d281ef287d01c655885050fb201c414181e703e63e54109407183f207ba035c053009a008c000825905d5014e02d8e29009a008c0028189000201c40358757037652ec0298b9080d738a40c48ab10a0a014c38e81f91d3600cc36986a928ea52bca3691b1225e00640358a4d047a20fc65c407180b638a40268023000a00040db808900e24bbc029821f037607f2044c0e9053d016e011804d000a1b5c0e6801f2912000438b818900b61f1c946813d01121e1202dc00500460134a448001014a1f0491d80ad00b629dc99d40ad916a035455840a58046013400286d7039a007ca4480010e2e06243c38785036e02261138f76809b02f47148005009a08140c48001044e022417280a525de4bcc31295c303810296026808905ca00043ef8005040a4a7405e8023033a0d0ca5d8b390506079c25f81de811300140268001044e02f47148189014a02fc33e8088814b02f4002804d040a074c0118001053e587c16f8745037e0a0c0f3851f015a029205ec0010e2e01343e38227011309643a0404d80460004a5d808900a638a40028189017a4bbc38c885725d208ec5eb87ef0a3e013410d40bd80460004a5d808900a61412044c00108ee06dc3e093830435016e00087c50f821c5c0118245071612ac79295b3212d008e002818900b6008c14e8e29011202f40308203028e587c0d9934e817b016c0008023017a0b6c7ca8089000a0a6414e81ef055102f601180bd01130014011805b00020b7416a82d901864d3c04485f90e8a148c28f8ef1286d030e011805b00020b7416c800501863e54062404d8d6a097c3a3402380b60014011804d00c2064490881b380c248ec2fd8ac5039d0646002805b004601340c881b32c3d06460308825032106ce002804d00c2008c02d9361039e1b640c8d43724210136011805b000a00040d9804d0fde09247ca851f00660a1c15495c12c9a06444a8846b0afd0926011804d2b2a016c032c0011f2a01920d9c02300b6001400086d7009a1dcc0d9828703773e5401941b3800a00049b081cf001e480c032c03315610136000802300b63e5401992668047016c0028189000201340ff8227253a008c23b80651c521fbc28f80930bb22af4b54857f22e657d499d4093a5fa2404016406584ba06ec0c487c5013a2afc97e890115d1008e0028001037a062423b80231c5202fcb0f4023844e008a026c005037a06ec02d8189000211dc11c82490fde) (ReplayFast.packedGroup 6 0x3bac5c1410387a6013432f80928187017c03191988127024c00f8ae881272ba40da800f003a0174277407b826a01ea035c63526fe3d9c274860513ea21c2032cdf5048a3942026c8b100d6030c336863b00ca22dc44c820507a622040498ca31cda39ac0268e38812722dc336863b040a220432c806b02720f4c32585a70126030c11d806511320ef40818c27183630940fc8be10e5a08e4ae4836d183a04845fa80f701fa20a40ef41039932329c6528c9d273627bc4769335043e542c645406b8cda019445b8c23116208141e9823b0cda024c0328899077a30945be8c2718362f8460381fd00d656dc9cd8135237227bc5af80db127e23b4081837902c20e5c8ce887d173202ec10e8bcb0e960b4c29c4253826a30e2124cfd51c3509167518e18847702dc10242399982267409b421f9932472c64a40939162024a026c5f302a22c6c58e864b077a02dc05780b31bf649d497f8cc11802397c41494df0692131c0264093916e19b404980651845086e1de81f8843349d48aa42138c66202c4af41fd96fa309c6128c0717ea3f545f041f9984e07f461241f58c6a3a8a049c0930cda01942f992db1766054405b8261184a2d7c60d872d024106e697f8be0812719b4049806503ea22642f983d3073604fc32583bd02a204a4612851503f221446134093812601943368c26812719b40328c250cda01940fa8433086a18ec1eb91b9077a56dc05b8261105222640fc8c1b133a1cb460e8f390ade36fc31b82d30372024a104c4512c7d07d63368065040207d43368065027218ec32585a722aa0f5c05780b3147249d20dec1bd292e3882035c06b184d0816032915683eb19b40fa806504030f4c5d941fd90a207e65f0813729da2d7a0fac1f50cda0194613961500d63ccc5af811f02a23ed2035c06b16f907d6336806517c219b40328899077a07bc6128b5f026e56dca7641ef82a204a20decea503790706a1793c0837b51ac675413d822e3002038c3e110a215d44658f3517f6542c5e8406580e201944588bf080e306f42f992db038202dc0e083d3116201940388899077a04f40298b6e827b07041e988b70c7606f403888b11102154c2f98139027a019444c864b077a5724026856f03ce07bc4008b6f06ee3104396934d1e7227d408f8929180a35c460b41ef9b02121462086350e5a312c60b84ed273647a428341e78c7615bc09c864b022e542c41481670a1e4f4a0efc1172a5e524c0b341c180ca22c45e141bd837a10ec038961523725c642fa806511322f0c1e996a31c2e10cc0e08cff1c2633c20e0c1370c6607020e7cc410c6a04dc0e0c80b180a536460b41bfa56e04da0dec8b100ca06ee5b781a982e22e320c8c00b235e3bda09ec065116e03ce4588c5c814b1284036406580ca0f4c03888b7077a02945d685f325b618ec44085530942214444c8bbf16aa2ebc6d2952d0bce48545d540a580ca0f4c05291b92d7d03163968e14814b01941e98071116e0ef405280c501e62ebca96813382d22eaa079c3d32d7d03565ad817116f10316600886500da585462740a580ca0f4c03888b70be618ec1de80a517da22042b783010aa635e405f961517c62f745f281370c12121c82d40a591322fb405f961501e62dda032c065014a030e2f992da814b22dc21d863b00e201944408553027202941eb85f31132192c1de80c501aa15bc18080c31052045c0b3853f0692214409b935f10162d8409e8b6281870c041de80c30266182497f8a0103762d8a099c63b0ade01340c840c397e6302c304872d0186280206ac63b1102154c09c85f3026620a408b950b2e16059c1ec80bb035202dc06a41bb8e3643ca06ac0d5186e2f44a1d90f281ab3bac06a82c5179d06a642881a9036730347758c0a835347446068c0915d62f22099c13307c206a4304881f25fe30e4501893322b616d45b241a9816e06965fd8eeb17f104ce4288bf316ba30342f38eeb1812474460540c58c76220409c85f31132192c062856f06022f7c0998bdd1052045ca85970b02ce1f3c29f83490bb64c0c09b8be317ca2f1424387511dcd04ce3048a010e364e6c5f240c58c7622042a981390be62f7c0628bdd1052045ca85816718f202ec5f380d58e9e24b498c8a0513b227bc4bf87bd0a661b7c2fe94d7109103163048a010e364e6c05b8be480cb10ec06a8071237217ccb0a925b0aa602941eb8899077a0314032813710ca2de2032c63b113201942b7830102663f540c8c13717ee2fe40a3c80b027b1cb4495406582663f545fd892d1402019409b4133826e21945f940c5818a0c045ef8bdd17ca182422890f2818b03cc05b80c481e72f9c77580f323a22f92079cbe317ba04dc25285890bbe4c4206ac0a508760f5c05f80710be6214431d8899077a22042a980f30a5215bc18080d507c203fc5c090f313de27ec476895d0c124cd4939881916a24d7c1bb846316f22dd409b82bf058e2dc40dc80930c6d03fe1f0885102e204d45078a1316c22d8c87989ef13f2036c49f88ed12e20e541cb927310fa0be42dd85af0b6e20743a681610f92410c486805113621b8426140f3877a03a45c18eeb016e2e02074c17116ca3bac05b8b6281ab2d740b88b7a818b338c7758ce081871c6c70a40bf96ee05c45ac40a580e222dc2f98899014a46e4600961525b62fb44328e411faa))) (q (ReplayFast.packedGroup 6 0x30045b58bd718b60bb462e432182e62e2a188d2eb101635cc5004303860652fa185c17316f10c0e5ab82e316a10be65e3840116f10bc608383ff18d23a82176cab507fa240c97542e3820e27ac7504011804a0064008802105c507d639681f485cf3f2c7d942e3ac1a3142097c2e9231e04bc16ec01b19890b6e1e795ba85a3200443487b910910b2e39685fe85832e244508b8c8577229c44e8d228573582c1678128839b08040e642af8d021a1c3c2926485531d449c6429f8ac2506214ed62918310a6641c91f0852f533c4c3938885271944a30861f2b0906f60de8c5a8523209c910400fa5f21c14172969b0d72231c8d4800f03a253a2146cbdf17e22fb499a8bc48513162c8444283abfa4cf2140d37b1a5509fe44e8e2082ab10940aa427d8412243a135c73b29cd09a62d28b608383090c822415582aa070448f42678082384212fc09d27c5095e190827c84a718549964249854e0aba027c29b009d071641181c4848b07fc22642219046088211dc033121108e608b8f5c843f0efc2d8421b91ea52ba102c5d1276908064138bd28157173c05541fd913626720fcc3bf126d079e24a95e483bf034406e92f6839f229ca5c41bd9806317c4878bd88003226400041bb8ac230620dac775082906ceb3d825d0df632ea0d2d50f2a3d051e2ee8136827b2db40bb8c2482432f640688c488227229c44e8e4681ff177472540f38bda210a074c6411eb2493a065c0332675031609a86688187226c06240938c6a024a032c34100ca18c2019c0330e91024e24385df1016476c2cc408990021152038c829021e0d8a032c341114622a462f404d9c2e06f2024c8a325fd00ce458809300e24934038925b0aa617d404980330c7622ec02688990c960ef404488b70092160407f80e9037a03cc061811302060484065872d018a04dc03289ef11da24ac750880b1bd5048666e8d011a0a051c68441139c7637f470f82531a1503fe2c081392586169c07f4049811201c42fa80330c7622ec0268899010a15bc02480bd03f903ce7378e631bfe38846868e3d0206517a065ce391bf63f5460040c39cae39646fb8d03049238ca024c0dd25c201240908a3925ed024e45d95e3011322ec019820080e322ec038803316bd01c6458809300e2022408e80330c7622ec0268899077a17cc079858b2302044c51c8a3d18362f8461386350e5a3a8c4ce80c517ea30744f7882911da030c8ce808b01962f2a089c8b7006622ec611409380e222dc044811d006618ec45d804d11320ef46118c1b17c22df4049856f183a08e44588c26819748140658112820718cc09b4071823a00cc31d88bb009a22643258071116217cc081858b23023dfc8e8808b003a007c0618835105231ec0a684f503f9040e45880f3823a00cc45d88990435032e0658256811300cc45d8c2480e347440494053aa5e514c1d640339162040c09e80f300a6496c2fa88b7006618ec45d804d1132192c03881a5058e2e34a4a8c5f1752021c04180890b0254d407481ce834b22ec0388103027a03cc029803311320ef40448b8d182e52546208c5f026a214c87989ef13f624fc4ae839508c60bcc17a8375180a2ea44149626827b0224026805325c2017409c80f324b617d445b80330c7622ec32585a701fe02142b780490242299c97b40ffa5c2491c2c080ff01a254ec2184121ad8a4b82081c8b70066317207fc10b0b0214840a187dc811302dc04440f387a602260198bc280e300cc5f84053806606ec45b8071006618ec02683bd01262204269810301122dbc8e881390be618ec44c864b00a62fc460b8c412b92537c0f383770e5a49b42988c04811322dc01980f280e3317c019c151009a192c31d80330bea01c445d8875011215bc09080e907ae0c04805814f10ea169c01d825b015e54c40969207282604240d1802b0cf61a3440b813c81d320a4087953b079a03fcad4814d28fa53040e180e88243013401988b701120f4c0a885f50602496c31d856f2a224a1c43a864b00765abcb5880b909f65b8c04f9531025a481c94b85d710be21742a892e9109253740b4916e81130544090803324b6013445b80890b02134c79b84db010a037443a85f5025a481c424958b151a18ec2e94121916e00cc92d80890b020f4c32f40898112048209ec4671449048645d95e281ff01847b8941281d3189c3fe9588811305441de8899006601c445b88bb10ea47441e9808924b603fc09080e901b24c943c483cd086e04cc6cf8f912142532467340e990a221d41f683eb199a03a41f48cd72bb20f32090c03307a605a207fc51b1e6d03a61f38bae817b05441e64071aa0a00ca024c0f5087900ce31d88bb11320ef40da8049116e17cc036865d0aa600cc03883d7017e2d445ae80e90a520c042b780fe80e306d402488b7006601b42f9863b009a226432583bd02e22dec05f922d25fe162c8c080d5105245ec090808a809306d431d804d077a024c2f8857b23a215bc32e84d3099a012403880bd16c63bac5b240bd8c7617c432e84cd09a615bc8e8857b0c96324c6548635017a32b47848801106a204409e84c8817b219460081172a165b148b940719132192c05e81b300e2280438d80c517ca48b497f858b1e12069441a920c80930134049857b036a22645b6804918b506d61e981032d7d04868e8856f1702) (q (ReplayFast.packedGroup 6 0x6f609b8ebf1821051e1ea902d0226021c11a80b7170e2fac0538c5503ea30ea089c23518b2021e1ea8087205a12b405b81470bca044c11a8c5f103e2f6462d80a7187e0ff43a8862d0aca4e320a3c2350226021c05b84ad07aa40b40de881f17b22db462d80a7187e0ff43a897350c5a15940a3938c837b044c11a8c5e810f044c0438b8a822718bc043823507aa06f413e8113113a40b415c80b7095a207c2f282bd25fe0fcc20642bd903e302c6098bc90aca1d441fe938c85730b045bd411384fa06f411a83d5016e40b40178bf1182e044c62e427d87aa40b415c81bd057a02dc256827d051e2d6213ec89d0c5e0bc45ae8b6316d62d5c1e1872d04f90bc609c889d248a5cd429083d9026e03b418842bd857222740de808705790b561c588c2857b2dec5bb8b890786472c500871b016e4e6c5c042b987aa40b40de8087046a2e345b78bf1182e029cb9a85210553214c1e181c9826e07060769648837b0f5481681c1037a021cb398851103e22742f2813f0c5e0f5405b82a908164ecc6a4846c83830f548169673046a021c0de813f07aa2e345f88c5d17b602dc2058c7f27660db4620846d172e0454695872d05be06b40e481c0837b021c1ea81bd205a59cc15c863f27d22d4450a85c88573214444e862f026e177405b881f0552540c5ab8adf07fa27f2154c2f917124e145c041cb87aa40b20dec235010e2e34a818b6e810f05cc0e581bd010e0b5411a83d5298e041c5f78b6d18be52f460a881f23960bd409a8a01140630e43778933069e0dac1928323174e4e2424a813683970f5481681bd046a0f54017862f02b60f541d194bd016e072c42892eb14021c6c15482b90bba04dca878f3711865444400847f1dd221ac1c58a2507861cb458442b983964bac503894f057a3f541b142a997ca3f5460541cb97e2310460b8c5d10a60f0c17a8135128d06f6b398086805f00bc000408782e6056c11a83d5010e072c0de83d5016e0ae42358c5f17b230fc619881f0c5a15842f1902d014e0aa462d42b9816e18bc15c8b6f09e62d845b1881f10a20ffc2f18ad313f90ae61ea93e9205a2e5c09b80a709320f642ee94cf057a268440588ed25d631041c68c348397021c0ad823507aa074c18181cb08720e94add80b30bf6029c98580fb06620f5423682bf2b760eb20e5c23502b60c0c0e982f10572072ca5786d90ce619fc6b5825c85e308d40ad830311320bc445c81d3046a17ec1b993e9066308040e5408787aa0cc4265833102b608d41ea8087037b10e45cb4087917222641988235016e021c5b681bd18b630fc9f48a070aca5a5c09b4087816e22e444c862f010e2dbc5ac8b6328ba2daa043c62f016e22e444c83d527d20fd409b846d0bba0f6415e83e90e12365c04392e3277d0fa65d48d431d450cc60ad823507aa074c198846f03960c0c15c843908e10c0e1ea902d08bd0ae60ad82b909e60bc65ac836b06050ae605b81d307aa0ae49f4902d08e204dc05383d90bba409415e836b208e40340d6831505e22f6a15ec2bd17d90cc60ad8235113222e422f83e916de2d645ab8c4d06610fa644c81d302b60f54b8481c906e610e423682bf075b0eb45ed8bc51faa2f221d6c44d06d62fc41468bed0ea228144ee80b7039e2f921b9c62f11324fa405b81370bba0dcc5ed8bc517ae51745e7437391320dcc62e82e306d62fb21b9c1ad07f6226416182bd06d640d4234844c857b18bc5f892b917c908d61ea84c306e60af400083ad046a315a1d6c37317d508d61ea88b3046a10fc255437387aa22cc11a837306420dcc1ea82bd0002130c4598235087e122a1b9c2bd09860f545b688a7205a2daa15ec3ad17fe0f5421f82bd116608d426183ad07d2501c23b84cb05be2f541b981ad21d6411c99888e520c90fa66328c9b196204d41f484ca875b130c1ea88b3046a553426183d5116608d421f83ad098e0c82265c3f508ed131e23b83f506e643ac245d40702e60f0c5bb43ad816e130c1ea88b3046a10fc816958116da2b7c5ac834d2d56501c24583ac89870f5445988250c9e02cc2fd94f1227a30b4816847726b60b7c26188170cfe1a34345870b2e125814084949889873cdc07d961509ae4c2a256c3d505aa3b0a255c3c3280d1016396840527e9125605b9590891f0f0c2d6423da41208f2245c3052d1e1fec4234489a7b6212a224c07d15910be62248b7507fa0be2239c481090603747e5959e852317dc148446f904e17dcb2242bd91660af2235c3fb07fe37a21a0c64506820fcc6de445f814e2e2c62f8bd918b631345f742b98bf60ae412e8847210e4b7a227c2992e4111360d683fb207d11261ff82f8885f1cb440f89da882f28445158a6725fe28c2208c62b026d0b065bc8b7705824bfa206cbed17ca2fc42b2862d278909ae33a819f04d50fa64298c8d192e2a544988c90874b13cc1d2438b81f609d41c543cf91664afa1dbcbeb25fe316420c88b327ae0eb21d7d2ff17d9044e2f292ff078616b4620402f875e044c1e1802e8227044c72143af9136229c70583c31c890eb617a83c321910eae1e18bea874b2d6c1d1cb5116b22d747ea8b6e873742f409b434790a60d1a1c7d3f517010e2e7399178870749b49ca926a86c7304c9fa8c0a868f0f0ca76433f90aa207c19f43438786599a1a0c3fd0c890cf639692ca8663) (ReplayFast.packedGroup 6 0x2dcc5e08baf103e023c0d989a111da4a848a580ef07a22eac3a5841517722b2c3a78bbe801f003c5da41b59d422f020d9c0ef026606cc0b981b5016a02c450e8a1f27462dca0dac133011e06cc0b994cf01de0f4409f85dd16e62edc9d9840b2cea1594ab38bbf177206d40648280836703bc0078b5505c606cc5df42e3811e04cc2ee93f5176a0f441718bb68367003c5da8b5501de0f440d982e3816a287450f970900ad06ce5db8b55011e04cca6785530bba559c5dc85f90b26287450f94cd11721c0c0d986b70911080642a881f040108de1e38107026a058429589968403041c09a95cf076503be5d78bb1011e472c500871b1782023c75f8bac801f0804077800f175e04cc315808f1a82268447691cb1761080607781330c56023c0078d41134223b44bd813f178208045d582371d422a7c5b99399177108de0778bae8403023c8fb8bae81df2f040778201057e35ba100c201171e04cc315808f001e35044d186ef01de54043968bad176e41046b34201840203bc099862b011e003c6a089a11ade0b645d588ed233a2f02100c1330c56023c0078d4113461bbc6b68cbd17824adc6b38ddd18c103be6b68b73001e04cc315808f1a8226840778567096a17745d881731dc62eac5aa8819081e17ec11b955481df23b404793351761003e1008bbf096a164c04788b905a204e448582e3001e02448e78baf175a03bc97f8efb17624e3c1e897372766102c140400f8272242c45c92f9156635dc00742e384022d52168ca6f026508065df82d1011e2eb41008bab15762ebc2048bc11faa2ec2100c59305c608045d742e3975a0b4419c8265011e22e42fd8ac5001e2f045c7836b05c50b46099862b011e2dcc09c890b25c2433c50e8a1f175e207ca7e9733177105a60b98133977a455c5de813302b605a492d96be82d3154c1858bbd05a204cc7ab8bc1011e36945aa8bbf02d22eac16287510aea28144bf89dd242e0c0a185c17102650c0e5dc87bb0ad6429216fc3c521d504ce0998bc1078a2eb2099c133177a18ec01982df02b204e4b5f42df82665afc16882df17562ef45aa83eb0c762f040478bad232a0ddc5df8575058a0e9a16fc04305a2287416f82f9a776077cb3a42dfaa1610845aa808f175e2eb4146d2ff176104ce5de82df051a04ca16fcbc1078a0b6a146c2d1177a369414681370bbe2f0431988510c7600cc04782f1197a0b7c405935d0ae90bc69d895170ea50b7e31d919519950b461688bc285b71d4c65e42d1acae2ef2160c86517810af609a9562857702d402b42b9878a2ada14ec62f2a9509d613a922709910a3607d8da504ae12d475b425785fa146ca65424382ea285a117c0fb2761063e0c5822e8017063c7aa92310015025614e8094846f103c8f942018b724b1a0fac5e5282d072e284937e837f126411b41bd862e051e12b8323061a3e4a053c47f01ba1504293402f8cda00ba043c5f508921f72017c02f014e021c6b68b8a810f0f5481680a7005e35b41ea8147037a347444d80871a4106f61ea802f028e029c6b680870575051e053802f1ada2e1c01783d5293e051c0de80a7016e1794317802f105235b45c48b7517022e341c785650e5a21443a889a3134a1bbc38d89dd018621ac16885ed037e2dda0dec0a7005e35b45c380a7005e35b41ea8b51016e021ca4f81cb0401029e1ea902d037a00bc1ea8087014d06f60fa81bd18ad08fe05995be837b00bc1ea949f03ea06f4608814718b20f545ea80b7205a30ec62a933514021c6c1d5939a837b07d40de8147005e0f5420382db17d6527c62a813f18b221445ea919d08022804377871b256e04dc31f85ed016e30ec31a872d2c823b1cae490ec837b07d401783d516d23d4c0438beb205a527c62c8c5503962f540de8451233907d60fa823e8397101c6b782df039508fe0178d6d064200bc1ea8b6d0bf63d4c1e68ac1205a527c09b80ed1166316c5ec85dd016e317c61f923d24ee268461988ed09264cd40e58407182908d642996a083eb051c0b9802f07aa527c01783d503ea40b405b820116de2d645b18b6b16ae2d7442883c31eb6248a100cf53079a04dc07685dd0402214411a96a117da0a345f29449140d08d65ef8c0b1826202c19e420198ba31045f8848f182d07d601783d5293e00bc20382db016e35bc15f82df039652fc5b18b6b16ae21443a889232306073a0e5c8290bf6043c7a991b906ca0804a3d4147805e0f54043c413116611c2017c66d005e2ffc0178c0307aa021c017902d180208d405b84ad114e30145e38bf910a21d442b2814716b617949fa89a1134a23b44ee887d039e0f64b924147aa060a3cb9a839b17e5021e01780871805044e40580ef2355021e0178bff005e08d4089808707aa051c8168c00828f22745bc80b72ce62f745fc94bd17e60f0c06194730b59044e0178235010e0c2c0e58851113a18bc60082e707aa2de45ad8bc7145602cc4918a07129e35045fb970922f2230c05b813717f21594a674087805e08d4602402f810e315c1ea8147205a07d40438235022608fc01783b7182108fe25680b707aa102c3098b9711320bb46d78ddf1446374c396813907aa102c9d985c91a5611b47948243047e48fc566427d97d63f5460841f5828e021c0898b6907aa40b42568087046a540c3a99735005e0d049758a010e36))))) (q (q (q (ReplayFast.packedGroup 6 0x2a1a00bc02f0052007c336808f01ba1a1c3458017004a218404e816902724e6204ec09d0fc60bac17387092d0e19042c3409d813a49943e682a3055d009600b802f0052007c33680dd09061a1c345868f0d0219e4412933f116600943a082eb14da0aec0b58419079e29e406980a714be2b0c0df8b3d228500963f18db6802f0aec00b8825116627c44254017857604e401780170052037432680250b4e190405c4029805e007c21f96b1090619041e880290236072c6b6840b275e4a4208dc01f005e5ac4320811b027e037417593990575046e06e847f090245b43e3961c803f00bc00b8025017219b404786870d16190400f88b302362184b438168823735bc1e8813f01ba00bc01480250236102c9cc828082370f4409f801f08fe19040478029023618f483a411b81ba193441e88350235007e00f843f07a240ac9a2828c803f190423f8483003e149c06982bb8cda023c0b4cf2b1435034e06e864d0272169c0b584190a8229e200fc02f01ba19343438481004a19e400f87470e821904811816911720b0406981392056169a0e5c2d905ca0b9a047c1b5011d05a606e856d0eea4992047ca2908fe3cdc3458679102e023a0aac4590001023e34580dd0c9a536c0148307004a005c05c808f04b604ce0a88466811f0aec06e864d01da536c04781cb026649940128017017200bc23f8f3702aa4c340b44155804a00a400f80170d16037432694db060e0cbcae28a8108fe3cdc2c392f91132055215dc5fb0252481c19641cb802e00a434781df25c104ce15d809d0aa61a2c06e864d29b600a4183808f0f021dd40128017017200bc23f8f370d0e19e400f82d107a604fc11593a7102e1cfc1ec82a104c657145408587263e08ec44c80ed145204cc5928afd162a2c3c5898b21103e18cc59a81ca82670b4c181845b061a04ca181c47f0606437c5978a47026e29940498a4086070c64171c45721190b4e169907908ae42ba169c45b08a641ea168c2bb011e03743c08025002e02e4017847f1e6e17ec32694db09061a2c33c843306060b448b8863b0b4e205c0a58129240e4c2c19682d308822bb2168c025002e02e404780dd0f020c0c017864d29b60aec04e868b00520c1c3ba847f1e6e161c1688a8105c50c0e06e864d029e055c2d342e3804a00a400f80172b8a1a2c33c82db902e0cba15dc68b01ba1934a6d8029060e023c3c08775004a005c05c802f08fe3cdc33c8541056e496c16888bf102e587c679825b0576013434580dd0c9a536c0148307002e009400f832f2b8a2a040df913321f20c6486542d195de2bb40ba8a90858303747d9856d01390aee123825b07610a3606e82e70ada3c620e8d0b5010b00bc042408f811e06d605b800e811f11fc00b8025017200bc79b808f2e3224546c58f19216a161c54082ef004a00a400f80171502571448a868b01ba1934a6d83070cf2205c7f396ba811f023c0da847305cd06d623f8017004a3cdc05c802f01ba1934a6d875302d304dc5358a65145e219451e4155948e04dc52c9277148104ce189909c811f009400b80b90bf60374326847f0b1a120400f808f299a05a4046813302aa3c620b4c5fb08fe009400b80b9011e3cdc33c8705091104ce06e85fb08fe009400b80b9011e533498f802f0d02007c32694db03a2163401484812b8a0234099815582164b7c2ed4133803e005c04680dd0906120401280d30aa21f4c3e589c515562abc0ba8a8a811f4c7c23f8f37005e1a2c06e864d29b600a41838017004a19e400f82af05ce161c9238753150210c4ae283d32c3e205c635400f8266055409b85dd001e02145d98bc3104a05a42fd8bad036a491c2128bb1077e10b408592e10ca2023c5e083d715ae214c178860d0c82176c64284a92805055604281b5001e2f0c0b49247084a04e41eb88c2810b003c5e181b52d2a28745d68d6d13ca04440aa926b178210640478b55175e2ec41a38137010a22cc4228baa82ab05540dac2d1051a2dcc007813302ea2ecc0da8bc2851b2ebc1688b73175a003c099808f02ea2ecc5e1843f227a2ec44008bc10c5e0af20aac3d102a906d64598474828f39cc15d40ef8c7e0f246c9408582724e6406e9730801f04cc0778173010a2ecc00781370c7e023c5b98a1f175a04e448585c9051a2eba077cb55001e04dc7a98baf010a2ecc007813727d23d4c0778d85020e2ec409a808f1762472c5018933103e003c09b80fb2a1e18fc2f7968f175a0bd461c834f077a051a077c00f026e5cd45b94085826610ec0bb817501de02145d740ef96aa2dcc00781370c7e12841eb822e810b2f043048a010e362d54099862f001e04dca87880107320b6a007c133001e2ecc07781b5010a12840bb8c77058231d2042c1b5010a003c5d994b1026506d65e081b5010a32f40da808510a2003c5d98133011e0f1443296491bba32fa0dacbc101de12840078bb302660a3c4328bae82d32ecc099817716a903be5d8800f176604cc0bb8b55010a2dcc0078bb30ea60b040078bb3077e215409985dd011e2f04b0080ed098902160078bb302ea04ca007c00f01de4d240b480ef0bf2043c09680ed22ee0214b848bc110a22efc5d681330bba023c405960103660ef45db8a1d143e015a0b4c16916a906ce2ee862b080905a60b480ef1ada2dca077c1b3134223b45d7808f036a) (ReplayFast.packedGroup 6 0x63c50143cf9142157c9f38a8286470c8c0ad83ce87bf03f42c582f706c601a41b342898bda16a440a88250b160d9c25484af051258421ebc1df02f90f560bb8be082fb17640be915487a703f424b432396ee0c8c1e8c08517c10c8e3a9817716b104be418864f021e0054b2e85fb064622bc53892f30eca4b144809337025e54aa1e7c033010a5aea17fc2ff00550ebe38287ea868b207c9f24275863209d2192ca0312660eca181c5912d4a14fc1b342ed81ba045c8b980f701fa027c8cc806900550b8604f82e485af49b417492c4840317ec09c810b248a4b8421880c7019a0b94096418f9326128c100400f831e003a11fc23f001d09ae135800e802300440074261864a003a12dc303001d093e127800e84b30984007425584b6003a123c247001d0946128800e84830954007422b84b2003a059c0b3001d0776120800e833f0b8400740b785ae003a057c19f001d02b639d800e814b08ac007406d98aa48d40ee8c55060e02b409f863b18ba296c611803316d62fb41bb80a518020f9c40f810500da22040ac80e318b6154c02182ed08420f14939813717ae280c5028a0901ee24cc4bf895d06a2118c1398271001e02bc05b8363063230f41a293a9188d02960528c2285db03b45b585e10c66162452d8609020a0dc402d8a011406128c37788e70b36049c242806d00de12dc0718c3108421bf45eb870905da2e92056cc5d182602b46008307075e2daa056c0ad16d60c1e183931e815b20a46118c5b0c7617cc3258bed068e05c409b8b890b16542c08b85db110202b48b943c9800243aa1dbc03b00863d1408f8fc687670f9c9dc43ab91324e94b0f430b88360c2c160c41b2ae90a261608288860f02145f68015074a226461182572e320c1c60083cd01da0eac62d813718ba0eb6319880b07da214434b4307ae320c1a1d5c3c518b50c1e62d8a4b18b902d691f83070cee19fc411870b0485015e05a8056874f5c5c9e343a5971217ec21e92e1013e0054172805d25b5095e019950f1e6e03ec16a82572d590e8e42883c52cb50e6e085865100ba293c0b3927102fa58aa1c7d6e106c5069e0e381a6828f00048924017802e051a077c01701dd021e00b808685ab005c16a418f802e063a11fc017047d0e2e00b93f080a7005c029420b802e082a02bc01700ad0dce00b93f886cf005c2884363802e13ba0b7c01702dd0d3e00b9508868b005ca494341802e272a19ec01724bd0cc600b8abc840b005c102432d802e24d2192c0170e6d0c8e00b95fe8643005c9204319802e49d218ac01715e10c4e00b8ff28623005c3ab430f802e2eea185c017216d050600b81408607005c3b742fd802e5b2a071c01701c50bde00b90cc85d7005c8c242e7802e3492172c0170fb90b6e00b83c885b3005c20142d1802e36b2160c01713c10aee00b91788573005c8c542af802e1a42015c01700550aa64ba9248854722248b7428d98da0dac1ba83791929098e35896548497589461042438bf6212210cc017043107461878d388397189c2e085cb14fa4d6a0c6c24b2a3206342af8c3a831b546461b417d904a20a4218401d810a28e200ac085147200540a8801c802b0054121801502ee1484508401d851a007458581cb002a05f44d581d082fb0efc0c6836926cd00761468a31002a05f40e5801d04c603ec154401d803a072a146c28d04c7098c00a428d839604fc34681870cf6063446182da85170b141f583a70ae9098e0bb8a10842f20040fcd50f026d072e0e58a1702ea00520e8c1771509072e00a875302ee29d20bec0151156298200ac01514a905a64188189031a10ac08b8366804f216ca33401d830e063400e4015acae021400a8a38803b074418b401584c629540fc8a67002a285c0b88a2504c629540fc8a67002a00cc15f8085030e284498f953b11320074013813f118628ac5258a60804f2be45858369057100761c383bf086634b200aca25002a06240c68a2b022e5cb200ac027002a03746a6833905160bf43f280330c7608bc44c808503960a3441a883b02d200742108416803b00cc0b48369103e0ce415f8689030e05f400a81890d06063400e843105de1e14a3382171ff6213c04584cd119646645018a09020224cc4ae834f08c60c5417b83c5200e40145068d3e851b00cc0c3818d065d0a2e0198187031a34da0fcca55006602140c5818d07b20ec41458af516462c340fc83df160a5c2c552428b8316063452a803307b20ec4042828b160e0fcc1fb83f915f62b54a858a988517062c0c6803307b20ec41f583ed07ce0f845688a972a162be2131c26314a90a0658194051f3d098e0c58187006605ac0e5c63b0be61a2433d865d0396470a0e8c187031a06f60de828a8397147c3ed416b84c6003a0b4c18b031a0ec40c48e1306d22c2c1e28344827702bc007411b821a20d4a09813081bb18ec01993b081a7418400740b98c224f0a053c01703164d6204ec3d3001d023e09d81ce805f15849734025804a115c22d90e4804b4264229908a803f178c9f94017802e009406e90d514b1005e00f801714790096012808f14290096012863b2cbe297c012863b0be6005c06e864d005e04e498b8fa50b4e0c0432e88990aa635ec51181d1147a29ac5328a2f2b2610bc523402f802e4ac451e402989723d42012c017011e53bc51e401f811e)) (q (ReplayFast.packedGroup 6 0x24e422a917d13de27e44fd85af11da253c4ae9335282e4f1c5b58553075f2d4c1d1c19f075d012ea858b5716be045c8aa83d922e600540c78033077a0a9443a8d812076573402580f716a60e2c9e3971b16c90dce042834b00d221540c783bd054a0dcc5be817303922d7a1b9c85500d2063c1de82a5034a05dc5a881c9879a3d4c0e4434b811201a40bb80bd16d902260428c2480d300cc62b8875054a063c1de8085013a308460883e100d22ffc205881f10ca30e409b86010112543a034c08506960a9408b91730272109c328809d10520dcc1e683fb026e18fc2f6834929c240ec9ee81b5027601a435b849d2ab6035a1b9c829010a0d2c01982a5022e45cc05d8139084e2f54328809d182230841f08c5710a200540c780ed074604dc1a480fd01ee128c1c58c4528561d64502897f2bc614dc2768c3a854b0dcc20e88a50549107643a8085091a0dce04288751eae01921a2c34506e602140ba8a3a868b0dcc0428a3b08c6119c519846b14d2021451d837314c622ac2348a49143211ec23e924725c2107473e83d9017628b41a28a2088cf021451d837314c622ac3178a1908ce284c236897d051e1c6c49c82179d7e085a236c46b14d2298c0428a3b08d229241b98a1908f611f497080bb24ae50a429b828f148a28fc3ac95eb144204dca858865145911ae0428a3b06e6298c45584691492286423d847d08ce284c970810b067633a405d8a3308d6495ca148a45147e17e4af5973b026e03b411a8a2688d711ac52e8a1906e6119c509833b1466021451d8a63115618bc2348a4912fa25ec38d89a11272506c4009219147d11ae1b98a1908ce284c9078a2d19d2288497080bb248e0f640428a3b14c622ac2348a4908fa509c162898312ba5c4c1474467810a119c51d446988d2021451d446986e628642318a0b02164b0c0a182e50a41119e0bb837288c705dc5094373941611e452b8463147618ec2f9846714ba11a450c80dd262e038cb2f888114c622641ec8a690aa621442358a490ad62914396850b12e625dc47689f725d615d4879837288d3298c2338a5d14ae118c51d863b115211a4534885107da11b4524846b08e3154c440446d94ae18ec440846914d2119c52e84631476295c23c847d0aa615ac52286350e5a141c4bb89f72d9a0f14513446b88f611f43a792790a5d11a6b2b8a5688cf3d5c52b44638cda295a230c13b005504ce099818e85d74eec1c582ea88bf5c24172445ba29e2b6418c418d8aa6063426a81be88b35c2402b445781c60372229c03b008604a211bc3f10c86207c8e58ee3046e281a217c42f07a111464528aa6889f0b940ac442f887610bc1eac65307aa5aea21fc0f7071510be7ab8bea87ab1d4c1ea8b5884174dfc93e9248800f577c31088af0ee256e42a4800704150b0605282c086e728845198a19145a3fe4524435d90b210ba097d637025d07460eb81d08367229c0d9428b913e0a2a047c8a7011d0a7644e829c84d7067c135433da82205aa0b4c16906790bfe0c4843e845f18fc11740e9a42603a20f0c1e10a01082e1058372843f0da410f42e385c643a2160c41b06ba0b0417f83b085bb135416e93e0889b0bdcac14449841e0bba21fc09f00ce00aa129c7f104a61fa221ecb5b16de21945b642439052090a21cc53b2e2904ce099832e885f193c8be92ee86f3063c019837506f24eb220cc1371832121c60d44179b7632240bb8dbc882b16841b34413834e47521fdc18f00660fea207c40f082609fe70f827f1c39104e1f783fd1c79103e1f18e2e818b063c1de80c487ef301c61383f717950c764a8857e86370c6c18e440599b63b921cfccdb086a3b92199c08526750c8607c82e528260c82195c39f272d0ca61948f9b204e0cac801432986663f4c1948fb686670c9c19990ee85a300543b982d1080a570425e888e881b07cc143431f95ae3292140c2811ffe103486d431b8636407c18f8ff686370ccc18d90d0863b3eac7cc831d1fa110361998fb0881300cc2048e668817063c019808518420c8c6088b6917fe316444f92fe8813063c0198e37194238746c38e5c878f077c1b141bb83763082125c407078e092a203cc210aca308a1e3c407078e4d0c0168e54878f0f1c611440798aa394c9a183c6880b0b44b27440396fe159c5c4440180660f1c0d2834b0abe2e0a1fdcb6906460d1c60843c79842157c60e434b80662e1c0d28c20867f04f462b4335831e00cc1de8177026e12346608c268613070c2fd918f06120cfcb3d41a5834a02f419a41a5834a00cc0ba8bfe867f090c33b844e866b05c40ad803328dd06960ba81a484e307e45ae41a582b610ec019933b00660274608827111320cfc04e818f06d20f9419c815b0876005401983bd05ea04d4191885318fa22a42308395103231544a19603125224cc42b834b060a0694b2e82d9066a2e8c0ed824120fd09c6019827118ad0e9e0c78369077a0e9a138c18f06d20f941fd813505ea056c1de885318fa12cc1ca88211286251449f892912660f1c4f7834b2d1a016413881a513be0cd4436803503aa1a849de43fb80660274608433f813a063c1b48033077a0fec19f817518210fee019817518b1069621d80332676063c400880b03490fd62f68ff087d7209498443e9915e32d2191c03318ad063e191803317d5041e40f81071402) (q (ReplayFast.packedGroup 6 0x4e4088833d01d64eec8ee80d1066a10c460c81bb0026006c14795df0102022c0db8587001a047c93b4395827204446038bf5067a03ac2c88013184228e41e18d87060a000404088230bf62b5c1b38557037612a460e4391a3ba004c51c83bd03ca16b444b8c232bbe5a921a1cc25180e05641de8305036a215c60d95df0b5a308a19ec01b14720b9407b808117c2361c09b41c98036301c6108a39241e0794613821d17c2215461283c303920204a7681370c7e03dc2f682da866b04442c8831782fa5c32080cc27103e087451c85572532040414e42e7a792306a058c0b105ed0b6e0ac93dd05750a4641481190a1e561c1a44269831e012c0de8c5f026e2b5c60b4239915e5bd210ec2a5184d07ee0bb800e83f301a461241e58096309a0e7c04b171906f6019804b18b105b60bb808082c3012c5d440f383ca07ec77e40e9837a0c5a06dc0db1c9e0f0c71840db878a0efc71f40d3867a1c8c38b816a811f05c4040c08501b62dbc04780e9010202140748b6901b62dbc0478a1116d64cec0b6842d16ca0b9c09b80f301a62d72079c55f16da02145af88ab15ae2d62074c0db2cae2dba06dc0db010a2d7a06dc1b516b22db4152800f16d23d5c5b58b630e5a192c31d804b011e0f140618eeb13de2d94476856f0c122d845ad809303f204dc5a885ed07da036c09f841b2b9243f206dcb6d054a003c5b48f5716d62d8c06189ef11da21443048b5b03f22d441f6887d0e9649cc2d985bb105218ec7758b650ade2d844fb89dd127e036c21d88751102154c3968635011e2d7409a8397072a19240b0821d05e613ac05d85510bae03a43df86e329822d4a074c2bf0a724dba047cb6d16ae023c5b782a5010a2d7c0078b691eae18ec5b595ef0ea215d450289dd036a2d8c39684710f75023e412833516da02145af80f32e462a6c4d38b6916d657bc3a580e9026e177404781b516c503a65b6833501e65c8c5b4862f104a269c3a5808516be2a6caf78b6b0756216c09c8b590c9e2d5c508858b0c7e17b47fe823916b60f8cb89895912b627744a781cf1a822d8c5b083d301d213dc18c829081e70cd49078b57010a2d7c5ae83dd066a04e45ac8b6d078a28445ad82f5068600cc12c8b690c5e22ac1d38b5301e62dacaf7971312ae256c38d894f27aa3afc8798d41100204dc1348b6281e7209432788af0e0a067c3f887e90aa61dac56b81370c7e0b6c079434396ba2d645ad808516be2db419a937316da2d745ac83c52d1e49b406e903b16d2000409b834315ae22bc9e493fa866b595c199429fa41e4cea0fcc2a52a1612845ab8b5d266a28040da871b16c643cc5b641918bda0d8c1eb83de801f10ec00783c507a9003e21d83d5054a06440fc8b5b0c12281c4a7862f102220040ba8b5102721944508843b009621d421e9623026e18fc2f6903b27ba03dc0da8b63053e04ec5b0836306320f7c14892b303be208c0be800f22920ae20fcc17503222d44508885100960a944148b5903f22d8c9e480b101da592409b85ed07bd07e602581912c462d640ba8b512a162d5c08b9173105204e450882a508a22d940a180cf2e1a2d8404981370c7e0bdc0ac419190a20a940c881f9066a07221b9c05d005507260e4828e866b0f1414741f983222144152843b0ca65aec1e281c8832305d4317843b0ca606445bc860914021c6cb5d806907310646025822f026e177492383d9021619443178851054a1d4c1e2806910ca0bc477484550c1a19042fd89f910322fe44a785db27ee559caa784a917f504061ec80c785f22f2a025c09d009501a6400880b03f1012e034818f077a0a94323804b0322215406383f9026a30e4601862f02e62d6c08089ef13f2036c476894f24e621f42dd85af0b661d2c0b09417133202ec296855309d615345fd40c78096031c19a8b5b00d205dc1a5c08517e90cd602580c716f22b9c03482a5018e012c601819116f221540c783bd2c9209c60768520842f06d45fc40c78322063c1de82a525fe472c61c8a010c021c6c0638b51171604060c783bd042e4f52063c04b002a21d40428201010a064415291cb140624cc500871b077a063c61c860105ea4bfc025801510ea2d7c5b6843d06d20ecc1c893d5026e04045ab880122e6033406382f7207506460c88b5d04e20cd45bd427180962fcc1ff8270866b491c1ec8271982a06440258bf300d2063c1de82a525d6280438d8ee91002202c138419180d205dc0428c06809701a4042804b180e06440bb8b5c8323012c034818f077a0a9460a88510391012e034804b0bca0dcc042834b022e45cca8582a5077a063c42a81c902721944414887502ee0cd45e585ed0c7e0d2405586210746498c0c88a010e363ba440083f4832345541ec917310aa01a400a818f054a21f499a942b0e96308c60e972f036a050c29f8c191b7e306c1ef856103210e8e042834b0c7e162c1b981390ca20964034862f10aa00cc1de82a510ea5734400957b10de45f44f789f911da253c99a94171846154c1d1404b86e602141a5811722aa0f64a8582a5077a063c0348855039209645af8b57009604dc75f8ad713de27ec2a988ed12ba21f499a93c70e960ebc5b5404b854a0ef40c7806910aa0d2c04283730392542c5ab8b5f022e45541ec91730272194441482590c5e21d42c5863f069202ac02588012af6) (ReplayFast.packedGroup 6 0x46e403d959d027618ec00a91b9079a03d4414810f0026095c8ca931f24b617d432582e5010e0c84029845f00c6555430d85810aa20a8c8ef9655232d01ee1e680f5105246e40878013002a18ec8ca80330c9604ec16080870612014a016cbe1001b0084b2b802d267600840068c07084a28e454d80b308b60bac17c82830775003609c8bf5005a02041b68c25184218bc0108a39070e361c1e182f5026e18fc03d80b3001a088c9358bcb07de02c440093d5217642c44fc88af1112253c12581f4816300b45fa8c25184202046c38137078617b401088250bca28e4b1c903b18460f7c2d680190162306a03dc5ed0b1600844128a39113206dc6ba835d04422b14157402d97ea00b460382f5184a0f0c42985fb004207e4610862f147201ecb2e8b9906d6035c00080c5124e19bc07680c716fa33a408592e1001a04ac9358140818f096401088af184a301c1e18853104a2fd451c815b026a580c498885717960b64120939c818b24bc49f80c716fa0fc406240c7818e008206bc36b05ea0f0c01093d5057a27bc5be892f018f491c67483d92c5e2f2a03dcbf5005a301c17a8c25078617ec0fc8c210c5e008461181b727aa0af44fc8b7d129e33a4085800d1a822f2c9358c192bea2e641778293035a0b0c819402d83f23084612813f013a230c09b807b1846031c4d18975036a306c01682cb0365031e0db8c23184204fc46181370bba30943178a391a824fd460c8459183501ee010833b10b620945fa88af0726577cb2e8a8907d22f2c55680d917325d040d68f651eda219c32a8f6b2b1a3da2010c21d184e00840638b7d036a18ec60d919500f606e46118bf5184a04dc081872d103e0ffc4288ea10b1228041548c190ade30742ac815d1545031e0108f5700f600840638113026d031e10e8c2717ea008406e8a3901c60f640638c2525d628043778975140e214431d85f30cba154c0408105103e194c0ad817b11de3d5c61180ed0c8e28dc1a285890b26178431989970b36167406b8c1d0aba129c60c880323a21cac278850d1835035e2b783010831031e01080dd008628e408592e101ea0e2c0ef96c522d1008606380d70041031e0f28a392676031c09b81b50285031e0758c210bba2df46138bf5103e0ffc612829d01fe308c0da802c804330840838bf5043a309c04080b303fa00842108100804302cc0fe8c2717ea031c61080810bca207c51c8021043605941c580cf184a164461380b3018e308404085e5103e079451c8185053a280437781191836101c0dd84f92aba5c3419884912a6d046651c93c9016203b408c8136843728e48b9825f0aa60a7461241fd94720be41758020818f28e41ec83fd018d06166138851043a28e4460914b25d62df45e583d901660be2083cc2717ea207c10e81e5051e491c11783d9026e18ac2ee8c2503f22144975829d14021bbc38d8d670b3221ac076850305cd03fe7ab8bf5043a309c0f28b7d267603fc09b811117c230947ea8c0681ff2fd46138b7d07fe3d5c610881f043a07942c4862b0bba309407f8ea1053a301c500813f0dde041c07681199ace2f82083cc2102b2183c3208c1b0aae06ec60e8e732a2a1f0c95e40eb843a20a403d8107184a3d5c99d810f17c2249461085dd01da359c37781b51346306ca6795670376307491281852ab901ee0758137020e01ea075c829147203ac07d811905da035a08cd33b022706d40dc40eb8bda18fc41481e51472056416d8c250c32046428781b5022501ee5be81e5184a03ac009933b0c7601ec603813f2d9103ae2c98c2316fa087461388510c6603ac60381fd183a0f3c61085f30c7606d432e8c1b0aa639d20fec64d03fa18ec0da856f022507f699d88bf0bf6043c98292c5247653d4afd86ab083601c49ad820708c903ae6118b7d184e28e41c3807b18424cec45f83cf01d63072083c829043a309c51c8139022e035c250842722e603742f98f570c76301c5e583f70176027c0218c230cba215418181b50716041c60d407b984618ec10e8c27036a306c089807b0ade30720a1d50f1e6e0b54b5640d78942035a089cc1b184630642b18c270c6a1cb40898c1d0e9e2a842528aa9184207f420c41139832308c60d81430226308445f85872676487c087948d2ad6590c962411398361cb46138851043a06e409b821b079a02040898be08437177c6138851043a03b4965880b17c1050e51c950b022e128406b9173028618ec06e80cf1102010c01585f310520c0a0dcc63b232a308c60d8c250e5a18d461385f3043a079451c81fd17c230740dc8bf51d462df406e93dd01ee0e2c0e4c13b06c506e631d85f30cba46543258291023f0b6c09d82f6822357b499d41079b1e3072080c1b9180d03fe6138855043a0fcc40f89fd0aa6472c3218237020e3072075d1b9079a043c41482d7247601c41b0962704360acc1588d2705b900865e58c1d17ea3084613821d2532008206bc00d180e04e46108a39241e542c08b8c27043a0fdc5e5816710aa02cc1c58c1d06be00860da8c1a802703e41e6400d839200845fa91dd0222004c6038139184228e4612833d01d600340ac81e5112e5a94144833501fe0d0a006cc2517ea4774009801b184228e4320863f183604dc2ee800d183a035c44b8100801b30943208c1b0c7e04dc6108c0717ea18442ee8391072a)))) (q (q (ReplayFast.packedGroup 6 0x2e489b913501061ea412090a281070274026805f031e00cc0418c5516d630040bb80d68107090404140b9813a02e4010950d180902e601083e707b6305a050c04d0195020e04e8063038a017c12c80150106205412d80a10ca20e7a050c25900c607143f4809d0c7e162c0a781b5027645f412988611ff9020e12c80630fd21fc404e863f0bda07142c58015108640ec2e8814d0105017e031805f04b9020e8be820510c23dfc7fe80a10871017e019809d0bda018c0e2804d2c3e09642c58015102a096c0ce80ef0862103c0798083033e093c14380b900be06b4a6a40838066205412c961f00c61fa431f85ed009a162c00a803302a2053c09d80b3010608141b3933a81e738bc13f40ef80c617b48e4405f80660a1c04e863f0bda01343288cdb086a3b84756805f03b64604a5b8eb481b310ec1ea8bea817300cc1bc82868107173c06c404d8172013202fc063006610147708ead081a3a72026c15100c601340948925253e017c119404d83de02140268083059e018c0c7803302a206dc6c8404d810a0132063c04b18bd013604e8063258a4204077818f02a2018c14085fb002a013418a80c6809b063c077815100c64b1400a8201009a10cc18d40ef8342020e0a880830251031e01981b681070544972801501060aec05c953308c102e604e81510bf6031a017d61f0053226465a92a92cae189442b80ef01e600a400a82d9005e04bc9eb81b504820544059813b281654cc739802a805f00540429657016604ec10c933a8053005444c96f501e632d40778101065a1adc4129369255203fc06987cd0fa6067c312861d0c22193c059813b0052201c2fb82fb089e0932014c0f311325bd44129369255203bc04280ff01a61f4c65a832d02021adc05c842f0c2235d43e6819f2cae000430e864f01b605fc0148443184a0f0c4338e371c6600bc71a4101996a1844412832d1aea5bd49b492a901fe034c3e692190d7a06d498140ff996a215cb2b8187065a0b6435c9219036a0944a0540f3810a595c0db40ef81de226465a96f50e3e06d4113873e8017002c10a819a81df226465a88572dea00543b58260805300a47a7912b097e44c2014c0291e9a13048964029897600a2075d09922321e74890407f80ce1f0a031c08500fe018c06540ab91121f4445f406381560794055807f00c60202073cf0703e203ca062c5f72e1a21fa055c8af015645cc00a80b302760c62055c0ab02ca005404f80bd81660862055c151015602f401988bf1afe01fc0c7889922aa10ac44484092e72104412580c50bca039c32b89a30dde1c6c075813d031e0ef495b939b1c6903ae09b92b71cad039e71c8e6b068e397a055c033117e04e441286510c7e0d248aa8885085a02aa06cc5ed0daa03ba05ec033117e01fc44c80d9064600cc62a8d7f01ce45541ec842d026e063c1bb8033077a4adc1a3898f017a105a073c03318aa063c6558c9b1d7e27ec4ae813900660ef48aa92cf07b210b41ad95e91919036603f816c817b2574af4407f817a069403f889901b2541407583a501ce17ec0d2818f101603fc080810713f2040a083c94f131a533ca838401080612148c34103834a063c75f809d16f504060c7880b034a00cc1de810113461c6c75f934d013a33da080c5dd27ea5b0207fc1a500662e1a075c8af034a54140e740d995ce0364019951f006622fc32785fb002a162ca8780fb0c7e5854492811b2302042423040e7834a00cca908d1e81b32b9c0d288af039d02f60c780bd0672003205ec0bd17e9035e71c92ff1cd902d604e808500fe0054182926b03460cac33b867f0d0a1ff400d82fd05a202d49e98166816b0c143fd960280ff20ec03f40b1802a00cc0a780b302a204ec0da862709fa4cec929838b06c501fe03f8255026501fe042807f016a01fc04e884124da031c065407f813a070c42088390162193c06b807f0bb604e48aa8167085a22140ab80aa80ff039c0d1807f1e0a59b206bc0b111120274420801502a2031c059813b0432032a063c12d021e068a062c18f0066326464f831f194102d605e80ca816320ec44c803302a202740da903b117e1c0c02581bd1882563c1344087837e0ca203fc355034501f62178bec80f722a416f406382ee06f2029c187031605aa00cd719004200cc063844108a602c407a8053002a031400c83c70bea021c098805d00c201fc031807d02965c6431d9195060e099498f864b036a01ec05a843304620ee442f861d1bb60cc408d88390d26035c9c180d901d6040407f8d4282030b8c7b9905d20f2420c43487f481ff0dbc1ba8bdc81d70b1c6a140d98066009206bcaff065e2e4a063d25b002a031400c85f5010e04c403f8c7308a602c407a8053078e0174030806300fa052c31d9195263e5c64019864b0456077412881b500f6160405a80c705f6046c4f488390d7a0cc2063c61b0c3a15441dc82a1009a3af47598eab03a23b12062c453016203d400a8460810f114c05880150bea192c2e685d9010d02c600a863b00660564492810d0575014eb8c80b100a60082058c0150bea192c96f8129261e021e09d832080a70054058863b232a5c640198053027e10d422082ef00fa020c15d405380660054058931f24b65c6411d813b010e466c2208437036a014a058c5f52e3204e406e924525b654741cd82e080a7) (q (ReplayFast.packedGroup 6 0x29482890fd0896486c7a280cb2776002c84c844b010a0b245be8c0712360fc446281b0806f02a40b183a9047900d60058039006a3d14011802b202e021401b81dd11e223ec837899f034e41440c480670796013c88c869b0d8200ec0cf86eb0016027c25a84bf2212146c023849b089a161a01dc00b05de466c01d40398016405c01a8f45004600ac132829b20a251a404e88fe806b002c01590e5007200d403e403b8ae6051a01ac00b0056017401180352232083c94040358f1e002c80b869b0056439401c8085032a23c401a82ef040641440d3803a806b002c14d829520a2069c8374023801600ac80b90e5004607a40f881d70063426488c83cb20a1008e005802b00463d14872803900ba405c01e8fc7002a00d4018805100aa5b640cc91230d4e442426b941f00824ad42cf80a7021204b202ac00b00463d1401590171f8e00d401c88f711c655dc065800b01c23f1a028c00b0056008c7a290e500721d2c02840318016405c01e8fc7006a00ac0118f4521ca00e43a5803100a344e403e403180aa23c4018403d8016439401580231e8a017480b803d00a2446403188f100e605ac107808d09ae09ba039c00b00463d140158039222201cc84c87a300f901ce0428295085e1122031c00b00a244640118f450056439401c9111202e071c02a809b20a20e8487e82ab00fa10bc3d1909900bf021422440558016203c0e3802b20de05ac1e5880d20a10146005802b00463d14872803922221e6c03e40398016405c8618327002a3f1c07280ca8063002c8729017032e49540c9910922322b3419384d7010d008e005802b202e01bc0188039213201441e5905121ca078c0c186930d4e1a9488491230046064c86183270ff23f1c17491490b464d92011c00b00aa405c018802311f1014600591110e96446489c869b23d500ee0ee906e8073002c15f816b202e07ac88887a30056014488c805f0016021488887a3057e1d2c153803904ee00ec87e405183d608b201dc2a702460df401d842b004100e6005911117ae2e443f58707036a018c5e6402b8016405c7c48039213209e40158f4503d60144888852d0f464d0448d8917237626b4332943280a3002c7c48039213200ac7a2901703d600c4028808b023a01cc468809d91e600da045c00b005602747a2403b8016009201bc00b2512065c88c84d1221100ae005803921323e2480b80370f1e028400580b1006e00ec01c8f892132405c05a9119014600ac04540a3801607b434d84b509a651640bc91088057002c029803b2132405c0f6816b014600ac06f811d05ca3f1c01a9255001600d447b88e301e20c9c87240b580161e3c94087e11a4e074c892905121ca1174a9c40578016015a058c00b1f1200e484c874b202e00dc3f5800b0f1e08cc050c0612dca414201bc00b007600e484c8f890e9600dc888852d0f46311c26a854f2c4206fc258925b011500de00580391f12426413c90170e9602840e98037040e018407581b504ce44241ab8196806f002c05081d3007242647c490170e96414402c80370d8e23fc479800b2132065c88484d101d63e9a050c00b007242647c490170142414402c81d5006e23fc47981972212134c63980908143002c01c9099202e1d2c693911901d607b45d2403980163e2480b80a11e8a00ec0ee906f0f9224348dd88c50162444405a90511a4e552488c84d321ca1a6c88481f10072451a05ac00b016902c60058f8903ba41bc3e4891312a60a1438980a11e8a14b4a41911901621e3c05b875f01061b1c82840b1801602847a281dd20de3e243e4891312a6520c88c890d118a00ec80b8ed31daa02c43cf912501725244aa4934f021e137414c40b980163e2482880b584525152058c00b1f1214b40ee906f0f92244c4a982850e261d2c042875f0d8e41440da934f00320632050c06f001602147a2800b1f12014405880a1001607740da906f208614a429691110fca160a04ec09d010102c6005814701430064040800b013b04948724087893e3f1a03bc5290f05018e005818080bf01dc828404d80160554847404b80160562019c00b02a900be00582b90762051421b400b84aa06d4042804b014200cc005801500c600bc37d831102d202d41a040338016021405c8063031e00ccb0f91b50bee0544b558086805f018c005825c8037039c00d4029816e4e7200dcf0700363c44780401b83e62c9a005c241009a0214019827b029e055c031800b0c3618740e5400b84b2027404280b900c600cc00d8ae1001655ec42b8029102e222c35587e9036d006e0a7815102ae06d404280b9002a018c01994e104422054b56846f055e0d74b0f870300bd002e0318259029e055c0e5813b036a02cc04e804d010a02e400a80332ae22b8405884fd2d1e463cb2a823f1052006c355970d0116094c96b802f037e0d4c005404b817200cc246804b2a86031a05cc08502a2027405c801500c6063c019824104aa053c0f788df181e3644b47933b047e0a7cb8581671f7608440b040d7863253e205cc15100c609540c78c0f1b221fe401d8085013a0c148c7801b009a018c05c8be90115032e01d809f06e502e600a803326763be41c740a1810a0282041c06122a1017e03181c5013a017c0778305086210cc0a8863f0bda4f7400a925302760f1a02fc5ed00c64724031805f04b2) (ReplayFast.packedGroup 6 0xa60148bf6811702540ba803700e7595c6174037806e30d2014c037005230d2001c72d000500a604a883100e6595c617920f005233d4aea841f02ee013c63191b91676566a014c0732cae483c04a808b185e22a41e0885300523d4c1e68d0f0382337a039d65700e60252048c095058a2f32045d657241e02540458c2e806f025c31d809110ea22043298c33012a005401b817100da06d42c08be316fe0f141bb809b05162f3201bc085006e025a048cc33012a3d5c0484097812a02446194095810a3062048c1fb185d022e0ba8d1280eb05dc617407382ea30ba02ac60906e20414192404581661182014c17718c5009610486088037548462b4005904a22bc00292fb0036005400288af104a193c21792f3108e0b6418783110f82163c34287f70ff2001c3b991ed00aa022c09f8153036a4e2a00dc8af000a209400a83131095003609f8044800b02144579657085e17ec002801b033e0cfc14f83c50019006eb2b8005115e0132006c085051a025a002c5fb2cae001454d8332800b06d40428015000a001c2fb9657012a0032002c015061e17dc2fd85c3115e595c012802900361f4c0cf823929a6024442b81b5000a0c72014c0ad0f8a0892012c015061e22bc12e401b8bee22bcb2b81b52815001604296570bf617b4457842f2c86205cb2587e9005219cc03a80051b66006c19f83c31a9500362f688af085e01cc04e8263001a0094878830d21b1027604288af00e617dc2f695d3085e0034012913b228a036c04e84871016395a039c5f7115e595c21780a101460034a05870500e5028e457801506260972050c0850bee17ec4579657107e502c0cf8dbf01223cba006c0852cae17ec14f8085085e595c019800c813b021471a83c31cc1026e09d80d101660d8a04cc085036d002e005811e812f002c1e4407b801601ea046c00b0769022e00580d2810f002c088407f80160c2a013c00b004d005e005801680fb002c178407980160b4a03bc00b070501d6005826a8023002c008400180160002039c00b0699019e00590d680c7002cb1140598016583202ac00b01d1014e005814880a3002c83a404f80161102023c00b1185011600582b88083002c873403f801642ba01ec00b21c500ee005909c8073002c8744035801640f2015c00b21b900960059116800b002cb2b88af0009008e0058142801310940b7400380123d5c00580092cae19b400190fd00460082001c00b0056002433696570be6009400191211da63b5401a8433086a0ce4414826505420adc15982ad00a63e24828906f00b2025c11f81af0bb623fc48286d5234223744e680c10e1a01da01ac00b0012595c31d8025000644847698ed5070e04fc8be803504ca0a8415b82b3055a42647c4905120de4de402c8097121a244446288dd2cf2030435f8076806b0024015866d2cae10dc00580090be63b4c00191212cae1e2476a863b027e45f43c288330d0608fa015c00b001219b4b2b8021003202042f9863b004a000c8908ed31daa056c98b813911020edc8be802321fa1f3c7c49173022e0454997905100561e243c284310a761afc1d494f720dd00ae005800322420a8402981c8804b002c004808500320204012837b21c9009600480852cae0082004c085001600240158024806340ec09d83de8057002c0019121028e002401180ab21f9008e005844721c900260058147000644847698ed50042222487e8009248e2df40af8f89004222249238887005a043c01182b52b35008e4438c1f0bf6176a004c021053e00b2001c00b00624444015802304a2091c84c906f0f46000ca258f888007002c01182512132091c837826d006244443d1804500561d2c0018f4500121fac01a81ff20a2069c8f140359df206d492d83848013421c01140038016008c1289099048e41bc136803122221e8c015936d059a000c004891b122e234c0d3807520a2130404c91188063021401a803100163d148728025024a02045f091b9001900de00c8080806b02140058023007e00c4015874b006a41bc01b803920a21b1c01e820d223203ac01d92ad18e6442434c84128077002c018874b004600f410680eb223200e48289099006a41bc38984b509a600ea01ec00b0072414401b805d0062426401a906f0e26008c01f874b00f24a0425a84d3223203ac01dd1090d32078201cc00b0046061c0188035006e032c02e803f213200ac7698ed503fe0914aa385f90212133487295ab08ca176c158835921fa0ec41c484451a9500de0058031006a41bc011803f213200ac7c48097006e41440ff954706fe12d4269911922121a64a2c89b7101e4c9a01bc00b1f1241bc389802b0d8e487201ac247004500c612880228057002c01181d304a24264018802b223100c600581f721c900ae83180238016405c0158023006a00c47a2805d0016074c940911903e24392018c00b03e607ac0ec8030806b002c01a816b004600ac7698ed5007200ec828803701660bfa01bc2490a7a01fc9dd8381006e054c929403b801600d401c802b00a6426401d90fd004a002c84c8273010a00ac0b580230aa63b4c76a921b1e8a0174ace96c50a7a00dc28e82671b8618ec31f8153221200046e38dcb1b8a3f1c2cb859525b24fda01dc00b07b2112c90d8f4501964eecace4039801600d40b5909900a600ac13282a70556))) (q (ReplayFast.packedGroup 6 0x6c5bb8b89078a202c9a681b517010026001801b1156194c4148001015605d400283cd2372004c7a9810f01b203b407a8137078a08d4b248b7b109e107c03f804f06ca080c04e4007800207ec5c64003836a007401080950006154cb2b8097010a155c003808a80070084b2b80970002024405a800301660f341a5400381660d2c0109657012e03b41e880050132000c07d80ad052e04da001c0ab0041000600f8339005a000cb2b801b003e00340048001067230441e08011026e5cd41ad937524da00fa008c0ed0c662fac405821e8003037460883c100020ce45f5937506d214840408031026e40ecb47803e8013000c008800300ce03940768425004e115c1f5801f067602041b882f3001a0ce400d8beb2c7a20ac1e28009042604da004c06701ca009c21286510c7e03f42f6805304ea0022006c00d02d9004609c804b0c22109401380110179003629092e101765cd409b800319d20cec00d88ab01da03d407c80150ea601641c582351ace59245e48c0d130a1814002897b284e304a001c01f003600dc001817703f6020400681b518810036b9a81370bba18bc006828f078a0da40348271066d00361799735026e1774085833902720a3c2fd83c506d201a417a8073071a305c046802917b657d45d48293035a00d2001c037003e0ce409c86510036000c1f3860914062824499895d005e2954021858b0c7e5cd4025808106b6036407e80f701c6041402a971306a20bcc9ba82bf035610842f690ad2c5a1c140da813b008a0f7c1b180cf00ba209c7f78215015e0032021c13710ca0362017c01f0036000c3048a0311ce2804377801901ba020402180ed06e2041402a82f3005e04dc2c486330bc217cc3a4805b024e166c25184b7027601bc242802909ca20e400a806306cd00be06e80430c763d5c440801f067219442c593fd0bd203dc00a8457036a04ec1b183df078e02a41c58827106a3fbc0f3802e8007316431d88810aa6006c023813700060f145f8404781ba18ec7ab8c5d036a310439680ed003202042f0820b005215bc62584ed270e202c5f840378036227c45580651eae3162001c63f0272194400d8f570bd231740da8002806330441a38bea803f04e400d801f006e483c010803102ee22ac0fd8081182e011c09b87531bba08d2018d50b00360294024920f00423044a858bd518b2014403683c12ade00cc08b80a5002a5c2c1ec9173036a30ec31a803113de27e4476898d10f650ac2d78c45019e002c09b807d0c1a02c4014809301b101f609c804b235a01f2005c63f0bda002a018c1b51876483c010950b17aa3164028806d002a5744400842f101604dc2f6803080fb483c62c950b17aa045c00a970b07b245cc09c86510096010c03e80290e060314121806280fb03b494a937f188a10fc09b4051878215d450081b50e36030c61d4049802a18ec4408139022e45cc04f80dd008617cc00c863b2a160bb41818050806f007c00d834b17e628ac1e08037010205dc5ff8f5708ae3004b2b8c05010e06d45fc8eeb01362fea01bc34b0036007c5f983c110a604e400c804700662ffc09b81fb0bba301401b807d17f100de00c8bff008e04dc2ee834b00360f042d680051801007e00d84a10696007c0bb81fb01020cec602401f894228ac1a5801b17fe3d5c31d80a701722204032806d180a2f1c2a982c50ea215d450289dd0f761cb410b401b8092006c250801f1805006e0448b8b011e006a00fc049016e317c530808901822f6401b801925c2042c62b81b5187e114462492c301920b947868037009202dc62f80890032315c0da8c3f027e011c09b85dd0c560a9401495f90ac2007caac902e806f298402480c117b202dc62f881f011200dc7ab8c5b1fc2280450286ef12fe06d406e80ed00863d5c62d863b009202dc62f8a61187e04ec06b80bb290a31242b780cf0052113468840c19cfa02e401b4049816e317c5308089182a215402480810032315c00d9735248e4b8409b862b0bba03046018087205e0994066812100ae155c61f40c18092020400c8c570112006c97080b718be2984a858bd90bf6148405291b9002603d402e834f00ae31242288c3e809302dc62f8c1510aa02241f082a514c204740b8803717163d5c31d80dd1102316c02180491806542c95d8bd90176027c05285f3060606d41c58c3f1b1e3122024c089023a00dc7ab8c5b016e317c60a804917dd02e62108456816f02e404080b71806595c044801b0676042c60a8bef00b20da417a803f24da249205cc0892cae05dc62b40b7a41e0224b2b801a80b301641df83c5182902d60b98080800757240018c4081670ce4016408f8032023a053c42508ad01f6320807c810b029c04a402f810a00ba058c085062d02b604281f88033021400c4021810a0082055c085053d02a60428190805b021401640a7810a101a052c08502f90196042806481470214b6040a1810a577204ec08505dd025e0428c20812b021460d4091810a2df2045c0851839021e042843080eb02140434059abb62fba01bc085067d00262128059028a10540044029806e00140148c3080e71844427807c8053025403a808b006e00a4212924716c100a6604803700e630cc04a88ad011600a41ed803702ee2d846749735051e024409b8ebf21a65c4a045c08b16fd01d603a9657006d) (q (ReplayFast.packedGroup 4 0x204002800b001202040028019000e000c000801b17fe31645f5886500ea04da004c081000a002400c80070002006c0068b8717fe09f462c400d8102001400180010036002e0078175171900160da8003001a0164002800b002204dc2ee81750002006c5c48b7b0b5a2e02008c01500450036001800b02ea001400a801b001618bc004801900022e245bb8075026e177400689f9129e26346a093f51ace00a405180ed002d002e001800100322e1c0038bff07ca002400d8beb06d201a40058c1126ea214c09a82bd096618a415f807700f1002e0028019078a315403d802b007220ec4448423007a010485687912a79002600c80330005001e00380030002006c00480110032595c04080bf03520f14660813724ba3d5c3258015001606d41484011800e002441480030002006c5c38beb06660f141e691b9021e03b407a80fb026e0eb462c864f000a004421495f1073a013c05083088023000c003800900020ccc8dc83cd01f62fac00d83c5170e03b409b83ad18b200440028c5501ea17ec0348015215a004c121801d00c2015c0e680a309261cb401481bf00d5007641480712b36107c8c740139076017c01d40118a6a48ecafd804d010601c2004c0030036226445480370e92001462a4007800605d40048003000e006a006c0030002) (ReplayFast.packedGroup 1 0x6006c000800502e204741998f57171222a400380d52cae06a40da8b810c6a1cb401283c516ed001600180010036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39153 : (runProg 6 (evenMask 217) (s39153,get4 s39153 0) p39153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h72 h78 h90 h92 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39153 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2946,(R Z7444 u92 92),(R u1 Z3 1)⟩,⟨Z1019,Z3882,Z1019,Z1019⟩,⟨Z1592,(R (R Z4845 u8 8) u72 72),Z1592,Z1592⟩,⟨(R u45 Z2301 45),(R Z5624 u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z177,Z3237,Z7641,Z177⟩,⟨Z1162,Z4104,Z1162,Z1162⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4959 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),(R Z5830 u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z512,Z3501,Z7774,Z512⟩,⟨Z1293,(R Z4506 u126 126),Z1293,Z1293⟩,⟨Z1949,Z5268,Z1949,Z1949⟩,⟨(R u124 Z2669 124),(R Z6783 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3686,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1437 u60 60),(R (R Z4776 u8 8) u72 72),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2098 u72 72),(R (R (R Z5441 u22 22) u90 90) u126 126),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2833,Z7137,Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u43 Z3019 43),Z7468,(R u65 Z28 65)⟩,⟨(R Z1063 u22 22),(R (R Z3995 u8 8) u72 72),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1612,(R (R Z4863 u8 8) u72 72),Z1612,Z1612⟩,⟨(R u109 Z2325 109),Z5671,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3272,Z7664,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1183,(R Z4246 u126 126),Z1183,Z1183⟩,⟨Z1782,Z5016,Z1782,Z1782⟩,⟨(R u49 Z2529 49),Z6008,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 Z577 16),Z3555,Z7791,(R u16 Z577 16)⟩,⟨Z1318,(R Z4584 u126 126),Z1318,Z1318⟩,⟨Z1986,Z5306,Z1986,Z1986⟩,⟨(R u113 Z2719 113),Z6810,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z930 u90 90),Z3758,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1499,(R (R Z4793 u8 8) u72 72),Z1499,Z1499⟩,⟨Z2200,(R Z5495 u22 22),Z2200,Z2200⟩,⟨Z2849,Z7206,Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3095 124),(R Z7525 u92 92),(R u65 Z65 65)⟩,⟨(R u70 Z1124 70),(R (R Z4016 u8 8) u72 72),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u16 Z1628 16),(R (R Z4882 u8 8) u72 72),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5739,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R Z323 u8 8),Z3318,Z7699,(R Z323 u8 8)⟩,⟨Z1206,(R Z4336 u22 22),Z1206,Z1206⟩,⟨Z1856,(R Z5211 u22 22),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R Z6534 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u109 Z657 109),Z3591,Z7837,(R u109 Z657 109)⟩,⟨Z1368,Z4696,Z1368,Z1368⟩,⟨Z2032,(R Z5351 u90 90),Z2032,Z2032⟩,⟨(R Z2782 u126 126),Z6850,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z971,Z3800,Z971,Z971⟩,⟨Z1523,(R (R (R (R Z4811 u8 8) u22 22) u72 72) u126 126),Z1523,Z1523⟩,⟨(R u107 Z2227 107),Z5541,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2867,Z7258,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3153 u126 126),Z7584,(R u65 Z117 65)⟩,⟨(R u70 Z1141 70),(R (R (R Z4042 u8 8) u72 72) u126 126),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u16 Z1645 16),(R Z4922 u22 22),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R Z2485 u80 80),(R Z5777 u126 126),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z414 1),Z3413,(R Z7735 u92 92),(R u1 Z414 1)⟩,⟨Z1240,Z4420,Z1240,Z1240⟩,⟨Z1885,(R Z5239 u90 90),Z1885,Z1885⟩,⟨Z2640,Z6612,Z2640,Z2640⟩⟩,⟨⟨Z750,Z3632,Z750,Z750⟩,⟨(R Z1409 u92 92),(R (R Z4742 u8 8) u72 72),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2060,(R Z5413 u126 126),Z2060,Z2060⟩,⟨Z2811,Z7044,Z2811,Z2811⟩⟩,⟨⟨Z996,Z3842,Z996,Z996⟩,⟨Z1576,(R (R (R Z4828 u8 8) u72 72) u90 90),Z1576,Z1576⟩,⟨(R u43 Z2246 43),(R Z5579 u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2883,Z7406,Z2883,Z2883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2964,(R Z7450 u92 92),(R u1 Z8 1)⟩,⟨Z1027,Z3886,Z1027,Z1027⟩,⟨Z1600,(R (R Z4850 u8 8) u72 72),Z1600,Z1600⟩,⟨(R u45 Z2311 45),(R Z5643 u90 90),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3246,(R Z7647 u92 92),(R Z188 u72 72)⟩,⟨Z1166,Z4120,Z1166,Z1166⟩,⟨Z1754,Z4968,Z1754,Z1754⟩,⟨(R u113 Z2517 113),Z5853,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3517,Z7778,(R u107 Z542 107)⟩,⟨(R Z1305 u90 90),Z4538,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z1965 u6 6),Z5273,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u124 Z2674 124),Z6790,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3710,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1467,(R (R Z4780 u8 8) u72 72),Z1467,Z1467⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5447 u22 22),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2837,Z7141,Z2837,Z2837⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 (R u107 Z3035 107) 124),Z7478,(R u65 Z32 65)⟩,⟨Z1068,(R (R (R Z4000 u8 8) u72 72) u90 90),Z1068,Z1068⟩,⟨Z1616,(R (R Z4868 u8 8) u72 72),Z1616,Z1616⟩,⟨Z2329,Z5698,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z232 65),Z3279,Z7678,(R u65 Z232 65)⟩,⟨Z1187,(R Z4263 u90 90),Z1187,Z1187⟩,⟨(R u107 Z1815 107),Z5032,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),Z6316,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3566,Z7796,(R (R Z612 u80 80) u92 92)⟩,⟨Z1322,Z4604,Z1322,Z1322⟩,⟨Z1996,(R Z5327 u90 90),Z1996,Z1996⟩,⟨Z2734,Z6823,Z2734,Z2734⟩⟩,⟨⟨(R Z934 u90 90),Z3763,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1506,(R (R Z4798 u8 8) u72 72),Z1506,Z1506⟩,⟨Z2204,(R Z5509 u90 90),Z2204,Z2204⟩,⟨Z2853,Z7239,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 (R Z3102 u92 92) 124),Z7531,(R u65 Z69 65)⟩,⟨Z1128,(R (R Z4023 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1632,(R (R (R Z4887 u8 8) u72 72) u126 126),Z1632,Z1632⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5754,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z341,Z3326,Z7704,Z341⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z4354 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z1866,(R Z5216 u22 22),Z1866,Z1866⟩,⟨(R u49 Z2590 49),Z6572,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u109 Z664 109),Z3598,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1377,(R Z4714 u126 126),Z1377,Z1377⟩,⟨Z2043,Z5362,Z2043,Z2043⟩,⟨(R Z2786 u126 126),Z6854,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z983,Z3816,Z983,Z983⟩,⟨(R Z1541 u22 22),(R (R Z4815 u8 8) u72 72),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u107 Z2232 107),Z5547,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2871,Z7262,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3176,Z7598,(R u65 Z127 65)⟩,⟨Z1150,(R (R Z4047 u8 8) u72 72),Z1150,Z1150⟩,⟨Z1660,(R Z4937 u22 22),Z1660,Z1660⟩,⟨(R u49 Z2492 49),Z5782,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3460,(R Z7739 u92 92),(R u65 Z449 65)⟩,⟨Z1249,(R Z4428 u90 90),Z1249,Z1249⟩,⟨Z1889,Z5247,Z1889,Z1889⟩,⟨Z2651,Z6664,Z2651,Z2651⟩⟩,⟨⟨(R Z773 u80 80),Z3639,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1414,(R (R Z4746 u8 8) u72 72),Z1414,Z1414⟩,⟨Z2076,(R Z5419 u22 22),Z2076,Z2076⟩,⟨Z2817,Z7089,Z2817,Z2817⟩⟩,⟨⟨Z1000,Z3861,Z1000,Z1000⟩,⟨Z1580,(R (R (R Z4832 u8 8) u72 72) u90 90),Z1580,Z1580⟩,⟨(R u107 Z2269 107),(R Z5586 u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2888,(R Z7424 u92 92),Z2888,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2972 u60 60),Z7454,(R u65 Z20 65)⟩,⟨(R Z1036 u92 92),(R (R Z3974 u8 8) u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1604,(R (R Z4854 u8 8) u72 72),Z1604,Z1604⟩,⟨(R u109 Z2316 109),(R (R Z5652 u90 90) u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3260,Z7652,(R Z192 u72 72)⟩,⟨Z1175,(R Z4204 u90 90),Z1175,Z1175⟩,⟨Z1771,(R Z4986 u90 90),Z1771,Z1771⟩,⟨(R u113 Z2521 113),(R Z5864 u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3524,Z7783,(R u107 Z551 107)⟩,⟨Z1310,Z4558,Z1310,Z1310⟩,⟨Z1970,Z5280,Z1970,Z1970⟩,⟨(R u49 Z2688 49),(R Z6796 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z898,Z3716,Z898,Z898⟩,⟨Z1487,(R (R Z4785 u8 8) u72 72),Z1487,Z1487⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5453 u22 22),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,Z7149,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u107 Z3044 107),Z7492,(R u1 Z38 1)⟩,⟨Z1082,(R (R Z4006 u8 8) u72 72),Z1082,Z1082⟩,⟨Z1620,(R (R Z4872 u8 8) u72 72),Z1620,Z1620⟩,⟨(R u45 Z2334 45),Z5708,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R u124 Z3296 124),(R Z7689 u92 92),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1191,Z4312,Z1191,Z1191⟩,⟨(R u107 Z1828 107),(R Z5049 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),Z6368,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3574,Z7803,(R (R Z616 u80 80) u92 92)⟩,⟨Z1326,Z4632,Z1326,Z1326⟩,⟨Z2018,Z5335,Z2018,Z2018⟩,⟨(R Z2757 u22 22),(R Z6839 u92 92),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z958,Z3769,Z958,Z958⟩,⟨Z1513,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1513,Z1513⟩,⟨(R u43 Z2214 43),(R (R Z5519 u90 90) u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2857,Z7247,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u45 Z3108 45),Z7535,(R u1 Z89 1)⟩,⟨(R u70 Z1133 70),(R (R Z4027 u8 8) u72 72),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1636,(R (R (R Z4892 u8 8) u72 72) u126 126),Z1636,Z1636⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5760,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z346,Z3352,Z7710,Z346⟩,⟨(R (R Z1227 u8 8) u22 22),Z4378,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z1875,Z5224,Z1875,Z1875⟩,⟨(R u113 Z2604 113),Z6582,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3608,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1385,(R (R Z4734 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2048,Z5378,Z2048,Z2048⟩,⟨Z2796,Z6858,Z2796,Z2796⟩⟩,⟨⟨Z988,Z3821,Z988,Z988⟩,⟨(R u78 Z1548 78),(R (R Z4819 u8 8) u72 72),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2236 107),Z5558,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2875,Z7270,Z2875,Z2875⟩⟩⟩,⟨⟨⟨Z161,Z3182,Z7602,Z161⟩,⟨Z1154,(R Z4064 u22 22),Z1154,Z1154⟩,⟨(R (R Z1674 u80 80) u92 92),Z4947,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2505 49),Z5789,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z480 u14 14),Z3488,(R Z7758 u92 92),(R Z480 u14 14)⟩,⟨(R Z1253 u72 72),(R (R Z4462 u90 90) u126 126),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u45 Z1904 45),Z5257,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2659 124),Z6740,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u16 Z783 16),Z3658,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1419,(R (R Z4768 u8 8) u72 72),Z1419,Z1419⟩,⟨Z2081,(R (R Z5431 u22 22) u90 90),Z2081,Z2081⟩,⟨Z2821,Z7099,Z2821,Z2821⟩⟩,⟨⟨Z1004,Z3874,Z1004,Z1004⟩,⟨Z1584,(R (R (R Z4837 u8 8) u72 72) u90 90),Z1584,Z1584⟩,⟨(R u107 Z2273 107),(R Z5598 u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2892,Z7433,Z2892,Z2892⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2999,Z7458,(R u65 Z24 65)⟩,⟨(R Z1040 u92 92),(R (R Z3983 u8 8) u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1608,(R (R Z4859 u8 8) u72 72),Z1608,Z1608⟩,⟨(R u109 Z2321 109),Z5663,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3264,Z7656,(R u1 Z207 1)⟩,⟨Z1179,Z4214,Z1179,Z1179⟩,⟨Z1778,Z5002,Z1778,Z1778⟩,⟨(R u49 Z2525 49),Z5994,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3546,Z7787,(R u107 Z558 107)⟩,⟨Z1314,Z4572,Z1314,Z1314⟩,⟨Z1980,Z5293,Z1980,Z1980⟩,⟨(R u113 Z2712 113),Z6801,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z907,Z3733,Z907,Z907⟩,⟨Z1493,(R (R Z4789 u8 8) u72 72),Z1493,Z1493⟩,⟨Z2176,(R Z5460 u22 22),Z2176,Z2176⟩,⟨Z2845,Z7194,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3083 124),Z7507,(R u1 Z45 1)⟩,⟨Z1091,(R (R Z4010 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1624,(R (R Z4877 u8 8) u72 72),Z1624,Z1624⟩,⟨(R u109 Z2357 109),Z5713,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R u124 Z3308 124),(R Z7695 u92 92),(R (R u70 Z296 70) u72 72)⟩,⟨Z1197,(R Z4322 u22 22),Z1197,Z1197⟩,⟨Z1849,Z5207,Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z6458,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3582,Z7819,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1360,Z4676,Z1360,Z1360⟩,⟨Z2023,(R Z5340 u90 90),Z2023,Z2023⟩,⟨Z2772,(R Z6844 u92 92),Z2772,Z2772⟩⟩,⟨⟨Z967,Z3794,Z967,Z967⟩,⟨Z1517,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1517,Z1517⟩,⟨(R u43 Z2223 43),Z5527,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2861,(R Z7253 u92 92),Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u109 Z3145 109),Z7552,(R u1 Z100 1)⟩,⟨(R u70 Z1137 70),(R (R Z4032 u8 8) u72 72),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u16 Z1641 16),(R (R Z4897 u8 8) u72 72),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨Z2478,Z5767,Z2478,Z2478⟩⟩,⟨⟨(R Z350 u72 72),Z3382,Z7722,(R Z350 u72 72)⟩,⟨Z1232,Z4400,Z1232,Z1232⟩,⟨Z1880,Z5230,Z1880,Z1880⟩,⟨(R u113 Z2616 113),Z6597,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3617,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1401,(R (R (R Z4738 u8 8) u72 72) u90 90),Z1401,Z1401⟩,⟨Z2052,Z5393,Z2052,Z2052⟩,⟨Z2807,Z6871,Z2807,Z2807⟩⟩,⟨⟨Z992,Z3826,Z992,Z992⟩,⟨Z1572,(R (R (R Z4824 u8 8) u72 72) u126 126),Z1572,Z1572⟩,⟨(R u107 Z2240 107),Z5572,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2879,Z7399,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3232,(R Z7633 u92 92),(R Z166 u8 8)⟩,⟨Z1158,Z4076,Z1158,Z1158⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4955 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),(R Z5809 u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3495,Z7770,(R u78 Z496 78)⟩,⟨Z1261,Z4470,Z1261,Z1261⟩,⟨(R u109 Z1930 109),Z5263,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2663 124),Z6760,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z3677,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1427,(R (R Z4772 u8 8) u72 72),Z1427,Z1427⟩,⟨Z2089,(R (R Z5435 u22 22) u90 90),Z2089,Z2089⟩,⟨Z2828,Z7119,Z2828,Z2828⟩⟩,⟨⟨Z1008,Z3878,Z1008,Z1008⟩,⟨Z1588,(R (R Z4841 u8 8) u72 72),Z1588,Z1588⟩,⟨(R u107 Z2277 107),(R Z5611 u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u113 Z2928 113),Z7438,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2952,(R Z7447 u92 92),(R u1 Z4 1)⟩,⟨Z1021,Z3883,Z1021,Z1021⟩,⟨Z1593,(R (R (R Z4847 u8 8) u72 72) u126 126),Z1593,Z1593⟩,⟨(R u45 Z2306 45),(R Z5631 u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z181,Z3238,(R Z7643 u92 92),Z181⟩,⟨Z1163,Z4108,Z1163,Z1163⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4961 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2514 113),Z5831,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3503,Z7775,(R u43 Z519 43)⟩,⟨(R Z1301 u90 90),(R Z4508 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1955,Z5269,Z1955,Z1955⟩,⟨(R u124 Z2671 124),Z6784,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3688,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1438 u60 60),(R (R Z4777 u8 8) u72 72),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R Z2099 u72 72),(R (R Z5442 u22 22) u90 90),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2834,Z7138,Z2834,Z2834⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 (R u107 Z3028 107) 124),Z7474,(R u65 Z29 65)⟩,⟨(R Z1064 u22 22),(R (R Z3996 u8 8) u72 72),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1613,(R (R Z4864 u8 8) u72 72),Z1613,Z1613⟩,⟨(R u109 Z2326 109),Z5675,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3273,Z7666,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1184,(R Z4248 u126 126),Z1184,Z1184⟩,⟨Z1784,Z5017,Z1784,Z1784⟩,⟨(R u49 Z2530 49),Z6148,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z579,Z3557,Z7792,Z579⟩,⟨Z1319,Z4586,Z1319,Z1319⟩,⟨(R u70 Z1988 70),Z5309,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2720 113),Z6812,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z931 u90 90),Z3759,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1503,(R (R Z4794 u8 8) u72 72),Z1503,Z1503⟩,⟨Z2201,(R Z5499 u22 22),Z2201,Z2201⟩,⟨Z2850,Z7229,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u124 Z3099 124),(R Z7526 u92 92),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1125,(R (R Z4018 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1629,(R (R Z4883 u8 8) u72 72),Z1629,Z1629⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5743,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z325 u8 8),Z3320,Z7701,(R Z325 u8 8)⟩,⟨Z1208,(R Z4340 u22 22),Z1208,Z1208⟩,⟨Z1862,(R Z5212 u22 22),Z1862,Z1862⟩,⟨(R u49 Z2577 49),(R Z6536 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u109 Z659 109),Z3593,Z7839,(R u109 Z659 109)⟩,⟨Z1369,(R Z4702 u126 126),Z1369,Z1369⟩,⟨Z2035,Z5352,Z2035,Z2035⟩,⟨Z2783,Z6851,Z2783,Z2783⟩⟩,⟨⟨Z979,Z3810,Z979,Z979⟩,⟨Z1526,(R (R (R Z4812 u8 8) u22 22) u72 72),Z1526,Z1526⟩,⟨(R u107 Z2228 107),Z5543,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2868,Z7259,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3169,(R Z7588 u92 92),(R u65 Z118 65)⟩,⟨Z1143,(R (R (R Z4043 u8 8) u72 72) u126 126),Z1143,Z1143⟩,⟨Z1647,Z4928,Z1647,Z1647⟩,⟨(R Z2486 u80 80),Z5778,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z434 65),Z3417,(R Z7736 u92 92),(R u65 Z434 65)⟩,⟨Z1242,(R Z4422 u90 90),Z1242,Z1242⟩,⟨Z1886,(R Z5240 u90 90),Z1886,Z1886⟩,⟨Z2647,Z6620,Z2647,Z2647⟩⟩,⟨⟨Z764,Z3633,Z764,Z764⟩,⟨(R Z1410 u92 92),(R (R Z4743 u8 8) u72 72),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2061,Z5414,Z2061,Z2061⟩,⟨Z2812,Z7073,Z2812,Z2812⟩⟩,⟨⟨Z997,Z3843,Z997,Z997⟩,⟨Z1577,(R (R (R Z4829 u8 8) u72 72) u90 90),Z1577,Z1577⟩,⟨(R u43 Z2247 43),Z5580,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2885,Z7408,Z2885,Z2885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2965,(R Z7451 u92 92),(R u1 Z9 1)⟩,⟨Z1028,(R (R Z3895 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1601,(R (R Z4851 u8 8) u72 72),Z1601,Z1601⟩,⟨(R u45 Z2312 45),(R Z5646 u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3252,(R Z7648 u92 92),(R Z189 u72 72)⟩,⟨Z1167,Z4192,Z1167,Z1167⟩,⟨Z1755,Z4969,Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z5855 u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3519,Z7779,(R u107 Z545 107)⟩,⟨Z1306,(R Z4546 u126 126),Z1306,Z1306⟩,⟨(R Z1966 u6 6),(R Z5275 u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2677,Z6792,Z2677,Z2677⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3712,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1468,(R (R (R Z4782 u8 8) u72 72) u126 126),Z1468,Z1468⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5448 u22 22),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2838,Z7142,Z2838,Z2838⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u107 Z3037 107),Z7480,(R u65 Z34 65)⟩,⟨Z1070,(R (R Z4002 u8 8) u72 72),Z1070,Z1070⟩,⟨Z1617,(R (R Z4869 u8 8) u72 72),Z1617,Z1617⟩,⟨(R u45 Z2330 45),(R Z5700 u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3280,Z7679,(R u65 Z233 65)⟩,⟨Z1188,Z4276,Z1188,Z1188⟩,⟨(R u107 Z1818 107),Z5042,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),Z6318,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3569,Z7797,(R Z613 u80 80)⟩,⟨Z1323,Z4608,Z1323,Z1323⟩,⟨Z2003,Z5328,Z2003,Z2003⟩,⟨Z2736,Z6824,Z2736,Z2736⟩⟩,⟨⟨Z936,Z3764,Z936,Z936⟩,⟨Z1507,(R (R (R Z4799 u8 8) u22 22) u72 72),Z1507,Z1507⟩,⟨Z2206,(R Z5510 u90 90),Z2206,Z2206⟩,⟨Z2854,Z7240,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 (R Z3103 u92 92) 124),Z7532,(R u65 Z70 65)⟩,⟨Z1130,(R (R Z4024 u8 8) u72 72),Z1130,Z1130⟩,⟨(R u16 Z1633 16),(R (R Z4888 u8 8) u72 72),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5755,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z342,Z3328,Z7706,Z342⟩,⟨(R Z1223 u22 22),(R Z4356 u22 22),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z1869,(R Z5218 u22 22),Z1869,Z1869⟩,⟨(R u49 Z2591 49),Z6574,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3599,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1381,(R Z4716 u126 126),Z1381,Z1381⟩,⟨Z2044,Z5363,Z2044,Z2044⟩,⟨Z2787,Z6855,Z2787,Z2787⟩⟩,⟨⟨Z984,Z3817,Z984,Z984⟩,⟨(R (R Z1543 u14 14) u22 22),(R (R Z4816 u8 8) u72 72),(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,⟨(R u107 Z2233 107),(R Z5549 u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2872,Z7263,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3179,Z7599,(R u65 Z128 65)⟩,⟨Z1151,(R (R Z4048 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1666,(R Z4939 u90 90),Z1666,Z1666⟩,⟨(R u49 Z2495 49),(R Z5784 u126 126),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z455,Z3464,(R Z7740 u92 92),Z455⟩,⟨(R Z1250 u72 72),(R Z4430 u90 90),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z1890,Z5248,Z1890,Z1890⟩,⟨(R Z2652 u60 60),Z6735,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z774 u80 80),Z3641,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1415,(R (R Z4747 u8 8) u72 72),Z1415,Z1415⟩,⟨Z2077,(R Z5420 u22 22),Z2077,Z2077⟩,⟨Z2818,Z7091,Z2818,Z2818⟩⟩,⟨⟨Z1001,Z3866,Z1001,Z1001⟩,⟨Z1581,(R (R (R Z4833 u8 8) u72 72) u90 90),Z1581,Z1581⟩,⟨(R u107 Z2270 107),(R Z5588 u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2889,Z7425,Z2889,Z2889⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z2975 124),Z7455,(R u65 Z21 65)⟩,⟨(R Z1037 u92 92),(R (R Z3975 u8 8) u72 72),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1605,(R (R Z4855 u8 8) u72 72),Z1605,Z1605⟩,⟨(R u109 Z2317 109),Z5653,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3261,Z7653,(R Z193 u72 72)⟩,⟨Z1176,Z4206,Z1176,Z1176⟩,⟨Z1772,(R Z4987 u90 90),Z1772,Z1772⟩,⟨Z2522,Z5865,Z2522,Z2522⟩⟩,⟨⟨(R u107 Z554 107),Z3525,Z7784,(R u107 Z554 107)⟩,⟨Z1311,Z4560,Z1311,Z1311⟩,⟨Z1975,(R Z5283 u126 126),Z1975,Z1975⟩,⟨(R u49 Z2694 49),Z6797,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z904 u22 22),Z3719,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1488,(R (R (R Z4786 u8 8) u72 72) u90 90),Z1488,Z1488⟩,⟨Z2155,(R Z5454 u22 22),Z2155,Z2155⟩,⟨Z2842,Z7191,Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u107 Z3045 107),Z7501,(R u1 Z39 1)⟩,⟨Z1083,(R (R Z4007 u8 8) u72 72),Z1083,Z1083⟩,⟨Z1621,(R (R (R Z4874 u8 8) u72 72) u126 126),Z1621,Z1621⟩,⟨(R u45 Z2335 45),Z5709,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R u124 Z3297 124),(R Z7691 u92 92),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1192,(R Z4314 u22 22),Z1192,Z1192⟩,⟨Z1833,(R Z5052 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2554 113),Z6370,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3575,Z7806,(R (R Z617 u80 80) u92 92)⟩,⟨Z1327,Z4636,Z1327,Z1327⟩,⟨Z2020,Z5336,Z2020,Z2020⟩,⟨(R Z2759 u22 22),(R Z6840 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z959,Z3773,Z959,Z959⟩,⟨Z1514,(R (R (R Z4803 u8 8) u22 22) u72 72),Z1514,Z1514⟩,⟨(R u43 Z2217 43),(R Z5520 u90 90),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2858,(R Z7248 u92 92),Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u45 Z3115 45),Z7536,(R u1 Z90 1)⟩,⟨Z1134,(R (R Z4028 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u16 Z1637 16),(R (R Z4893 u8 8) u72 72),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2435,Z5763,Z2435,Z2435⟩⟩,⟨⟨(R Z347 u72 72),Z3353,Z7711,(R Z347 u72 72)⟩,⟨Z1228,Z4380,Z1228,Z1228⟩,⟨Z1876,Z5225,Z1876,Z1876⟩,⟨(R u113 Z2605 113),Z6586,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3613,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1397,(R (R Z4735 u8 8) u72 72),Z1397,Z1397⟩,⟨Z2049,(R Z5380 u126 126),Z2049,Z2049⟩,⟨Z2797,Z6863,Z2797,Z2797⟩⟩,⟨⟨Z989,Z3823,Z989,Z989⟩,⟨(R u78 Z1553 78),(R (R Z4820 u8 8) u72 72),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2237 107),Z5561,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2876,Z7281,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3184,Z7604,(R Z162 u8 8)⟩,⟨Z1155,Z4068,Z1155,Z1155⟩,⟨(R Z1675 u80 80),(R Z4952 u22 22),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2506 113),Z5792,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z483,Z3489,(R Z7764 u92 92),Z483⟩,⟨Z1254,(R (R Z4464 u90 90) u126 126),Z1254,Z1254⟩,⟨(R u109 Z1918 109),Z5258,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2660,Z6742,Z2660,Z2660⟩⟩,⟨⟨(R u16 Z784 16),Z3671,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1421,(R (R (R Z4769 u8 8) u22 22) u72 72),Z1421,Z1421⟩,⟨Z2083,(R (R Z5432 u22 22) u90 90),Z2083,Z2083⟩,⟨Z2822,(R Z7108 u92 92),Z2822,Z2822⟩⟩,⟨⟨Z1005,Z3875,Z1005,Z1005⟩,⟨Z1585,(R (R Z4838 u8 8) u72 72),Z1585,Z1585⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z5602 u90 90),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z2893,(R Z7434 u92 92),Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u43 Z3011 43),Z7459,(R u65 Z25 65)⟩,⟨(R Z1041 u92 92),(R (R Z3984 u8 8) u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1609,(R (R Z4860 u8 8) u72 72),Z1609,Z1609⟩,⟨(R u109 Z2322 109),Z5664,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z211 1),Z3266,Z7657,(R u1 Z211 1)⟩,⟨Z1180,Z4232,Z1180,Z1180⟩,⟨Z1779,Z5007,Z1779,Z1779⟩,⟨(R u49 Z2526 49),Z5996,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z559,Z3547,Z7788,Z559⟩,⟨Z1315,Z4574,Z1315,Z1315⟩,⟨(R u70 Z1982 70),Z5299,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2713 113),Z6803,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z908 u22 22),Z3735,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1496,(R (R Z4790 u8 8) u72 72),Z1496,Z1496⟩,⟨Z2177,(R Z5463 u22 22),Z2177,Z2177⟩,⟨Z2846,Z7196,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u124 Z3089 124),(R Z7512 u92 92),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1093,(R (R Z4011 u8 8) u72 72),Z1093,Z1093⟩,⟨Z1625,(R (R Z4878 u8 8) u72 72),Z1625,Z1625⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5715 u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z300,(R u124 Z3309 124),(R Z7696 u92 92),Z300⟩,⟨Z1199,(R Z4326 u22 22),Z1199,Z1199⟩,⟨Z1850,(R Z5208 u22 22),Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z6460,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3585,Z7822,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1361,(R Z4688 u126 126),Z1361,Z1361⟩,⟨Z2025,(R Z5345 u90 90),Z2025,Z2025⟩,⟨Z2773,(R Z6847 u92 92),Z2773,Z2773⟩⟩,⟨⟨Z968,Z3795,Z968,Z968⟩,⟨Z1518,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1518,Z1518⟩,⟨(R u43 Z2224 43),Z5532,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2864,(R Z7255 u92 92),Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u109 Z3147 109),Z7558,(R u1 Z104 1)⟩,⟨(R u70 Z1138 70),(R (R Z4034 u8 8) u72 72),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u16 Z1642 16),(R (R (R Z4899 u8 8) u72 72) u126 126),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2482,Z5769,Z2482,Z2482⟩⟩,⟨⟨(R Z351 u72 72),Z3385,Z7732,(R Z351 u72 72)⟩,⟨Z1234,Z4402,Z1234,Z1234⟩,⟨Z1882,Z5234,Z1882,Z1882⟩,⟨(R u113 Z2617 113),Z6598,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z724,Z3618,Z724,Z724⟩,⟨Z1403,(R (R Z4739 u8 8) u72 72),Z1403,Z1403⟩,⟨Z2054,Z5408,Z2054,Z2054⟩,⟨Z2808,Z6872,Z2808,Z2808⟩⟩,⟨⟨Z993,Z3827,Z993,Z993⟩,⟨Z1573,(R (R Z4825 u8 8) u72 72),Z1573,Z1573⟩,⟨(R u107 Z2241 107),Z5573,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2880,(R Z7401 u92 92),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3234,Z7634,(R Z167 u8 8)⟩,⟨Z1159,Z4088,Z1159,Z1159⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z4956 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2510 113),(R Z5816 u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3496,Z7771,(R u78 Z498 78)⟩,⟨Z1276,Z4474,Z1276,Z1276⟩,⟨(R u109 Z1931 109),Z5264,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2665 124),Z6763,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z3680,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1430,(R (R Z4773 u8 8) u72 72),Z1430,Z1430⟩,⟨Z2092,(R (R Z5436 u22 22) u90 90),Z2092,Z2092⟩,⟨Z2830,Z7120,Z2830,Z2830⟩⟩,⟨⟨Z1009,Z3879,Z1009,Z1009⟩,⟨Z1589,(R (R Z4842 u8 8) u72 72),Z1589,Z1589⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5613 u90 90),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u113 Z2934 113),Z7441,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2953,(R Z7448 u92 92),(R u1 Z5 1)⟩,⟨Z1022,Z3884,Z1022,Z1022⟩,⟨Z1594,(R (R Z4848 u8 8) u72 72),Z1594,Z1594⟩,⟨(R u45 Z2309 45),(R (R Z5641 u90 90) u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z182,Z3241,(R Z7644 u92 92),Z182⟩,⟨Z1164,(R Z4114 u126 126),Z1164,Z1164⟩,⟨Z1731,(R Z4962 u22 22),Z1731,Z1731⟩,⟨(R u113 Z2515 113),(R Z5833 u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3505,Z7776,(R u43 Z522 43)⟩,⟨(R Z1302 u90 90),Z4510,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z1960,Z5271,Z1960,Z1960⟩,⟨(R u124 Z2672 124),Z6787,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3707,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1439 u60 60),(R (R Z4778 u8 8) u72 72),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2100 u72 72),(R Z5443 u22 22),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2835,Z7139,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 (R u107 Z3031 107) 124),Z7475,(R u65 Z30 65)⟩,⟨(R Z1065 u22 22),(R (R (R Z3998 u8 8) u72 72) u90 90),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1614,(R (R (R Z4866 u8 8) u72 72) u126 126),Z1614,Z1614⟩,⟨(R u109 Z2327 109),Z5682,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3274,Z7673,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1185,Z4250,Z1185,Z1185⟩,⟨(R u43 Z1789 43),(R Z5019 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),Z6160,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z582 16),Z3559,Z7793,(R u16 Z582 16)⟩,⟨Z1320,Z4588,Z1320,Z1320⟩,⟨(R u70 Z1989 70),(R (R Z5314 u22 22) u90 90),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2725 113),Z6820,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z932,Z3761,Z932,Z932⟩,⟨Z1504,(R (R Z4795 u8 8) u72 72),Z1504,Z1504⟩,⟨Z2202,(R (R Z5501 u22 22) u126 126),Z2202,Z2202⟩,⟨Z2851,Z7232,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u124 (R Z3100 u92 92) 124),(R Z7527 u92 92),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1126,(R (R Z4019 u8 8) u72 72),Z1126,Z1126⟩,⟨Z1630,(R (R Z4884 u8 8) u72 72),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5746,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z326,Z3322,Z7702,Z326⟩,⟨Z1210,(R Z4350 u22 22),Z1210,Z1210⟩,⟨Z1863,(R Z5213 u22 22),Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R Z6538 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u109 Z660 109),Z3595,Z7842,(R u109 Z660 109)⟩,⟨Z1371,(R Z4704 u126 126),Z1371,Z1371⟩,⟨Z2038,Z5353,Z2038,Z2038⟩,⟨(R Z2784 u126 126),Z6852,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z980,Z3811,Z980,Z980⟩,⟨Z1532,(R (R (R Z4813 u8 8) u72 72) u90 90),Z1532,Z1532⟩,⟨(R u107 Z2229 107),Z5545,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2869,Z7260,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3171,(R Z7596 u92 92),(R u65 Z125 65)⟩,⟨Z1148,(R (R (R Z4044 u8 8) u72 72) u126 126),Z1148,Z1148⟩,⟨Z1653,Z4932,Z1653,Z1653⟩,⟨(R u49 Z2490 49),Z5779,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3418,(R Z7737 u92 92),(R u65 Z440 65)⟩,⟨Z1245,(R Z4424 u90 90),Z1245,Z1245⟩,⟨Z1887,(R (R Z5245 u90 90) u126 126),Z1887,Z1887⟩,⟨(R Z2649 u60 60),Z6628,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z767,Z3635,Z767,Z767⟩,⟨(R Z1411 u92 92),(R (R Z4744 u8 8) u72 72),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2063,(R Z5417 u126 126),Z2063,Z2063⟩,⟨Z2815,Z7086,Z2815,Z2815⟩⟩,⟨⟨Z998,Z3847,Z998,Z998⟩,⟨Z1578,(R (R (R Z4830 u8 8) u72 72) u90 90),Z1578,Z1578⟩,⟨(R u43 Z2249 43),(R Z5582 u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2886,Z7414,Z2886,Z2886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z2968 u60 60),(R Z7452 u92 92),(R u1 Z12 1)⟩,⟨Z1031,(R Z3967 u126 126),Z1031,Z1031⟩,⟨Z1602,(R (R Z4852 u8 8) u72 72),Z1602,Z1602⟩,⟨(R u109 Z2314 109),(R (R Z5648 u90 90) u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3255,(R Z7650 u92 92),(R Z190 u72 72)⟩,⟨Z1168,(R Z4194 u22 22),Z1168,Z1168⟩,⟨Z1756,Z4974,Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z5856,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3521,Z7781,(R u107 Z547 107)⟩,⟨Z1308,Z4550,Z1308,Z1308⟩,⟨(R Z1967 u6 6),Z5276,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2681,Z6793,Z2681,Z2681⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3713,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1471,(R (R Z4783 u8 8) u72 72),Z1471,Z1471⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5449 u22 22),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2839,Z7143,Z2839,Z2839⟩⟩⟩,⟨⟨⟨Z35,(R u107 Z3041 107),Z7484,Z35⟩,⟨Z1076,(R (R Z4003 u8 8) u72 72),Z1076,Z1076⟩,⟨Z1618,(R (R Z4870 u8 8) u72 72),Z1618,Z1618⟩,⟨(R u45 Z2331 45),Z5701,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3284,Z7682,(R u65 Z239 65)⟩,⟨Z1189,Z4294,Z1189,Z1189⟩,⟨(R u107 Z1819 107),Z5043,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),Z6320,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3570,Z7798,(R (R Z614 u80 80) u92 92)⟩,⟨Z1324,(R Z4616 u126 126),Z1324,Z1324⟩,⟨Z2006,Z5329,Z2006,Z2006⟩,⟨Z2748,Z6828,Z2748,Z2748⟩⟩,⟨⟨Z941,Z3765,Z941,Z941⟩,⟨Z1509,(R (R (R (R Z4800 u8 8) u22 22) u72 72) u90 90),Z1509,Z1509⟩,⟨(R u43 Z2212 43),(R Z5511 u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2855,Z7242,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 (R Z3104 u92 92) 124),Z7533,(R u65 Z71 65)⟩,⟨(R u70 Z1131 70),(R (R Z4025 u8 8) u72 72),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1634,(R (R Z4889 u8 8) u72 72),Z1634,Z1634⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5756,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z343,Z3337,Z7708,Z343⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4364 u22 22) u126 126),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z1870,(R Z5222 u90 90),Z1870,Z1870⟩,⟨(R u113 Z2602 113),Z6578,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z703 78),Z3601,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1382,Z4720,Z1382,Z1382⟩,⟨Z2046,Z5372,Z2046,Z2046⟩,⟨Z2789,Z6856,Z2789,Z2789⟩⟩,⟨⟨Z985,Z3818,Z985,Z985⟩,⟨(R (R Z1545 u14 14) u22 22),(R (R Z4817 u8 8) u72 72),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R u107 Z2234 107),Z5550,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2873,Z7264,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3180,Z7600,(R u65 Z130 65)⟩,⟨Z1152,Z4056,Z1152,Z1152⟩,⟨(R (R Z1672 u80 80) u92 92),Z4940,(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R u49 Z2496 49),Z5785,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z459,Z3465,(R Z7744 u92 92),Z459⟩,⟨(R Z1251 u72 72),(R Z4432 u90 90),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u45 Z1892 45),Z5253,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2653 u60 60),Z6736,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z775 u80 80),Z3652,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1416,(R (R (R Z4749 u8 8) u72 72) u126 126),Z1416,Z1416⟩,⟨Z2078,(R Z5421 u22 22),Z2078,Z2078⟩,⟨Z2819,Z7094,Z2819,Z2819⟩⟩,⟨⟨Z1002,Z3868,Z1002,Z1002⟩,⟨Z1582,(R (R (R Z4834 u8 8) u72 72) u90 90),Z1582,Z1582⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z5593 u90 90),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2890,Z7429,Z2890,Z2890⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z2986 124),Z7456,(R u65 Z22 65)⟩,⟨Z1038,(R (R Z3976 u8 8) u72 72),Z1038,Z1038⟩,⟨Z1606,(R (R (R Z4857 u8 8) u72 72) u126 126),Z1606,Z1606⟩,⟨(R u109 Z2319 109),Z5658,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z194,Z3262,Z7654,Z194⟩,⟨Z1177,Z4208,Z1177,Z1177⟩,⟨Z1774,Z4992,Z1774,Z1774⟩,⟨(R u49 Z2523 49),(R Z5868 u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3536,Z7785,(R u107 Z556 107)⟩,⟨Z1312,Z4568,Z1312,Z1312⟩,⟨(R u70 Z1976 70),Z5284,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u49 Z2700 49),Z6798,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z905 u22 22),Z3721,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1489,(R (R Z4787 u8 8) u72 72),Z1489,Z1489⟩,⟨Z2170,(R Z5455 u22 22),Z2170,Z2170⟩,⟨Z2843,(R Z7192 u92 92),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3079 124),(R Z7502 u92 92),(R u1 Z43 1)⟩,⟨Z1089,(R (R Z4008 u8 8) u72 72),Z1089,Z1089⟩,⟨Z1622,(R (R Z4875 u8 8) u72 72),Z1622,Z1622⟩,⟨(R u45 Z2337 45),Z5711,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3299,(R Z7693 u92 92),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1193,(R Z4316 u22 22),Z1193,Z1193⟩,⟨Z1837,Z5194,Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z6372,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u45 Z634 45),Z3579,Z7811,(R u45 Z634 45)⟩,⟨Z1329,Z4648,Z1329,Z1329⟩,⟨Z2021,(R Z5338 u126 126),Z2021,Z2021⟩,⟨Z2763,(R Z6842 u92 92),Z2763,Z2763⟩⟩,⟨⟨Z960,Z3774,Z960,Z960⟩,⟨Z1515,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1515,Z1515⟩,⟨(R u43 Z2221 43),Z5521,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2859,(R Z7249 u92 92),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u45 Z3121 45),Z7537,(R u1 Z91 1)⟩,⟨(R u70 Z1135 70),(R (R Z4030 u8 8) u72 72),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1638,(R (R Z4894 u8 8) u72 72),Z1638,Z1638⟩,⟨(R u16 Z2455 16),Z5764,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z348 u72 72),Z3357,Z7719,(R Z348 u72 72)⟩,⟨Z1229,Z4382,Z1229,Z1229⟩,⟨Z1877,Z5226,Z1877,Z1877⟩,⟨(R u113 Z2613 113),Z6588,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z716 78),Z3614,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1398,(R (R (R Z4736 u8 8) u22 22) u72 72),Z1398,Z1398⟩,⟨Z2050,Z5381,Z2050,Z2050⟩,⟨Z2801,Z6869,Z2801,Z2801⟩⟩,⟨⟨Z990,Z3824,Z990,Z990⟩,⟨(R u78 Z1559 78),(R (R Z4821 u8 8) u72 72),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2238 107),Z5566,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2877,Z7282,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3211,Z7608,(R Z164 u8 8)⟩,⟨Z1156,(R Z4070 u90 90),Z1156,Z1156⟩,⟨(R (R Z1676 u80 80) u92 92),(R (R Z4953 u22 22) u90 90),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2507 113),Z5798,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3491,(R Z7768 u92 92),(R u78 Z486 78)⟩,⟨Z1255,(R Z4466 u90 90),Z1255,Z1255⟩,⟨(R u109 Z1924 109),Z5259,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2661,Z6755,Z2661,Z2661⟩⟩,⟨⟨(R u16 Z787 16),Z3672,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1424,(R (R Z4770 u8 8) u72 72),Z1424,Z1424⟩,⟨Z2086,(R (R Z5433 u22 22) u90 90),Z2086,Z2086⟩,⟨Z2823,Z7109,Z2823,Z2823⟩⟩,⟨⟨Z1006,Z3876,Z1006,Z1006⟩,⟨Z1586,(R (R Z4839 u8 8) u72 72),Z1586,Z1586⟩,⟨(R u107 Z2275 107),(R Z5608 u90 90),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u49 Z2902 49),Z7435,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u43 Z3016 43),Z7460,(R u65 Z26 65)⟩,⟨Z1042,(R (R (R Z3990 u8 8) u22 22) u72 72),Z1042,Z1042⟩,⟨Z1610,(R (R Z4861 u8 8) u72 72),Z1610,Z1610⟩,⟨(R u109 Z2323 109),Z5667,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3267,Z7658,(R u1 Z213 1)⟩,⟨Z1181,Z4236,Z1181,Z1181⟩,⟨Z1780,Z5013,Z1780,Z1780⟩,⟨(R u49 Z2527 49),Z6000,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z565,Z3551,Z7789,Z565⟩,⟨Z1316,Z4576,Z1316,Z1316⟩,⟨(R u70 Z1984 70),Z5303,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u113 Z2714 113),Z6806,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z921,Z3737,Z921,Z921⟩,⟨Z1497,(R (R Z4791 u8 8) u72 72),Z1497,Z1497⟩,⟨Z2178,(R Z5483 u22 22),Z2178,Z2178⟩,⟨Z2847,Z7200,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3090 124),(R Z7522 u92 92),(R u65 Z63 65)⟩,⟨Z1094,(R (R Z4012 u8 8) u72 72),Z1094,Z1094⟩,⟨Z1626,(R (R Z4879 u8 8) u72 72),Z1626,Z1626⟩,⟨(R u109 Z2360 109),Z5716,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z320,Z3310,Z7697,Z320⟩,⟨Z1200,(R Z4332 u22 22),Z1200,Z1200⟩,⟨Z1852,(R (R Z5209 u22 22) u90 90),Z1852,Z1852⟩,⟨Z2574,Z6502,Z2574,Z2574⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3586,Z7833,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1362,Z4692,Z1362,Z1362⟩,⟨Z2026,(R Z5347 u90 90),Z2026,Z2026⟩,⟨Z2776,Z6848,Z2776,Z2776⟩⟩,⟨⟨Z969,Z3797,Z969,Z969⟩,⟨Z1519,(R (R (R Z4808 u8 8) u22 22) u72 72),Z1519,Z1519⟩,⟨(R u43 Z2225 43),Z5537,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2865,(R Z7256 u92 92),Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u109 Z3150 109),(R Z7568 u92 92),(R u65 Z115 65)⟩,⟨Z1139,(R (R Z4035 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1643,(R (R Z4900 u8 8) u72 72),Z1643,Z1643⟩,⟨(R Z2483 u80 80),Z5774,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z352,Z3388,(R Z7733 u92 92),Z352⟩,⟨Z1236,(R Z4414 u126 126),Z1236,Z1236⟩,⟨Z1883,(R Z5237 u90 90),Z1883,Z1883⟩,⟨Z2626,Z6599,Z2626,Z2626⟩⟩,⟨⟨(R u16 Z726 16),Z3619,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1407 u92 92),(R (R Z4740 u8 8) u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2055,(R Z5410 u126 126),Z2055,Z2055⟩,⟨Z2809,Z6873,Z2809,Z2809⟩⟩,⟨⟨Z994,Z3829,Z994,Z994⟩,⟨Z1574,(R (R (R Z4826 u8 8) u72 72) u90 90),Z1574,Z1574⟩,⟨(R u43 Z2243 43),Z5576,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2881,Z7402,Z2881,Z2881⟩⟩⟩,⟨⟨⟨Z175,Z3235,Z7637,Z175⟩,⟨Z1160,Z4092,Z1160,Z1160⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4957 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2511 113),Z5819,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3498,Z7772,(R u78 Z503 78)⟩,⟨Z1278,Z4476,Z1278,Z1278⟩,⟨Z1939,(R Z5266 u126 126),Z1939,Z1939⟩,⟨Z2666,Z6779,Z2666,Z2666⟩⟩,⟨⟨Z830,Z3682,Z830,Z830⟩,⟨Z1434,(R (R Z4774 u8 8) u72 72),Z1434,Z1434⟩,⟨Z2096,(R (R Z5437 u22 22) u90 90),Z2096,Z2096⟩,⟨Z2831,(R Z7128 u92 92),Z2831,Z2831⟩⟩,⟨⟨Z1016,Z3880,Z1016,Z1016⟩,⟨Z1590,(R (R Z4843 u8 8) u72 72),Z1590,Z1590⟩,⟨(R u45 Z2299 45),(R (R Z5615 u90 90) u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2937 113),Z7442,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2963,(R Z7449 u92 92),(R u1 Z7 1)⟩,⟨Z1025,Z3885,Z1025,Z1025⟩,⟨Z1599,(R (R Z4849 u8 8) u72 72),Z1599,Z1599⟩,⟨(R u45 Z2310 45),(R Z5642 u90 90),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z187,Z3242,(R Z7646 u92 92),Z187⟩,⟨Z1165,(R Z4116 u126 126),Z1165,Z1165⟩,⟨Z1742,(R Z4966 u90 90),Z1742,Z1742⟩,⟨(R u113 Z2516 113),(R Z5837 u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3506,Z7777,(R u43 Z531 43)⟩,⟨(R Z1304 u90 90),Z4514,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1964,Z5272,Z1964,Z1964⟩,⟨Z2673,Z6788,Z2673,Z2673⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3708,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1466,(R (R Z4779 u8 8) u72 72),Z1466,Z1466⟩,⟨(R Z2101 u72 72),(R Z5445 u22 22),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2836,Z7140,Z2836,Z2836⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 (R u107 Z3033 107) 124),Z7477,(R u65 Z31 65)⟩,⟨(R Z1067 u22 22),(R (R (R Z3999 u8 8) u72 72) u90 90),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1615,(R (R Z4867 u8 8) u72 72),Z1615,Z1615⟩,⟨(R u109 Z2328 109),Z5693,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3278,Z7675,(R u65 Z231 65)⟩,⟨Z1186,Z4252,Z1186,Z1186⟩,⟨(R u43 Z1801 43),Z5020,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2532 49),Z6314,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z589,Z3563,Z7795,Z589⟩,⟨Z1321,Z4592,Z1321,Z1321⟩,⟨Z1990,(R Z5316 u22 22),Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z6821,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z933 u90 90),Z3762,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1505,(R (R (R Z4797 u8 8) u72 72) u126 126),Z1505,Z1505⟩,⟨Z2203,(R (R Z5504 u22 22) u126 126),Z2203,Z2203⟩,⟨Z2852,(R Z7238 u92 92),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u124 (R Z3101 u92 92) 124),(R Z7530 u92 92),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1127 70),(R (R Z4020 u8 8) u72 72),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u16 Z1631 16),(R (R Z4885 u8 8) u72 72),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5749,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z340,Z3324,Z7703,Z340⟩,⟨Z1219,(R Z4352 u22 22),Z1219,Z1219⟩,⟨Z1864,(R Z5215 u22 22),Z1864,Z1864⟩,⟨(R u49 Z2588 49),(R Z6540 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u109 Z663 109),Z3596,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1374,Z4708,Z1374,Z1374⟩,⟨Z2041,Z5358,Z2041,Z2041⟩,⟨(R Z2785 u126 126),Z6853,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z982,Z3813,Z982,Z982⟩,⟨(R (R Z1540 u14 14) u22 22),(R (R Z4814 u8 8) u72 72),(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨(R u107 Z2230 107),Z5546,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2870,Z7261,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3173,Z7597,(R u65 Z126 65)⟩,⟨Z1149,(R (R Z4046 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1655,Z4933,Z1655,Z1655⟩,⟨(R u49 Z2491 49),(R Z5781 u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3434,(R Z7738 u92 92),(R u65 Z446 65)⟩,⟨(R Z1248 u72 72),(R Z4426 u90 90),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1888,(R Z5246 u90 90),Z1888,Z1888⟩,⟨(R Z2650 u60 60),Z6642,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z772 u80 80),Z3637,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1412,(R (R Z4745 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2066,(R (R Z5418 u22 22) u90 90),Z2066,Z2066⟩,⟨Z2816,Z7087,Z2816,Z2816⟩⟩,⟨⟨Z999,Z3854,Z999,Z999⟩,⟨Z1579,(R (R (R Z4831 u8 8) u72 72) u90 90),Z1579,Z1579⟩,⟨(R u43 Z2251 43),Z5583,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2887,Z7423,Z2887,Z2887⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2970 u60 60),Z7453,(R u65 Z19 65)⟩,⟨Z1034,(R (R Z3973 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1603,(R (R Z4853 u8 8) u72 72),Z1603,Z1603⟩,⟨(R u109 Z2315 109),(R Z5649 u90 90),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z191,Z3258,(R Z7651 u92 92),Z191⟩,⟨Z1169,(R Z4196 u22 22),Z1169,Z1169⟩,⟨Z1768,Z4975,Z1768,Z1768⟩,⟨(R u113 Z2520 113),(R Z5862 u126 126),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3522,Z7782,(R u107 Z548 107)⟩,⟨Z1309,Z4556,Z1309,Z1309⟩,⟨(R Z1969 u6 6),Z5279,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u49 Z2682 49),Z6794,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z883,Z3715,Z883,Z883⟩,⟨Z1477,(R (R (R Z4784 u8 8) u22 22) u72 72),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5450 u22 22),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,Z7144,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u107 Z3042 107),Z7488,(R u1 Z37 1)⟩,⟨Z1077,(R (R Z4004 u8 8) u72 72),Z1077,Z1077⟩,⟨Z1619,(R (R Z4871 u8 8) u72 72),Z1619,Z1619⟩,⟨(R u45 Z2332 45),(R Z5707 u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R u124 Z3295 124),(R Z7688 u92 92),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1190,Z4296,Z1190,Z1190⟩,⟨(R u107 Z1827 107),Z5047,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),Z6366,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z615 u92 92),Z3572,Z7800,(R Z615 u92 92)⟩,⟨Z1325,Z4620,Z1325,Z1325⟩,⟨Z2017,Z5330,Z2017,Z2017⟩,⟨(R Z2756 u22 22),Z6833,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z957,Z3767,Z957,Z957⟩,⟨Z1510,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1510,Z1510⟩,⟨(R u43 Z2213 43),(R Z5516 u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2856,Z7246,Z2856,Z2856⟩⟩⟩,⟨⟨⟨Z88,Z3105,Z7534,Z88⟩,⟨Z1132,(R (R Z4026 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u16 Z1635 16),(R (R Z4890 u8 8) u72 72),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5759 u126 126),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z344,Z3351,Z7709,Z344⟩,⟨(R Z1226 u8 8),(R Z4372 u90 90),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1873,Z5223,Z1873,Z1873⟩,⟨(R u113 Z2603 113),Z6580,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z3602,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1383,(R Z4732 u126 126),Z1383,Z1383⟩,⟨Z2047,Z5377,Z2047,Z2047⟩,⟨Z2795,Z6857,Z2795,Z2795⟩⟩,⟨⟨Z986,Z3820,Z986,Z986⟩,⟨Z1547,(R (R Z4818 u8 8) u72 72),Z1547,Z1547⟩,⟨(R u107 Z2235 107),Z5554,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2874,Z7269,Z2874,Z2874⟩⟩⟩,⟨⟨⟨Z141,Z3181,Z7601,Z141⟩,⟨Z1153,(R Z4062 u22 22),Z1153,Z1153⟩,⟨(R Z1673 u92 92),Z4942,(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u49 Z2499 49),(R Z5788 u126 126),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z475,Z3473,(R Z7757 u92 92),Z475⟩,⟨(R Z1252 u72 72),(R Z4452 u90 90),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u45 Z1899 45),(R Z5256 u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2654 u60 60),Z6739,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z776,Z3654,Z776,Z776⟩,⟨Z1418,(R (R Z4750 u8 8) u72 72),Z1418,Z1418⟩,⟨Z2080,(R Z5427 u22 22),Z2080,Z2080⟩,⟨Z2820,Z7098,Z2820,Z2820⟩⟩,⟨⟨Z1003,Z3873,Z1003,Z1003⟩,⟨Z1583,(R (R (R (R Z4836 u8 8) u72 72) u90 90) u126 126),Z1583,Z1583⟩,⟨(R u107 Z2272 107),(R (R Z5596 u90 90) u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2891,Z7432,Z2891,Z2891⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2997 u90 90) u126 126),Z7457,(R u65 Z23 65)⟩,⟨(R Z1039 u92 92),(R (R Z3982 u8 8) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1607,(R (R Z4858 u8 8) u72 72),Z1607,Z1607⟩,⟨(R u109 Z2320 109),Z5662,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3263,Z7655,(R u1 Z206 1)⟩,⟨Z1178,Z4210,Z1178,Z1178⟩,⟨Z1775,Z4997,Z1775,Z1775⟩,⟨(R u49 Z2524 49),(R Z5871 u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3545,Z7786,(R u107 Z557 107)⟩,⟨Z1313,Z4570,Z1313,Z1313⟩,⟨(R u70 Z1979 70),Z5287,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2708 113),Z6800,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z906 u22 22),Z3722,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1490,(R (R Z4788 u8 8) u72 72),Z1490,Z1490⟩,⟨Z2175,(R Z5457 u22 22),Z2175,Z2175⟩,⟨Z2844,Z7193,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3080 124),Z7503,(R u1 Z44 1)⟩,⟨Z1090,(R (R Z4009 u8 8) u72 72),Z1090,Z1090⟩,⟨Z1623,(R (R Z4876 u8 8) u72 72),Z1623,Z1623⟩,⟨(R u109 Z2356 109),Z5712,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R u124 Z3307 124),(R Z7694 u92 92),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1194,(R (R Z4318 u22 22) u90 90),Z1194,Z1194⟩,⟨Z1841,Z5197,Z1841,Z1841⟩,⟨(R u113 Z2556 113),Z6428,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u45 Z638 45),Z3581,Z7814,(R u45 Z638 45)⟩,⟨Z1330,Z4656,Z1330,Z1330⟩,⟨Z2022,Z5339,Z2022,Z2022⟩,⟨Z2764,(R Z6843 u92 92),Z2764,Z2764⟩⟩,⟨⟨Z962,Z3793,Z962,Z962⟩,⟨Z1516,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1516,Z1516⟩,⟨(R u43 Z2222 43),Z5522,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2860,(R Z7251 u92 92),Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u109 Z3143 109),Z7538,(R u1 Z92 1)⟩,⟨Z1136,(R (R Z4031 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u16 Z1639 16),(R (R (R Z4896 u8 8) u72 72) u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2456,(R Z5766 u126 126),Z2456,Z2456⟩⟩,⟨⟨(R Z349 u72 72),Z3359,Z7720,(R Z349 u72 72)⟩,⟨Z1231,Z4398,Z1231,Z1231⟩,⟨Z1879,Z5229,Z1879,Z1879⟩,⟨(R u113 Z2614 113),Z6590,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z3615,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1400,(R (R Z4737 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2051,Z5392,Z2051,Z2051⟩,⟨Z2804,Z6870,Z2804,Z2804⟩⟩,⟨⟨Z991,Z3825,Z991,Z991⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z4822 u8 8) u72 72),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u107 Z2239 107),Z5567,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2878,Z7292,Z2878,Z2878⟩⟩⟩,⟨⟨⟨Z165,Z3220,Z7609,Z165⟩,⟨Z1157,(R Z4072 u90 90),Z1157,Z1157⟩,⟨(R (R Z1677 u80 80) u92 92),(R Z4954 u22 22),(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R u113 Z2508 113),Z5807,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3493,Z7769,(R u78 Z492 78)⟩,⟨Z1258,(R Z4468 u90 90),Z1258,Z1258⟩,⟨(R u109 Z1925 109),Z5260,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2662 124),Z6758,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u16 Z796 16),Z3675,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1425,(R (R (R Z4771 u8 8) u72 72) u90 90),Z1425,Z1425⟩,⟨Z2087,(R (R Z5434 u22 22) u90 90),Z2087,Z2087⟩,⟨Z2827,Z7110,Z2827,Z2827⟩⟩,⟨⟨Z1007,Z3877,Z1007,Z1007⟩,⟨Z1587,(R (R Z4840 u8 8) u72 72),Z1587,Z1587⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5609 u90 90),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u113 Z2924 113),Z7436,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u43 Z3018 43),Z7466,(R u65 Z27 65)⟩,⟨Z1062,(R (R (R Z3992 u8 8) u22 22) u72 72),Z1062,Z1062⟩,⟨Z1611,(R (R Z4862 u8 8) u72 72),Z1611,Z1611⟩,⟨(R u109 Z2324 109),(R Z5670 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3268,Z7659,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1182,Z4240,Z1182,Z1182⟩,⟨Z1781,Z5015,Z1781,Z1781⟩,⟨(R u49 Z2528 49),Z6006,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 Z576 16),Z3553,Z7790,(R u16 Z576 16)⟩,⟨Z1317,(R Z4582 u126 126),Z1317,Z1317⟩,⟨(R u70 Z1985 70),(R Z5305 u126 126),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2718 113),Z6809,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z922,Z3756,Z922,Z922⟩,⟨Z1498,(R (R Z4792 u8 8) u72 72),Z1498,Z1498⟩,⟨Z2195,(R Z5490 u22 22),Z2195,Z2195⟩,⟨Z2848,Z7201,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3092 124),(R Z7523 u92 92),(R u65 Z64 65)⟩,⟨Z1122,(R (R Z4015 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1627,(R (R (R Z4881 u8 8) u72 72) u126 126),Z1627,Z1627⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5723 u126 126),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R Z321 u8 8),(R Z3314 u126 126),Z7698,(R Z321 u8 8)⟩,⟨Z1201,(R Z4334 u22 22),Z1201,Z1201⟩,⟨Z1853,(R Z5210 u22 22),Z1853,Z1853⟩,⟨Z2575,Z6504,Z2575,Z2575⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3589,Z7834,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1365,Z4694,Z1365,Z1365⟩,⟨Z2029,(R (R Z5350 u90 90) u126 126),Z2029,Z2029⟩,⟨(R Z2781 u126 126),Z6849,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z970,Z3799,Z970,Z970⟩,⟨Z1520,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1520,Z1520⟩,⟨(R u107 Z2226 107),Z5538,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2866,Z7257,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u109 Z3151 109),Z7569,(R u65 Z116 65)⟩,⟨(R u70 Z1140 70),(R (R Z4036 u8 8) u72 72),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u16 Z1644 16),(R (R (R Z4903 u8 8) u72 72) u126 126),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R Z2484 u80 80),Z5775,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z406,Z3390,(R Z7734 u92 92),Z406⟩,⟨Z1238,(R Z4416 u126 126),Z1238,Z1238⟩,⟨Z1884,(R Z5238 u90 90),Z1884,Z1884⟩,⟨Z2628,Z6600,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z732 16),Z3620,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1408 u92 92),(R (R Z4741 u8 8) u72 72),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2057,Z5411,Z2057,Z2057⟩,⟨Z2810,Z6875,Z2810,Z2810⟩⟩,⟨⟨Z995,Z3830,Z995,Z995⟩,⟨Z1575,(R (R (R Z4827 u8 8) u72 72) u90 90),Z1575,Z1575⟩,⟨(R u43 Z2244 43),Z5577,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2882,Z7405,Z2882,Z2882⟩⟩⟩,⟨⟨⟨Z176,Z3236,Z7638,Z176⟩,⟨Z1161,Z4100,Z1161,Z1161⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4958 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),Z5828,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3500,Z7773,(R Z509 u90 90)⟩,⟨Z1292,Z4496,Z1292,Z1292⟩,⟨Z1943,Z5267,Z1943,Z1943⟩,⟨(R u124 Z2668 124),Z6781,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3684,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1435 u60 60),(R (R Z4775 u8 8) u72 72),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R Z2097 u72 72),(R (R Z5439 u22 22) u90 90),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2832,(R Z7129 u92 92),Z2832,Z2832⟩⟩,⟨⟨Z1018,Z3881,Z1018,Z1018⟩,⟨Z1591,(R (R Z4844 u8 8) u72 72),Z1591,Z1591⟩,⟨(R u45 Z2300 45),(R Z5616 u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2942,Z7443,Z2942,Z2942⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39153 ok39153)
